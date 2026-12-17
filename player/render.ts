// Draw a compiled Motion timeline at a time into an <svg>. Deterministic in `t`, so the same
// code renders the live player and exported frames. Units are scene units, y up (manim's).

import { type Compiled, type MotionObject, type Props, propsAt } from './timeline.ts'

const NS = 'http://www.w3.org/2000/svg'
const FONTS = {
	serif: "'Libre Baskerville', Georgia, serif",
	sans: "'Inter', system-ui, sans-serif",
	mono: "'Roboto Mono', ui-monospace, monospace",
}

interface Node {
	g: SVGGElement
	el: SVGGraphicsElement
	clip?: SVGRectElement
	/** Text width, measured once the fonts are in. */
	width?: number
	/** The curve points last drawn. */
	pts?: number[]
}

/** SVG path data for a curve's points (y up, so flipped). */
const curvePath = (pts: number[], closed: boolean) => {
	const f = (i: number) => `${pts[i]} ${-pts[i + 1]}`
	let d = `M${f(0)}`
	for (let i = 2; i + 5 < pts.length; i += 6) d += `C${f(i)} ${f(i + 2)} ${f(i + 4)}`
	return closed ? d + 'Z' : d
}

const el = <K extends keyof SVGElementTagNameMap>(tag: K, attrs: Record<string, string | number> = {}) => {
	const e = document.createElementNS(NS, tag)
	for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, String(v))
	return e
}

export class MotionRenderer {
	readonly svg: SVGSVGElement
	private nodes = new Map<string, Node>()
	private c!: Compiled
	private uid = Math.random().toString(36).slice(2, 7)

	constructor(svg: SVGSVGElement) {
		this.svg = svg
	}

	load(c: Compiled) {
		this.c = c
		const { w, h } = c.tl.frame
		this.svg.setAttribute('viewBox', `${-w / 2} ${-h / 2} ${w} ${h}`)
		this.svg.replaceChildren()
		this.nodes.clear()
		const defs = el('defs')
		const marker = el('marker', {
			id: `${this.uid}-arrow`, viewBox: '0 0 10 10', refX: 8, refY: 5,
			markerWidth: 5, markerHeight: 5, orient: 'auto-start-reverse',
		})
		marker.append(el('path', { d: 'M0,0 L10,5 L0,10 z', fill: 'context-stroke' }))
		defs.append(marker)
		this.svg.append(defs, el('rect', { x: -w / 2, y: -h / 2, width: w, height: h, fill: c.tl.background }))
		for (const o of c.order) this.svg.append(this.make(o, defs).g)
	}

	private make(o: MotionObject, defs: SVGDefsElement): Node {
		const g = el('g')
		const s = o.shape
		let node: Node
		switch (s.kind) {
			case 'text': {
				const t = el('text', {
					'text-anchor': 'middle', 'dominant-baseline': 'central',
					'font-size': s.size, 'font-family': FONTS[s.font], 'font-weight': s.weight,
				})
				t.textContent = s.text
				t.style.whiteSpace = 'pre'
				const clipId = `${this.uid}-c-${o.id}`
				const cp = el('clipPath', { id: clipId })
				const clip = el('rect', { y: -s.size * 2, height: s.size * 4 })
				cp.append(clip)
				defs.append(cp)
				t.setAttribute('clip-path', `url(#${clipId})`)
				g.append(t)
				node = { g, el: t, clip }
				break
			}
			case 'rect':
				node = { g, el: el('rect', { x: -s.w / 2, y: -s.h / 2, width: s.w, height: s.h, rx: s.radius, pathLength: 1 }) }
				g.append(node.el)
				break
			case 'circle':
				node = { g, el: el('circle', { r: s.r, pathLength: 1 }) }
				g.append(node.el)
				break
			case 'line': {
				const l = el('line', { x1: s.a[0], y1: -s.a[1], x2: s.b[0], y2: -s.b[1], pathLength: 1, 'stroke-linecap': 'round' })
				node = { g, el: l }
				g.append(l)
				break
			}
			case 'curve': {
				const p = el('path', { pathLength: 1, 'stroke-linecap': 'round', 'stroke-linejoin': 'round' })
				g.append(p)
				node = { g, el: p }
				break
			}
			case 'path': {
				const flip = el('g', { transform: 'scale(1,-1)' })
				const p = el('path', { d: s.d, pathLength: 1 })
				flip.append(p)
				g.append(flip)
				node = { g, el: p }
				break
			}
		}
		this.nodes.set(o.id, node)
		return node
	}

	draw(t: number) {
		for (const o of this.c.order) {
			const n = this.nodes.get(o.id)!
			const p = propsAt(this.c, o, t)
			if (p.opacity <= 0.001) {
				n.g.setAttribute('display', 'none')
				continue
			}
			n.g.removeAttribute('display')
			n.g.setAttribute('transform', `translate(${p.x} ${-p.y}) rotate(${-p.rotation}) scale(${p.scale})`)
			n.g.setAttribute('opacity', String(p.opacity))
			this.paint(o, n, p)
		}
	}

	private paint(o: MotionObject, n: Node, p: Props) {
		const d = Math.min(1, Math.max(0, p.draw))
		if (o.shape.kind === 'text') {
			n.el.setAttribute('fill', p.fill)
			if (n.width === undefined || n.width === 0) {
				try { n.width = n.el.getBBox().width } catch { n.width = 0 }
			}
			const w = n.width || o.shape.text.length * o.shape.size * 0.6
			n.clip!.setAttribute('x', String(-w / 2 - o.shape.size))
			n.clip!.setAttribute('width', String(d >= 1 ? w + 2 * o.shape.size : o.shape.size + w * d))
			return
		}
		if (o.shape.kind === 'curve' && p.pts && p.pts !== n.pts) {
			n.pts = p.pts
			n.el.setAttribute('d', curvePath(p.pts, o.shape.closed))
		}
		// Strokes draw on over the first part of `draw`; fills come in over the rest.
		const strokeU = Math.min(1, d / 0.7)
		const fillU = Math.max(0, (d - 0.6) / 0.4)
		// An arrowhead appears once its line has reached it.
		if ((o.shape.kind === 'line' || o.shape.kind === 'curve') && o.shape.arrow) {
			if (strokeU >= 1) n.el.setAttribute('marker-end', `url(#${this.uid}-arrow)`)
			else n.el.removeAttribute('marker-end')
		}
		n.el.setAttribute('stroke', p.stroke)
		n.el.setAttribute('stroke-width', String(p.strokeWidth))
		n.el.setAttribute('fill', p.fill)
		n.el.setAttribute('fill-opacity', String(fillU))
		if (strokeU < 1) {
			n.el.setAttribute('stroke-dasharray', `${strokeU} 1`)
		} else n.el.removeAttribute('stroke-dasharray')
	}

	/** Font metrics change once web fonts load; measure again. */
	remeasure() {
		for (const n of this.nodes.values()) n.width = undefined
	}
}
