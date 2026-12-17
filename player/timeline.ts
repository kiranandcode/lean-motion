// A Motion timeline (`razzle-motion/1`, written by the Lean library in Motion/) and its
// evaluation. Lean makes every decision; this only places beats on the clock and interpolates.
//
// Time: keyframe times are local to their beat, and beats follow each other with no gaps:
// that is animation time. The voice-over comp gives a time map (`Timing`) from the clock the scene
// plays by to animation time, which holds the animation where the narration paused it and retimes
// it so cues land on their words. Without one the two are the same.

export type Val = number | string | number[]
export type EaseName = 'linear' | 'smooth' | 'rushInto' | 'rushFrom' | 'thereAndBack'

export type Shape =
	| { kind: 'text'; text: string; size: number; font: 'serif' | 'sans' | 'mono'; weight: number }
	| { kind: 'rect'; w: number; h: number; radius: number }
	| { kind: 'circle'; r: number }
	| { kind: 'line'; a: [number, number]; b: [number, number]; arrow: boolean }
	| { kind: 'path'; d: string }
	/** Cubic Béziers whose points are the `pts` property: x0 y0, then c1 c2 p per segment. */
	| { kind: 'curve'; closed: boolean; arrow: boolean }

export interface Props {
	x: number
	y: number
	opacity: number
	scale: number
	rotation: number
	fill: string
	stroke: string
	strokeWidth: number
	draw: number
	/** A curve's points, relative to (x, y), y up. */
	pts?: number[]
}

export interface MotionObject {
	id: string
	z: number
	shape: Shape
	init: Props
}

export interface MotionBeat {
	id: string
	dur: number
	script: string[]
	tactic?: string
	/** Moments of the beat to land on a spoken word (Lean's `cue`). */
	cues?: { t: number; word: string }[]
}

export interface MotionKey {
	target: string
	prop: keyof Props
	beat: number
	t0: number
	t1: number
	from: Val
	to: Val
	ease: EaseName
}

export interface Timeline {
	format: 'razzle-motion/1'
	id: string
	title: string
	background: string
	frame: { w: number; h: number }
	objects: MotionObject[]
	beats: MotionBeat[]
	keys: MotionKey[]
}

/** The comp's time map: [clock time, animation time] knots, linear between, nondecreasing; and
 *  when each beat starts on the clock. */
export interface Timing {
	knots: [number, number][]
	starts: number[]
	duration: number
}

const smooth = (t: number) => {
	// manim's smooth: a sigmoid rescaled to [0, 1]
	const s = (x: number) => 1 / (1 + Math.exp(-x))
	const k = 10
	const e = s(-k / 2)
	return Math.min(1, Math.max(0, (s(k * (t - 0.5)) - e) / (1 - 2 * e)))
}

export const ease: Record<EaseName, (t: number) => number> = {
	linear: (t) => t,
	smooth,
	rushInto: (t) => 2 * smooth(t / 2),
	rushFrom: (t) => 2 * smooth(t / 2 + 0.5) - 1,
	thereAndBack: (t) => smooth(t < 0.5 ? 2 * t : 2 - 2 * t),
}

const parseHex = (c: string): [number, number, number] | null => {
	const m = /^#([0-9a-f]{6})$/i.exec(c)
	if (!m) return null
	const n = parseInt(m[1], 16)
	return [(n >> 16) & 255, (n >> 8) & 255, n & 255]
}

const hex = (r: number, g: number, b: number) =>
	'#' + [r, g, b].map((v) => Math.round(v).toString(16).padStart(2, '0')).join('')

export function lerp(a: Val, b: Val, u: number): Val {
	if (typeof a === 'number' && typeof b === 'number') return a + (b - a) * u
	// Lean aligns both ends of a morph to the same number of points.
	if (Array.isArray(a) && Array.isArray(b) && a.length === b.length) return a.map((v, i) => v + (b[i] - v) * u)
	const ca = typeof a === 'string' ? parseHex(a) : null
	const cb = typeof b === 'string' ? parseHex(b) : null
	if (ca && cb) return hex(...(ca.map((v, i) => v + (cb[i] - v) * u) as [number, number, number]))
	return u < 1 ? a : b
}

interface Track {
	/** Absolute start/end, from beat layout. */
	keys: { s: number; e: number; key: MotionKey }[]
}

export interface Compiled {
	tl: Timeline
	/** When each beat starts on the clock. */
	starts: number[]
	/** When each beat starts in animation time. */
	animStarts: number[]
	duration: number
	/** The time map's knots (clock time, animation time). */
	knots: [number, number][]
	/** Stretches of the clock where the animation holds. */
	holds: [number, number][]
	tracks: Map<string, Track>
	order: MotionObject[]
}

/** Compile a timeline, played by `timing` if it was made for these beats. */
export function compile(tl: Timeline, timing?: Timing | null): Compiled {
	const animStarts: number[] = []
	let total = 0
	for (const b of tl.beats) {
		animStarts.push(total)
		total += b.dur
	}
	const fits =
		!!timing &&
		timing.starts.length === tl.beats.length &&
		timing.knots.length >= 2 &&
		Math.abs(timing.knots[timing.knots.length - 1][1] - total) < 1e-2
	const knots: [number, number][] = fits ? timing!.knots : [[0, 0], [total, total]]
	const starts = fits ? timing!.starts : animStarts
	const duration = fits ? timing!.duration : total
	const holds: [number, number][] = []
	for (let i = 1; i < knots.length; i++) {
		const [t0, a0] = knots[i - 1]
		const [t1, a1] = knots[i]
		if (t1 - t0 > 1e-3 && Math.abs(a1 - a0) < 1e-6) holds.push([t0, t1])
	}
	const tracks = new Map<string, Track>()
	for (const key of tl.keys) {
		const id = `${key.target}\u0000${key.prop}`
		let tr = tracks.get(id)
		if (!tr) tracks.set(id, (tr = { keys: [] }))
		const s = (animStarts[key.beat] ?? 0) + key.t0
		tr.keys.push({ s, e: s + (key.t1 - key.t0), key })
	}
	// Stable: keys emitted in order at the same instant keep that order.
	for (const tr of tracks.values()) tr.keys.sort((a, b) => a.s - b.s)
	const order = [...tl.objects].sort((a, b) => a.z - b.z)
	return { tl, starts, animStarts, duration, knots, holds, tracks, order }
}

/** Animation time at clock time `t`. */
export function animAt(c: Compiled, t: number): number {
	const k = c.knots
	if (t <= k[0][0]) return k[0][1]
	let lo = 0
	let hi = k.length - 1
	if (t >= k[hi][0]) return k[hi][1]
	while (hi - lo > 1) {
		const mid = (lo + hi) >> 1
		if (k[mid][0] <= t) lo = mid
		else hi = mid
	}
	const [t0, a0] = k[lo]
	const [t1, a1] = k[hi]
	return t1 > t0 ? a0 + ((a1 - a0) * (t - t0)) / (t1 - t0) : a1
}

/** One property of one object at clock time `t`. */
export const valueAt = (c: Compiled, o: MotionObject, prop: keyof Props, t: number): Val | undefined =>
	valueAtAnim(c, o, prop, animAt(c, t))

/** One property of one object at animation time `t`. */
function valueAtAnim(c: Compiled, o: MotionObject, prop: keyof Props, t: number): Val | undefined {
	const tr = c.tracks.get(`${o.id}\u0000${prop}`)
	let v: Val | undefined = o.init[prop]
	if (!tr) return v
	for (const { s, e, key } of tr.keys) {
		if (t < s) break
		if (t >= e) {
			v = key.ease === 'thereAndBack' ? key.from : key.to
			continue
		}
		const u = ease[key.ease]((t - s) / (e - s))
		return lerp(key.from, key.to, u)
	}
	return v
}

const PROPS: (keyof Props)[] = ['x', 'y', 'opacity', 'scale', 'rotation', 'fill', 'stroke', 'strokeWidth', 'draw', 'pts']

export function propsAt(c: Compiled, o: MotionObject, t: number): Props {
	const p = {} as Record<keyof Props, Val | undefined>
	const a = animAt(c, t)
	for (const k of PROPS) p[k] = valueAtAnim(c, o, k, a)
	return p as unknown as Props
}

/** The animation offset into beat `i` at clock time `t`. */
export const animOffset = (c: Compiled, i: number, t: number): number =>
	Math.min(Math.max(0, animAt(c, t) - (c.animStarts[i] ?? 0)), c.tl.beats[i]?.dur ?? 0)

/** The beat showing at `t` (while it animates or holds). */
export function beatAt(c: Compiled, t: number): number {
	let i = 0
	while (i + 1 < c.starts.length && c.starts[i + 1] <= t) i++
	return i
}

/** Where a time sits, by beat id, so it survives a recompile with other holds or a new scene. */
export interface Anchor {
	beat: string
	offset: number
}

export const anchorOf = (c: Compiled, t: number): Anchor => {
	const i = beatAt(c, t)
	return { beat: c.tl.beats[i]?.id ?? '', offset: t - (c.starts[i] ?? 0) }
}

export const timeOf = (c: Compiled, a: Anchor): number => {
	const i = c.tl.beats.findIndex((b) => b.id === a.beat)
	if (i < 0) return 0
	const next = c.starts[i + 1] ?? c.duration
	return Math.min(c.starts[i] + a.offset, next)
}
