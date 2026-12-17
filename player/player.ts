// Play a scene from out/<id>.json: space plays and pauses, the arrow keys step between beats.
// The page follows the Lean build, and keeps its place when a scene is rebuilt.
import { MotionRenderer } from './render.ts'
import { type Compiled, type Timeline, anchorOf, beatAt, compile, timeOf } from './timeline.ts'

interface Proof { source: string; firstLine: number; steps: { id: string; line: number; endLine: number }[] }

const $ = <T extends Element>(id: string) => document.getElementById(id) as unknown as T
const svg = $<SVGSVGElement>('stage')
const proofEl = $<HTMLElement>('proof')
const caption = $<HTMLElement>('caption')
const playBtn = $<HTMLButtonElement>('play')
const beatsEl = $<HTMLElement>('beats')
const seek = $<HTMLInputElement>('seek')
const clock = $<HTMLElement>('clock')
const select = $<HTMLSelectElement>('scene')
const status = $<HTMLElement>('status')

const query = new URLSearchParams(location.search)
document.body.classList.toggle('bare', query.has('bare'))

const renderer = new MotionRenderer(svg)
let c: Compiled | null = null
let proof: Proof | null = null
let t = 0
let playing = false

function draw() {
  if (!c) return
  renderer.draw(t)
  const i = beatAt(c, t)
  const beat = c.tl.beats[i]
  seek.value = String(t)
  clock.textContent = `${t.toFixed(1)} / ${c.duration.toFixed(1)} s`
  // the beat's lines, shared out over it by length
  const lines = beat.script
  const total = lines.reduce((a, l) => a + l.length, 0)
  let upTo = 0
  const u = beat.dur ? (t - c.starts[i]) / beat.dur : 0
  caption.textContent = lines.find(l => (upTo += l.length) / total >= u) ?? lines.at(-1) ?? ''
  const step = proof?.steps.find(s => s.id === beat.id)
  ;[...proofEl.children].forEach((el, n) => {
    const line = n + (proof?.firstLine ?? 0)
    el.classList.toggle('lit', !!step && line >= step.line && line <= step.endLine)
  })
}

function setTime(x: number) { t = Math.min(Math.max(0, x), c?.duration ?? 0); draw() }

function setPlaying(p: boolean) {
  if (p && c && t >= c.duration) t = 0
  playing = p
  playBtn.textContent = p ? '❚❚' : '▶'
  playBtn.ariaLabel = p ? 'Pause' : 'Play'
  if (p) { last = performance.now(); requestAnimationFrame(tick) }
}

let last = 0
function tick(now: number) {
  if (!playing || !c) return
  setTime(t + Math.max(0, now - last) / 1000)
  last = now
  if (t >= c.duration) setPlaying(false)
  else requestAnimationFrame(tick)
}

async function load(id: string) {
  const r = await fetch(`out/${encodeURIComponent(id)}.json`)
  if (!r.ok) return
  const tl: Timeline & { proof?: Proof } = await r.json()
  const place = c && c.tl.id === tl.id ? anchorOf(c, t) : null
  c = compile(tl)
  t = place ? timeOf(c, place) : 0
  proof = tl.proof ?? null
  renderer.load(c)
  document.title = tl.title
  seek.max = String(c.duration)
  beatsEl.replaceChildren(...tl.beats.map((b, i) => {
    const el = document.createElement('button')
    el.textContent = el.title = b.id
    el.style.left = `${(c!.starts[i] / c!.duration) * 100}%`
    el.style.width = `${(b.dur / c!.duration) * 100}%`
    el.onclick = () => setTime(c!.starts[i])
    return el
  }))
  proofEl.hidden = !proof || query.has('bare')
  proofEl.replaceChildren(...(proof?.source.split('\n') ?? []).map(l => {
    const el = document.createElement('div')
    el.textContent = l || ' '
    return el
  }))
  await document.fonts.ready
  renderer.remeasure()
  draw()
}

async function refresh() {
  const list: { id: string; title: string }[] = await (await fetch('scenes')).json()
  const want = select.value || query.get('scene') || list[0]?.id
  select.replaceChildren(...list.map(s => new Option(s.title, s.id)))
  if (!want) return
  select.value = want
  await load(want)
}

playBtn.onclick = () => setPlaying(!playing)
seek.oninput = () => setTime(Number(seek.value))
select.onchange = () => {
  setPlaying(false)
  history.replaceState(null, '', `?scene=${encodeURIComponent(select.value)}`)
  void load(select.value)
}
addEventListener('keydown', e => {
  if (!c || e.target === select) return
  const i = beatAt(c, t)
  if (e.key === ' ') setPlaying(!playing)
  else if (e.key === 'ArrowRight') setTime(c.starts[i + 1] ?? c.duration)
  else if (e.key === 'ArrowLeft') setTime(t - c.starts[i] > 0.3 ? c.starts[i] : (c.starts[i - 1] ?? 0))
  else return
  e.preventDefault()
})

if (!query.has('bare')) {
  new EventSource('events').onmessage = m => {
    const e = JSON.parse(m.data)
    status.hidden = e.t === 'built'
    status.textContent = e.t === 'building' ? 'Building…' : (e.message ?? '')
    if (e.t === 'built') void refresh()
  }
}

await Promise.all([...document.fonts].map(f => f.load()))
await refresh()
// for player/render-video.ts
;(window as any).motion = { duration: () => c?.duration ?? 0, frame: setTime }
