// Render a scene to an MP4 or GIF with headless Chrome and ffmpeg, using the player's own renderer.
//   node player/render-video.ts <scene> out.mp4 [--fps 30] [--width 1920]
//   node player/render-video.ts <scene> still.png --at 4.5
// Needs the player running (node player/serve.ts; MOTION_URL if not on port 5180), ffmpeg, and
// Chrome (set CHROME if it is not found).
import { spawn } from 'node:child_process'
import fs from 'node:fs'
import os from 'node:os'
import path from 'node:path'

const URL_BASE = process.env.MOTION_URL ?? 'http://localhost:5180'
const CHROME = process.env.CHROME ?? [
  '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
  '/usr/bin/google-chrome', '/usr/bin/chromium', '/usr/bin/chromium-browser',
].find(p => fs.existsSync(p))

const [scene, out, ...rest] = process.argv.slice(2)
const opt = (k: string) => { const i = rest.indexOf(k); return i >= 0 ? rest[i + 1] : undefined }
if (!scene || !out) { console.error('usage: render-video.ts <scene> <out.mp4|out.gif|out.png> [--at s] [--fps n] [--width px]'); process.exit(2) }
if (!CHROME) { console.error('Chrome not found; set CHROME'); process.exit(1) }
const W = Number(opt('--width') ?? 1920)
const H = 2 * Math.round(W * 9 / 32)
const fps = Number(opt('--fps') ?? 30)

const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'motion-chrome-'))
const chrome = spawn(CHROME, ['--headless=new', '--hide-scrollbars', '--remote-debugging-port=0', `--user-data-dir=${profile}`, 'about:blank'], { stdio: 'ignore' })

async function connect() {
  const portFile = path.join(profile, 'DevToolsActivePort')
  for (let i = 0; i < 100; i++) {
    try {
      const port = fs.readFileSync(portFile, 'utf8').split('\n')[0]
      const list = await (await fetch(`http://127.0.0.1:${port}/json/list`)).json() as { type: string, webSocketDebuggerUrl: string }[]
      const page = list.find(p => p.type === 'page')
      if (page) {
        const ws = new WebSocket(page.webSocketDebuggerUrl)
        await new Promise((ok, no) => { ws.onopen = ok; ws.onerror = no })
        return ws
      }
    } catch { /* not up yet */ }
    await new Promise(r => setTimeout(r, 100))
  }
  throw new Error('Chrome did not start')
}

try {
  const ws = await connect()
  let id = 0
  const pending = new Map<number, (m: any) => void>()
  ws.onmessage = m => { const r = JSON.parse(String(m.data)); pending.get(r.id)?.(r); pending.delete(r.id) }
  const call = (method: string, params: object = {}) => new Promise<any>((ok, no) => {
    pending.set(++id, m => m.error ? no(new Error(`${method}: ${m.error.message}`)) : ok(m.result))
    ws.send(JSON.stringify({ id, method, params }))
  })
  const evaluate = async (expression: string) =>
    (await call('Runtime.evaluate', { expression, awaitPromise: true, returnByValue: true })).result.value
  await call('Emulation.setDeviceMetricsOverride', { width: W, height: H, deviceScaleFactor: 1, mobile: false })
  await call('Page.navigate', { url: `${URL_BASE}/?bare=1&scene=${encodeURIComponent(scene)}` })
  let duration = 0
  for (let i = 0; i < 100 && !duration; i++) {
    duration = await evaluate('window.motion?.duration() ?? 0')
    if (!duration) await new Promise(r => setTimeout(r, 100))
  }
  if (!duration) throw new Error(`scene ${scene} did not load from ${URL_BASE}`)
  const shot = async (t: number) => {
    await evaluate(`window.motion.frame(${t})`)
    return Buffer.from((await call('Page.captureScreenshot', { format: 'png' })).data, 'base64')
  }
  if (out.endsWith('.png')) fs.writeFileSync(out, await shot(Number(opt('--at') ?? 0)))
  else {
    const codec = out.endsWith('.gif')
      ? ['-filter_complex', 'split[a][b];[a]palettegen[p];[b][p]paletteuse=dither=none']
      : ['-c:v', 'libx264', '-crf', '18', '-pix_fmt', 'yuv420p', '-movflags', '+faststart']
    const ff = spawn('ffmpeg', ['-y', '-loglevel', 'error', '-f', 'image2pipe', '-framerate', String(fps), '-i', '-', ...codec, out], { stdio: ['pipe', 'inherit', 'inherit'] })
    const closed = new Promise<number | null>(r => ff.on('close', r))
    for (let f = 0; f <= Math.ceil(duration * fps); f++)
      if (!ff.stdin.write(await shot(f / fps))) await new Promise(r => ff.stdin.once('drain', r))
    ff.stdin.end()
    if (await closed) throw new Error('ffmpeg failed')
  }
  console.log(`wrote ${out}`)
  ws.close()
} finally {
  const exited = new Promise(r => chrome.once('exit', r))
  chrome.kill()
  await exited
  fs.rmSync(profile, { recursive: true, force: true, maxRetries: 5 })
}
