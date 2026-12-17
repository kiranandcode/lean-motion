// The player's server: serves the player and out/*.json, and rebuilds a scene when its Lean file
// (or the library) is saved. No dependencies.   node player/serve.ts [--port 5180]
import { spawn } from 'node:child_process'
import fs from 'node:fs'
import http from 'node:http'
import { stripTypeScriptTypes } from 'node:module'
import path from 'node:path'

const HERE = import.meta.dirname
const ROOT = path.resolve(HERE, '..')
const OUT = path.join(ROOT, 'out')
const TYPES: Record<string, string> = {
  '.html': 'text/html; charset=utf-8', '.css': 'text/css', '.ts': 'text/javascript',
  '.json': 'application/json', '.woff2': 'font/woff2',
}

const clients = new Set<http.ServerResponse>()
const emit = (e: object) => { for (const c of clients) c.write(`data: ${JSON.stringify(e)}\n\n`) }

function scenes() {
  if (!fs.existsSync(OUT)) return []
  return fs.readdirSync(OUT).filter(n => n.endsWith('.json')).flatMap(n => {
    try {
      const tl = JSON.parse(fs.readFileSync(path.join(OUT, n), 'utf8'))
      return [{ id: tl.id, title: tl.title, duration: tl.beats.reduce((a: number, b: { dur: number }) => a + b.dur, 0) }]
    } catch { return [] } // half-written
  })
}

function lake(args: string[]): Promise<{ code: number, output: string }> {
  return new Promise(resolve => {
    const p = spawn('lake', args, { cwd: ROOT, env: { ...process.env, MOTION_OUT: OUT } })
    let output = ''
    p.stdout.on('data', d => { output += d })
    p.stderr.on('data', d => { output += d })
    p.on('error', e => resolve({ code: 1, output: String(e) }))
    p.on('close', code => resolve({ code: code ?? 1, output }))
  })
}

/** Build the library and proofs, then elaborate each scene file, which writes its JSON. */
async function build(files: string[]) {
  emit({ t: 'building' })
  let r = await lake(['build'])
  for (const f of files) if (r.code === 0) r = await lake(['env', 'lean', `Scenes/${f}`])
  console.log(r.output.trim())
  emit(r.code === 0 ? { t: 'built' } : { t: 'error', message: r.output.trim() })
}

const sceneFiles = () => fs.readdirSync(path.join(ROOT, 'Scenes')).filter(n => n.endsWith('.lean'))

// One build at a time; saves made during a build are built after it.
const dirty = new Set<string>()
let building = false
let timer: NodeJS.Timeout | undefined
function later(files: string[]) {
  files.forEach(f => dirty.add(f))
  clearTimeout(timer)
  timer = setTimeout(run, 150)
}
async function run() {
  if (building) return
  building = true
  while (dirty.size) {
    const files = [...dirty].filter(f => fs.existsSync(path.join(ROOT, 'Scenes', f)))
    dirty.clear()
    await build(files)
  }
  building = false
}

for (const dir of ['Scenes', 'Motion', 'Proofs'])
  fs.watch(path.join(ROOT, dir), (_, name) => {
    if (name && /^[A-Za-z0-9].*\.lean$/.test(name)) later(dir === 'Scenes' ? [name] : sceneFiles())
  })

const i = process.argv.indexOf('--port')
const port = i >= 0 ? Number(process.argv[i + 1]) : 5180

http.createServer((req, res) => {
  const url = decodeURIComponent(new URL(req.url ?? '/', 'http://x').pathname)
  if (url === '/events') {
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache' })
    res.write('\n')
    clients.add(res)
    req.on('close', () => clients.delete(res))
    return
  }
  if (url === '/scenes') {
    res.writeHead(200, { 'Content-Type': 'application/json' })
    res.end(JSON.stringify(scenes()))
    return
  }
  const base = url.startsWith('/out/') ? ROOT : HERE
  const file = path.join(base, url === '/' ? 'index.html' : url)
  const type = TYPES[path.extname(file)]
  if (!file.startsWith(base + path.sep) || !type || !fs.existsSync(file)) { res.writeHead(404).end('not found'); return }
  res.writeHead(200, { 'Content-Type': type, 'Cache-Control': 'no-cache' })
  res.end(file.endsWith('.ts') ? stripTypeScriptTypes(fs.readFileSync(file, 'utf8')) : fs.readFileSync(file))
}).listen(port, '127.0.0.1', () => {
  console.log(`motion: http://localhost:${port}`)
  if (!scenes().length) later(sceneFiles())
})
