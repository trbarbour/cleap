// @ts-check
// Step I42: runs GitHub's own download action, unchanged, against a local server and on a clock that only moves when
// nothing else can happen. Loaded before the action: node --import ./clocked.mjs dist/index.js (see action_replay.py).
//
// I42_CASE holds what the store's server does at each attempt, as JSON (the last entry repeats):
//   {"do": "refuse"}                        503
//   {"do": "mute"}                          the connection is accepted, no answer comes
//   {"do": "send", "sizes": [..], "gap": S, "then": "end" | "silence" | "cut", "corrupt": bool, "unsized": bool}
// Prints one JSON line for each event, with the clock's seconds, and stops the process at I42_LIMIT seconds, as the job's
// limit does.
import http from 'node:http'
import net from 'node:net'

/** @typedef {{do: 'refuse' | 'mute' | 'send', sizes?: number[], gap?: number, then?: 'end' | 'silence' | 'cut', corrupt?: boolean, unsized?: boolean}} Attempt */

const real = { setTimeout: globalThis.setTimeout, now: Date.now.bind(Date) }
const attempts = /** @type {Attempt[]} */ (JSON.parse(process.env.I42_CASE ?? '[]'))
const limit = Number(process.env.I42_LIMIT ?? '1800') * 1000
const store = Buffer.alloc(Number(process.env.I42_SIZE ?? '1000'), 'x')
const began = real.now()
let clock = 0

/** @param {string} what @param {Record<string, unknown>} [more] */
const note = (what, more = {}) => console.log('i42 ' + JSON.stringify({ at: clock / 1000, what, ...more }))

class Timer {
  /** @param {() => void} run @param {number} ms @param {boolean} counts */
  constructor(run, ms, counts) {
    this.run = run
    this.ms = Math.max(1, ms)
    this.counts = counts
    this.due = 0
    this.refresh()
  }
  refresh() { this.due = clock + this.ms; timers.add(this); return this }
  close() { timers.delete(this); return this }
  ref() { this.counts = true; return this }
  unref() { this.counts = false; return this }
  hasRef() { return this.counts }
  [Symbol.toPrimitive]() { return 0 }
}
/** @type {Set<Timer>} */
const timers = new Set()

// The action's timers, its clock, and the idle limits of sockets, all on this clock.
Object.assign(globalThis, {
  setTimeout: (/** @type {(...a: unknown[]) => void} */ f, /** @type {number} */ ms = 1, /** @type {unknown[]} */ ...a) => new Timer(() => f(...a), ms, true),
  clearTimeout: (/** @type {unknown} */ t) => { if (t instanceof Timer) t.close() },
})
Date.now = () => began + clock
/** @type {WeakMap<net.Socket, Timer>} */
const idle = new WeakMap()
const socket = /** @type {any} */ (net.Socket.prototype)
/** @param {number} ms @param {() => void} [f] */
socket.setTimeout = function (ms, f) {
  idle.get(this)?.close()
  if (f) this.once('timeout', f)
  if (ms > 0) idle.set(this, new Timer(() => { note('socket idle limit', { limit: ms / 1000 }); this.emit('timeout') }, ms, false))
  return this
}
const touched = socket._unrefTimer
let activity = 0
socket._unrefTimer = function () { activity++; idle.get(this)?.refresh(); return touched.call(this) }

// The clock moves to the next timer only after the process has been quiet for a while of real time: no timer ran, and no
// local socket sent or received anything.
const quiet = 25
let seen = -1
let open = 0
const later = () => { real.setTimeout(turn, quiet) }
const turn = () => {
  if (activity !== seen) { seen = activity; later(); return }
  // Without a timer of the action or an unanswered request, the action is over. The server's side of its spare connections
  // is in this process too and would keep it alive.
  const waiting = open > 0 || [...timers].some(x => x.hasRef())
  if (!waiting) process.exit()
  const next = [...timers].sort((a, b) => a.due - b.due)[0]
  if (next && next.due <= limit) {
    timers.delete(next)
    clock = Math.max(clock, next.due)
    activity++
    next.run()
  } else {
    clock = limit
    note('job limit')
    process.exit(137)
  }
  later()
}

let served = 0
/** @param {http.ServerResponse} res @param {unknown} body */
const json = (res, body) => { res.setHeader('content-type', 'application/json'); res.end(JSON.stringify(body)) }
const server = http.createServer((req, res) => {
  const path = req.url ?? ''
  if (path.endsWith('/ListArtifacts')) {
    json(res, { artifacts: [{ workflow_run_backend_id: 'r', workflow_job_run_backend_id: 'j', database_id: '1', name: 'store', size: String(store.length), digest: process.env.I42_DIGEST }] })
  } else if (path.endsWith('/GetSignedArtifactURL')) {
    json(res, { signed_url: `http://127.0.0.1:${/** @type {net.AddressInfo} */ (server.address()).port}/blob?sig=secret` })
  } else {
    const a = attempts[Math.min(served++, attempts.length - 1)]
    note('request', { attempt: served, answer: a.do })
    open++
    res.on('close', () => { open-- })
    if (a.do === 'refuse') { res.statusCode = 503; res.end('busy') }
    if (a.do === 'send') send(res, a)
  }
})

/** @param {http.ServerResponse} res @param {Attempt} a */
const send = (res, a) => {
  const body = a.corrupt ? Buffer.alloc(store.length, 'y') : store
  res.setHeader('content-type', 'application/octet-stream')
  res.setHeader('content-disposition', 'attachment; filename="store"')
  if (!a.unsized) res.setHeader('content-length', String(body.length))
  res.flushHeaders()
  let from = 0
  const sizes = [...(a.sizes ?? [body.length])]
  const step = () => {
    if (res.destroyed) return
    const n = sizes.shift()
    if (n === undefined) {
      if (a.then === 'cut') res.destroy()
      else if (a.then !== 'silence') res.end()
      return
    }
    res.write(body.subarray(from, from += n))
    new Timer(step, (a.gap ?? 0) * 1000, false)
  }
  step()
}

await new Promise(ready => server.listen(0, '127.0.0.1', () => ready(undefined)))
server.unref()
const at = `http://127.0.0.1:${/** @type {net.AddressInfo} */ (server.address()).port}/`
const claims = Buffer.from(JSON.stringify({ scp: 'Actions.Results:r:j' })).toString('base64url')
Object.assign(process.env, { ACTIONS_RESULTS_URL: at, ACTIONS_RUNTIME_TOKEN: `e30.${claims}.x`, NO_PROXY: '*', no_proxy: '*' })
process.on('exit', code => note('exit', { code, attempts: served }))
later()
