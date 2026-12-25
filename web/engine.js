// Runs web/sheet.wasm: the verified Lean engine and the text protocol in App/Protocol.lean.
// There is no spreadsheet logic in this file. Used by the page and by the tests.
export async function startEngine(bytes) {
  let memory
  const wasi = {
    clock_time_get(_id, _precision, out) {
      new DataView(memory.buffer).setBigUint64(out, BigInt(Math.round(performance.now() * 1e6)), true)
      return 0
    },
    fd_write(_fd, parts, count, out) {
      const view = new DataView(memory.buffer)
      let text = '', total = 0
      for (let i = 0; i < count; i++) {
        const at = view.getUint32(parts + 8 * i, true), length = view.getUint32(parts + 8 * i + 4, true)
        text += new TextDecoder().decode(new Uint8Array(memory.buffer, at, length))
        total += length
      }
      console.error(text)
      view.setUint32(out, total, true)
      return 0
    },
    proc_exit(code) { throw new Error(`the engine stopped (${code})`) },
  }
  const { instance } = await WebAssembly.instantiate(bytes, {
    wasi_snapshot_preview1: new Proxy(wasi, { get: (t, name) => t[name] ?? (() => 52) }), // 52: not supported
  })
  const lean = instance.exports
  memory = lean.memory
  lean._initialize?.()
  if (!lean.init()) throw new Error('the engine did not start')

  const send = (text, f) => {
    const bytes = new TextEncoder().encode(text + '\0')
    const p = lean.alloc(bytes.length)
    new Uint8Array(memory.buffer).set(bytes, p)
    try { return f(p) } finally { lean.release(p) }
  }
  const receive = (p) => {
    const all = new Uint8Array(memory.buffer)
    return new TextDecoder().decode(all.subarray(p, all.indexOf(0, p)))
  }
  const words = (p) => { const s = receive(p); return s ? s.split(' ') : [] }

  return {
    /** cells: [{ name, visible, content }]. Returns null, or { name, message } if it can't be loaded. */
    load(cells) {
      const text = cells.map((c) => `${c.name}\t${c.visible ? 1 : 0}\t${c.content}`).join('\n')
      const error = send(text, (p) => receive(lean.load(p)))
      if (!error) return null
      const [name, message] = error.split('\t')
      return { name, message }
    },
    /** edits: ['set 12 450', 'show 3', 'hide 4'], where the number is the cell's place in the list. */
    update(edits) { send(edits.join('\n'), (p) => lean.update(p)) },
    /** The cells computed by the latest load or update, in order. */
    recomputed: () => words(lean.recomputed()).map(Number),
    /** Every cell's value: a string of digits, '!' for division by zero, '?' for never computed. */
    values: () => words(lean.values()),
    race: {
      start: (groups) => lean.race_start_(groups),
      order: (times) => lean.race_order_(times),
      rate: (times) => lean.race_rate_(times),
      full: () => lean.race_full_(),
    },
  }
}
