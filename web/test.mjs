// Tests the file the page really loads, web/sheet.wasm, against a spreadsheet written separately
// here in JavaScript. The proofs stop at the Lean code. This covers the rest: the parser, the
// meaning of each operator, the compiler, and the glue.
//
// node web/test.mjs [number of sheets] [seed]
import fs from 'node:fs'
import { startEngine } from './engine.js'

const sheets = Number(process.argv[2] ?? 1500)
let seed = Number(process.argv[3] ?? 1) >>> 0
// a small random number generator (mulberry32), so that failures can be repeated
const random = () => {
  seed = (seed + 0x6d2b79f5) >>> 0
  let t = seed
  t = Math.imul(t ^ (t >>> 15), t | 1)
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61)
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296
}
const below = (n) => Math.floor(random() * n)
const pick = (list) => list[below(list.length)]

const nameOf = (i) => String.fromCharCode(65 + (i % 5)) + (Math.floor(i / 5) + 1)
const ERROR = '!'

// ---- Random formulas: their text, their inputs, and how to work them out ----
const floorDiv = (a, b) => { const q = a / b; return a % b !== 0n && (a < 0n) !== (b < 0n) ? q - 1n : q }
const bit = (b) => (b ? 1n : 0n)
const operators = {
  '+': [2, (a, b) => a + b], '-': [2, (a, b) => a - b], '*': [3, (a, b) => a * b],
  '/': [3, (a, b) => (b === 0n ? ERROR : floorDiv(a, b))],
  '=': [1, (a, b) => bit(a === b)], '<>': [1, (a, b) => bit(a !== b)], '<': [1, (a, b) => bit(a < b)],
  '<=': [1, (a, b) => bit(a <= b)], '>': [1, (a, b) => bit(a > b)], '>=': [1, (a, b) => bit(a >= b)],
}
const strict = (f) => (a, b) => (a === ERROR || b === ERROR ? ERROR : f(a, b))
const folds = { SUM: strict((a, b) => a + b), MIN: strict((a, b) => (a < b ? a : b)), MAX: strict((a, b) => (a > b ? a : b)) }

/** level: how tightly the text binds. Parentheses are added only where they are needed. */
function formula(depth, usable) {
  const sub = (min = 0) => {
    const f = formula(depth - 1, usable)
    return f.level < min || random() < 0.05 ? { ...f, text: `(${f.text})`, level: 9 } : f
  }
  const kind = depth === 0 ? below(2) : below(9)
  if (kind === 0 || !usable.length) { const n = below(30); return { text: `${n}`, level: 9, uses: [], run: () => BigInt(n) } }
  if (kind <= 2) { const c = pick(usable); return { text: nameOf(c), level: 9, uses: [c], run: (v) => v(c) } }
  if (kind <= 5) {
    const o = pick(Object.keys(operators)), [level, f] = operators[o]
    const a = sub(level), b = sub(level + 1), s = pick(['', ' '])
    return { text: a.text + s + o + s + b.text, level, uses: [...a.uses, ...b.uses], run: (v) => strict(f)(a.run(v), b.run(v)) }
  }
  if (kind === 6) {
    const [a, b, c] = [sub(), sub(), sub()]
    return { text: `IF(${a.text}, ${b.text},${c.text})`, level: 9, uses: [...a.uses, ...b.uses, ...c.uses],
      run: (v) => { const t = a.run(v); return t === ERROR ? ERROR : t !== 0n ? b.run(v) : c.run(v) } }
  }
  if (kind === 7) {
    const [a, b] = [sub(), sub()]
    return { text: `iferror(${a.text}, ${b.text})`, level: 9, uses: [...a.uses, ...b.uses],
      run: (v) => { const x = a.run(v); return x === ERROR ? b.run(v) : x } }
  }
  // a rectangle, if one fits
  const c1 = below(5), r1 = below(4), c2 = c1 + below(5 - c1), r2 = r1 + below(3)
  const cells = []
  for (let r = r1; r <= r2; r++) for (let c = c1; c <= c2; c++) cells.push(r * 5 + c)
  if (!cells.every((c) => usable.includes(c))) { const c = pick(usable); return { text: `-${nameOf(c)}`, level: 9, uses: [c], run: (v) => { const x = v(c); return x === ERROR ? ERROR : -x } } }
  const o = pick(Object.keys(folds)), extra = sub()
  return { text: `${o}(${nameOf(cells[0])}:${nameOf(cells.at(-1))},${extra.text})`, level: 9, uses: [...cells, ...extra.uses],
    run: (v) => folds[o](cells.map(v).reduce(folds[o]), extra.run(v)) }
}

// ---- The slow spreadsheet ----
function scratch(cells) {
  const memo = []
  const value = (c) => (memo[c] ??= cells[c].formula ? cells[c].formula.run(value) : cells[c].typed)
  return cells.map((_, c) => value(c))
}
function needed(cells) {
  const seen = new Set()
  const visit = (c) => { if (!seen.has(c)) { seen.add(c); cells[c].formula?.uses.forEach(visit) } }
  cells.forEach((cell, c) => cell.visible && visit(c))
  return seen
}

const engine = await startEngine(fs.readFileSync(new URL('./sheet.wasm', import.meta.url)))
let updates = 0, computed = 0, possible = 0

for (let n = 0; n < sheets; n++) {
  const start = seed
  const fail = (why) => { console.log(`wasm: ${why}\nseed ${start}`); process.exit(1) }
  const size = 2 + below(38)
  // cells may use any cell that comes earlier in a random order, so formulas point both ways
  const order = [...Array(size).keys()].sort(() => random() - 0.5)
  const cells = Array(size)
  order.forEach((c, i) => {
    const f = random() < 0.35 || i === 0 ? null : formula(below(4), order.slice(0, i))
    cells[c] = { formula: f, typed: BigInt(below(40) - 12), visible: random() < 0.6 }
  })
  const error = engine.load(cells.map((c, i) => ({ name: nameOf(i), visible: c.visible, content: c.formula ? `=${c.formula.text}` : `${c.typed}` })))
  if (error) fail(`did not load: ${error.name} ${error.message}: ${cells.map((c, i) => `${nameOf(i)}=${c.formula?.text ?? c.typed}`).join('; ')}`)

  const last = Array(size).fill(null) // the values of a cell's inputs, each time since it was computed
  for (let k = 0; ; k++) {
    const right = scratch(cells), need = needed(cells), log = engine.recomputed(), shown = engine.values()
    for (const h of last) h?.push(right)
    cells.forEach((cell, c) => {
      if (cell.visible && shown[c] !== `${right[c]}`) fail(`${nameOf(c)} shows ${shown[c]}, not ${right[c]}: ${cell.formula?.text}`)
    })
    if (new Set(log).size !== log.length) fail('computed a cell twice')
    for (const c of log) {
      if (!cells[c].formula) fail('computed a typed cell')
      if (!need.has(c)) fail(`computed ${nameOf(c)}, which nothing visible needs`)
      if (last[c] && !cells[c].formula.uses.some((d) => last[c].some((v) => v[d] !== last[c][0][d]))) fail(`computed ${nameOf(c)} for no reason`)
      last[c] = [right]
    }
    updates++; computed += log.length; possible += cells.filter((c) => c.formula).length
    if (k === 8) break
    const edits = []
    for (let e = below(4); e >= 0; e--) {
      const c = below(size), what = below(5)
      if (what === 0) { cells[c].visible = true; edits.push(`show ${c}`) }
      else if (what === 1) { cells[c].visible = false; edits.push(`hide ${c}`) }
      else { const v = BigInt(below(40) - 12); if (!cells[c].formula) cells[c].typed = v; edits.push(`set ${c} ${v}`) }
    }
    engine.update(edits)
  }
}
// the biggest shapes: a long chain would overflow the stack if anything recursed along it
const race = engine.race.start(334)
if (race !== 100536 || engine.race.order(10) !== 3 || engine.race.rate(1) <= 33000) { console.log('wasm: the race is wrong'); process.exit(1) }
const long = Array.from({ length: 60000 }, (_, i) => ({ name: `A${i + 1}`, visible: i === 59999, content: i ? `=A${i}+1` : '1' }))
if (engine.load(long) || engine.values().at(-1) !== '60000') { console.log('wasm: the long chain is wrong'); process.exit(1) }
engine.update(['hide 59999', 'set 0 5']); engine.update(['show 59999'])
if (engine.values().at(-1) !== '60004' || engine.recomputed().length !== 59999) { console.log('wasm: the long chain is wrong after an edit'); process.exit(1) }
console.log(`wasm: ${sheets} random sheets, ${updates} updates, ${computed} of ${possible} formulas computed, no differences`)
