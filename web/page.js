// The page: draws the sheet, passes edits to the engine, and marks the cells the engine says it
// computed. It works out no values itself.
import { startEngine } from './engine.js'
import { summary, sections } from './budget.js'

const $ = (id) => document.getElementById(id)
const el = (tag, props = {}, ...kids) => {
  const e = Object.assign(document.createElement(tag), props)
  e.append(...kids)
  return e
}

// ---- The cells, in the order the engine numbers them ----
const cells = [] // { name, label, content, format, visible, el, dot }
const add = (name, label, content, format, el, dot) => {
  const i = cells.push({ name, label, content, format, visible: true, el, dot }) - 1
  el.dataset.i = i
  return i
}
const dot = (row, col) => { const d = el('i'); d.style.gridArea = `${row} / ${col}`; return d }

const top = el('button', { className: 'all', type: 'button', tabIndex: -1 })
$('map').append(top)
const body = $('rows').tBodies[0]
const totals = []
let row = summary.length + 1
const blocks = sections.map((s) => ({ ...s, row: (row += 1), items: s.items.map((i) => ({ item: i, row: (row += 1) })) }))
for (const b of blocks) totals.push(`D${b.row}`)

summary.forEach(([label, content, format], k) => {
  const e = el('button', { type: 'button' }, el('span', { textContent: label }), el('b'))
  $('big').append(e)
  const d = dot(1, k + 1)
  top.append(d)
  add(`B${k + 1}`, label, content.replace('TOTALS', totals.join()), format, e, d)
})
for (const b of blocks) {
  const block = el('button', { type: 'button', tabIndex: -1 })
  $('map').append(block)
  const first = b.items[0].row, last = b.items.at(-1).row
  const line = (label, r, column, contents, className) => {
    const tr = el('tr', { className }, el('th', { scope: 'row', textContent: label }))
    contents.forEach(([kind, content, format], c) => {
      const td = el('td', { className: c === 3 ? 'g' : '' })
      if (content) {
        const e = el('button', { type: 'button' }), d = dot(c + 1, column)
        td.append(e)
        block.append(d)
        add('BCDE'[c] + r, `${label}: ${kind}`, content, format, e, d)
      }
      tr.append(td)
    })
    body.append(tr)
    return tr
  }
  const head = line(b.name, b.row, 1, [[], [], ['cost', `=SUM(D${first}:D${last})`, 'dollars'], ['per guest', `=D${b.row}*100/B1`, 'cents']], 'sec')
  b.items.forEach(({ item: [label, price, many], row: r }, k) => line(label, r, k + 2, [
    ['price', price, 'dollars'], ['how many', many, 'number'],
    ['cost', `=B${r}*C${r}*(100+B3)/100`, 'dollars'], ['per guest', `=D${r}*100/B1`, 'cents']]))
  block.append(el('span', { textContent: b.name }))
  block.onclick = () => { $('scroll').scrollTop = head.offsetTop - 34 }
}
const byName = new Map(cells.map((c, i) => [c.name, i]))
const at = (name) => byName.get(name)
const isFormula = (c) => c.content.startsWith('=')

// who uses whom, only to explain on the page why the engine stopped
const uses = (c) => {
  if (!isFormula(c)) return []
  const list = []
  const text = c.content.toUpperCase().replaceAll('$', '').replace(/([A-Z]+)(\d+):([A-Z]+)(\d+)/g, (_, a, r, b, s) => {
    for (let k = +r; k <= +s; k++) for (let x = a.charCodeAt(0); x <= b.charCodeAt(0); x++) list.push(String.fromCharCode(x) + k)
    return ''
  })
  return list.concat(text.match(/[A-Z]+\d+/g) ?? []).map(at)
}

// ---- Showing values ----
const group = (digits) => digits.replace(/\B(?=(\d{3})+$)/g, ',')
function show(value, format) {
  if (value === '!') return '÷ 0'
  if (value === '?') return ''
  const sign = value.startsWith('-') ? '−' : '', digits = value.replace('-', '')
  if (format === 'dollars') return `${sign}$${group(digits)}`
  if (format === 'cents') { const d = digits.padStart(3, '0'); return `${sign}$${group(d.slice(0, -2))}.${d.slice(-2)}` }
  return sign + group(digits) + (format === 'percent' ? '%' : '')
}

const engine = await (async () => {
  try {
    const file = await fetch(new URL('./sheet.wasm', import.meta.url))
    if (!file.ok) throw new Error(`sheet.wasm: ${file.status}`)
    return await startEngine(await file.arrayBuffer())
  } catch (e) {
    $('count').textContent = 'The engine did not start'
    $('why').textContent = `This page needs WebAssembly. (${e.message})`
    throw e
  }
})()

let values = [], chosen = null
const undo = []

/** Draw what the engine did. `why` gets the cells it computed and says something about them. */
function draw(why) {
  const before = values, log = engine.recomputed()
  values = engine.values()
  const total = cells.filter(isFormula).length
  for (const c of cells) for (const e of [c.el, c.dot]) e.classList.remove('lit')
  void document.body.offsetWidth // so that a cell marked twice in a row is marked again
  cells.forEach((c, i) => {
    if (values[i] !== before[i]) (c.el.querySelector('b') ?? c.el).textContent = show(values[i], c.format)
    c.el.classList.toggle('typed', !isFormula(c))
    c.dot.classList.toggle('off', !c.visible)
  })
  log.forEach((i, k) => {
    const delay = `${Math.round(Math.min(70 * k, (450 * k) / log.length))}ms`
    for (const e of [cells[i].el, cells[i].dot]) { e.classList.add('lit'); e.style.animationDelay = delay }
  })
  $('count').innerHTML = ''
  $('count').append('Recomputed ', el('b', { textContent: log.length }), ` of ${total} formulas`)
  // computed, came out the same, and somebody who uses it was therefore left alone
  const done = new Set(log)
  const stopped = log.filter((i) => values[i] === before[i] && cells.some((c, j) => c.visible && !done.has(j) && uses(c).includes(i)))
  const names = stopped.length ? `${cells[stopped[0]].label} came out the same (${show(values[stopped[0]], cells[stopped[0]].format)}), so the engine stopped there${stopped.length > 1 ? `, and in ${stopped.length - 1} more places` : ''}.` : ''
  $('why').textContent = [why(log), names || (log.length && log.length < total && before.length ? 'Everything that isn’t yellow was left alone.' : '')].filter(Boolean).join(' ')
}

const load = () => engine.load(cells)
function pick(i) {
  if (chosen !== null) cells[chosen].el.classList.remove('on')
  chosen = i
  cells[i].el.classList.add('on')
  $('name').textContent = cells[i].name
  $('cell').value = cells[i].content
  $('cell').inputMode = isFormula(cells[i]) ? 'text' : 'numeric'
}

/** Change what a cell holds. Returns false if it can't be done. */
function change(i, content, remember = true) {
  const c = cells[i], old = c.content
  content = content.trim()
  const number = content.replace(/^\$|,|%$/g, '')
  const typed = /^[+-]?\d+$/.test(number)
  if (typed) content = BigInt(number).toString()
  if (typed && !isFormula(c)) {
    c.content = content
    engine.update([`set ${i} ${content}`])
    draw((log) => log.length ? `${c.label} is now ${show(content, c.format)}.`
      : content === old ? `${c.label} is still ${show(content, c.format)}. Nothing changed, so there was nothing to do.`
        : `${c.label} is now ${show(content, c.format)}. No visible formula uses it.`)
  } else {
    c.content = content
    const error = load()
    if (error) {
      c.content = old
      $('why').textContent = `Not changed: ${error.message}.`
      return false
    }
    values = []
    draw(() => 'A formula changed, so the whole sheet was loaded again and every visible formula computed once.')
  }
  if (remember && old !== content) undo.push([i, old])
  $('undo').disabled = !undo.length
  return true
}

/** Scroll the sheet, never the page. */
function reveal(i) {
  const tr = cells[i].el.closest('tr'), box = $('scroll')
  if (tr && (tr.offsetTop < box.scrollTop + 40 || tr.offsetTop > box.scrollTop + box.clientHeight - 60)) box.scrollTop = tr.offsetTop - box.clientHeight / 3
}

// ---- Controls ----
$('sheet').addEventListener('click', (e) => {
  const i = e.target.closest('[data-i]')?.dataset.i
  if (i === undefined) return
  pick(+i)
  $('cell').focus({ preventScroll: true })
  $('cell').select()
})
$('bar').addEventListener('submit', (e) => {
  e.preventDefault()
  if (chosen === null) return
  if (change(chosen, $('cell').value)) { pick(chosen); $('cell').blur() }
})
$('cell').addEventListener('keydown', (e) => { if (e.key === 'Escape' && chosen !== null) { pick(chosen); e.target.blur() } })
$('undo').onclick = () => { const [i, old] = undo.pop(); change(i, old, false); pick(i); reveal(i) }

const cake = cells.findIndex((c) => c.label === 'Wedding cake: price')
const bump = (i, by) => { const now = cells[i].content; change(i, /^-?\d+$/.test(now) ? `${BigInt(now) + BigInt(by)}` : now); pick(i); reveal(i) }
$('cake').onclick = () => bump(cake, 50)
$('same').onclick = () => bump(cake, 0)
$('guest').onclick = () => bump(at('B1'), 1)
$('hide').onclick = () => {
  const column = cells.flatMap((c, i) => (c.name[0] === 'E' ? [i] : [])), hide = cells[column[0]].visible
  for (const i of column) cells[i].visible = !hide
  engine.update(column.map((i) => `${hide ? 'hide' : 'show'} ${i}`))
  $('rows').classList.toggle('none', hide)
  $('hide').textContent = `${hide ? 'Show' : 'Hide'} “Per guest”`
  draw((log) => hide ? 'Hidden cells cost nothing until someone looks. Change something now, then show the column again.'
    : log.length ? `Shown again. ${log.length} of its ${column.length} cells had an input that changed while they were hidden.`
      : 'Shown again. Nothing it uses changed while it was hidden, so the old values are still right.')
}

// ---- Start with one edit already made, so that there is something to see ----
{
  const error = load()
  if (error) throw new Error(`${error.name} ${error.message}`)
  values = engine.values()
  cells.forEach((c, i) => { (c.el.querySelector('b') ?? c.el).textContent = show(values[i], c.format) })
  bump(cake, 50)
  undo.length = 0
  $('undo').disabled = true
}

// ---- The race ----
let ready = false
/** Milliseconds for one run of `f(times)`, from enough runs to trust a coarse clock. */
function time(f, times) {
  for (;;) {
    const t = performance.now()
    f(times)
    const ms = performance.now() - t
    if (ms > 60) return ms / times
    times = Math.ceil(times * Math.min(8, 90 / Math.max(ms, 1)))
  }
}
function race(kind, run) {
  const box = $(`res-${kind}`)
  box.replaceChildren(el('p', { textContent: ready ? 'Running' : 'Building a sheet with 100,536 cells' }))
  setTimeout(() => {
    ready ||= engine.race.start(334) > 0
    let computed
    const us = time((n) => { computed = run(n) }, 1), all = time((n) => { while (n--) engine.race.full() }, 1)
    const ms = (x) => `${x < 1 ? x.toPrecision(2) : x.toFixed(1)} ms`
    const bar = (name, x, className) => {
      const i = el('i')
      i.style.width = `${(100 * x) / Math.max(us, all)}%`
      return el('div', { className }, el('span', {}, el('span', { textContent: name }), el('span', { textContent: ms(x) })), i)
    }
    box.replaceChildren(bar(`Engine: ${computed.toLocaleString('en-US')} formulas`, us, 'us'), bar('Recompute everything: 33,735 formulas', all, ''),
      el('p', { textContent: us < all ? `The engine is ${Math.round(all / us).toLocaleString('en-US')} times faster.` : `The engine is ${(us / all).toFixed(1)} times slower.` }))
  }, 30)
}
$('race-order').onclick = () => race('order', engine.race.order)
$('race-rate').onclick = () => race('rate', engine.race.rate)
