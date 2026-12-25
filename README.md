# A spreadsheet engine that is proved correct

A small spreadsheet engine written in Lean 4, in the spirit of Jane Street's
[Incremental](https://github.com/janestreet/incremental). When you change a cell, it recomputes only
what it has to. Two things are proved about it: it never shows a stale value, and it never recomputes
a cell without a reason. The same Lean code, compiled to WebAssembly, runs the demo page in `web/`.

To see the demo, run `python3 -m http.server --directory web` and open http://localhost:8000.

## What is proved

The exact statements are in [`Sheet/Spec.lean`](Sheet/Spec.lean), the one file to review. In words, for
any sheet and any sequence of updates, where each update is a batch of edits:

1. **Never stale.** After every update, each visible cell shows what you would get by recomputing the
   whole sheet from scratch.
2. **No needless work.** In one update, no cell is recomputed twice. A cell is recomputed only if
   something visible depends on it, and it is new or one of its direct inputs changed since it was last
   computed.
3. **It loads exactly the valid sheets**: those where every mentioned cell exists and no cell depends on
   itself.

An engine can't hide work from the second claim. It never sees a formula and has no way to make a value.
It can only ask for a cell to be computed, and the code that answers, which is in the spec, writes down
every request. `Sheet/Sanity.lean` checks the definitions themselves, for example that "from scratch"
gives the only values that satisfy every formula, and that an engine that recomputes everything fails.

The fine print:

- "Changed" compares the right answers after each update. Typing 5 and then the old value in one batch is
  no change. If an input changes and changes back while a cell is hidden, showing the cell may recompute it.
- A formula depends on every cell it mentions, including the side of an `IF` that isn't used.
- The second claim counts formulas computed. It says nothing about the time spent on bookkeeping.
- Values are whole numbers or a division error. Division rounds down. Changing a formula reloads the sheet.

## What isn't proved, and what you have to trust

- **`Sheet/Spec.lean`** says what you want it to say.
- **Lean's kernel.** The check script also runs two independent checkers, con-leche and nanoda, which
  ship with Lean. The proof uses only Lean's three standard axioms.
- **Lean's compiler and runtime, clang, and the browser.** The proofs are about the Lean code. `web/test.mjs`
  compares the finished `web/sheet.wasm` with a second spreadsheet written in JavaScript, on random sheets.
- **The formula parser** (`App/Parse.lean`), the glue (`App/`, `wasm/glue.cpp`, `web/engine.js`) and the page.
  The parser and the glue are tested, not proved. That test found a real bug: `=-7/2` was read as `-(7/2)`.
- **Speed.** It is measured, not proved. An engine could satisfy every theorem and be slow.

## How fast it is

One update by the engine against one full pass, which computes every formula once in a known order with no
bookkeeping. Median of 25 updates, native code, Apple M4 Pro.

| Update | Cells | Recomputed | Engine (ms) | Full pass (ms) | |
|---|---:|---:|---:|---:|---|
| orders: one quantity | 100235 | 3 | 0.011 | 3.134 | 281x faster |
| ledger: an amount 100 rows from the end | 100000 | 100 | 0.010 | 1.506 | 139x faster |
| grid: one input | 100000 | 5049 | 0.841 | 3.828 | 4.5x faster |
| grid: one input, only a far corner visible | 100000 | 0 | 0.000 | 3.437 | 27501x faster |
| grid: 1% of the inputs | 100000 | 50490 | 7.648 | 3.725 | **2.0x slower** |
| one big SUM: one input | 100001 | 1 | 1.377 | 1.858 | 1.3x faster |
| orders: the rate every row uses | 100235 | 33634 | 5.515 | 2.704 | **2.0x slower** |
| grid: every input | 100000 | 99000 | 15.064 | 3.752 | **4.0x slower** |
| ledger: the first amount | 100000 | 50000 | 6.179 | 1.420 | **4.3x slower** |

It wins when an edit reaches a small part of the sheet and loses, by 2 to 4 times here, when it reaches
most of it. One big `SUM` is about even because the whole sum is redone when one input changes. Loading
100,000 cells took 25.8 ms, against 3.9 ms for one full pass. In headless Chrome on the same machine, one
order took 0.010 ms against 4.9 ms, and the shared rate 9.6 ms against 4.9 ms. The page has buttons to try
both on your own device.

## The check

`scripts/check.sh` is the only gate, and takes about 15 seconds. It copies the project to a fresh folder and then:

1. reads the engine and proof files with Lean's parser, and refuses anything not on a short list of
   allowed commands and attributes, before any of it runs
2. builds everything from nothing
3. audits every declaration for axioms, `sorry`, and code that differs from what the proofs are about
4. rechecks the finished proof with con-leche and nanoda, against the claim compiled from the trusted spec
5. runs the fuzzer, the hand-computed cases, and a speed limit
6. rebuilds `web/sheet.wasm`, requires the same bytes, and tests it

**To check work nobody has reviewed, run the script from a copy you trust:**

    trusted-copy/scripts/check.sh path/to/changed-copy

Only `Sheet/Engine.lean`, `Sheet/Proofs/*.lean` and `web/sheet.wasm` are taken from the changed copy. If any
other file differs, the check fails and names it. Run without a path, the script checks its own folder, and
then it can't tell whether the spec or the script itself was changed. It has no time limit.

`scripts/test_check.sh` plants 54 violations, from a plain `sorry` to a "proof" of `False` slipped past
Lean's kernel, and confirms that each is caught for the right reason.

## Planted bugs: who notices?

From `scripts/bugs.sh`. "Fails" means that the proof in that file no longer goes through. Harmless changes
can cause that too, as one row shows, but for a real bug no proof exists.

| Planted bug | Fuzzer | Proofs | Rest of the gate |
|---|---|---|---|
| none (the real engine) | **not noticed** in 40,000 sheets | **not noticed** |  |
| No early stop: users become dirty even when the value stays the same | within 10 sheets: computed again for nothing | Update.lean fails |  |
| A newly shown cell isn't queued if it is dirty | within 10 sheets: stale | Edit.lean fails |  |
| A newly shown cell is always queued as dirty | in the first sheet: stale | Edit.lean fails |  |
| A hidden cell with a changed input isn't marked dirty | within 1000 sheets: stale | Queue.lean fails |  |
| Hidden cells are computed too | in the first sheet: computed but not needed | Queue.lean fails |  |
| Hiding a cell doesn't release its inputs | in the first sheet: computed but not needed | Need.lean fails |  |
| Hiding a cell that others still use drops it | within 100 sheets: stale | Edit.lean fails |  |
| Levels off by one: a cell may share a level with its input | within 10 sheets: computed twice in one update | Load.lean fails |  |
| The level comes from the last input, not the highest | within 10 sheets: computed twice in one update | Load.lean fails |  |
| The queue doesn't go back for a lower level | within 10 sheets: stale | Queue.lean fails |  |
| Edits in a batch take effect one by one | within 10 sheets: stale | Edit.lean fails |  |
| Typing into a formula cell overwrites it | within 10 sheets: stale | Edit.lean fails |  |
| A computed cell isn't marked clean | within 10 sheets: stale | Update.lean fails |  |
| A cycle is loaded anyway | within 10 sheets: loaded an invalid sheet | Load.lean fails |  |
| Not a bug: the check for missing cells is loosened, but the cycle check refuses those sheets too | **not noticed** in 40,000 sheets | Load.lean fails |  |
| Correct, but copies an array on every edit | **not noticed** in 40,000 sheets | **not noticed** | speed limit |
| The spec's division rounds toward zero | **not noticed** in 40,000 sheets | Sanity.lean fails | hand-computed cases |
| The parser reads 10-3-2 as 10-(3-2) | **not noticed** in 40,000 sheets | **not noticed** | hand-computed cases |

The fuzzer found every real engine bug, most within 10 sheets. The proofs add certainty that there isn't a
rarer one. Neither can notice a slow engine or a parser mistake, so the gate has other checks for those.

## Building

Install [elan](https://github.com/leanprover/elan) and Node. `lake build` builds the engine and checks the
proofs. `wasm/build.sh` rebuilds `web/sheet.wasm`; the first run downloads about 180 MB of tools into
`.tools` and compiles Lean's runtime, so run it once before the check. It has been run only on an Apple
silicon Mac. The planted-violation and planted-bug scripts also use Python 3.

| Folder | What it holds |
|---|---|
| `Sheet/` | the spec, the engine and the proofs |
| `App/` | the parser, the text protocol for the page, the 100,000-cell race |
| `wasm/`, `web/` | the build for the browser, and the page |
| `Tests/`, `scripts/` | the fuzzer, hand-computed cases, benchmarks, and the check |

## Prior work

The ideas here are not new.

- [Incremental](https://github.com/janestreet/incremental) (Jane Street): the design this engine follows.
  Cells are ordered by height, recomputed only while something observes them, and cut off when a value
  comes out the same. It handles far more, such as dependencies that change while running.
- [Incremental Computation with Names](https://arxiv.org/abs/1503.07792) (Hammer and others, OOPSLA 2015):
  Nominal Adapton, a general language for incremental computation. It is proved "from-scratch consistent",
  which is this project's first claim for a much richer setting.
- [DeCo](https://arxiv.org/abs/2602.20866) (Böhler, Reinhard, Richter and Mezini, OOPSLA 2026): a calculus for
  incremental functional programs over user-defined data types, proved sound in Lean. It updates results
  inside an operation, for example adjusting a sum, where this engine redoes the whole formula.
- [Build Systems à la Carte](https://www.microsoft.com/en-us/research/uploads/prod/2018/03/build-systems-a-la-carte.pdf)
  (Mokhov, Mitchell and Peyton Jones, 2018): treats Excel as a build system and defines "minimal" as running each
  task at most once, and only if it depends on something that changed. The second claim here is a relative of
  that definition, stated for direct inputs so that it includes stopping early.
- [Forward Build Systems, Formally](https://arxiv.org/abs/2202.05328) and
  [CloudMake](https://microsoft.com/en-us/research/wp-content/uploads/2014/05/krml235.pdf): machine-checked
  correctness proofs for build systems, in Agda and Dafny.

The check script and audit grew out of [connect4-lean](https://github.com/stovsky/connect4-lean).
