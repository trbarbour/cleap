# Report: step I28 (the premise `NatOnly`, checked without splitting a large function)

24 December 2026 · Claude for Timothy Barbour · Brief: "I28" in `doc/TASK-LEAN-PARALLEL-478.md` · Rule `Cleap/Bridge/I28NatOnly.lean` · Trial `Cleap/Bridge/I28Trial.lean` · Controls `Cleap/Tests/I28NatOnly.lean` · Measurements `scripts/i28/` · Trace `doc/trace/I28.md` · Base: `b3d205366e05fb6bdd29e8cdbfbea76871676dc2`

## 1. Answer

**The premise can be proved from the values of the site tables, without a split.** On all 1,363 contexts of the library and its tests that the lifter writes, the trial gives a definite answer: 1,142 proofs and 221 proofs of the negation. The kernel accepts each one. No context was left undecided.

**The production proof refuses 47 contexts that do satisfy the premise.** They are exactly the contexts with a table that reads itself, that is, of recursive definitions. Splitting doesn't end there, since the proof needs an induction on the path. The message says that such a context "is not number-only", which is false. The trial proves all 47.

**It is cheaper wherever both succeed.** On the 1,095 contexts that both prove, the trial was faster each time, between 2.3 and 12 times. With 64 calls it takes 3.7 s instead of 94 s. With 72 calls the old proof reaches Lean's heartbeat limit and the trial uses a quarter of it.

**One cost isn't better.** On a table with many sites and no calls the kernel alone takes longer than with the old proof: 211 ms against 135 ms at 64 sites. It grows with the square of the number of sites (section 5).

I changed no production code. No command uses the trial.

## 2. What the premise says

`NatOnly S` (`Cleap/Bridge/PairComplete.lean`) says `∀ p s, S p = some (.data s) → s = .nat`. So at each path:

| Value of the context | Allowed |
| --- | --- |
| nothing | yes |
| a branch site (a choice) | yes |
| a data site of type `nat` | yes |
| a data site of type `bool`, or of a product type | no |

`okSite` is this table as a Boolean function, and `natOnly_iff` proves that `NatOnly` is that check at every path.

**It is stronger than flatness.** `FlatCtx` forbids only product roots. `flat_of_natOnly` proves one direction, and `flat_not_natOnly` refutes the other with a Boolean root.

## 3. The rule

The lifter gives each definition a table `f.ctxR`, and `f.ctx p` is `f.ctxR p.reverse`. The table reads a path from the outermost site inward. It finds a site of its own, or passes the rest of the path to the table of a call.

**A set of tables is closed** if each table, at each site number `m` and rest of a path, has an allowed value or the value that a table of the set has at that rest. `Closed.all` proves that all values of a closed set are allowed.

- **Delegation ends** because the rest is shorter than the path. The proof is an induction on the path, so a table may read itself.
- **The direction** matters only for a counterexample. Every path is the reverse of one, so the positive theorem needs nothing about it. A counterexample is found in the table's direction, and `not_natOnly_reverse` turns it round. `nested` checks both readings.
- **The bound.** `table_of_rows` asks for the rows below `B`, and for a proof that the table is empty at `k + B` for *every* number `k` and every rest. That last proof is by computation on an unknown `k`. It fails if any site is at `B` or beyond, so a truncated table can't certify its suffix.

The rule needs no axiom beyond `propext`. `Closed.all` and `natOnly_of_closed` need none.

This is a proof for each context, not a verified decision procedure: that the trial always finds an answer on the lifter's tables is measured, not proved.

## 4. The trial

`examine ctx` computes each table at `[m]` and at `m :: a :: r` with `a` and `r` unknown, classifies the row, and writes the proof term. It takes the bound from the greatest number in the table's body. All of that is a guess, and the kernel checks the result. Its two walks have fixed limits on the rows and on the depth of calls, and a table beyond them is uncovered. Its answers are separate:

| Answer | Meaning |
| --- | --- |
| `proved` | a proof of `NatOnly ctx`, with the statement that production uses |
| `rejected` | a path to a root that isn't a number, and a proof of `¬ NatOnly ctx` |
| `uncovered` | a table or a row whose shape the rule doesn't serve, named; it says nothing about the property |
| `exhausted` | Lean reached a limit |

The controls, all pinned:

| Control | Answer |
| --- | --- |
| no site; no call; one call; a table that reads itself; three calls that share tables | proved |
| empty; sites 2, 40 and 90 only; two rows that call one table | proved |
| two rows for one site, the unreachable one Boolean | proved |
| a Boolean root, a pair root, a root at the empty path | rejected, with the path |
| a Boolean root one call below | rejected at the nested path |
| a Boolean at a site beyond the guessed bound | uncovered: not shown to be empty from 4 on |
| a number at *every* site (the property holds) | uncovered, for the same reason |
| a site that also has a call below it; a site two levels deep in one table | uncovered, with the row |
| the number 1,000,000 as a site; a path that isn't reversed | uncovered |
| one heartbeat | exhausted |

**A bound that is too small** is also given to the kernel directly, without the trial's own check. `oneCall` has three sites: of the bounds 1 to 5 the kernel accepts 3, 4 and 5. Of the context with the hidden Boolean it accepts none of 1 to 7.

**One mistake found on the way.** Lean uses one matcher for two tables of the same shape, under the name of the first. My first guess of the bound looked only at names below the table's own, so it was too small on such tables. The tail premise refused them, and nothing false was proved. `linked` keeps that case.

## 5. Comparison

Both sides prove the same statement and are added by the same `addGenTheorem`, each from the same environment with Lean's default limits. The old side is a copy of `emitNatOnly`'s text, because that function returns no term. On the 51 contexts with a registered `q.natOnly` its proof is the registered one, up to the module name in private names.

**The library** (one process):

| | old | trial |
| --- | --- | --- |
| proved | 1,095 | 1,142 |
| property shown false | 0 | 221 |
| refused, property false | 221 | 0 |
| refused, property true | 47 | 0 |
| limit reached | 0 | 0 |

Sums over the 1,095 that both prove:

| | old | trial |
| --- | --- | --- |
| construction | 25.3 s | 2.3 s |
| registration (with the kernel's check) | 6.3 s | 3.4 s |
| the kernel alone | 1.5 s | 0.9 s |
| proof, nodes as a tree | 5,105,035 | 269,591 |
| other constants added (splitters and their lemmas) | 8,696 | 0 |

**Families** (medians of three processes; one for `calls 64` and `calls 72`). `sites k` has `k` choices, one unknown and no call. `calls k` has `k` calls of one definition. `chain k` is a chain of calls `k` deep.

| Case | Total, old | Total, trial | Kernel, old | Kernel, trial | Heartbeats, old | Heartbeats, trial | Proof tree, old | Proof tree, trial |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `sites 16` | 148 ms | 68 ms | 11 ms | 13 ms | 2,370 | 1,056 | 48,069 | 1,407 |
| `sites 64` | 1,746 ms | 916 ms | 135 ms | 211 ms | 30,738 | 12,242 | 373,413 | 4,959 |
| `calls 16` | 2,200 ms | 210 ms | 46 ms | 46 ms | 10,910 | 2,657 | 364,047 | 3,537 |
| `calls 64` | 93,861 ms | 3,731 ms | 764 ms | 831 ms | 196,438 | 40,785 | 4,680,303 | 13,425 |
| `calls 72` | limit reached | 4,310 ms | | 1,366 ms | 200,000 | 51,558 | | 15,073 |
| `chain 32` | 1,109 ms | 133 ms | 42 ms | 23 ms | 9,840 | 1,490 | 1,378,243 | 132,351 |

Heartbeats are in the unit of `maxHeartbeats`, whose default is 200,000. All cases are in `scripts/i28/results.txt`.

**Why the kernel's time grows with the square.** To compute row `m`, the kernel goes past the `m` rows before it, because Lean compiles the match to a chain of tests. A proof that follows this chain once would avoid that, but it would depend on how Lean compiles a match. The values don't depend on it: with Lean's other way of compiling matches (`backward.match.sparseCases` on) every control gives the same answer, and only one message names another bound. From the growth between 32 and 64 sites I estimate that the trial would reach the limit at about 250 sites, and the old proof at about 160. I didn't run those sizes.

## 6. What a command needs before it uses this

1. **The table's shape.** The context is `fun p => R p.reverse`, and each row of each table is a site of its own, a call, or nothing. The lifter writes only such tables today. Any other shape is refused by name.
2. **The bodies.** The tables, their matchers and the helper of a recursion must be unfoldable where the proof is checked. A later move of generated code into Lean modules has to expose them.
3. **The rule's module** below the generators. It imports only `Cleap/Bridge/PairComplete.lean`, so this adds no cycle.
4. **The four answers** in the command's messages. A refusal should say "not number-only" only when the negation is proved.
5. **One way in.** `emitNatOnly` can take the term as it is, and the name, the statement and the registration stay. `natOnlyTerm` in `Cleap/Bridge/GraphGen.lean` returns syntax with a tactic block, and has to take the term instead.

A theorem for each table isn't needed. It is possible (`proveTable`, `step_known`; the control `reuse`), and would save reading a shared table again in each query. It would add a declaration for each definition, so I would measure it before proposing it.

No limit has to be raised, and no change to the emitter is needed.

## 7. Limits of this work

- For the 47 recursive contexts I proved this premise only. Whether the commands then serve these programs depends on their other premises, which I didn't check.
- The library's times are from one process. The families' are medians of three, on a virtual machine with four cores.
- The trial is tested on what the lifter writes at this base.
- Nothing is imported from I26, and I haven't read its pull request. The two can now be compared.

## 8. Checks

Run locally on the base above with these files: `lake build --wfail`, `lake test`, `lake exe coverage --repin`, `lake exe inventory --write`, and the `scripts/check-*.sh`. The self-tests of the scripts are left to CI. No axiom, no `sorry` and no choice. Shared files changed: the two generated lists, `Cleap/Bridge/AuditAllImports.lean` and `Audit/InventoryExamples.lean`, both written by `lake exe inventory --write`.

Reproduce the measurements after `lake build` and `lake test`:

```
scripts/i28/measure.py run RAW && scripts/i28/measure.py show RAW
scripts/i28/measure.py run LIB --processes 1 library && scripts/i28/measure.py library LIB
```
