# Report: step REP29 (which tests suffice for three shared environment fields)

25 December 2026 · Claude for Timothy Barbour · Brief [REP29](../TASK-LEAN-AFTER-588.md) · Base `c951d90d` · Lean 4.36.0 · New modules `Cleap/Bridge/REP29Fields.lean`, `REP29Decide.lean` · Tests `Cleap/Tests/REP29Pairs.lean`, `REP29Deep.lean`, `REP29Three.lean` · Trace [REP29](../trace/REP29.md)

## 1. Answer

A closed program `d` is fixed and gives three bits, `(x₁, (x₂, x₃))`. A piece with these fields free gives a bit `y`. The client shares both: `let p := d; let y := e; t`. An *order* is a client that asks for some of the four bits, one after another, without repetitions. REP5 and REP18 give 64 orders that decide every client together.

**26 orders are enough** (kernel proof), and the reduction that the brief proposes holds:

* the fields before `y` may come in one fixed order;
* after `y`, at most two of the fields that are still unread, in either order. If one field came before `y`, one field after it is enough.

| Fields before `y` | Fields after `y` | Orders |
| --- | --- | --- |
| none | none; one; two, in either order | 1 + 3 + 6 |
| one | none; one | 3 × (1 + 2) |
| two | none; the last one | 3 × (1 + 1) |
| three | none | 1 |

**23 of the 26 are needed** (kernel proof). For each there are two pieces that agree in the other 25 orders and differ in this one, so every part of the 26 that decides all clients has these 23 (`any_family`).

**The other three are `(y, x₁)`, `(y, x₂)` and `(y, x₃)`.** An argument on paper says that they follow from the 23 (section 4), so that the 23 would be the only smallest family. This is not proved in Lean. A bounded search found nothing against it.

```text
fields_iff : (∀ o ∈ orders c, e and e' agree in the order o, in the environment d)
  ↔ ∀ t, Agree (let p := d; let y := e; t) (let p := d; let y := e'; t)
```

Agreement is REP5's outcome: the value, the events in order with place and alternative, the alternatives left, or the place at which the run waits.

**The proof doesn't use that there are three fields.** `fields_iff` holds for bits in any nesting `c`. The rule is: after `y`, some of the fields that are left but not all, unless there is only one. For one, two and three fields that gives 3, 8 and 26 orders. The 8 are REP27's. REPORT-REP27 conjectured "one field fewer than the environment has, after `y`"; this proves it. That each order is needed is shown for three fields only.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. Why the reduction holds

It follows from the landed demand laws, with two generalisations of REP27.

* **The order before `y`** (`before`). `demands_again` generalises REP27's `demands_swap` from two bits to any lists with the same members: a run with a result can be made again in the other order, with the same decisions. The piece sees only what is decided.
* **All fields that are left** (`left_out`). A piece touches its environment only by asking for a whole field. So after `y` either a field is known that wasn't known before, or nothing more of the environment has been decided (`piece_touches`, now relative to the fields before `y`). If a field `l` is known in one program, the order `(…, y, l)` says that it is known in the other one too (`known_across`). Then `l` can be left out of any later order (`like_skip`), and the order without `l` has a test. If neither program has decided anything more, both go on in the same state (`like_env`).

The second argument needs the order with one field and the orders with all fields but one. For two fields these are the same, which is why REP27 could stop at one field.

## 3. Each of the 23 is needed

All coins have one place, so an event says that a coin was tossed and what it gave, and not which coin it was. `s`, `u` and `w` are coins of the environment, `o` is a coin of the piece, and `a; b` asks for `a` and ignores it. The names `a`, `b`, `c` stand for the three fields in any roles.

| Orders | Environment | Pieces | What differs |
| --- | --- | --- | --- |
| `y` | all fields are the coin `s` | `x₁; false` and `false` | the alternatives left |
| `(y, b, a)`: 6 | `a` asks for `u` and `w` and is `u`; `b` asks for `u` or `w`, by `s`; `c` asks for `s` | `c; o; false` and `o; c; false` | the value of `a`: the order of its two coins |
| `(a, y)`: 3 | `needs_fst` of REP27, with its second field twice | as there | the alternatives left |
| `(a, y, b)`: 6 | `a` asks for `s`; `b` is `u`; `c` asks for `u` | `a; b; o; false` and `o; b; a; false` | the value of `b` |
| `(a, b, y)`: 3 | three silent coins | `c; false` and `false`, hidden | the alternatives left |
| `(a, b, y, c)`: 3 | the same, but `c` shows its coin | `c; o; false` and `o; c; false`, hidden | the value of `c` |
| `(x₁, x₂, x₃, y)` | three silent coins | `false` and `true`, hidden | the value of `y` |

The second row shows why both orders of two fields after `y` are needed. After `y`, both programs know `c`, but the hidden coin `s` may differ. Asked in the order `a`, `b`, both read two coins and give the same values. In the order `b`, `a` the first coin is `u` in one program and `w` in the other.

Where the alternatives left differ, a shorter list shows it as a wait: one program has ended and the other waits for a choice.

**Hidden** is a construction that the last three rows use. Take two pieces `e` and `e'` and a field `i` that waits for a coin of its own.

```text
first i e e' = i; toss r; toss;   if r then e' else e
last  i e e' = toss; toss r;   i; if r then e' else e
```

If `i` isn't known, both decide by the second of three coins, and no client sees a difference. If `i` is known, one decides by the first of two coins and the other by the second. So the two differ only for clients that ask for `i` before `y`, and there only as `e` and `e'` do. Applied once for each field, it turns any difference into one that needs those fields first.

## 4. The three open orders

**Claim** (on paper). Two pieces that agree in the 23 orders agree in `(y, a)` for each field `a`.

1. Follow the runs of both pieces for the same alternatives, up to `y`. As long as they ask for the same coins of the environment at the same points, the environment is in the same state in both.
2. Suppose they part: one piece, `e`, goes on to ask for a field `l` that isn't known, and `e'` does something else. Then `l` is known at the end of every run of `e` from here.
3. Count coins on average, over all alternatives from this point on. The coins of `y` and then `l` are the coins of `l` and then `y`, in another order, so their average number is the same. The order `y` says that `y` takes the same number in both programs, and `(l, y)` says that `l; y` does. So the number that `l` adds after `y` is the same on average. In `e` it is zero. So it is zero in every run of `e'`: **`l` is known at the end in both programs.**
4. So at the end of `y` either the environment is in the same state in both, and `(y, a)` agrees; or some field `l` is known in both. If `l` is `a`, asking for `a` costs nothing in both, and `(y, a, b)` says that the values agree. If `l` is another field, `(y, l, a)` agrees, and `l` costs nothing there, so `(y, a)` agrees.

Step 4 uses a third field, so it says nothing about REP27's two fields, where `(y, x₁)` is needed. What a Lean proof lacks is step 3: a count over all alternatives, restricted to the runs through one point.

**Search.** `scripts/rep29/open_orders.py` looks for a counterexample with a SAT solver: two pieces that agree in the 23 orders and differ in `(y, a)`. It covers environments whose fields are silent sets of coins, and pieces with a bounded number of questions on a path. Two control searches, for orders that are needed, do find pieces, which a separate simulation confirms.

| Coins of the three fields | Field after `y` | 3 questions on a path | 4 questions on a path |
| --- | --- | --- | --- |
| `0`, `1`, `2` (independent) | first | none | none |
| `0`, `1`, `01` | first; third | none | none |
| `0`, `0`, `1` | first; third | none | none |
| `01`, `02`, `12` | first | none | none |
| `0`, `01`, `012` | first; second; third | none | none |

The number of questions is the only bound: a field can ask for several coins at once, and the script allows for that. The other fields of these environments are mirror images. For silent fields both orders of two fields after `y` are one order, so the script counts 20 orders for the 23. I stopped the searches with five questions after some minutes, without a result.

The searches cover small pieces only. The pieces for `(a, b, y)` need seven questions on a path, so a search of this depth alone would be weak evidence.

## 5. Controls and boundaries

* **One field after `y` isn't enough** (`one_field_fails`). REP27's pieces for `three_fields` agree in every order with at most one field after `y`, and differ in `(y, x₂, x₃)`.
* **A piece that first enters the environment while it computes** (`again_same`): `if x₁ then x₂ else false`, and the same with `x₁` asked for again at the end. They agree for every client.
* **A piece that ignores the environment** (`once_differs`): `toss` against a piece that asks for `x₃` before it answers false. They have the same values. A client sees the choice of `x₃`, unless the environment makes none for that field.
* **First boundary.** Without any one of the 23 orders the theorem is false: two pieces pass the rest and differ for some client.

## 6. Agreement for all clients, computed

`REP29Decide.lean` makes the theorem executable. `everywhere d e e'` is a Boolean, and `everywhere_iff` says that it is true exactly if the pieces agree for every client. It compares finite trees of all runs, so there is no bound to choose, unlike REP27's `passes`. The kernel evaluates it.

| Module | Build | Contents |
| --- | --- | --- |
| `REP29Pairs` | 9 s | 16 pairs with at most five choices on a path |
| `REP29Deep` | 47 s | 6 pairs with seven or eight choices on a path |
| `REP29Three` | 21 s | the pair with nine choices, and the results |

One run each on this session's container (4 cores), Lean 4.36.0, `lake build`; not a benchmark. The last seven pairs dominate, since the trees double with each coin.

## 7. What is left

* **The three open orders** (section 4), and which orders are needed for four fields or more.
* **Results of other types than a bit**, and clients that run the piece at each use. The brief excludes repeated calls.
* **One environment for both pieces.** `d` is the same on both sides.
* **Trust.** As in REP18 and REP27: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6). Recursion, unknowns, failure and a demand for a constructor alone are outside of the language.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP29Three
pip install python-sat
python3 scripts/rep29/open_orders.py --control
python3 scripts/rep29/open_orders.py 4 1 0,1,2
```

**Shared files changed, all by additions:** `Audit/Library.lean` (two modules), one import in `CleapTests.lean` and one in `Cleap/Bridge/E9Tests.lean`, and the generated lists. No declaration is generated, so there are no pins. The new modules have a namespace of their own, `Cleap.Trace.Obs.FieldsEnv`. No production, CI, command or policy change.
