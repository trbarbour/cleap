# Report: step REP223 (two unknown numbers)

2 January 2027 · Claude for Timothy Barbour · Brief REP223 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `ab819a023895d5cc5451345a831ba019b23b910b` (`main` with #1761), which has [REP201](REPORT-REP201.md) and [REP210](REPORT-REP210.md) · Lean 4.36.0 · Module `Cleap/Bridge/REP223Two.lean` · Test `Cleap/Tests/REP223Client.lean`, with the queries in `REP223Queries.lean` · Trace [REP223](../trace/REP223.md)

## 1. Answer

**One search can count the solutions of a query with two unknown numbers**, for any finite list of pairs. The first query is

```lean
@[logic] def twoDeep : Bool :=
  let n : N := free; let k : N := free; let b : Bool := free
  let x : Bool := callingDeep n b; let y : Bool := callingDeep k b
  (match (match x with | true => y | false => false) with | true => true | false => false)
```

For the numbers 0 to 2 it has 9 assignments for `true`, 28 for `false` and 61 failures. That is all 98, and a theorem says that they are exact (`two_exact`). For every list of pairs, every fuel and every budget the counts are bounds (`bounds`).

The theorems are for any number of unknown numbers, calls and bits. The counts need no text written by hand, except for the body over the two answers. `two_call` proves that the generated query is that program at every fuel.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The world depends on the numbers

`callingDeep` draws one bit for each `succ`. So there is no single world for the draws of this query. A `Case` has the values of the numbers and the draws that exist **for these values**. An assignment is a case and a bit for each of its draws.

A draw belongs to the case even if the program doesn't get to it. For example, the second call isn't looked at after a first answer `false`. Its draws are then left open, and the path counts for all their values.

## 3. Shared and independent numbers

| Query | Cases | `true` | `false` | Failed |
| --- | --- | ---: | ---: | ---: |
| Two numbers, one bit for both calls | 9 pairs | 9 | 28 | 61 |
| One number for both calls, one bit | 3 numbers | 3 | 11 | 28 |
| Two numbers, a bit for each call | 9 pairs | 9 | 68 | 119 |

* **One number for both calls** has the counts of the three pairs of equal numbers (`one_exact`). Each call still has draws of its own.
* **With a bit for each call, every case is the product of the two calls** (`product`). This goes through all assignments of the 9 cases, without a search. With a shared bit none of the 9 cases is the product.

## 4. Each fuel short

A client has fuels for each call (constructors of its number, and its matches), for the body and for the match on the answer. The generated query has one fuel for all. For the 9 pairs:

| One unit less for | `true` | `false` | Failed | Cut |
| --- | ---: | ---: | ---: | ---: |
| nothing | 9 | 28 | 61 | 0 |
| the first number | 6 | 28 | 57 | 7 |
| the second number | 6 | 28 | 61 | 3 |
| the matches of the first call | 3 | 28 | 53 | 14 |
| the matches of the second call | 3 | 28 | 61 | 6 |
| the body | 6 | 21 | 57 | 14 |
| the match on the answer | 6 | 28 | 61 | 3 |

What is missing is always cut, never a wrong answer. With a budget of 20 it waits instead (15 assignments). `enough` says what suffices for any two numbers.

## 5. Positions and assignments

* **A list counts by position.** `[(1, 1), (1, 1), (0, 2)]` has 3 assignments for `true`, and 2 without the repetition. The path for `(1, 1)` is found once and has two equal tags (`repeated`).
* **A path can leave a number open, which is new with two numbers.** The query has only two paths for `false`. One found that the first number is 0, and the other only that it is 1 or more. Neither looked at the second number. They have 3 and 6 tags in a list without repetition (`left_open`). These aren't repetitions: each tag is for another pair, with its own draws.
* **`one_tag`** is for paths that found a number in which the cases differ. Such a path has one tag at most.

## 6. Labels that meet

`Apart` is the premise, and it can be computed: no two of the numbers' labels, bits and calls meet, and each call uses a number and bits of its client. Two clients violate it, and with nothing open their counts are wrong (`labels_wrong`):

| | Counted | By the text |
| --- | --- | --- |
| Both calls at one label | 9, 19, 32 | 15, 28, 55 |
| The second number's own unknown as the bit | 0, 28, 70 | 9, 28, 61 |

## 7. What is open

**First unmet obligation:** a call whose bit is the answer of another call. An argument is a known bit or a draw of the client here.

The list of pairs has to be given, as in step REP201. The body and the labels of a client are written by hand, and its agreement with the generated query is a short proof for each query. A command could write both, and nobody needs it yet.

I propose no change to the library, and there is no decision for Tim.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,572 jobs), `lake build --no-build --wfail`, `lake test` (125,275 declarations), coverage, inventory and the check scripts. The test takes 12 s and 2.1 GB, mostly imports, and no proof of it takes 3 s. The weekly job's second kernel isn't installed here, so I haven't measured it.

```sh
lake build Cleap.Tests.REP223Client
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
