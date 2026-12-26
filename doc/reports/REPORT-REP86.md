# Report: step REP86 (which of two last fields needs a test of its own)

26 December 2026 · Claude for Timothy Barbour · Brief REP86 in `doc/TASK-LEAN-AFTER-928.md` (PR 976) · Base `aa683e36` (#920), which contains REP66 · Lean 4.36.0 · New module `Cleap/Bridge/REP86Form.lean` · Tests `Cleap/Tests/REP86Last.lean` · Search `scripts/rep86/search.py` · Trace [REP86](../trace/REP86.md)

## 1. Answer

The environment is known and has four shared fields. The *last order* of a field `a` asks for all other fields, the result, and then `a`. Each family of tests that is right for all environments has these four orders.

| Question | Answer | Status | In Lean |
| --- | --- | --- | --- |
| Both fields show both values in each state | **both** last orders can go | proved | `both_last` |
| They do so in **one** state only, whatever happens in the others | both can go | proved | `both_last`, `mixed` |
| `a` shows both values in some state, and `b` in **another** one | not enough: a last order can stay necessary | checked example | `apart` |
| Only `a` shows both values | its last order is needed | checked example | `alone` |
| What it saves | one order less than 57 for each field with a partner | proved | `saves` |
| Can one of the two always go? | in a single state I found no exception | finite search | none |

So a known environment in which each field shows a coin of its own needs at most **53** orders instead of 57 (`four_open`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The premise

All fields but `a` and `b` are known. `Mutual F a b S` says that in the state `S` both fields show both values, **and that each still does once the other one is known**. The second part matters. Two fields that show the same coin show both values, but the second one is fixed by the first (`same_coin`).

`both_last` needs one such state among those that can come up. In addition the two pieces must agree in one order: all other fields, the result, `a`, `b`. Then they agree in the last orders of `a` and `b`, in all states.

## 3. Why it holds

What a piece still does when only `a` and `b` are left is a short *form* (`two`): toss coins, ask for one of the two fields, toss, ask for the other one, toss. The client that asks for both fields after the result sees the whole form (`form_inj`):

* **Which field comes first.** If the piece asks for `a` first, then on each path the value of `a` is fixed before the value of `b`. If it asks for `b` first, it is the other way round (`Early`).
* **How many coins come before it.** Each coin makes the least depth larger at which the value of `a` is fixed (`no_toss`).

The form doesn't mention the state. That is why one good state is enough for all others, also for those in which `a` has one value.

The argument is about whole trees of runs. It uses no hashes and no bound on the size of the pieces.

## 4. What it saves

A family of 57 orders always asks for `a` and `b` together after the result (`pair_in`). If it asked for one at a time, one order could take the place of two, and 56 would do. So nothing has to be added when the last orders go:

* each field of a list `D` has a partner: 57 less the length of `D` (`saves`);
* four fields that show coins of their own: 53 (`four_open`);
* two fields that show both values in one state, while in the other state one has one value and the other waits: 55 (`mixed`).

These are upper bounds for a **known** environment. They aren't claimed to be the least numbers. A tester that doesn't know the environment has to find out first.

## 5. The weaker premise

It isn't enough that each field shows both values in some state (`apart`). The field `2` hides a coin that selects one of two states:

| | field `0` | field `1` |
| --- | --- | --- |
| first state | tosses four coins and shows whether the second and the fourth differ | tosses the fourth and the first of these coins and shows nothing |
| second state | one value, no coin | shows a coin |

One piece tosses, asks for `1`, and then for `0`. The other one asks for `0`, tosses, and asks for `1`. In the first state the trees have the same shape and the same values at each leaf, because the shared coins change places. Only a client that knows `1` before the result and asks for `0` after it sees a difference. Of 261 orders these are exactly the ones that differ.

**Limits of this example.** It needs five coins for the first two fields. The model of [REP38](REPORT-REP38.md) has four coins for all fields, so the example is in a copy of the model with any number of coins. The copy isn't linked to the source language. The differing orders include some with fewer fields before the result, so the last order of `0` could be replaced by one of those. I haven't an example in which it is the only one.

## 6. What is open

**Can one of the two orders always go?** `scripts/rep86/search.py` takes 160 environments with two fields over three coins. It builds all pieces up to depth 3 with both results (up to 14,070 for each environment), and up to depth 4 with the result `false` only (up to 307,217). In no environment were both orders needed. The last order of `a` was needed only if two things hold: after some reading of `b` the field `a` can still show both values, and after every reading of `a` the field `b` has one value. For the last order of `b` it is the other way round, so the two can't be needed together.

That is about a single state. With several states, the first missing lemma is: if the last order of `a` is needed because of one state, then the last order of `b` isn't needed because of another one. The example of section 5 shows that a proof has to look at shared coins. I didn't find an environment that needs both.

## 7. Limits

* **Fields that are bits,** and a result that is a bit. `both_last` holds for any number of fields, `saves` for four.
* **A piece doesn't act on the value of a field.** This is the model of REP38. The client may act on the values, since they are in the trees.
* **A known environment.** Nothing here changes the bounds 17 to 57 for a tester that doesn't know it.
* The search doesn't cover pieces of depth 4 with both results, since there are too many. It compares trees by hashes.

## 8. Checks and reproduction

On the submitted sources, all pass: `lake build --wfail` (2,735 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations, no violations), `lake exe coverage`, `lake exe inventory`, the seven `check-*.sh` scripts, `gen-e3-company.py --check` and `value_readers.py`. The self-tests of the checks are left to CI.

```text
lake build Cleap.Tests.REP86Last
python3 scripts/rep86/search.py       # about a minute on four cores
```

**Shared files changed:** none. The two modules are registered as examples, by a file each in `Audit/examples/`. REP75 isn't imported: the few lemmas on known fields that both need are private copies. No production, CI, command or policy change.
