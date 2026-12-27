# Report: step REP116 (one call below the root)

27 December 2026 · Claude for Timothy Barbour · Brief REP116 of the work packages after #1033 (`TASK-LEAN-AFTER-1033.md`, #1147) · Base `b19ded70933e805712f383c5b68402905aaaf960` (`main` with #1143) · Lean 4.36.0 · New module `Cleap/Bridge/REP116Place.lean` · Tests `Cleap/Tests/REP116Client.lean` · Trace [REP116](../trace/REP116.md)

## 1. Answer

**Moving a query to another place and writing its calls out commute, and the `Setting` premises of step REP96 hold for a caller at every place.** So its judgement needs nothing about a run.

| Question of the brief | Answer | Status |
| --- | --- | --- |
| Do the two commute? | **Yes**, if the longer text gets the caller's names. The path map of step REP106 moves with the caller | proved (`outer_mv`, `square`) |
| Can movement replace the path map? | Only if all draws are in one call. Not for two calls | proved (`single`), refuted (`two_not_move`) |
| Names, probes and counts | All numbers, flags, nodes and costs stay, at every fuel and budget | proved (`count_place`, `count_mv_text`) |
| The `Setting` premises | Derived for one layer of calls, from the caller's agreement and the reader's check | proved (`called_setting`) |
| Positive fuel | From fuel 1 on `justified` is `exact`, as in step REP108. At fuel 0 it isn't | proved (`caller_fueled`), with a control |

**Axioms:** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. **Any injective move of names commutes with the translation** (`trans_mv`), for every text and fuel. Unification compares names, so injectivity is needed there.
2. The caller's names at `s ++ t` are its names at `s`, with `t` behind each (`names_mv`). With step REP106's `called_inline` this gives the square.
3. **The premises for any names.** Step REP96 proved them at the root. The same proof works for every injective naming of the draws (`setting_at`). This also closes the first unmet obligation of step [REP108](REPORT-REP108.md): a generated query without calls has a setting at every place (`follows_setting`).
4. The caller is the longer text with the caller's names. So it has a setting there (`called_setting`).

## 3. Two calls and one shared result

| | `two`: two calls | `shared`: one call, used twice |
| --- | --- | --- |
| Names at the root | `[0,0]`, `[0,1]` | `[0,0]` |
| Names at `[7,4]` | `[0,0,7,4]`, `[0,1,7,4]` | `[0,0,7,4]` |
| Probe after `true` for the first | asks for the second name | has the value `true` |
| The longer text, moved by one path | never gives these names | gives them, with `[0]` |
| Counts of `true` and `false` | 1 and 3 | 1 and 1 |

`mix` has draws of its own before and after a call, and its definition matches on an unknown. Its counts are 6 and 10 at every place. These judgements are theorems for every place and positive fuel, and I also ran the client at the root, `[2]` and `[7,4]`.

## 4. Controls

| Control | Client of step REP69 | With this step |
| --- | --- | --- |
| `two` at `[7,4]` with its world of the root | `exact`, 4 and 8 | refused: `[0,0,7,4]` is missing |
| `shared` at `[7]` with the longer text's world there | `exact`, 2 and 2 | refused: `[0,0,7]` is missing |
| `two` with the world of `shared` | `exact`, 1 and 2 | refused: `[0,1,7]` is missing |
| `mix` at fuel 0 | `exact`, 0 and 0 | `explored`, not `justified` |
| Fuel for the caller, none for the definition | `exact`, 0 and 0, and a match was cut | outside the theorems, which give both the same fuel |
| `mix` with a budget of 5 | not exact | `bounds`, the same at the root and at `[2]` |
| `pass`, whose result isn't read | `exact`, wrong | no setting exists (`unread`) |

* **A stale world has no setting at all** (`no_stale`). So the premise about the world can't be dropped.
* **Fuel 0 isn't always too little.** `two` matches only on draws whose values are given, and is `justified` at fuel 0. `callerJudge_iff` is the exact condition at any fuel: nothing waits, and no match was cut.

## 5. What is not claimed

* **One layer of closed calls.** The definitions make no calls, take no input and aren't recursive, as in step REP106.
* **The caller's text with its calls is written by hand**, and so is its proof of agreement (`Called`).
* A caller that follows other names than the generator's needs its own path map.
* `follows_setting` is for queries that step REP76 can read.

## 6. First unmet obligation

**A reader that gives a caller's text with its calls, and the proof that the program agrees with it.** `source%` writes the calls out, and `agreement%` has no rule for a call. With both, `callerJudge` would work for a generated caller without work by hand. For two layers the path map needs one more number for each layer. `setting_at` already covers any injective map.

I recommend no change to the generator, a command or a default.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP116Client
```

**Shared files changed:** none. The two modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
