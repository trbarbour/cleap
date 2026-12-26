# Report: step REP54 (five-field necessity without assuming the answer)

26 December 2026 · Claude for Timothy Barbour · Brief [REP54](../TASK-LEAN-AFTER-754.md) · Base `ebae4568` · Lean 4.36.0 · New modules `Cleap/Bridge/REP54Chain.lean`, `REP54Need.lean` · Tests `Cleap/Tests/REP54Five.lean` · Trace [REP54](../trace/REP54.md)

## 1. Answer

**226 is the least number of tests for five shared fields, among all 872.** More than that is proved: for any number of fields, a family of tests decides exactly if it meets the condition of step REP46.

The setting is that of steps REP29 to REP46. A closed program gives some bits, in any nesting. Two pieces with these fields free give a bit `y`, and a client shares both. An *order* `(g, y, t)` is a client that asks for the fields `g`, then `y`, then the fields `t`, which may be all that are left. A family *decides* if two pieces that agree in all of its orders, in any one environment, agree for every client.

| Fields | All orders | Least family | Before this step |
| --- | --- | --- | --- |
| 3 | 38 | 18 | known (REP43) |
| 4 | 168 | **57** | 57 are enough (REP43, REP46) |
| 5 | 872 | **226** | 226 are enough (REP46) |
| 6 | 5,296 | **at least 1,099** | no lower bound for families that decide |

The theorems are `five_least`, `least_numbers` and `six_lower`. For six fields it isn't shown here that 1,099 are enough.

**The exact condition** (`decides_iff`), for each set `g` of fields before the result:

1. `(g, y)` is in the family;
2. for each other field `m`, and each list `u` of further fields without repetition, the family has `(g, y, t)` for some `t` that is `u`, or `u` with `m` put in anywhere;
3. each other field `m` occurs in some `(g, y, t)` of the family.

Step REP46 proved that this is enough, and left open whether a family can decide without it. It can't. So the question about programs and clients is now a finite question about lists, for every number of fields. An importing client asks it by a computation (`computed`). For example, all 272 orders for five fields with at most two fields after the result don't decide (`short_fails`).

**What the orders are.** As in earlier steps, the fields `g` are listed in the order of the environment. `IsOrder` says this, and that no field occurs twice.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The witnesses

Each witness is one environment and two pieces. A family that decides must have one of the orders in which they differ.

**One tail, up to one field** (`chain`, `split`). Take `g`, a field `m` and a tail `u` of `l ≥ 1` fields. There may be any number of extra fields. The pieces are "ask for `m` and toss" and "toss and ask for `m`". The field `m` waits for a coin `s`. After the result `s` is known, and the pieces differ only in how the values of `s` are spread over the branches.

The environment has further coins `x` and `p₁, q₁` to `p₍ₗ₋₁₎, q₍ₗ₋₁₎`. Every field answers `true`, so a client can see nothing but the number of choices.

| Field | What it does |
| --- | --- |
| number `j` of `u`, but not the last | waits for `s` and the pairs before `j`, looks at `p₍ⱼ₋₁₎` (at `s` for `j = 1`), and then waits for `pⱼ, qⱼ` or for `qⱼ, pⱼ` |
| the last one of `u` | the same, but then it waits for `x`, or for nothing |
| an extra field | waits for all coins |

So the value of `s` moves along the chain. The order in which the pair `j` is tossed depends on `p₍ⱼ₋₁₎`, and the next field makes this into the order of the next pair. The last field makes it into one toss more or less, which a client sees. If a field comes too early, it tosses all pairs before it in a fixed order, and the chain is cut. The same holds for an extra field, as the brief suggested. The field `m` tosses nothing new, so it may stand anywhere.

`split` is exact: **of all orders, the pieces differ in `(g, y, u)` and in `(g, y, t)` where `t` is `u` with `m` put in, and in no others.** Fields before the result are handled by the hidden pieces of steps REP38 and REP45.

**The two special cases** need witnesses of their own.

* *The empty tail* (`bare`, `full`): one choice is left, and the piece makes it or doesn't. Any field after the result makes it. If no field is left, the pieces give different results.
* *The only field that is left* (`last`): it shows the coin `s`. The tail up to this field is the empty one, so the first two parts of the condition don't ask for it. Its value does.

**The number** follows from step REP46's count of lists that meet the condition. The script counts it in the way that the brief suggests: for one field `m` at each `g`, the forced groups are disjoint, and there are 18, 57, 226 and 1,099 of them for three to six fields.

## 3. The way there

The brief's start, two fields with two extra ones, is `two_of_five`. The witness of step REP45 for two fields does the same for all 872 orders, if its extra fields wait for all coins, and so does its witness for four fields. I then looked for one shape for all lengths, since six coins for four fields left no clear pattern. The chain above is this shape. A program checked it for up to six fields before the proof.

**First obstruction.** With the empty tail the chain has no field that could show anything, and with a single field left there is no tail `u` without `m`. These two are the only places where the group isn't of the shape "`u` up to `m`".

**What was not used:** neither step REP47 nor its search, nor PR 823 (step REP58) or any other open branch. The family of 226 is step REP46's, which is in the base.

## 4. Controls

* **Positive:** the groups for tails of one, two and three fields among the 872 orders, computed by the kernel apart from the proof (`one_of_five`, `two_of_five`, `three_of_five`). The case without an extra field, the two special cases, and one field before the result are computed for three or four labels.
* **Positive:** for the environment of `two_of_five` as a program of step C6's language, the translated programs are run in 14 orders (`run_two`). The four of the group see a difference, the other ten don't.
* **Negative:** the family without any one of its 226 orders doesn't decide (`one_less`).
* **Negative:** if an extra field waits for one coin only, an order outside of the group sees the difference, and the group forces nothing (`early_extra`). If the last field tosses `x` in any case, nothing is seen (`no_look`).
* **A second reading:** `scripts/rep54/groups.py` shares no code with Lean. It uses the trees of `scripts/rep45/orders.py`. It checks all tails for two to five fields, with one naming of the fields, and in part for six.

These controls are finite. The theorems hold for any number of fields.

## 5. Recommendation

* **The search for smaller families can stop.** Within these orders 18, 57 and 226 can't be improved.
* **Step REP53** (six fields): a table of 1,099 orders that passes step REP46's check is a least family. No more witnesses are needed.
* **Step REP58** asks whether 57 is the least for four fields. It is.
* No change to a procedure, command or default is proposed.

## 6. What is left

* **Six fields or more:** whether the bound `total low n` is reached. This is now only a question about lists.
* **All least families:** the condition says which they are, but they aren't counted here.
* **Outside of the setting:** clients that choose their next question (step REP43 treats three fields), results of other types, different environments for the two pieces, and pieces that run at each use.
* **Trust.** As in steps REP29 to REP46: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI. The two modules under `Cleap/Bridge` build in about three seconds together, the tests in about 45 seconds, and the script takes eight seconds.

```text
lake build Cleap.Tests.REP54Five
python3 scripts/rep54/groups.py
```

**Shared files changed:** none. The three modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
