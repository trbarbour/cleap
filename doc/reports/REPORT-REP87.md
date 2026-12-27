# Report: step REP87 (two fields that settle each other)

27 December 2026 · Claude for Timothy Barbour · Brief REP87 of the work packages after #928 (`TASK-LEAN-AFTER-928.md`, #976) · Base `e5802be857800ac4709e176eec33ce261f91bfca` (`main` with #962, step REP80) · Lean 4.36.0 · New modules `Cleap/Bridge/REP87Settle.lean`, `REP87Programs.lean` · Tests `Cleap/Tests/REP87Mutual.lean` · Trace [REP87](../trace/REP87.md)

## 1. Answer

**Yes: if each field settles the other one, the nine tests give `y` and `2y`, and so they decide every client.** The proof is short and has no condition on the pieces.

The same work settles most of what step REP80 left open. **The nine tests decide in every environment, as long as the pieces share no place with it.** The *place* of a choice is the number that it has in the source, and a client sees it. So if all choices in a program have places of their own, nine tests are enough.

The nine tests are `1`, `2`, `12`, `21y`, `1y`, `1y2`, `2y1`, `y12` and `yy`. Here `y` is a run of the piece, and `yy` runs it twice.

| Claim | Status |
| --- | --- |
| Both fields need a choice at the start, and either one settles the other: the nine tests decide every client, whether it shares the result or runs the piece at each use, also with two different environments | proved (`mutual_decide`) |
| The choice that `x₂` begins with is at a place that neither piece has: the same | proved (`nine_fresh`, `apart_env`) |
| The pieces have no place of the environment: the same, without any other condition | proved (`places_decide`) |
| The nine tests decide without a condition exactly if the lemma of section 3 holds | proved (`shared_iff`) |
| That lemma | **open**; no counterexample in finite searches |

There is no separation to show in the mutual case. **Axioms:** `propext` and `Quot.sound` at most, pinned for three theorems.

## 2. Why

Compare the trees of the two pieces `R` and `R'` from the start. They can only differ in form if one of them ends where the other one goes on.

**Each field settles the other** (`Mutual.stop`). An end knows both fields or none.

1. If it knows both, `y12` shows nothing more after it, so the other piece can't go on there.
2. If it knows none, say in `R`, then by `y12` all ends of the other side know both. So by `yy` the runs of `R` are as many as the ways to read the fields first and then run `R'`. By `1y` this is the number of ways to read `x₁` and then run `R`.
3. Reading `x₁` first or last gives equally many ways. But read last, it adds ways at the end that knows no field. So `R` has fewer runs than that, a contradiction.

This gives `y`. After `x₂`, `x₁` is known, so `21y` gives `2y`.

**No shared place** (`nine_fresh`). Step REP80 compares ends that know `x₂` by counting them. New is an end of `R` at the start where `R'` goes on and reads `x₂`.

1. If `R` tosses there and `R'` reads `x₂`, the two choices have to be at one place, by `y12`. That is excluded (`Fresh.apart`). So `R` has ended.
2. Then `yy` says that `R'` has fewer ways to run after `x₂` than `R` (`fewer`).
3. So such ends can't be on both sides. If only `R` has them, the count of step REP80 says that `R'` has at least as many ways, for each value of `x₂` (`ParE.ways_le`). That contradicts (2). So there are none, and the rest is as in step REP80.

This argument doesn't ask whether `x₁` leaves a choice in `x₂`. If `x₂` needs no choice at the start, step REP80's theorem applies. The two together give `places_decide`.

## 3. What is left

**The open lemma** (`Shared`). It is step REP80's lemma with two more conditions: some run of `x₂` leaves a choice in `x₁`, and a piece has a choice at the place where `x₂` begins.

**First obstruction.** A client sees places, not identities. So a toss of one piece can pass for the beginning of `x₂` in the other one, and an end of the first piece can lie in the middle of `x₂`. Then step 1 above fails, and with it the count in step 2 for the part below that end. `collision` is the smallest case: only `yy` tells these two pieces apart. With the coin at a place of its own, `y12` does so as well.

**How a shared place can come about.** The source language of step C6 lets any two choices have the same number, and the tests of the earlier steps use this freely (`toss` is always at place 1). I haven't looked at whether CLeaP's generator could give one place to an environment and to a piece.

## 4. Examples and controls

* **Two aliases of one coin:** either name does, also with private coins before and after each read, and with reads of both names (`alias_one`, `alias_around`, `alias_mixed`).
* **Different functions of a shared draw:** a coin and its opposite (`opposite_around`), and two functions of two coins that read them in different orders (`crossed_twice`).
* **Hidden choices:** both fields always give `true`, but reading one makes a client wait (`hidden_one`).
* **An importing client:** `thrice` runs the piece three times and reads both fields in between (`thrice_same`).
* **A coin of its own place:** `oneWay_same`, in an environment that is neither step REP80's case nor the mutual one (`oneWay_new`).
* **Controls:** without `yy` two pieces pass that a client tells apart, for the aliases and for the hidden choices (`only_twice`). With two coins in place of one, the two names are told apart (`not_alias`). The pieces of `collision` are outside of what is proved (`collision_left`), though the nine tests are right about them.

## 5. Evidence for the open case, finite

`scripts/rep87/settle.py` shares no code with Lean. In it every toss shows the same place, so every pair of pieces may collide. For five mutual environments and five in which only `x₁` settles `x₂`, it compares all 590 pieces with at most two questions and tosses on a way, and all 7,204 with at most three and one result. **No pair passes the nine tests and differs in `y` or `2y`.** Without `yy` there are such pairs in all ten environments. Leaving out one of the other five tests with a run loses nothing for the 590 small pieces, so this search says little about them. For the nine as a whole, step REP80's `needed` shows that each is needed in some environment.

Before this step I also ran a solver on the open case, with pieces that may depend on the value of `x₂`, and a fixed value for `x₁`. It found no pair with up to five tosses of a piece on a way in three environments, and up to three in a fourth. That program isn't part of this change.

## 6. Recommendation

* **For two fields, the nine tests may take the place of step REP70's ten wherever the pieces share no place with the environment.** This can be read off the source (`Tm.Avoids` of step REP18), and is easier to check than step REP80's condition.
* If a place is shared, one of the other two conditions will do. Otherwise keep the ten.
* No change to a procedure, command or default is proposed.

## 7. Limits

* Two fields of one bit, and a piece that gives a bit.
* The condition on places is about the first program's environment and both pieces.
* **Trust.** As in steps REP18 to REP80: the theorems are about C6's source language and its translation, not about CLeaP's generator (REPORT-C6).

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP87Mutual
python3 scripts/rep87/settle.py              a quarter of a minute
```

**Shared files changed:** none. The three modules are registered as examples, each by a file of its own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
