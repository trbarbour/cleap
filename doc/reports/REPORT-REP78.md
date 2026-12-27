# Report: step REP78 (the lower bound for seven shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP78](../TASK-LEAN-AFTER-867.md) · Base `99c108b0` · Lean 4.36.0 · Module `Cleap/Bridge/REP78Word.lean`, tests `Cleap/Tests/REP78Seven.lean` · Trace [REP78](../trace/REP78.md)

## 1. Answer

**Seven shared fields need at least 6,397 tests**, whatever orders these are (`seven_lower`). The bound before was 6,396. It joins three steps that were separate:

1. REP62: seven letters have no tight table whose pairs are in one order.
2. REP61: the pairs of each tight table are in one order, once its fields are renamed.
3. REP68: any order says the same as a tidy one, so the bound is about all orders.

So seven fields that are left need 1,958 tails, not 1,957. Nothing is assumed about which tail is the extra one.

```text
1 × 1,958 + 7 × 326 + 21 × 65 + 35 × 16 + 35 × 5 + 21 × 2 + 7 × 2 + 1 = 6,397
```

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The bridge

REP61 has a table as a list of tails, with the empty tail in it. REP62 has it as a set of words, and doesn't ask for the empty tail. `tight_words` says that a list is tight exactly if its members are a tight set of words, the empty tail is there, and no tail is there twice.

**The empty tail is a real premise.** For three fields the five words `1`, `2`, `3`, `123` and `321` are a tight set without it (`no_empty`). For the bound this is no gap: a family that decides has the order that asks for the result only, so REP46's condition has the empty tail in it.

The normal form of REP61 is the one of REP62 as it stands (`runs_normal`). So `none_of_normal` needs only REP62's theorem, for any number of fields.

## 3. The count

A table is needed for each set of fields that is asked for first. The extra tail counts where seven fields or more are left (`above`). For seven fields that is one place, before any field, and so the bound goes up by one. For eight it is nine places (`one_place`).

**Asking twice gains nothing.** A family may have fields twice in an order, or the first fields in another order. REP68 gives each order a tidy form that says the same. `nothing_gained` says that the tidy forms, each counted once, are 6,397 at least. So a family with two orders that say the same has 6,398 at least (`repeated`).

## 4. Controls

* **Six fields** (`six_reached`): nothing is added, and 1,099 is reached by the orders of REP53. So the step is about seven.
* **A table without the empty tail** (`no_empty`), as above.
* **Eight fields** (`one_place`): 9 more than the plain count.

## 5. What is left

* **6,398** is within reach. It needs that no single extra tail is enough. REP71 to REP74 are about this, and REP72 has settled the case of the empty tail. The join is a small step after they have landed.
* **The gap.** 6,397 orders are needed. REP63 has 6,440 that are enough, and REP79 (PR 964) has 6,438.
* **Not covered:** clients that choose the next field by what they have seen, results of other types than a bit, and clients that run the piece at each use. That CLeaP's generator is C6's translation is not proved.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP78Seven      # about a second after steps REP61, REP62 and REP68
```

**Shared files changed:** none. Both modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
