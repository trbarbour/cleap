# Report: step REP209 (three tight faces, matched with the patterns of four absent lists)

1 January 2027 · Claude for Timothy Barbour · Brief REP209 of the work packages after #1635 (`TASK-LEAN-AFTER-1635.md`, #1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (`main` with #1700) · Lean 4.36.0 · Tests `Cleap/Tests/REP209Narrow.lean`, `REP209Weak.lean`, `REP209Seven.lean` · Program `scripts/rep209/match.py` · Trace [REP209](../trace/REP209.md)

## 1. Answer

**The three-face weights exclude none of the 117 classes.** A class is excluded if each arrangement of its three tight faces needs more than 1,961 tails. But each class allows one of these four, and they need only 1,957 to 1,960 by step REP198's weights:

| Arrangement | At least | Classes for which it is used here |
| --- | --- | --- |
| 4:1, 5:1, 6:1 | 1,957 | 79 |
| 2:0, 3:0, 4:0 | 1,958 | 29 |
| 1:2, 3:0, 4:0 | 1,959 | 6 |
| 2:4, 3:4, 4:4 | 1,960 | 3 |

An arrangement says which three fields are in all four lists, and which of the six tables of step REP74 the face without each of them has. `2:0` is the field 2 with the table 0. The seven fields are named along the pairs of the table.

`each_weak` proves this for all 117: the kernel checks a choice of tables for every face with at most one absent list. They agree with each other, and the orders of the lists fit the eleven rules of step REP195. `not_excluded` adds that no condition on the tight faces can be proved for a class by this method, unless one of the four arrangements satisfies it. **So no better weights for the other arrangements can help here.** That doesn't say that the classes have tables: it says that known faces, orders and three tight faces together don't exclude them.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Which arrangements a class allows

By program (`scripts/rep209/match.py`, five seconds). There are 110 arrangements in one order, and 33 of them need more than 1,961 tails.

| Classes | Arrangements that each allows | Of these above 1,961 |
| --- | --- | --- |
| 7 | 1 | 0 |
| 8 | 2 | 0 |
| 1 | 6 | 0 |
| 6 | 8 | 0 |
| 4 | 8 | 2 |
| 7 | 14 | 0 |
| 3 | 15 | 0 |
| 4 | 24 | 0 |
| 18 | 52 | 20 |
| 20 | 64 | 23 |
| 39 | 110 | 33 |

**Seven classes have just one arrangement**, `2:0, 3:0, 4:0`. This is a theorem (`seven_kind`): each table of such a class has these three faces, in names that go along its pairs. One of them has the lists `1 2 4 5 6`, `2 3 4 5 6`, `2 3 4 5 6`, `3 4 5 6`. So for these the arrangement is known, and it is a weak one, with 1,958 tails.

**A matched case for `kind_least`.** Step REP198 proves 1,966 tails for `2:5, 3:0, 4:3`. By program 39 classes allow it. All of them allow each of the 110. `strong_too` proves it for the lists `2 3 4` four times, and `strong_weak` that this class allows a weak one as well. So the theorem can't be used for a whole class. `least_of_kind` says what it would give: if the check finds only this arrangement for a pattern, each of its tables has 1,966 tails. It is proved for any pattern, and none of the 117 satisfies its premise, by `not_excluded`.

**Cycles.** `no_cycle`: the pairs of a table never form a cycle. So step REP198's 26 arrangements with a cycle, which have the largest bounds (up to 1,970), don't occur.

The bounds for seven fields stay at 6,400 to 6,427.

## 3. How the check works

```lean
def allows (T : List Rule) (ok : List (Nat × Nat) → Bool) (ms : List (List Bool)) : Bool
theorem narrowed (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) … (h : allows T ok (pattern ys rs) = true) :
    ∃ g : Nat → α, … ∧ ∃ l, ok l = true ∧ ∀ x ∈ l, …        -- the face without `g x.1` has the table `x.2`
```

It is step REP197's search through all names of the fields and all tables that agree. At the end it asks whether `ok` holds for the tight faces chosen. So a yes holds for **every** allowed arrangement, and `has_kind` turns it into the premise of step REP198's bounds.

Premises: the table lacks just four lists, each with four fields or more, and the rules in `T` hold. Step REP197A proves this for the eleven rules (`known`). It isn't imported here, so `seven_kind` has it as a premise.

| | |
| --- | --- |
| `each_weak`, 117 classes | 10 seconds |
| `seven_kind` | fourteen proofs of 13 to 19 seconds, two for each class |
| Peak memory | 4 GB for `REP209Seven`, 3.3 GB for `REP209Weak` |

## 4. Controls

| Theorem | What it shows |
| --- | --- |
| `strong_weak`, `not_excluded` | The weaker arrangements stay allowed. |
| `not_both` | The check refuses "only `2:0, 3:0, 4:0`" for a class that allows more. |
| `wrong_way` | Tables that don't agree are refused as a choice. |
| `no_cycle` | The cyclic control: no table has one. |

## 5. Proved, evaluated, estimated

- **Proved:** the four arrangements are allowed for the 117 patterns listed in `classes`, `seven_kind`, `no_cycle`, and the bound 1,966 of step REP198.
- **Counted by program:** that these 117 are the classes of step REP196, and the table in section 2.
- **Computed in whole numbers by program:** the bounds of the other arrangements. The weights aren't kept. `match.py bounds` computes them again in ten minutes.
- **Not known:** whether a table with one of the weak arrangements and at most 1,961 tails exists. The bounds are only lower ones.

**First unmet obligation:** a bound that uses more than the three tight faces, for instance the faces with one absent list too. A linear program with five faces, in which the orders of the other lists are open, needed more memory than this machine has (15 GB), so this is open.

I propose no change to the library, and there is no decision for Tim.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP209Seven` (1,093 jobs, all modules of this step) and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The build of the whole repository, `lake test` and the self-tests are left to CI.

```sh
lake build Cleap.Tests.REP209Seven                                # six minutes with step REP198's modules
lake env lean scripts/rep186/tables.lean > tables.txt
python3 scripts/rep209/match.py < tables.txt                      # the counts
python3 scripts/rep209/match.py lean < tables.txt                 # also the rows of `classes`
python3 scripts/rep209/match.py bounds < tables.txt               # all weights again, needs highspy
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
