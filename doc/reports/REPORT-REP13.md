# Report: step REP13 (may private root names be exchanged?)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-LEAN-PARALLEL-478, REP13](../TASK-LEAN-PARALLEL-478.md) · Trace [`doc/trace/REP13.md`](../trace/REP13.md) · Started from the round's baseline `b3d2053` · Theorems [`REP13Rename`](../../Cleap/Bridge/REP13Rename.lean) · Controls [`Cleap/Tests/REP13Rename.lean`](../../Cleap/Tests/REP13Rename.lean)

## 1. Answer

**Yes, if the exchange acts on everything the search is given: every waiting branch, its log, the waiting term and the typing context.** Then a round on the renamed input is *equal* to the renamed round (`bbfs_ren`). The answers come in the same order, with the same flags and node count, and each refusal has the same reason. This holds for every number term and needs no freshness. A bijection applied to everything can't make two names collide.

**Freshness is the price of not renaming the term.** If the term stays as it is, then no exchanged name may occur in it, *under any of its alternatives, including those that no branch has reached yet*. Under that condition each waiting branch may even have its names changed in its own way (`round_hidden`).

**Freshness only for the initial map isn't enough.** The root `[3]` occurs nowhere in a branch, so its private `[2]` is renamed to `[3]`. The first step agrees. One alternative then allocates `[3]`, and an answer is lost (`fresh_too_early`).

The runtime is unchanged, and no change is proposed.

## 2. The renaming

`swap p q` exchanges two root paths and fixes all others. It is its own inverse. The theorems are stated for any bijection of root paths given with its inverse (`Renaming`), because the proofs use nothing else. Swaps compose (`Renaming.trans`), so a finite list of them is covered too.

| Part | What happens to it |
| --- | --- |
| an unknown | its root is renamed, and its argument suffix is kept |
| the map | keys and alias targets |
| the log | the key of each post, and the references in each atom |
| the waiting term | choices, holes, guard keys, bindings and atoms, under every alternative |
| the typing context | the type of a root goes with the root (`renS`) |
| a valuation | reindexed with the inverse (`renV`) |

A root that the supply makes below `[2]`, such as `[0, 2]`, is a different root, so `swap [2] [3]` leaves it alone.

## 3. Premises

| Claim | Premises |
| --- | --- |
| Joint satisfaction is transported (`joint_ren`) | none |
| A probe, a binding step, a post, a decision or a round commutes (`bprobe_ren`, `addBinds_ren`, `preparePost_ren`, `bdecide_ren`, `bbfs_ren`) | none, but the term and the typing context are renamed as well |
| Two different branches step alike (`step_upTo`, `round_upTo`) | `SameUpTo`, and a good closed term, renamed on the second side |
| The same with the term left as it is (`round_hidden`) | in addition, every root in the term is fixed (`AllT ρ.Fixes t`), and so is the typing context |
| The visible values are the same (`renV_visible`) | the visible roots are fixed |

For `swap p q`, "fixed" means different from both `p` and `q` (`swap_fixes`). Hence, when a client's term isn't renamed:

* **visible roots** must be neither `p` nor `q`;
* **every later allocation** must be neither `p` nor `q`, so it must be fresh for *both* sides;
* `q` needn't be new to the branch itself. If the branch uses it, the swap moves that use to `p`.

`later_fixed` states the second condition for a term that is a function of its supply.

## 4. Two branches, one namespace

`SameUpTo ρ b c` says: rename `b` by `ρ`, and the result is related to `c` by REP10's `SameBranch`. So the two remaining differences, representatives and the order of entries, are still allowed.

**The step for an induction** is `step_upTo`. From `SameUpTo ρ b c`, with the term `t` on the first side and its renaming on the second:

1. the probes are of one kind, with corresponding contents;
2. the k-th child on one side is related to the k-th on the other, **by the same `ρ`**;
3. a refusal has the renamed key and the same reason.

Because `ρ` is unchanged, nothing has to be chosen again at a child, and `round_upTo` is REP10's round applied after the renaming.

**No weaker relation will do** for this `ρ`: if every good closed term and its renaming give the two branches probes of one kind, then `SameUpTo ρ` holds (`upTo_iff`). It assumes well-scoped maps and logs without repeated keys.

## 5. Controls

| Control | Result | Where |
| --- | --- | --- |
| Private-name collision | the same term is refused by one branch and accepted by the other; with the term renamed both refuse | `collision`, `collision_renamed` |
| Guard-key collision | a clash on one side and a post on the other; with the term renamed both clash | `keys` |
| Stale term: only the branch is renamed | a decided choice is asked again, and one answer becomes two | `stale` |
| Alias to a visible root | related, in either direction of the alias, and a client that knows only the visible name sees no difference at any budget | `alias_visible` and the example after it |
| A visible root is moved | the client's binding is refused before and accepted after | `visible_moved` |
| Later allocation of the new name | the first step agrees, then two answers become one | `fresh_too_early` |
| The same with a name that is fresh for both sides | the rounds agree at every budget | `fresh_for_both` |
| Independent sibling that allocates later | one branch and the shared term are renamed, and the *sibling* loses its answer; renaming the whole queue keeps it | `sibling_later`, `sibling_left` |
| Siblings renamed each in its own way | the rounds agree at every budget, for a term that mentions none of the names | `sibling_own` |
| Typing context not renamed | the renamed post is refused as wrongly typed | `context` |

**Why the sibling matters.** The search keeps one term for the whole queue and evaluates it again at each branch. Renaming the term for one branch therefore renames it for all of them. Either the whole queue follows the renaming, or the term must be one that it fixes.

## 6. Which claims survive

| Claim | Survives a renaming of everything | Survives with the term fixed |
| --- | --- | --- |
| Order and number of answers | yes, equal | yes |
| Order and number of children | yes, equal | yes |
| A refusal's reason | yes, equal | yes |
| A refusal's key | renamed | yes, equal: keys come from the term |
| Cut, failure and other flags | yes, equal | yes |
| Node count at each budget | yes, equal | yes |
| Which name of a class is printed | the renamed one | may differ, as in REP10 |

The second column is `bbfs_ren`, and the third is `HiddenResult`.

## 7. Limits

* **Only `N.L` terms.** Booleans, lists and pairs have their own probes, for which nothing is proved here.
* **Private names must be known in advance.** The fixed-term premise ranges over all alternatives of the term. It is sufficient, not necessary: a name in an alternative that no branch can reach does no harm. Nothing here computes the set of names, and a term may mention infinitely many.
* **How the source allocates names is outside this study.** The theorems say what a supply must avoid. They don't say that today's supplies avoid it after a renaming.
* **The solver isn't covered.** A finished branch goes to it with its columns in an order that depends on the representatives' names, so its labels might differ. REP10 has the same limit.
* **No store or runtime migration is justified by this alone.** An implementation that renames one branch in place would have to rename the shared term too, which means a term for each branch.

**Difference from the brief:** it asks for one probe or binding step on an executable fragment, and for a swap. The equations hold for all of `N.L`, whole rounds and any bijection, with no longer proofs, so I stated them that way. Nothing in the brief was left out. **No decision is needed from Tim.**

## 8. Trusted inputs and checks

Trusted: Lean's kernel. Sections 2 to 4 and 6 are quantified proofs. Among the controls, `alias_visible`, `fresh_for_both` and `sibling_own` apply those proofs for every valuation or budget. The others are finite examples that the kernel evaluates. Nothing is measured or estimated. Axioms are at most `propext` and `Quot.sound`, pinned in the tests.

Lean 4.36.0, four cores, 24 December, on `b3d2053` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1928 jobs |
| `lake test` | passed: 38,111 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 37,527 pairs in 798 modules |
| `lake exe inventory` | passed: 859 modules, no excepted edge |
| `check-owner-imports`, `check-source-deps`, `check-forbidden`, `check-guard-order`, `check-classical`, `check-compat`, `check-trace` in `scripts/` | passed |
| `python3 scripts/import-bounds.py`, `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | passed, all 28 files |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
