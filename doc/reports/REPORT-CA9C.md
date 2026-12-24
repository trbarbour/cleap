# Report: step CA9C (how sharing and partial demand compose)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA9C](../TASK-CA9C.md) · Trace [CA9C](../trace/CA9C.md) · Base `68e2d39` · Sources [`agda/clients/CA9C/`](../../agda/clients/CA9C)

## 1. Answer

**The successful ways to compute a pair are exactly the compatible pairs of successful ways to compute its two sides.** Compatible means that no choice was decided differently by the two. The sides may share choices, and either may leave a choice unread. This is proved for any two finite search trees, in both directions, with inverse laws ([`pairs≅`](../../agda/clients/CA9C/Pairs.agda)). The branches read by the pair are the union of those read by its sides (`pairs-end`).

The product and the pullback are its two extreme cases:

| When | The pairs are | Proof in [`Universal`](../../agda/clients/CA9C/Universal.agda) |
| --- | --- | --- |
| The two sides have no choice in common | the product | `product≅` |
| Both sides always read the same fixed set of choices | the pullback of the two reports | `pullback≅` |
| Both sides are one computation used twice | the diagonal | `diagonal≅` |
| In general | compatible pairs, and **no pullback of any two reports** | `occurrences`, [`no-common-label`](../../agda/clients/CA9C/Cases.agda) |

**What replaces equality of reports is agreement where both have decided.** It can't be turned back into an equality by reporting something cleverer. "Went left" fits "undecided", and "undecided" fits "went right", but left doesn't fit right. For equal labels the first two would imply the third. `no-common-label` proves this for two actual lifted numbers and any type of labels.

Everything is in the compatible core, with `--safe`, and nothing in the shared modules was changed.

## 2. The universal properties

**Objects** are the types `Occ t` of successful occurrences of a tree `t`. An occurrence is a value with a derivation of it, so two ways to reach 0 are two occurrences. **Maps** are functions, and two are equal when they agree at every argument. **The observation** of an occurrence is its value and its report, which holds the alternatives that it read and no others (`was-read`). `Occ (both-of t u)` belongs to the program that computes the pair, and isn't defined as a set of pairs.

- **Pairing.** Two maps from any context whose results fit at each point factor through `Occ (both-of t u)`, with both projection equations and pointwise uniqueness (`pairing`, `pairing-π₁`, `pairing-π₂`, `pairing-unique`). The next two cases are instances.
- **Independence.** The one premise is that no identity occurs in both trees. **Independent allocation enters only there**: two sibling supplies share no identity (`allocated-apart`, from `siblings` in `Kics.Supplies`). Complete demand isn't needed for the product. It only fixes how many factors there are.
- **Total reports.** `Total` gives the commuting square, the factorisation and its uniqueness. The coin used twice is an instance (`shared-pullback`).
- **The diagonal needs no total reports.** Two occurrences of one tree that fit are the same occurrence, whatever they left open (`fit-same`).
- **Agreement isn't counted.** Compatibility is the result of a test, with one witness or none (`compatible-prop`). Equality of tables has one witness because it can be decided.

## 3. Partial decisions

[`Partial`](../../agda/clients/CA9C/Partial.agda) uses the runtime's own lists of decisions and its own lookup. All statements are about lookups, so repeated entries and the order of writes don't matter, and there is no premise about freshness.

| Statement | Proof |
| --- | --- |
| Compatible assignments have a least common extension, their union | `merge-least` |
| It is unique up to lookup, and doesn't depend on which side comes first | `least-unique`, `merge-comm` |
| Incompatible ones have no common extension | `no-common` |
| Restricting a least extension to a fixed set gives the least extension of the restrictions | `restrict-least` |
| A set that hides the conflict shows none, so compatibility there proves nothing globally | `At.hidden`, `At.no-global` |
| Agreement on a set and on its complement is agreement | `agree-glue` |

For the union as a function on lists, restriction commutes with no premise (`restrict-merge`). Compatibility is what makes the union a common extension.

**The union and the pullback are different things.** The pullback is a set of pairs of occurrences. The union is one assignment, made from a pair that already fits. An empty assignment and one left decision have a union although the reports differ. With total reports on one domain the union adds nothing to either side (`full-merge`).

**No completion of unread choices is involved.** The proof uses only the union itself. A derivation is recovered unchanged from any larger set of decisions (`any-completion`).

## 4. The controls

The expected lists in [`Cases`](../../agda/clients/CA9C/Cases.agda) are written by hand. In the rows marked ✓ each is compared both with the compatible pairs and with the search of the pair, including the branch labels.

| Example | Result |
| --- | --- |
| Two fresh coins, and one coin used twice ✓ | 4 pairs, and the 2 on the diagonal |
| Only the first component observed ✓ | 2. The second coin is in no report |
| Nothing decided, and one left decision ✓ | 1 pair. Requiring equal reports would give 0 |
| Nothing decided on either side ✓ | 1 pair. Completing the missing bit would give 2 |
| Opposite alternatives of one choice ✓ | None, and `no-opposite` proves it |
| Two choices that both give zero | 2 occurrences and one distinct value. Exchanging them keeps every value and changes the branch (`exchanged`, `not-kept`) |
| Failure before a coin, and the reverse | No occurrences in either. At zero fuel both lists are empty. One search is finished and the other is cut |
| Failure in a component that isn't demanded ✓ | The 2 occurrences of the coin remain |

**The evaluation order is separate.** `no-status-from-pairs` proves that whether a search is finished can't be computed from the compatible pairs with their unions. The comparison says nothing about budgets, about the order in which answers appear, or about progress.

## 5. What observers can forget

[`Observers`](../../agda/clients/CA9C/Observers.agda) treats a score of answers as a fold into a monoid.

| Observer | Laws needed | Sees | Doesn't see |
| --- | --- | --- | --- |
| Listing | associativity, unit | order | |
| Count | also commutativity | a lost duplicate | order |
| Is this value there? | also idempotence | the last one lost | repetition |
| Any answer at all? | the same | the last answer lost | which values there were |

- **One extension.** A score of single answers extends in exactly one way (`fold-one`, `fold-++`, `fold-unique`). Reordering is respected with commutativity, and dropping duplicates with idempotence as well (`bag-score`, `set-score`).
- **The bag relation is the correspondence that CA2 to CA4 use.** Two lists are the same bag exactly when, for every value, their positions correspond one to one (`positions≅`, `from-positions`). Neither direction needs a test of equality.
- **For actual searches.** No commutative score can tell which side of a pair was computed first, for any two trees and also when they share choices (`order-forgotten`). It can't tell the source's answers from those of the search either, for any program with CA4B's correspondence (`source-score`).
- **No way back.** A map that respects reordering can't return the original list, and one that respects repetition can't even return the original bag (`no-order`, `no-multiplicity`). The information isn't in its input.

Folds and relations need no equality test. Only the question about one given value does.

## 6. Compared with CA4B

[`Bridge`](../../agda/clients/CA9C/Bridge.agda) connects the comparison with CA4B's own definitions. To demand a part of a pair is an instance, for any parts, also when nothing is asked of one component (`pair-demand`). The derivations of `freshPair` and `sharedPair` **in the source** correspond to compatible pairs of occurrences of their two coins (`fresh-source`, `shared-source`), through `closed-correct`.

| CA4B | Here |
| --- | --- |
| Fixed decisions: under one set of decisions a demand succeeds or doesn't | Unchanged and essential. Under fixed decisions a pair is a plain product (`Joint`). The new step goes from there to partial reports, by way of the least union |
| Lookup agreement of final states | The states of the parts now determine that of the whole |
| Reconstruction (`led`, `led-once`) | Gives both inverse laws |
| `any-order`, `one-demand` | Proved again from the comparison. This isn't shorter than the original, so it confirms them and doesn't replace them |

- **Reusable:** `merge-least` and `pairs≅`. `Link.Correct` has three private lemmas about adding a source derivation's decisions to a state. Two of them are instances of the least union (`added-least-again`, `added-into-again`). The third, `added-kept`, speaks of every entry of a list and does need CA4B's `OneWay`.
- **Redundant:** a pullback layer. Its square, factorisation and uniqueness all follow from the comparison, and it covers only total reports.
- **Obstruction:** `no-common-label`. A framework in which sharing is always a pullback over reported decisions can't describe lazy search.

**Nothing here needed Cubical Agda.** In it, agreement as a function type would have at most one proof without the detour by a test, since functions that agree everywhere are equal there. That would save a few lines. We haven't built that variant.

## 7. Limits

- **The trees are finite**, as in the whole study, and results concern successful occurrences.
- **The second computation may not depend on the first one's value.** Shared bindings are covered because both sides hold the same lifted value. The statement for `t >>=ᵀ k`, with a pair for each intermediate value, is a likely generalisation that we haven't proved.
- **The pair's constructor must be exposed.** For a choice *between* pairs the comparison applies in each branch. [REP3](../TASK-REP3.md) studies what a projection does there.
- **The source link is instantiated for two programs.** `source-pairs` holds for any program with CA4B's correspondence whose lifted form is a pair constructor.
- "Same set" is proved to respect membership (`members`), and the converse isn't proved.

## 8. Proposals, with no shared code changed

1. **Lean, a regression.** Compare four queries on one shared choice: read on both sides, read on one side only, read on neither, and read with opposite demands. The counts are 2, 2, 1 and 0. A rule that asks for equal decision maps fails the second, and one that fills in open choices fails the third. The last example of `Cases` with its three fitting pairs is a stronger version.
2. **Lean, a statement to try.** REP3 or a later step could state its projection rule by compatibility of partial decision maps and their least union.
3. **Agda, a simplification.** Move `merge-least` next to `Link.States`, and replace two private lemmas of `Link.Correct` by it, as `Bridge` shows. This is worth doing only if a second module needs it.
4. **For the joint review.** CA9B studies redundant stores. Its notion of equal stores should be checked against the equality by lookup used here before either is shared.

## 9. Evidence

`agda/scripts/check.sh`, on the pinned toolchain with these files added to the base, accepted 66 files and confirmed 59 refusals in 8.9 minutes on four cores. That is six files and four refusals more than before this step, and no longer than before. The three modes, the compiled clients and the faulty generator behave as before. The six new modules have about 1,370 lines and take a few seconds each once the modules that they import are checked.

**Refusals.** Four files under [`agda/test/refused/CA9C/`](../../agda/test/refused/CA9C), each with an accepted twin in the same file: opposite alternatives as compatible, a hidden conflict as agreement, a listing as a score of bags, and a count as a score of sets.

**Trust.** The proofs rest on Agda's core mode, on the existing modules that they import, and on nothing Cubical. The controls run in Agda's evaluator. Nothing of this step is compiled, and there is no separate run outside the check. The Agda issues 9031 and 9032 concern primitives that this mode can't reach.

**Recommendation.** Take the compatible pairs, and not the pullback, as the description of sharing under partial demand. Carry `merge-least` and `pairs≅` to the joint review, and build no categorical framework on them. We need no decision from Tim now.
