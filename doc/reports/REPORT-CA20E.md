# Report: step CA20E (counting the runtime's completions, with private bits)

26 December 2026 · Claude for Timothy Barbour · Brief [CA20E](../TASK-AGDA-CA20.md) · Review [after #653](../REVIEW-AGDA-AFTER-653.md) · Trace [`doc/trace/CA20E.md`](../trace/CA20E.md) · Base `790d90cb` · Sources [`agda/clients/CA20E/`](../../agda/clients/CA20E), [`agda/test/refused/CA20E/`](../../agda/test/refused/CA20E)

## 1. Answer

**Yes. The completions of the actual search can be counted after the private bits are removed.** Each answer of `Kics.Runtime.search` contributes the rows that are left, times one factor of its own. The sum is the length of the tagged readout before the removal (`Readout.runtime-size`). This holds for every program of CA19D, every fuel, distinct keys and every list of the caller's conditions.

**The factor belongs to the answer, not to the search.** It is 2 for each private bit that the answer's alternative leaves open. No single factor works for a whole search (`no-one-factor`).

**The number is about this fuel.** It is final if the runtime says `exhausted`, or with one unit of fuel for each common bit (`Fuel.final`, `enough`). Otherwise the stopped paths owe the rest, and `more-fuel` says exactly what.

**No completion is counted twice** (`Distinct.readout-once`). CA19C's `one-position` gives a part of that, and section 4 says which.

Everything is in the verified core. No axiom, no choice, no change to earlier modules.

## 2. How the parts are connected

| Part | From | Here |
| --- | --- | --- |
| The region of each answer, returned by the runtime itself | CA19C's `noted`, `runtime-noted` | `Count.runtime` is `search` on the noted program, and no model of it |
| Private bits for each answer | CA19D's `Leaf`: an answer returns its alternative | `Found` |
| Removing them | CA19D's `removed`, `removed-rows`, `removed-narrow` | `without-locals`, `own-factor` |
| Rows without a list | CA19E's `weight`, `listed-weight` | `rows-left` |

The caller's conditions are narrowed after the removal in the number. In the readout they come before it, reindexed past the private bits. CA19D's `removed-narrow` makes the two agree. `by-tag` gives each number with the tag of its path, in the runtime's order.

`any-answers` states the theorem for any list of answers. So it doesn't matter how alternatives were attached to positions.

## 3. What is proved

| Statement | Name |
| --- | --- |
| For one answer: rows left times factor is the length of its readout | `Readout.one-answer` |
| **For the runtime's list: the weighted sum is the length of the readout** | `Readout.runtime-size` |
| This readout is CA19D's `delivered`, and the specification that expands first and then filters, with tags, order and multiplicity | `readout-delivered`, `readout-specified`, `specified-size` |
| The number at fuel f + g is the number at f plus what the stopped paths find with g | `Fuel.more-fuel` |
| `exhausted` makes the number final; n common bits need at most n units, whatever the private bits | `final`, `enough`, `settled` |
| Completions with the same common bits belong to one position | `Distinct.one-owner` |
| The readout has no completion twice, after any conditions | `Distinct.readout-once` |

## 4. What `one-position` gives, and what it doesn't

`one-position` says that a row of common bits is in the region of one position at most.

| Claim | Follows? |
| --- | --- |
| Completions of two different positions differ, already in their common bits. Equal values, equal alternatives and a missing tag don't matter | **Yes**, from it alone (`one-owner`) |
| Two completions of the same position differ | No. It says nothing about private bits. This needs `above-once`: above fixed common bits, private bits are listed once |
| The whole readout has no repetition | From both (`readout-once`) |
| Rows differ after the private bits are hidden | **False.** Each row is there 2^o times (`seen-alike`) |
| Visible results differ | **False**: eight different completions, one result (`seen-alike`) |
| Equal values mean one position | **False** (`not-by-value`) |

So the number counts tagged completions. It counts neither results nor paths.

## 5. Controls

Two common bits: which alternative, and x. The caller sees x.

| Case | Numbers for each tag | Name |
| --- | --- | --- |
| **Different widths**: no private bit, and two free ones | 2 and 8; with x true 1 and 4 | `widths-counted`, `widths-listed` |
| **A private bit fixed by the visible one**, alone and beside a free one | 2 and 4, factors 1 and 2 | `fixed` |
| An alternative that says something of x, and one that contradicts itself | 1 and 0. The tags stay | `told` |
| **Identical returns**: two answers with one value, alternative included | 4 and 4 | `same-twice-counted` |
| **A cut** in the left alternative | In all 0, 2, 6 at fuel 0, 1, 2, and 6 after that. At fuel 1, four are owed | `by-fuel`, `owed-by-cut` |

**Why one factor fails.** In the first case, with x true, two rows are left and there are five completions. A single factor would be 5/2.

**Why `x or y` with y private is outside.** With x false there is one completion, and with x true there are two (`or-numbers`). By CA19D's `uniform` all visible rows of an alternative that have completions have the same number. `no-alternative` proves that no alternative gives 1 and 2, whatever its private bits and conditions. The theorem stays with CA13H's conditions: values, equality and disequality.

| Wrong count | It gives | Right | Refused |
| --- | --- | --- | --- |
| One factor for the whole search | 8 | 5 | `OneFactor` |
| Rows without their factor | 4 | 10 | `LocalsForgotten` |
| A factor for each private bit, fixed ones included | 4 | 2 | `FixedAsFree` |
| The number at a cut as the eventual one | 2 | 6 | `CutAsFinal` |
| Equal values joined into one entry | 8 | 4 and 4 | `TagsMerged` |

Each refused file has an accepted twin. The smallest separating example is `widths`, with one answer for each alternative.

**Tested by hand, not in CI.** Five faults were put into copies, and Agda refused the proofs each time: no factor, a factor for every private bit, the caller's condition lost, a contradiction counted as one, and nothing owed by stopped paths.

## 6. Limits

- **The paths of the search are enumerated**, once each. Their completions are not.
- Keys must be distinct, and all alternatives share the same common bits, as in CA19C.
- For other tests of the visible bits, CA19E's `tested` works without private bits. I didn't connect it to them.
- The order of `readout-now` is CA19D's. Order between private bits means nothing to a caller.
- Nothing was compiled or timed.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the five refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(cat agda/ca20e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 3 and 4, for all cases. **Tested:** section 5, by computation inside Agda. **Measured:** nothing.

## 8. Recommendation

1. **Count per answer, and keep the tag with the number.** `by-tag` is the table to hand out.
2. **Report the number together with the runtime's status.** Without it, a number at a cut looks final.
3. **Say "tagged completions" in any interface.** Results and paths are different numbers.
4. **Change nothing shared.** `Count` has no proof in it and could move into a library with `Readout` as its evidence.

No decision of Tim's is needed for this step to land.
