# Step CA11E: the price of one occurrence (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, CA11E; `doc/REVIEW-AGDA-THROUGH-474.md` §2. Report `doc/reports/REPORT-CA11E.md`. New files only, under `agda/clients/CA11E/`, `agda/test/refused/CA11E/` and `agda/ca11e/`. The runtime, earlier steps' modules, `check.sh`, `ci.yml` and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A price by recursion on a derivation, counting only fresh decisions | `Price.price` | `Controls.again-price`, `before-price`; `refused/CA11E/PathLength`; 60 random trees in `prices.py` |
| In the image of `sound` at `f` exactly when price ≤ `f`, for any decisions | `paid`, `bought`; `returned→paid` | Accepted; `OtherOccurrence`, `OtherStart` |
| Both maps, and the position reads back | `admitted`, whose forward map is the reader; second part of `bought` | Accepted |
| Uniqueness | `one-position`, `price-determined` | From CA10E's `distinct` |
| Transfer through one fixed translation | `renamed-priced`; `Source.Through`: `found→paid`, `paid→found`, `same-reader` | The reader is CA8's `source`, by `refl` |
| The whole-tree bound stays separate | `need` of CA10E; `price≤need`, `prices-dont-finish` | `AllPaidIsNotFinished` |
| Full triangle: price by cases | `priced-at`, `triangle-price`, `triangle-source-price` | 286 pairs against `prices.py` |
| Its count, with n = 0, fuel n and n + 1 | `triangle-count`, `triangle-count-all`, `twice-lower`; the check at 0 | 2,016, 8,129 and 8,385 at 128; `BoundaryPair`; 2,013 cases in Python |
| Its whole-tree fuel | `triangle-need`: n + 1, and 0 at n = 0 | Computed for n up to 10 |
| A repeated, already decided key | `again`, `before-0` | By `refl` |
| Unequal prices for equal values | `sevens`, `no-price-of-values`, `far-is-missing` | `OtherOccurrence` |
| An empty failing tree | `barren` | By `refl` |
| A cut with every success present | `residue`, `all-there` | `AllPaidIsNotFinished` |
| What can guide a scheduler | Report §5 | An argument from the definition, apart from the named theorems |
| Common: closure and modes of each root | `agda/ca11e/prices.py`, `closure.txt`; `agda/caf2/run.sh roots` | From clean, without the Cubical library |
| Audit class of each root (PR 481) | All four are verified core; no executable support | `closure.txt` and the CAF2 audit name no `Agda.Builtin.Strict` |

## Decisions, and what was rejected

**The price is defined on the derivation, and not as the least fuel.** The least fuel would make the theorem true by definition and say nothing about how to compute it. `price-determined` shows that the two agree.

**`Priced` is a record over CA10E's `Provider`.** Uniqueness, the correspondence at a cut and the comparison of two searches then need no recursion on trees. The right-first search meets it by its own recursion, so the record has two independent instances.

**The triangle's price isn't proved by following the generated tree.** The tree's identities would have to be computed for every n. Instead, CA10F's closed walk says at which fuels a pair is returned, and the price theorem turns that into the price.

**The count is a theorem.** The brief allowed the counting lemma to stay open; it didn't need to.

**The transfer is in a module of its own**, so that `Price` and `Controls` don't import the source link and check in seconds.

## Left open

A search that uses the price to choose its order. Prices for policies that charge for something other than an open choice.
