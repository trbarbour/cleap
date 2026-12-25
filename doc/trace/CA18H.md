# Step CA18H: free extension for counting (25 December)

Source: `doc/TASK-AGDA-CA18.md`, CA18H; `doc/REVIEW-AGDA-THROUGH-621.md`, "Counting needs more". Report `doc/reports/REPORT-CA18H.md`. Base `e246aad5c507151036597e348246ab60e8d795b5`. The branch starts at `b5119ef`, which adds planning documents only. New files only, under `agda/clients/CA18H/`, `agda/test/refused/CA18H/` and `agda/ca18h/`, and the step's own `agda/caf3/inventory/CA18H.tsv`. Shared sources, earlier studies, CA15C's signature, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA18 package or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The three-child counterexample against the exact CA15C laws | `Controls.Extra`, a `Space` and `Domain` of `CA15C.Signature` | `extra-three`, `extra-not-two`, `MultipliedAnyway` |
| If other fields rule it out, which ones | None does: `Grown.solver`, `complete`, `lists` | Accepted |
| Separation of the two images would not fix it | `extra-apart` | `extra-not-free` |
| A fibre equivalence over each parent, both inverse laws, explicit equality | `Extension.Free`, `Read`, `read-free`, `free-read`, `free-pairs` | `ExtraRebuilt`, `CollapsedValue` |
| Instantiate for an actual Boolean row representation | `Rows.bits-read`, `bits-free`, `bits-pairs` | By computation |
| The factor for a free bit, from a duplicate-free finite enumeration | `Lists.Every`, `Counting.fresh-count`, `Rows.both-bits`, `doubles` | `free-four`, `aged-doubles` |
| How a constraint changes the allowed fibre | `Allowed`, `Kept`, `told-count`, `told-factor`; report §5 | `equal-two`, `either-three`, `ProductForSum` |
| Collapsed extensions | `Controls.Collapsed` | `collapsed-one`, `collapsed-not-free` |
| An extra child | `Controls.Extra` | As above |
| One forced bit, no allowed value | `is-true-two`, `equal-two`, `none-zero` | In both solvers |
| Rows distinguished from proof witnesses | `SameRow`, `values` | `three-proved`, `two-proofs`, `ProofsAreRows` |
| Whether hiding still preserves possibility when the count changes | `hide-extends`, `hide-count`, `hide-zero` | `either-back`, `none-gone`, `uneven-lost`, `blank-lost` |
| No choice, global proof irrelevance or change to the shared signature | `unique` for types with decidable equality only | The audit |

## Audit of the roots

All six are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA18H.Extension`, `CA18H.Lists`, `CA18H.Counting`, `CA18H.Grown`, `CA18H.Rows` and `CA18H.Controls`, each at `clients/CA18H/<name>.agda`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Outcome`, `Kics.Runtime`, modules of CA13H and CA15C, and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA18H/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Children are compared as rows.** Equality of the pairs with their witnesses would need a fact about witnesses in every instance. `free-pairs` derives it where rows can be compared.

**The equivalence goes through `add`.** Any other one to one correspondence would give the number too. But then it would not say which values a constraint allows, and `told-count` would have no meaning.

**The number of children comes first, and `add` second.** `sum-count` needs no condition on `add`. So it can count the spaces that are not free, and show the accident of §4.

**The counterexamples share one construction.** `Grown` has the solver and its laws once. Each fault is a choice of kids and of `pick`.

**A record beside the signature, no new field in it.** A field would shut out the solvers and spaces that possibility clients may use.

## Left open

Hiding an unknown that is not the newest. Counts of derivations. Infinitely many values.
