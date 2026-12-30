# Step CA19F: a generated guard, handed over and checked (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19F (PR 653). Starting commit `c353322ba229bb862f5ac0eda121e833d5f614bd`. Report `doc/reports/REPORT-CA19F.md`. New files only, under `agda/clients/CA19F/`, `agda/test/refused/CA19F/` and `agda/ca19f/`, with their lines in `agda/caf3/inventory/CA19F.tsv`. The runtime, the generator, CA18B, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private producer | `HandOver.hand-over` | The eleven offers in `Queries`; `replay.py compare` |
| A checked consumer | `Package.ask`, `ask-quick` | `Right.answers-right`, `told-right`, `outcome-right`, for every offer |
| The parsed guard with its term equation and its tree equation | `Package` | Both by `refl`, in the types of the offers |
| Coverage of its referenced keys | `Right.environment-covered`, `after-covered` | Proved for every program, not for each package |
| The landed pruning theorem, for a generated client beyond the two reported ones | `bundle`, `weighed-in`, `wider` | `Right.Pruned` uses `CA18B.Pruned`; `pays-seven`, `weighed-pays` |
| Private declarations | All in `clients/CA19F` | No other file changed |
| Reflection outside the trusted argument | The producer proposes a term of the type `Offer fᴱ fᴸ` | Refused `ForgedRegistry`; six producer faults |
| A repeated variable | `bundle` | `bundle-read`, `pays-seven` |
| A weakened context | `wider` | `wider-same` |
| A failed tree that hides its target | `unpaid` | `both-fit`, `one-term`; refused `HiddenTarget` |
| Change a binder reference | | Refused `MovedReference` |
| Swap the target | | Refused `SwappedTarget` |
| An unsupported product: rejection or an explicit fallback | `area`; `Offer.ordinary` | `not-handed`, `area-pays`; refused `ProductAsSum`, `NoPackage` |
| Which evidence still needs per-query work | Report, section 6 | |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA19F/{Program,Package,Right,HandOver,Queries,Controls}` | Verified core | None |
| `test/refused/CA19F/*` | Refused | None |

## Decisions, and what was rejected

**The package holds a program, and not only a guard.** With the draws in it, the numbers at the test are computed from the program, so the producer doesn't have to supply them, and the coverage of the keys can be proved for all programs. A package with a guard, an environment and a coverage proof would move this work back to each query.

**The tree equation is about all supplies and all lifted arguments.** One about closed numbers would accept a wrong target whenever both targets fail.

**The target is typed as a parameter.** The alternative, any variable in scope with a proof that it is known, needs an argument for each query.

**What isn't supported is an offer, and not an error.** A query without a sum is a correct query. An error is right for a package that is wrong, and there Agda gives one.

**The producer doesn't try another package when Agda refuses one.** That would hide its faults as missing savings.

**The producer doesn't check the registry.** The equations find a false entry, and the check would run again for each offer.

**The keys come from all numbers around the test.** The landed theorem about the status asks for this. The price is recorded in `unused-open`.

**Each key once, by a helper that takes the list as an argument.** The first version wrote the recursive call twice, and one control didn't finish in two minutes. With the helper, all of them take seconds.

## Left open

Keys of the numbers that are read, only. A certificate for the source of a new query. Other shapes of tests. Time and memory.

## Later: the faster route behind the interface (26 December)

Tim adopted step CA24P's migration (PR 911, `agda/ca24p/migration.patch`), with CA19F's own keys for the solver. The shorter list of keys isn't part of it.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| CA23Q's route for the user of a package | `Client`, with the names and types of `Package` | `ClientRight.same-quick`, `same-outcome`: the values are those of `Package`, for every offer |
| The theorems for the user stay | `ClientRight.answers-right`, `told-right`, `outcome-right` | The names and types of `Right`; `Controls` uses them, and none of its cases changed |
| Old and new imports side by side, with a proof client | `Both`: one program and its proof, written once over what a user can import, for `Package` with `Right` and for `Client` with `ClientRight` | It passes for both; `same-for-user`; four closed cases with each import |
| The later steps stay as they are | `Package` keeps its functions | Every module of CA20F to CA24P passes unchanged |

`Client` and `ClientRight` are in the verified core, without builtins beyond the list. `Both` is there to notice a change of type in either module, and a user needn't import it.

**A dependency to maintain.** `Client` imports `CA24P.Package`, and `ClientRight` imports `CA24P.Right`. Through them the interface rests on modules of CA20F, CA21L, CA22L, CA22O and CA23Q, and on nothing else that is later than CA19F (from the audit of `ca19f/roots.txt`: 9 roots, 101 modules, all in the core). These modules are no longer only studies: a change to one of them is a change to the interface, and must keep `ClientRight`. The import goes one way. `Package` and `Right` import neither `Client` nor any later step, so the steps built on them see no cycle. Moving the route to a place of its own would be a separate change. `run.py migrate` of CA24P now says where to run it.

## Later: the improved key list, by name (27 December)

Tim chose on 27 December to offer step CA27O's improved mode by name, beside the installed client. It is `CA19F.Improved`. `Client` stays the default, and its values don't change.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| A user changes to it by the import | `Improved`, with the names and types of `Client` | `ImprovedControls.improved` fits the interface of `Both`, and the user's program and proof there work with it |
| The same answers and the same settled outcome | `quick`, `whole`, over CA27O's functions | `ImprovedRight.same-answers`, `same-outcome`, for every offer, budget and fuel |
| Every status that `Client` tells | The first key of all draws, in front of the sum's keys | `ImprovedRight.nothing-lost` |
| The theorems for the user | `ImprovedRight.answers-right`, `told-right`, `outcome-right` | The names and types of `ClientRight` |
| It can tell more | The sum's keys as evidence | `ImprovedControls.gained`; refused `ImprovedIsClient` |
| It costs no more | Both indexes, and the first key by the index | CA27O's `measured.txt`; `agda/ca27o/run.py` |

`Improved`, `ImprovedRight` and `ImprovedControls` are in the verified core, without builtins beyond the list.

**The reason isn't told.** With this evidence a status that isn't known always has the same reason, too little fuel. So the type stays that of `Client`, and nothing is hidden from the user.

**The exact mode isn't offered.** Without its reason it is `Client`.

**What was run once by hand.** CA27O's comparison with `Improved` in the place of its own function: all 610,200 replies agree, and the counts of searches, nodes, comparisons and index steps are those in `agda/ca27o/recorded.txt`. The driver there still calls CA27O's function, on which `Improved` is built.

**A dependency to maintain.** `Improved` imports `CA27O.Use`, and `ImprovedRight` imports `CA27O.Right`. Through them they rest on CA25A and CA26O. A change to one of these is a change to this offer, and must keep `ImprovedRight`.

## Later: one search for chains, by name (27 December)

Tim approved the certified client of step CA28O for an offer by name (PR 1202, CA30A). It is `CA19F.Certified`. `Client` stays the default, and `Improved` stays beside it.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| One search, and always a status | `ask-chain`, and `ask-chain-after` for a call after decisions | `chain-right`, `chain-after-right`: the outcome of the ordinary search |
| Only for a caller with evidence | `Drawn-all`, `Chain-offer`, both explicit | Refused `CA30A.Dependent`, `OtherBound`, `Computed` |
| The outcome of the installed clients | | `CA30A.Agree.as-client`, `as-improved` |
| How it is used | `CA30A.Caller` | `CA30A.Controls` |

`Certified` is in the verified core, without builtins beyond the list. It has no definitions of its own.

**A dependency to maintain.** `Certified` imports `CA27B.Chains`, `CA28O.Chains` and `CA28O.ChainsRight`. Through them it rests on CA27C. A change to one of these is a change to this offer, and must keep `CA30A.Agree`. No module of CA19F imports `Certified`, so there is no cycle.

## Later: a large amount given as a number, by name (30 December)

Tim chose on 30 December to offer step CA35P's way for large amounts by name, beside the installed client. It is `CA19F.GivenAmount`. `Client` stays the default, and its values don't change.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| The time doesn't grow with the amount | `ask-quick`, `ask`, which leave the amount out of the search for keys | `agda/ca35p/measured.txt` |
| Only for a caller who says the number, with evidence | `Amount.number` | Refused `CA35P.AnotherArgument`, `CA35P.OpenAmount` |
| Any other amount is answered as before | `Amount.computed` | `GivenAmountControls.by-client`, `CA35P.Controls.open-amount` |
| The replies of `Client` | | `same-quick`, `same-outcome`, for every offer, amount, budget and fuel |
| The theorems for the user | `answers-right`, `told-right`, `outcome-right` | They speak of the same ordinary search as `ClientRight`'s |
| How it is used | `GivenAmountControls.change`, for all numbers, and `change-right` | `large`, with 10^9 due, and `small` |

`GivenAmount` and `GivenAmountControls` are in the verified core, without builtins beyond the list. `GivenAmount` has no definitions of its own, so CA35P's comparison and times are those of the offer.

**Not in place of `Client`.** The call has one argument more, so a user changes the call and not only the import.

**A dependency to maintain.** `GivenAmount` imports `CA34P.Target`, `CA35P.Skip` and `CA35P.Right`. A change to one of these, or to a step they rest on, is a change to this offer, and must keep `same-quick` and `same-outcome`. No other module of CA19F imports `GivenAmount` but its controls, so there is no cycle.
