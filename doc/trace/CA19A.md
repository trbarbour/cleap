# Step CA19A: the solver for repeated and decided keys (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19A; `doc/REVIEW-AGDA-THROUGH-652.md`. Report `doc/reports/REPORT-CA19A.md`. Base `c353322ba229bb862f5ac0eda121e833d5f614bd`. The branch starts at `b28f1b6`, which adds planning documents only. New files only, under `agda/clients/CA19A/`, `agda/test/refused/CA19A/` and `agda/ca19a/`, and the step's own `agda/caf3/inventory/CA19A.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA19 package or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Compile the key word and the initial lookups into CA15A's position guards | `Compile.added`, given to CA15A's unchanged `by-store` | `KeysNotCompiled` |
| One equality to the first occurrence for each repeat | `linkC`, third case | `twice-added`, `thrice` |
| One constant per preset representative | `linkC`, second case; `number` | `all-preset`, `shadowed` |
| Consistency exactly when the added guards hold | `added≅consistent`, `added-test` | Accepted |
| Ordered readout equals the actual paths | `Client.same-list`, `path≅position` | `other-order` |
| The outcome at every fuel | `same-outcome`, `outcome-exactly` | `one-short`, the replay |
| Inverse occurrence maps before the return value is projected | `path≅position`, `path≅member`, then `fibre` | `its-position`, `and-back` |
| CA18D's need is charged even on contradiction | `outcome-at`, `outcome-exactly` | `incompatible`, `ContradictionIsFree` |
| Empty, all preset, shadowed, reversed order, incompatible, repeated visible results, one short | Report §4 | By `refl` |
| Replay the 13,662 cases against the new translation | `agda/ca19a/replay.py` | No disagreement |
| Mutate the fuel to the word's length | `by-length` | `length-wrong`, `LengthCharged`, the replay, the changed module |
| Omit a repeat equality | `forgetful` | `repeats-needed`, `RepeatForgotten`, the replay, the changed module |

## Audit of the roots

All three are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA19A.Compile`, `CA19A.Client` and `CA19A.Controls`, each at `clients/CA19A/<name>.agda`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Outcome`, `Kics.Runtime`, modules of CA13H, CA14C, CA15A and CA18D, and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA19A/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Guards in the program's language, and not constraints of the store.** So CA15A's theorem applies unchanged, and the added guards mean something without a solver.

**The table of keys maps to a term.** A key stands for a bit or for a position. A repeat needs no search back through the word, and the first position of a decided key takes over from the constant.

**The proof goes through CA14C's `Fits`.** It changes its decisions along the word as the translation does. CA18D's `fits→` and `fits←` then give the consistent rows. A direct proof against CA18D's two demands would have needed both for a part of the word.

**The client is defined with `need`, and not with the length less the number of added guards.** `number` shows that these agree. `need` is what CA18D's theorem names.

**The account of the replay is CA18D's, imported.** A second one would test the same lines again.

## Left open

Keys that depend on earlier bits. Tests between draws. Whether this is cheaper than the search for any client. A link from generated programs.
