# Step CA13E: evidence of freshness for recursion that chooses (24 December)

Source: [CA13E](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-PARALLEL-502.md#ca13e) (PR 527). Report [`doc/reports/REPORT-CA13E.md`](../reports/REPORT-CA13E.md). Base `fc3044219e04c35b14e88c5f5226a5a1c39301d9` (PR 500), kept fixed. New files only: `agda/clients/CA13E/`, `agda/test/refused/CA13E/`, `agda/ca13e/`, the report and this page. No module, expected result or script of a pending PR is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A small private description of a recursive call and an allocating step | `Step.Step` | Eight recursions in `Applied`, which use every constructor |
| Infer the prefix and the region from placement operations | `Beside.path`, `beside`; the index `t` of `Step` | Agda finds `t`. For `upTo` and `shared` it is also written by hand |
| Inclusion below the parent, apartness from the recursive region, at every supply | `beside-in`, `follow-in`, `fresh-path` | Agda; `only-beside` for the converse |
| Explain how path composition orders bits | `follow-path`, `path-then`; report, section 2 | `same-at-root`, `leaves-the-parent` |
| Apply it to the real rule, with independently fixed endpoints | `Step.recursion`, by `rec⁺`; `TranslatesFor steps …` | `Applied` |
| State the obligations supplied by hand | Report, section 3 | |
| A local allocation, and a whole sibling region | `upTo-step`; `shared-step` | `upToᵗ`, `sharedᵗ` |
| A nonempty parent | `Controls.parent`, `upTo-at-parent` | Identities written by hand; refused `BitsBehind` |
| Reversed prefix | `not-unfolded`, `fresh-though-crossed` | Refused `ReversedPrefix` |
| Step at the recursive root | `root-refused`, `no-rooted`, `shiftedDownᵗ` | Refused `StepAtCall`, `RegionAtCall` |
| Shifted argument; incorrect callee | | Refused `ShiftedArgument`; `WrongCallee`, `WrongCertificate` |
| A refusal identifies the failed obligation | `Equations.unfolds` | The `-- because:` lines |
| The same bound value twice, against allocating twice at one place | `calledTwiceᵗ`, `one-place-isn't-two-draws` | Refused `TwoPlacesForOne`, `TwoDrawsAtOnePlace` |
| Producer local and first order; no new quiet recursion, argument spine, declaration checker or registry change | No producer of proof terms except the macro for four `refl`s; private registry `steps` | The diff |
| The smallest reusable component, and what blocks automation | Report, sections 1 and 6 | |

## Modules

All under `agda/clients/CA13E/`, class **verified core**, options `--safe --cubical-compatible` with `-W error`. `agda/caf2/run.sh roots` accepts the seven together. They reach Agda's own `Bool Char Equality Float Int List Maybe Nat Reflection Sigma String Unit Word` and `Agda.Primitive`, and not `Agda.Builtin.Strict`. No exclusions, and no executable support.

| Module | Role |
| --- | --- |
| `Beside` | Turns, regions and the three facts |
| `Step` | The description and the rule |
| `Equations` | The macro `unfolds`. Reflection, as in `Link.Derive` |
| `Programs` | Declarations and the private registry |
| `Applied` | The proofs about generated programs |
| `Controls` | Refutations, and answers written by hand |
| `UpToAlone` | The smallest witness, used by `agda/ca13e/fault.sh` |

`agda/ca13e/fault.sh` is a script outside the pilot's check. It works on a copy.

## Decisions

**The largest region instead of the exact one.** A first version computed exactly what a step chooses. It needed an index that says which part has the call, and Agda warns there that a match isn't supported in the Cubical modes, which the check treats as an error. The region beside the call needs the turns alone, is accepted wherever any region is, and loses nothing, since the rule's conclusion only says "below `s`".

**Turns in the order in which they are taken**, with the bits computed. The bits themselves would invite the reversed prefix.

**The description carries certificates of its parts** and doesn't make them. A producer for them would copy `Link.Derive`, whose `term` is private.

**The matched argument is taken out by `put`**, so that no proof has to write a function that reorders the arguments. A function with a pattern in the statement also defeats the macro: printed back, it is a different function to Agda.

## Left open

Making `Link.Derive.term` public, and a producer on top of it. Matches without a recursive call. Calls with three or more arguments.
