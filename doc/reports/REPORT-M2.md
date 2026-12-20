# Report: step M2 (two public endpoints and a private witness)

20 December 2026 · brief: `doc/TASK-M2.md` (PR 248) · design: `doc/DESIGN.md` D41, D43, Q26 (not edited) · library: `Cleap/Bridge/NegTable.lean` · generators: `Cleap/Bridge/GraphGenPair.lean`, `Cleap/Bridge/NegTableGen.lean` · client: `Cleap/Bridge/M2Client.lean` (86 lines) · tests: `Cleap/Bridge/M2Tests.lean` · trace: `doc/trace/M2.md` · Fable's rulings 1 and 2 (no escalation): `/mnt/project-files/m2/fable-ruling.md`.

**Status: M2.0 to M2.6 complete; F1 to F5 proved; T1 to T8 pass.** Axioms: `propext`, `Quot.sound` (pinned in `M2Tests`). M1's client and tests are unchanged and build (T7). R1's and R3's tests are unchanged; R2's change in two places (§4).

## 1. Design findings

**F1. What the negative record needed from the selection that M1's did not.** M1's negative query held one realisation of one public binder (a free number at its root, `holeB N.L`) and derived its canonical valuation and its converse decoding law from it. With two endpoints the query has a public *context* `Γ`, not a binder. Following Fable's ruling (Q1, option C), `NegQuery` is now indexed by `Γ` and stores only what the shell consumes: an environment read off the interface, the opened body, a canonical valuation at each input with its domain membership and its read-back at a total input, and (where the representation has it) B10's capability. How the canonical valuation is built is a constructor's business:

- `NegQuery.ofBinder` takes the old fields (now `BinderQuery t a`) for the pair route and M1's route;
- `NegQuery.ofNumSel` takes the selection (`q.pubs`), the opened body, the roots' typing and their distinctness, all four already emitted by `#logic_graph`. Its environment is the positive side's (`envOf σ (NumSel.holes ns .nil)`), so the positive claims and the replies read one graph record (N9). Its canonical valuation puts each public value on its root (`Binders.setAll` over `NumSel.binders`), and B10 is A5 of step R3 (`NumSel.decode_total`).

The input of a request is `Inp Γ`: the value at one public binder (by `rfl`, so M1's client still writes `Request.any (.ofNat 2)`), the environment otherwise. The command emits `q.input lo hi` (named and ordered as in the source; compiled, so a client's request is a definition that runs) and `q.input_env`, by `rfl`, tying it to the input of `graph_iff`. One new inverse was needed, `Sel.split` (the public values of an environment, `Sel.extend_split`), and no new law.

**F2. B10 is stored without a decoder.** Fable's ruling put the capability as `∀ σ, dom σ → total (dec σ)`. No consumer reads a decoder, so the field is `∀ σ, dom σ → ∀ u, env 0 σ = Inp.env u → Inp.Total u`, and the query has no `dec` field. For one binder it follows from the binder's law (`NegQuery.ofBinder_exhaustive`).

**F3. Placement was free.** `between'.body = between.body` holds by `rfl`: opening the source at the selection removes the private binder's position, so only the public binders' types reach the graph. The selections differ (the second binder's gap counts the private binder before it), but `selGraph` reads only their types, so F4 is `Iff.rfl`. The replies are equal by `decide` at three inputs. No lemma was needed.

**F4. The next query that crosses a boundary this one does not.** `between` keeps the private unknown as the result, so the value guard applies by inversion and `graph_iff` is in the one-point form. The mutant returning `lo` (T5) already shows the next shape: its readable graph is existential (`∃ y, lo ≤ y ∧ y ≤ hi ∧ v = lo`), and step R3's value guard does not apply to a result that is not the private variable (REPORT-R3 F2). A query with two private unknowns (out of scope here) or a pair among the inputs would cross the next boundaries: the selection record covers only numbers.

## 2. The replies (T8)

| Request | Reply |
| --- | --- |
| `any (1, 3)` with `witness? 1 3` | has a result: 1 (a supplied witness, checked: a total value derived at the input) |
| `value (1, 3) 0`, `value (1, 3) 4` | certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input) |
| `any (2, 2)` with `witness? 2 2` | has a result: 2 (a supplied witness, checked: a total value derived at the input) |
| `value (2, 2) 1`, `value (2, 2) 3` | certified: this value is excluded, by the rule valueGuard (tree valueGuard; witnessed at the canonical valuation of the input) |
| `any (3, 1)` | certified: no result at this input, by the rule letFree (tree letFree(guardJoint); every total output excluded); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library) |
| `value (3, 1) 2` | certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); the same through `AnyAnswer.toValue` |
| `any (3, 1)` with no budget | the same, with "cuts of the round, beside the outcome: budget cut at stage 0" |

Each reply has "cuts of the round, beside the outcome: none" under the full run. 1, 2, 3 are covered at `(1, 3)` and 2 at `(2, 2)` (`coversAtRead`).

## 3. The three-column table

| Brief item | Done | Where |
| --- | --- | --- |
| M2.0 / T1 | Before M2, `#logic_neg_table between` was refused ("number graph has no record"). Now a selection record is written; two public numbers with no private unknown stay refused with M1's message (the boundary of §4) | probe; `M2Tests` T1 |
| M2.1 / F1 | `graph_iff`, `soundAtRead`, `coversAtRead` pinned | `M2Tests` F1 |
| M2.2 / N9 / T6 | `NegQuery Γ a`, `ofNumSel`, selection record, `q.input`; a request about `bounded`'s record is refused by its type | `NegTable.lean`; `M2Tests` T6 |
| M2.3 / F2, F3 / T2, T3 | existence iff `lo ≤ hi`; absence at `(3, 1)`; 0 and 4 excluded at `(1, 3)`; singleton at `(2, 2)`; conversion | `exists_iff`, `f2`, `f3`, `t2`, `t3` |
| M2.4 / F4 | same graph, same body, same replies | `f4`, `f4_replies` |
| M2.5 / F5 | outcomes unchanged at budget zero, cut shown | `f5`, T8 |
| M2.6 / N1 | client in 86 lines, no hand specification, reply, certificate or reader | `M2Client.lean`, client view (30 names) |
| N7 / T4 | `public hi lo` normalised to source order, stated in the message (pinned); the source-swapped query differs at `(1, 2)` | `t4` |
| T5 | the mutant's graph lacks 2 at `(1, 3)` | `t5` |
| T7 | M1's client and tests unchanged | `git diff` empty for both files |
| Registration, rollback | `#logic_neg_table` on a selection adds 12 declarations (`input` recorded as a definition, `input_env` as a proof); a failure leaves nothing, the selection record included | `M2Tests` |

The step stopped nowhere.

## 4. Decisions, and proposals for Tim

| # | Decision taken |
| --- | --- |
| D1 | `NegTable.lean` is outside the brief's edit list ("generators, test modules and a new client"): the generic layer had to take a public context. Fable's ruling 1 (Q1) chose this; the edit is the type and its constructors, no new rule, reader or law. |
| D2 | N6 restated (Fable Q4): "same graph" is the user graph (`selGraph`, `∀ u v`), plus the body by `rfl`; "same replies" is the same status, hence the same text. The selections themselves differ. |
| D3 | N7 (Fable Q4): a public list out of source order is normalised, not refused; the message states the order. The swapped query is another source. |
| D4 | The selection record is written only for at least two public numbers **and** at least one private unknown (Fable's ruling 2). This is solely to keep M1's tests byte-identical: they pin a refusal for one public number at position 1 (`second`) and for two public numbers without a private unknown (`twoPub`). With the wider condition of ruling 1 (every selection other than M1's), both were accepted and their tables built; only those two pins failed. |
| D5 | R2's tests change in accessors: `qaNoCap`'s type is `NegQuery [.pair .nat .nat] …`; `c3` now states the read-back as `env 0 σ = .cons u .nil` (the query has no decoder) and takes its capability through `NegQuery.ofBinder_exhaustive`. |

**Proposal P1 (Tim's call: it edits the permanent acceptance test).** Widen the selection record to every number selection other than M1's shape, replace M1Tests' two refusal pins (`second`, `twoPub`) with acceptance tests, and update the refusal text, which does not mention M2's shape.

**Proposal P2.** Move M1's record onto the selection route (`ofNumSel` at one binder), retiring the hand realisation in the generator's number branch (Fable Q2: a follow-up).
