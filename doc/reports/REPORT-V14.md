# Report: step V14 (the joint reader: atoms of several terms; the independent-pair mutant; a first page)

19 December 2026 · brief: `doc/TASK-V14.md` · design: `doc/DESIGN.md` D34, Q26 · code: `Cleap/Bridge/PairEnvAtom.lean` (the reader for an operand list, `AtomField`, `GSAs`/`GCAs`; `GSA`/`GCA` derived), `Cleap/Meta/PairEnvEmit.lean` (the joint route for any number of terms; the `postedTerms` and `AtomField` checks; the mutant option), `Cleap/Bridge/PairEnvKit.lean` (doc comment of `HoleScalar`, R5) · tests: `Cleap/Bridge/V14Tests.lean` (new) · example: `Cleap/Bridge/FirstPage.lean` (new) · trace: `doc/TRACE.md` §116

**Status: V14.1 to V14.4 done; T1 to T5 met; acceptance 1 to 3 met.**

No claim statement changed. Nothing renamed. `doc/DESIGN.md` not edited. `env_core`'s statement unchanged; V11's tests unchanged (statements and pins).

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| V14.1, D1, T1 | Done. `ip` (`let p := free; let q := free; atom!(1 ≤ p.1) &> (p, q)`) against the diagonal query `t3` (`(p, p)`). `ip_candidate`: round 1 of the default schedule has a candidate whose valuation (`p = (1, 0)`, `q = (0, 0)`) represents `((1, 0), (0, 0))`, by `decide +kernel`. `t3_obs_diag`: every observation of `source% t3` is on the diagonal, from `t3`'s generated source theorem and `t3_diag`. Hence `ip_unsound : ¬ SourceSound ip.ctx (source% t3) scalarView ip.L`. The emitter generates `ip.sourceA`; registered as `t3`'s `source` it is refused, "differs in: the context, the reading, the program". `t3` still passes (`V11Tests`, unchanged) | `V14Tests.lean` |
| V14.2, D2 | Done. `atom_reader`: under a pair whose fields read as the numbers their IDs decode to, `letProj ks x (atom r ops d)` derives success iff `⟨ts, d, relOf r⟩` is true, wherever `postedTerms q ks ops = some ts`. By induction on the projections (`letProj_iff`) and on the operand list (`linVal_eq_sumRead`), one valuation. V11's `GSA`/`GCA` keep their statements and are now one-line instances of `GSAs`/`GCAs` (`ks = [k]`, `ops = [(c, here)]`, `rfl`) | `PairEnvAtom.lean` |
| D3, T2 | Done. `r2` (`p.1 + p.1 ≤ 4`), `r3` (`p.1 ≤ p.2`), `r4` (`p.1 ≤ p.1 + 4`), `r5` (`0 * p.1 ≤ 4`): each `#logic_pair_source` (generated `guard_shape`, `sourceA`) and `#logic_derive_claims` (certified, sound, covered, correct at the default schedule), pinned. `r5` has one term and takes the single-term route | `V14Tests.lean` |
| T3 (R3) | Done. `r4_L`, `r5_L`: the lifted terms post every operand (`(.arg 0 (.prog [0]), 1)` and `(…, -1)`; `(…, 0)`), at every fuel. The reader's terms keep them too (`rfl`). With `set_option logic.pairSource.mutantDropCancelled true` (drop operands whose coefficients sum to zero) the command refuses both; the recorded run is in F3 | `V14Tests.lean` |
| V14.3, T4 (R4) | Done. `AtomField α β`: the runtime's reading of a value's ground term is the source numeral of its encoding (`read_gr`), with the instance for Peano numbers. `pair_rootF` takes the fields' values from `gr_onto`; `GSAs`/`GCAs` use only `AtomField.read_gr`, for any field types. The emitter checks `AtomField` for each field an atom reads (`requireAtomField`); on `Bit.L` it refuses, naming the type and the missing instance. The surface already refuses an `atom!` operand of type `Bool` by name | `PairEnvAtom.lean`, `PairEnvEmit.lean`, `V14Tests.lean` |
| R5 | Done. `HoleScalar`'s doc comment says what it is (holes realise every value; nothing about arithmetic); not renamed | `PairEnvKit.lean` |
| V14.4, R6 | Done. `Cleap.Bridge.FirstPage`: the query `ordered` (`p.1 ≤ p.2`), the two commands with their output pinned, and `example`s of the source term and of the five statements (`SourceLevelA`, `Certified`, `SourceSound`, `Covered`, `Correct`). It imports `Cleap.Meta.PairEnvEmit` only; it is in the audit and in the inventory | `FirstPage.lean` |
| R7 | Pinned refusals: a pair of pairs on one root (`k1`), a private unknown beside the guard (`k2`); the alias queries stay pinned in `V11Tests`. Also pinned: an atom on fields of two pairs (`k3`, F4) | `V14Tests.lean` |
| T5 | Done. `V11Tests` unchanged; its single-term messages unchanged | build |
| Acceptance 1 | `env_core` unchanged (`PairEnvJoint.lean` not edited) | diff |
| Acceptance 2 | Axioms `propext`, `Quot.sound` (`atom_reader`, `GSAs`, `GCAs`, `ip_unsound`, `r3.correct`, `ordered.correct` pinned) | `V14Tests.lean`, `FirstPage.lean` |
| Acceptance 3 | `lake build Cleap.Bridge.FirstPage` alone; inventory entry (example) | `Audit/Inventory.lean` |

## 2. Findings

**F1. What the induction needed of the atom's representation.** Two things. First, the reader binds each projection the atom reads once, in order of first occurrence, and the operands are variables that name those bindings (`p.1 + p.1` is one `let` and two operands on it). So the source guard has the shape `letProj ks x (atom r ops d)`, with `ks` a list of projections of one pair variable `x` (weakened by one at each binding), and the induction runs on `ks` and then on `ops`. Second, the correspondence between source operands and posted terms had to be data: `fieldOf` sends a variable of the extended context to the projection it names (or to the outer context), and `postedTerms` computes the posted terms from the operands. The proof uses `postedTerms q ks ops = some ts` by `rfl`; neither the key equation nor the truth dependencies is derived from the other (V11's J3 kept). Monotonicity in the environment (`Derives.env_mono`) turns the approximate projection value of `let_` into the field's value.

**F2. R3 holds by construction, and the emitter checks it.** The macro `atom!` keeps every summand in written order and merges nothing; the lift posts each operand; the reader keeps each operand (`r4_L`, `r5_L`, the `source%` equations). The emitter compares the posted terms with `postedTerms` of the source operands before it builds the proof and refuses, naming R3, if they differ. So R3 is by construction in the lift and the reader, and by a check in the emitter.

**F3. The mutant run (T3).** With `logic.pairSource.mutantDropCancelled` the emitter drops the operands of the posted atom whose coefficients sum to zero: for `r4` both terms, for `r5` the zero term; the guard meaning becomes the atom with no terms. The command refuses both, at the R3 check ("the posted atom's terms are not the source operands in order (none merged or dropped, R3): []"). With the check disabled (a local run, not committed) the proof fails instead: the guard meaning no longer matches the atom of `q.guard_shape` ("the joint obligations do not check: Application type mismatch …"). Both layers catch it.

**F4. One pair per atom.** R2 reads an atom whose operands are fields of one pair variable. An atom across two pairs (`p.1 ≤ q.1`) is refused by name. The induction would extend to it (bind per pair variable), but the posted IDs then sit on two roots and the realisation must give both; not needed by any test and not in the brief.

**F5. Field types.** On the joint route every pair variable is realised as `Prod.L N.L N.L` (the result reader's choice since V11), so the `AtomField` check succeeds on every query the surface accepts; its refusal is reached by calling the check directly (`Bit.L`). The surface refuses a non-Peano operand before any emitter runs. The reader lemmas (`GSAs`, `GCAs`) are stated for any field types with `HoleScalar … .nat` and `AtomField`; `FS.proj`/`FC.proj` (a projection in the result) still use the Peano lemmas.

**F6. The first page.** Awkward for a user: (a) the source term is printed with de Bruijn variables (`.var (.there .here)`), and the page states it by an `example` that a user would not write; (b) the commands' messages name internal lemmas (`env_rule2`, `GSAs`, `GCAs`) and the schedule's facts; (c) `N` comes from `Cleap.Tests`, so a user's first `open` names a test namespace; (d) the five statements need `open Cleap.Bridge` and the reader's `source%`, `scalarView` and `defaultSchedule` to be read at all. None of these is wrong; each is a candidate for the user-facing layer.

## 3. Proposals

1. **Reader:** extend `letProj` to several pair variables (F4) when a query needs it.
2. **Result reader:** generalise `FS.proj`/`FC.proj` through `AtomField`-like laws for the projected field's type (F5), so that no Peano lemma remains on the joint route.
3. **User layer:** a printer for source terms with names, a shorter message mode for the two commands, and a library home for `N` outside `Cleap.Tests` (F6).
