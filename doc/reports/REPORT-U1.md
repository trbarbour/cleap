# Report: step U1 (the user layer: a number type in the library, names in terms, short messages, a readable graph)

20 December 2026 · brief: `doc/TASK-U1.md` (PR 223) · design: `doc/DESIGN.md` Q26, L15, L17 (not edited) · code: `Cleap/Std/Peano.lean` (`N` in `Cleap.Std`, the alias), `Cleap/Bridge/Printer.lean` (new: `#logic_print`), `Cleap/Meta/Messages.lean` (new: `cleap.messages.long`, `Report`), `Cleap/Meta/PairGen.lean`, `Cleap/Meta/PairEnvEmit.lean`, `Cleap/Bridge/GraphGen.lean`, `Cleap/Bridge/GraphGenPair.lean` (short reports; `q.graph_iff`, `q.soundAtRead`, `q.coversAtRead`), `Cleap/Bridge/GraphRead.lean` (new: the library theorems the generated equivalence applies) · tests: `Cleap/Bridge/FirstPage.lean`, `Cleap/Bridge/G4Tutorial.lean` (rewritten), `Cleap/Bridge/U1Tests.lean` (new: T1–T3, T5, G3, registration and rollback), `Cleap/Bridge/G4Query.lean` (T4, G1, G2) · trace: `doc/TRACE.md` §126 · the earlier step U1's report (a theorem about a run) is now `doc/reports/REPORT-U1-run.md`, its references updated.

**Status: U1.1 to U1.5 complete; G1, G2 (required) and G3 (wanted) proved; T1 to T5 pinned.** No existing generated theorem changed its statement (the new declarations are additions; the pinned long reports differ only by the added lines). Every new generated declaration is recorded (registration fixtures for both routes) and rolled back on an injected failure (number route in `U1Tests`; the pair route's existing checks cover the added declarations). Axioms: `qa.graph_iff`, `qa.soundAtRead`, `qa.coversAtRead`, `rel2.*Read` depend on `propext` and `Quot.sound` only; `GraphRead`'s lemmas likewise. The audit (`lake test`), inventory, coverage and the scripts pass; `AuditAll` and `E4Boundary` re-pinned after merging `main` (A1, E9, G5, R1, P15, V16, G6).

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| V1, U1.1 | Done. `N` is declared in `namespace Cleap.Std` in its owner module `Cleap/Std/Peano.lean`, with its lift `Cleap.Std.N.L`. `Cleap.Tests` keeps `export Cleap.Std (N)`, under a comment marking it for removal after one round. Clients that write `open Cleap.Tests (N)` compile unchanged (80 such lines left). | `Peano.lean`; §4 D1 for the limit of the alias |
| V2, U1.2 | Done. `#logic_print q` prints the source term with the skeleton's binder names. **Suffix rule:** a binder named `x` prints as `x` when no visible binder prints as `x`, otherwise as `x_k` for the least `k ≥ 1` such that `x_k` is not visible; a binder without a usable name gets `n`, `b`, `p` or `x` by its source type. The output is a function of the term and the skeleton only, so two runs agree (T1). `set_option cleap.print.full true` prints the full term. No theorem mentions the output. | `Printer.lean` (`fresh`, `nameByType`, `pr`); T1 in `U1Tests` |
| V3, U1.3 | Done. Default (short) reports for `#logic_pair_source`, `#logic_derive_claims`, `#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers`: the public binders with types and order, private unknowns, the observation, each claim with the schedule assumptions it took, each missing claim with its reason. `set_option cleap.messages.long true` gives the long report (unchanged text plus the new lines); the 30 test modules that pin long reports set it at their top. | `Messages.lean`; `PairGen.shortClaimsReport`; `GraphGen.graphShort`; pages; T2, T3 |
| V4, U1.4 | Done for both routes. When `q.body` is a list of guards over a result (`GraphRead.guards`), each guard an atom over public numbers or fields of a public pair (the reader's `let_ (fst (var p))` around the atom), and the result is built from the inputs by variables, pairs and projections, `#logic_graph` emits `q.graph_iff : ∀ inputs v, selGraph q.sel q.body input v ↔ P ∧ v = r`, with `P` in `Nat` arithmetic (`L ≤ R` or `L = R`, coefficients on the positive side). `#logic_graph_sound` and `#logic_graph_covers` then also emit `q.soundAtRead` and `q.coversAtRead` (at another schedule `q.coversAtRead_at.S`): the same statements with the graph replaced by `P ∧ v = r`. Outside the fragment the report names `q.graph_iff` as not generated, with the reason, and the claims are emitted as before. | `GraphGen.emitGraphIff`, `emitRead`, `emitReadIf`; `GraphGenPair.runGraphPair`; `GraphRead.readGuards`, `atom_le_iff`, `atom_eq_iff` |
| V5 | Kept: a recogniser for one shape with a kernel proof, not a simplifier (§2 F1, §3 for the next shape's cost). | `GraphRead.lean` |
| V6 | Not started. | |
| G1 | Proved: `graph_iff_generated : type_of% @qa.graph_iff = type_of% @qa.graph_iff_hand := rfl`. | `G4Query` |
| G2 | Proved: `qa.soundAtRead`, `qa.coversAtRead` generated; the first's statement pinned against G4's `sound_readable` by `rfl`; the page uses both. | `G4Query`, `G4Tutorial` |
| G3 | Proved: `rel2 := x + 1 ≤ y &> y` (step G3's shape; G3's own `rel2` also gets them): `rel2.graph_iff`, `rel2.soundAtRead`, `rel2.coversAtRead`, statements pinned by `rfl`. | `U1Tests`, `G3Query` |
| T1 | `sh := let x := free; let x := succ x; …` prints `let x := free; let x_1 := x + 1; let y := 2; atom!(x_1 ≤ y) &> x_1`, twice. | `U1Tests` |
| T2 | Short messages of both pages pinned; the long mode pinned once in `U1Tests` (`#logic_graph_covers rel2`). | pages, `U1Tests` |
| T3 | `#logic_derive_claims qt at resOnlyU1` (resource growth registered, no leaf progress): `covered: missing (the schedule … has no registered progress of its solver along a leaf)`, `correct: missing (needs certified, sound and covered)`. | `U1Tests` |
| T4 | G4's hand theorem kept as `qa.graph_iff_hand`, reference only; every use in `G4Query` now goes through the generated one. | `G4Query` |
| T5 | `relW` (a private `w` beside public `x`, `y`): `relW.graph_iff: not generated: … (a local binding or a private unknown before the result); the claims stay over the source term`; `relW.soundAt`'s statement pinned unchanged. | `U1Tests` |
| Criterion 1 | Each page builds alone, imports one library module (`Cleap.Meta.PairEnvEmit`, `Cleap.Bridge.GraphGenPair`), no test module and no comparison proof; 75 and 98 lines. | pages |
| Criterion 2 | Registration fixtures: number route in `U1Tests` (12, 5, 5 recorded), pair route in `G4Query` (9, 4, 4); rollback checks for the number route in `U1Tests`; `#logic_print` registered (records nothing) in `E5Registration`, listed among the 47 entry points in `E9Tests`. | |
| Criterion 3 | `propext`, `Quot.sound` at most. | `#print axioms` pins |

## 2. Design findings

**F1. The readable graph by evaluation, not by rewriting.** `GraphRead` proves once, for the fragment `Tm.det` (variables, `let`, pairs, projections, atoms, guards; no unknowns, choices, failure, cases, recursion, unification or numerals), that a term derives exactly the approximations of one value computed by `dev` over an environment of approximants (`PD`: numbers as `Nat`, so that `Val.ofNat k` with a variable `k` never blocks reduction): `derives_iff_dev`. `readGuards` specialises it to guards over a result, and `atom_le_iff` / `atom_eq_iff` turn an atom's value into `Nat` arithmetic. The generator only instantiates these and checks the instantiation by `rfl` (decidability of `Tm.det`, totality of the inputs, each atom's `dev`). So the kernel checks a small proof term per query, and a new shape costs a library lemma and a reader case, not a tactic.

**F2. Approximants instead of numerals.** A first attempt over `Val` stalled: `Val.ofNat k` for a variable `k` does not reduce, so `linVal` on it does not compute. Carrying numbers as `Nat` in `PD` and encoding only at the end (`PD.enc`, `enc_get`, `linVal_enc`) makes the evaluation definitional.

**F3. A test namespace in generated statements.** The number route's `q.coversAt` (since G2) states `σ (.prog r) = Cleap.Tests.AtomSurface.gn x`, so `q.coversAtRead` does too: a generated statement a user reads names a test-namespace constant. Not changed here (it would change an existing statement); proposal P2.

**F4. Fixed binder names on the pair route.** The pair route's statements bind the pair's fields as `k j` (G4's choice), not from the user's `p`; the printer shows `p.1`. The two layers name the same thing differently.

## 3. Proposals for `doc/DESIGN.md`, and V5's estimate

- **P1.** Record the fragment of `q.graph_iff` (guards of atoms over the inputs, result built from the inputs) and `GraphRead`'s evaluation approach under Q26/L17, with the cost model below.
- **P2.** Move `gn` (and any other constant that generated statements mention) out of `Cleap.Tests` into the library, with an alias for one round, as V1 did for `N`.
- **P3.** Remove the `Cleap.Tests` alias of `N` next round (80 `open Cleap.Tests (N)` lines to change to `open Cleap.Std (N)`).

**V5: what the next shape would cost.** (a) *Numerals and `succ` in the result or an atom* (`x + 1` as a result): extend `Tm.det` and `dev` with `PD.num` arithmetic; one case in `derives_iff_dev`, one in the result reader: about half a day. (b) *A case on a public number* (`match x with | 0 => … | n+1 => …`): a `dev` case selected by the input; the statement becomes a disjunction by cases on `x`: about a day. (c) *A private unknown constrained by atoms* (`relW`): the predicate needs `∃ w, …`; `dev` must treat `free` as a bound existential, with a lemma that `Derives (let_ free b)` holds exactly when some total value of the private type does: one to two days, and the first shape whose statement is not a conjunction. (d) *Recursion*: needs an invariant per query; this is where a recogniser stops and a normaliser or a user-supplied lemma begins. Not proposed.

## 4. Brief and design disagreements, and choices

- **D1 (V1, "no client's statement changes").** A Lean `export` alias is resolved only through `open Cleap.Tests (N)`: a qualified `Cleap.Tests.N.L`, `open Cleap.Tests.N`, and a namespace-relative `N.L` inside `namespace Cleap.Tests` do not resolve. Every source that named `N` qualified (65 modules, and after merging `main`, the new G5 and E9 modules) now names `Cleap.Std.N`; clients that only `open Cleap.Tests (N)` are unchanged. The constant itself is now `Cleap.Std.N`, so statements elaborate to the new name (statement hashes in `E9Tests`' client views changed accordingly, nothing else).
- **D2 (U1.2, allowed edits).** The reader `Extract.lean` is not in the brief's list, so the printer does not thread names through the reader: it walks the source term and the skeleton side by side, using the skeleton only as a naming hint, and falls back to names by type where the two walks part.
- **D3 (U1.3).** The short mode also covers `#logic_pair_source` (its message heads the first page); its short form prints the source term with `#logic_print`'s names.
- **D4.** `cleap.messages.long` and the `Report` type live in `Cleap/Meta/Messages.lean` (generator category), so the structure's automatic theorems stay out of the bridge audit's classical check.
- **D5.** No `partial def` in the new bridge code: the printer and the readers recurse on a fuel bound (100 000, far above any term the reader builds), so the forbidden-keyword check and the audit's R2 need no new waiver.
- **D6.** The read claims are named `q.soundAtRead` and `q.coversAtRead` (`q.coversAtRead_at.S` at a schedule other than the stated one), beside the claims they restate.
- **D8.** After merging `main` (R1): `#logic_neg_table` uses the graph module's wrapper, so it now returns a report with the same text in both modes (it is not one of V3's commands); `Cleap/Bridge/R1Client.lean`'s `not28` uses the generated `G4Tutorial.qa.graph_iff` (same statement as the hand theorem it named).
- **D7.** `doc/TASK-G6.md` restructured the graph generators and merged first; this branch merged `main` after it (one elaborator per graph command, in `Cleap.Bridge.GraphGenPair`): the U1.4 additions sit in both routes' run functions, and the fixtures name G6's elaborators.

## 5. The two pages, verbatim

### `Cleap/Bridge/FirstPage.lean`

```lean
import Cleap.Meta.PairEnvEmit

/-!
# A first page: a constrained pair, its source theorem and its claims (steps V14.4, U1.5)

A query, three commands and the statements they give, importing only the library
(`Cleap.Meta.PairEnvEmit`): no reference proof, no comparison, no test namespace.

**The query.** `ordered` is a free pair `p` of numbers with `p.1 ≤ p.2`, returning `p`: its answers
are the ordered pairs. `#logic_print` shows the source term the specification is read from, with
the query's own names.

**`#logic_pair_source ordered`** proves that the program's answers are exactly the observations of
that source term, and registers the theorem as the query's `source`.

**`#logic_derive_claims ordered`** derives from it, and from the default schedule's facts, that the
search is certified, sound (each result is an observation), covered (each observation is reached)
and correct (both). The messages are short; `set_option cleap.messages.long true` gives every lemma.
-/

namespace Cleap.Bridge.FirstPage

open KicsLean Cleap.Bridge
open Cleap.Std (N)

/-- **The query**: an ordered pair of numbers. -/
@[logic] def ordered : N × N :=
  let p : N × N := free
  atom!(p.1 ≤ p.2) &> p

/--
info: ordered := let p := free; atom!(p.1 ≤ p.2) &> p
-/
#guard_msgs in #logic_print ordered

/--
info: ordered.sourceA: the answers of `Cleap.Bridge.FirstPage.ordered` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(p.1 ≤ p.2) &> p
-/
#guard_msgs in #logic_pair_source ordered

/--
info: #logic_derive_claims Cleap.Bridge.FirstPage.ordered (from its source theorem ordered.sourceA):
  certified: ordered.certified
  sound: ordered.sound
  covered: ordered.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: ordered.correct
-/
#guard_msgs in #logic_derive_claims ordered

/-! ## The statements a user reads -/

/-- The source theorem: answers and observations agree. -/
example : SourceLevelA ordered.ctx (source% ordered) Faithful.enc ordered.L := ordered.sourceA

/-- The search is certified. -/
example : Certified ordered.ctx ordered.L := ordered.certified

/-- Soundness: every candidate's represented value is an observation. -/
example : SourceSound ordered.ctx (source% ordered) scalarView ordered.L := ordered.sound

/-- Coverage at the default schedule: every observation is reached. -/
example : Covered ordered.ctx defaultSchedule (source% ordered) scalarView ordered.L :=
  ordered.covered

/-- Correctness at the default schedule: soundness and coverage. -/
example : Correct ordered.ctx defaultSchedule (source% ordered) scalarView ordered.L :=
  ordered.correct

/--
info: 'Cleap.Bridge.FirstPage.ordered.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ordered.correct

end Cleap.Bridge.FirstPage
```

### `Cleap/Bridge/G4Tutorial.lean`

```lean
import Cleap.Bridge.GraphGenPair

/-!
# Tutorial: a query with a public pair (steps G4, U1.5)

The query, its commands and the statements a user reads, importing only the generator's pair route
(`Cleap.Bridge.GraphGenPair`): no proof about the query, no comparison, no test namespace.

**The query.** `qa` takes a pair of numbers `p` and returns it when its first field is at least 1.

**The commands**, in order: the source term, the source theorem and the closed claims, then the
graph with `p` public, its soundness, and its coverage at the default schedule. The graph's request
also states the graph in arithmetic (`qa.graph_iff`), and the two others restate their claims
through it (`qa.soundAtRead`, `qa.coversAtRead`). The messages are short;
`set_option cleap.messages.long true` gives every lemma.
-/

namespace Cleap.Bridge.G4Tutorial

open KicsLean Cleap.Bridge Cleap.Bridge.Graph
open Cleap.Source (Val)
open Cleap.Std (N)

/-- **The query**: a pair whose first field is at least 1. -/
@[logic] def qa : N × N := let p : N × N := free; atom!(1 ≤ p.1) &> p

/--
info: qa := let p := free; atom!(1 ≤ p.1) &> p
-/
#guard_msgs in #logic_print qa
/--
info: qa.sourceA: the answers of `Cleap.Bridge.G4Tutorial.qa` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; atom!(1 ≤ p.1) &> p
-/
#guard_msgs in #logic_pair_source qa
/--
info: #logic_derive_claims Cleap.Bridge.G4Tutorial.qa (from its source theorem qa.sourceA):
  certified: qa.certified
  sound: qa.sound
  covered: qa.covered, at `Cleap.Bridge.defaultSchedule`, assuming the schedule's resource growth and its solver's progress along a leaf
  correct: qa.correct
-/
#guard_msgs in #logic_derive_claims qa
/--
info: #logic_graph Cleap.Bridge.G4Tutorial.qa: public input p : N × N; private unknowns: none
observation: the result, of type N × N
qa.graph: the graph, relating each public input to the results it admits
qa.graph_iff: at the input (k, j), the result v is in the graph exactly when 1 ≤ k ∧ v = Val.pair (Val.ofNat k) (Val.ofNat j)
-/
#guard_msgs in #logic_graph qa public p
/--
info: #logic_graph_sound Cleap.Bridge.G4Tutorial.qa:
  qa.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  qa.soundOfGraph: the closed soundness, by hiding the input
  qa.soundAtRead: the same, read through qa.graph_iff
-/
#guard_msgs in #logic_graph_sound qa
/--
info: #logic_graph_covers Cleap.Bridge.G4Tutorial.qa at `Cleap.Bridge.defaultSchedule`:
  qa.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  qa.coveredOfGraph: the closed coverage, by hiding the input
  qa.coversAtRead: the same, read through qa.graph_iff
-/
#guard_msgs in #logic_graph_covers qa

/-! ## The statements a user reads

`selGraph qa.sel qa.body (u, ()) v` is the graph at the input `u`; `pairAt σ qa.pub` is the public
pair at the valuation `σ`. -/

/-- The graph at `(k, j)`: exactly `(k, j)`, when `k ≥ 1`. -/
example (k j : Nat) (v : Val (.pair .nat .nat)) :
    selGraph qa.sel qa.body (.pair (.ofNat k) (.ofNat j), ()) v ↔
      1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j) :=
  qa.graph_iff k j v

/-- Soundness at an input: what the search represents where the public pair is `(k, j)` is
`(k, j)`, and `k ≥ 1`. It holds at every schedule. -/
example (k j : Nat) (σ : Valuation) (v : Val (.pair .nat .nat))
    (hp : pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j))
    (hr : CandRep qa.ctx qa.L scalarView σ v) : 1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j) :=
  qa.soundAtRead k j σ v hp hr

/-- Coverage at an input: for `k ≥ 1`, `(k, j)` is represented late at a valuation of the domain
whose public pair is `(k, j)`. -/
example (k j : Nat) (hk : 1 ≤ k) :
    ∃ σ, Dom qa.ctx (iface qa.pub) σ ∧ pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j) ∧
      LateRep qa.ctx defaultSchedule qa.L scalarView σ (.pair (.ofNat k) (.ofNat j)) :=
  qa.coversAtRead k j _ ⟨hk, rfl⟩

/-- The closed claims, by hiding the input. -/
example : SourceSound qa.ctx (source% qa) scalarView qa.L := qa.soundOfGraph
example : Covered qa.ctx defaultSchedule (source% qa) scalarView qa.L := qa.coveredOfGraph

/-- info: 'Cleap.Bridge.G4Tutorial.qa.coversAtRead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa.coversAtRead

end Cleap.Bridge.G4Tutorial
```

## 6. What was still awkward

- The statements still read through `selGraph q.sel q.body (u, ())` and `pairAt σ q.pub`; the readable form appears only on the right of `q.graph_iff` and in the read claims.
- Values print as `Val.pair (Val.ofNat k) (Val.ofNat j)`, not `(k, j)` (a pretty-printer for values is out of scope).
- Headers print the query's full name (`Cleap.Bridge.G4Tutorial.qa`); a not-generated `q.graph_iff` is named in full since it is not a constant.
- The number route's read coverage mentions `Cleap.Tests.AtomSurface.gn` (F3), and the pair route binds `k j` where the user wrote `p` (F4).
- The full term (`cleap.print.full`) is the elaborated source term in de Bruijn form; it is there for debugging, not reading.
