# Report: step P7 (a source theorem for a typed pair result)

18 December 2026 · brief: `doc/TASK-P7.md` · design: `doc/DESIGN.md` D32, D34, D39, D41, L14, L15, L17, Q24 · code: `Cleap/Bridge/Faithful.lean` (pair cases only), `Cleap/Bridge/FaithfulProd.lean` (new), `Cleap/Bridge/PairSourceLemma.lean` (new) · tests: `Cleap/Bridge/PairSource.lean`, `Cleap/Bridge/PairSourceGen.lean`, `Cleap/Bridge/PairSourceNest.lean` (new) · trace: `doc/TRACE.md` §77 · review during the step: Fable (two rulings on the encoding, F1)

**Status: complete for P7.1 to P7.4. P7.5 (the raw route, optional) was not attempted, and F6 recommends not building it.**

- `SourceLevel`, `answers`, the product owner's instances, the fields and laws of the class `Faithful`, and the `bit` and `nat` cases of `Ctors` and `Preserves` are unchanged. Only the **pair cases** changed: from `Empty` (no instance possible) to the field reads `(β → Val a) × (β → Val b)` and the law `enc p = pair (f p) (g p)` (F1; Fable's ruling). Every existing instance and pinned `#logic_encoding` is unchanged (C5).
- No generator and no `Cleap/Meta` module was touched (B6 owns `Cleap/Meta/Capability.lean`).
- Every new theorem depends on `propext` alone, not even `Quot.sound`. Axioms are pinned in each module. The two new `@[logic]` queries pass the generated-code audit, pinned in their own modules (F8).

> **A pair result has a source theorem against typed answers, with an encoding built from its fields', and none of it needs a search theorem, a raw-answer theorem or conservation.**
>
> - **Encoding (G1).** One generic instance, `Faithful (β₁ × β₂) (pair a b)`, from the fields' instances; laws 1 to 3 are proved from theirs, and law 4 says the encoding is the pair of the field reads `(enc ∘ fst, enc ∘ snd)` (corollary `enc (x, y) = pair (enc x) (enc y)`). A nested pair resolves with no extra code (G6).
> - **Three programs (G2).** `(free, free)` gives all four pairs; `let x := free; (x, x)` and one choice used twice give the diagonal. The statement is the fixed one: every fuel, every coherent, well-typed valuation, every value.
> - **A generated query (G4).** `twoFreeQ : Bit × Bit`, against `source% twoFreeQ`, its generated context and lift. Registration is refused, at the encoding check only (F5).
> - **What they share (G5).** `SourceLevel` for `mk (A n) (B n)` from `SourceLevel` for each field and one of two sharing facts: `Glue` (independent fields) or "the same field program twice" (one value used twice, which needs nothing more).

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| G1 (P7.1) | Done. `Ctors` and `Preserves` gain a pair case (the field reads and their law), the `bit` and `nat` cases unchanged. `instFaithfulProd`; laws `encProd_injective`, `encProd_onto`, `encProd_total` from the fields'; law 4 by `rfl` with `ctors := (enc ∘ fst, enc ∘ snd)`, corollary `enc_pair` (F1). Also `instFaithfulBool` (F2) | `Faithful.lean`; `FaithfulProd.lean` |
| C5 | Done. Every existing `Faithful` instance (`Bit`, `N`, the fixtures' `Bit2`) and every pinned `#logic_encoding` (`OpenPaired.lean`, `CapabilityFixtures.lean`) builds unchanged | build |
| C1 | Done. `enc_eq`, `encP_eq`: step P5's `enc` and `encP` are G1's encodings of `Bool` and `Bool × Bool` | `PairSource.lean` |
| G2 (P7.2) | Done. `twoFree_source`, `shared_source`, `choiceTwice_source`, each `SourceLevel Γ2 e Faithful.enc P` with P3's source terms (`PairObs.twoFree`, `PairObs.sharedFree`, `Examples.e1`) | `PairSource.lean` |
| G3 | Done. `shared_no_offDiag`: at no fuel, under no coherent, well-typed valuation, is an off-diagonal pair the meaning of `sharedP`; `shared_not_answer` | `PairSource.lean` |
| G7 | Done. `zeroFailedP` (`(zero, failed)`): `zeroFailed_no_answer` (no typed answer) and `zeroFailed_source` (pairs with `PairObs.zeroFailed`, both sides empty) | `PairSource.lean` |
| C2 | Done. `sharedMutP` (two holes): `sharedMut_offDiag` names `(false, true)`, an answer the diagonal source doesn't observe; `sharedMut_not_source` | `PairSource.lean` |
| G4 (P7.3) | Done. `twoFreeQ_source : SourceLevel twoFreeQ.ctx (source% twoFreeQ) Faithful.enc twoFreeQ.L`; the reader's term pinned by `x1_twoFreeQ` | `PairSourceGen.lean` |
| C3 | Done, pinned: `#logic_typing twoFreeQ` reports `typed: twoFreeQ.typed; not conserving: the result type has no Conserves instance`; `#logic_encoding Bit × Bit` is refused by the constructor check, while `Bit` and `Bool` report their encodings. The refusal of `@[logic_capability twoFreeQ source]` is pinned too (M6, F5) | `PairSourceGen.lean` |
| G5 (P7.4) | Done. `SourceLevel.pair_of_joint` (general), `SourceLevel.pair_indep` (independent fields, with `Glue`), `SourceLevel.pair_share` (one value used twice). All three G2 programs re-proved from their fields: `twoFree_source'`, `shared_source'`, `choiceTwice_source'` | `PairSourceLemma.lean`; `PairSource.lean` |
| G6 | Done. `nest_instance` (the encoding of `N × (N × N)` is the generic instance twice, by `rfl`), `enc_nest`; `nestQ_source` for the generated query `let x := free; let y := free; (x, (x, y))` | `PairSourceNest.lean` |
| C4 | Done: every G2, G4, G6 theorem depends on `[propext]` only, pinned | each module's last lines |
| Checks | `lake build --wfail`, `lake test` (R9: 0 need `Classical.choice`), `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps`, `test-checks` all pass | CI |
| P7.5 | Not attempted (F6) | |

## 2. Design findings

**F1. M1 as worded can't be stated; the closest reading was taken (against M1, D32 G2; Fable's two rulings).** Before this step `Ctors β (pair _ _)` was `Empty`, so no pair instance of `Faithful` could exist (the merged brief says so too). The brief's M1 asks for a pair case of `Ctors` that is "the pair constructor over its two field types", with `Preserves` saying the encoding of a constructed pair is the source pair of the fields' encodings. That isn't expressible: `Ctors β a : Type` names only `β`, a type can't be taken apart into `β₁ × β₂`, and a Σ over the field types lives in `Type 1`, which would move the class (whose fields the brief forbids changing) to `Type 1`.

The reading taken, at Fable's revised ruling: the pair case lists the **field reads**, `Ctors β (pair a b) := (β → Val a) × (β → Val b)`, and `Preserves` says `enc p = pair (f p) (g p)`. The generic instance lists `(enc ∘ fst, enc ∘ snd)` and proves the law by `rfl`; `enc_pair` is its corollary at a constructed pair.

- **Alone, the law is as weak as the `bit` law.** With law 3, any total encoding meets it for some `f`, `g` (the projections of `enc p`), just as a swapped `bit` encoding meets its law with swapped `ctors`. `Faithful.lean` says so of every case: law 4 is checked relative to `ctors`, and registration checks `ctors`. For a pair, registration must check that the reads are the fields' registered encodings after the projections, recursively (F5).
- **Considered and dropped.** `Ctors` at a pair `PUnit` and `Preserves` `True`, with law 4 as the theorem `enc_pair` plus a check of instance identity (Fable's first ruling, before the brief was revised). It met "the fourth law included" only trivially and put the law outside the class. A second class for pairs: registration would have to merge two classes.

**F2. The runtime's `Bool` had no encoding.** Step P5's programs are over `KicsLean.Bool.L`, whose meaning is `Bool`; only `Bit` (S2) and the tests' `N` had instances. `instFaithfulBool` (`false` is `zero`, `true` is `one`, declaration order, so `checkFaithfulCtors` would accept it) is in `FaithfulProd.lean`. C1 shows P5's hand-written `enc`, `encP` are exactly the registered encodings.

**F3. Completeness needed nothing beyond a valuation, except where fields are independent (M3).** Soundness is the program's meaning under the given valuation, through the joint instance lemma; no search theorem is used. Completeness builds one valuation from the observation (`σof`), and for a field read twice nothing more is needed: under one valuation the meaning is a function, so both reads agree (`pair_share`). For independent fields the observation gives two valuations and possibly two fuels, one per field; the pair needs **one** of each. That is `Glue`, the one extra hypothesis, and it is exactly the statement "the fields don't share". For fuel-independent fields with disjoint roots it is the valuation that takes each field's roots from its own witness (`twoFree_glue`).

**F4. G5's hypotheses, and whether a generator could emit them.**
- `SourceLevel` for each field (`field A`, the field's program at the pair's fuel and context). A field of a pair query is not a query, so no field claim exists today. A generator could emit it: the field is a scalar lift at the pair's roots, typed in the pair's context, and its source term is the reader's subterm. This is the scalar `source` statement with another program and term.
- `Glue`: two facts a generator has: the fields' root sets are disjoint (allocation by `Supply.idAt` is syntactic), and each field's answers are monotone in fuel (what `iterates` says of a scalar field; it is unsupported for a pair result today). Turning them into `Glue` needs a **frame lemma** that doesn't exist yet: the meaning of a term depends only on the roots it reads, and a valuation merged from two coherent, well-typed ones on disjoint root sets is coherent and well-typed (proposal 3).
- Sharing beyond the two shapes. `(x, (x, y))` (G6) is neither independent nor the diagonal, so `nestQ_source` uses the general `pair_of_joint` with the joint relation proved directly. The general shape is a vector of let-bound unknowns and fields that are functions of them. A lemma for that shape would cover G2 and G6 at once (proposal 4).

**F5. What M6's registration needs (for the step that owns the capability record).** I tried `@[logic_capability twoFreeQ source]` on G4's theorem. Every requirement of `Cleap.Meta.statementOf` is met except one:
- the generated context `twoFreeQ.ctx` exists;
- the typing evidence `twoFreeQ.typed` exists (D39);
- the semantics is the owner's `instSemantics`;
- `source% twoFreeQ` reads;
- the statement is the fixed one.

The refusal comes from `faithfulOf` → `checkFaithfulCtors`. It finds the listed field reads as a `Prod.mk` of two terms, takes them for two constructors, and compares them with `Prod`'s declared constructors, of which there is one (pinned: "Bit × Bit does not have the constructors of the source type"). `#logic_encoding Bit × Bit` gives the same refusal.

**Conservation is not required.** Registration records a conservation theorem only when the proof is `SourceLevel.of_raw` (`evidenceOf`). The typing source's "not conserving" is a fact about the raw route, not a barrier to `source`.

What registration needs, for `.pair a b` in `checkFaithfulCtors`:
1. Take `β` apart as `β₁ × β₂` (refuse anything else) and synthesize `Faithful β₁ a` and `Faithful β₂ b`.
2. Check by `isDefEq` that the listed reads are `(enc ∘ Prod.fst, enc ∘ Prod.snd)` with those instances' encodings.
3. Recurse into the fields' instances (a nested pair, or `bit` and `nat` as today).
4. Leave `instanceConsts` as it is: it already records the whole instance, arguments included (R4).

Evidence for G4 would then be `twoFreeQ_source`, `instFaithfulProd`, `Bit`'s instance and `twoFreeQ.typed`.

**F6. The raw route isn't worth building for products now (M8, P7.5).** `SourceLevel` is about typed answers, and every pair theorem here was proved against them directly. The raw route would add a theorem (`Conserves (Prod.L …)`, scoped repair under the enclosing scope) whose only use is `SourceLevel.of_raw`, which registration doesn't need (F5). Build it when a client needs `sourceRaw` for a pair, or the raw relation itself. Two observations if it's ever built:
- Raw answers range over valuations that aren't well-typed, under which a hole may decode to nothing or to a value of another sort. Not checked here; a proof would have to rule these out field by field.
- Scoped repair has to be stated about fields that aren't closed (M8, as the brief says).

**F7. Against Q24 and D41.**
- Q24: a source theorem for a pair result needs neither `Simulates` nor `TermTyping`. It's a statement about meaning, so the split interface matters only for certification and coverage (step P6).
- D41: the partial pair `(zero, failed)` has no typed answer and no observation, and pairs with its source. The first projection's observation `zero` is a different specification, as D41 says. G3 is stronger than G2's diagonal half: it holds at every fuel and every coherent, well-typed valuation, not only for answers.

**F8. The bridge's `Lifted` clash still splits the audit.** `Cleap.Bridge.ExtractTests` (via `Capability`, needed for `Bit`) and `Cleap.Tests.Basic` (via `OpenPaired`, needed for `N`) can't be imported together. Lean reports "environment already contains 'Bool.L.recOn'". So the generated-code audit is pinned in each of the two query modules: 122 declarations / 637 proofs, and 188 / 527, `twoFreeQ`'s and `nestQ`'s included. `Axioms.lean` and `AxiomsOpen.lean` don't move. A sibling change to what these modules import moves those pins.

## 3. Proposals (for `doc/DESIGN.md`; not edited here)

1. **D32 (G2), law 4 for products:** "A product's constructor list is its field reads, and its law 4 says the encoding is the source pair of the reads. Registration checks that the reads are the fields' registered encodings after the projections, recursively, as it checks the constructors of `bit` and `nat`."
2. **Registration of a pair `source`** (F5): the pair branch of `checkFaithfulCtors` above. With it, G4 registers as it stands. The typing source's report for a pair result should then say that `source` doesn't need conservation.
3. **A frame lemma** (F4): the meaning of a term depends only on the roots it reads, and valuations agreeing on two disjoint root sets merge. With it, `Glue` follows from disjoint roots plus fuel monotonicity, both generator facts.
4. **One sharing lemma for a vector of unknowns** (F4): `let x⃗ := free⃗; (f x⃗, g x⃗)` from the fields as functions of `x⃗`. It covers `(free, free)` (now `pair_indep`), the diagonal (now `pair_share`) and G6's shape, and is the form a generator for product results would target.
5. **P5's encodings** (C1): `PairResultRun.enc` and `encP` duplicate the registered ones. Retire them when that module is next touched.
