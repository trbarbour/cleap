import Cleap.Std.ProdBranch
import KicsLean.LegalHole
import Cleap.Std.ProdProj
library_module generator

/-!
# Cleap.Std.ProdLegal: legality of a pair, and its probe (step P11.1)

doc/TASK-P11.md P11.1, M2, G2; step S10's classes (`KicsLean.LegalShape`, `KicsLean.LegalProbe`).
The product owner's legality predicate, generic in the fields: a pair of legal fields; the pair's
own choices, guards and holes as for a scalar (a pair hole in scope). And its probe: a post or a
clash of a legal pair is prepared without refusal (`preparePost`), in the probe's order
(REPORT-P8 F3): a guard above the pair first, then the left field, then the right field once the
left is a value, each field by its own `LegalProbe`.

A pair hole is legal when it is in scope **and has the pair's type code** (step P12.5, Fable's
ruling 1 on P12, option A), as a number hole is (`N.L.Legal.hole`). Its probe is the binding probe,
which never posts, so the probe needs nothing of it; the type code is for narrowing.

**A matched pair (step P12.4, N5, N7).** `match p with | (a, b) => …` lifts to a match-site unit
whose legality the generator proves by induction on the scrutinee's `LG` (`Cleap.Meta.Legal`),
with the owner's lemmas and without unfolding the lift:

* **an opened pair** (`.mk a b`): `LG.mk` gives the fields' legality directly;
* **an unopened pair** (a hole): `narrow_lg`, which takes **the scrutinee's type evidence** (its
  type code, which `LG.hole` carries) and types the two field holes `.arg 0 i`, `.arg 1 i` from it;
  each is legal by its type's `LegalHole` (`KicsLean.LegalHole`). No untyped form is kept: no caller
  wanted one (REPORT-P12).
-/

namespace Prod.L

open KicsLean

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
  [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β'] [LegalShape α] [LegalShape β]

/-- **A legal pair** (G2): the fields' legality, and the scalar rules for the pair's own nodes; a
pair hole in scope with the pair's type code (P12.5). -/
inductive LG (S : TypingCtx) : Scope → Prod.L α β → Prop
  | mk {Γ : Scope} {x : α} {y : β} : LegalS S Γ x → LegalS S Γ y → LG S Γ (.mk x y)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : InScope Γ i →
      (∀ k a, nth ars k = some a → LG S ((i, a) :: Γ) (alts k)) → LG S Γ (.choice i ars alts)
  | fail {Γ : Scope} : LG S Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i →
      typeCodeOf S i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β)) →
      LG S Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {a : LinAtom} {x : Prod.L α β} : AtomLegal S Γ a → LG S Γ x →
      LG S Γ (.guard g (.atom a) x)
  | bind {Γ : Scope} {g : ID} {bs : Binds} {x : Prod.L α β} : LG S Γ x →
      LG S Γ (.guard g (.bind bs) x)
  | cut {Γ : Scope} : LG S Γ .cut

theorem LG.weaken {S : TypingCtx} {Γ Γ' : Scope} {t : Prod.L α β} (hs : Scope.Sub Γ Γ')
    (h : LG S Γ t) : LG S Γ' t := by
  induction h generalizing Γ' with
  | mk hx hy => exact .mk (LegalShape.weaken hs hx) (LegalShape.weaken hs hy)
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi hc => exact .hole (InScope.mono hs hi) hc
  | guard ha _ ih => exact .guard (AtomLegal.mono hs ha) (ih hs)
  | bind _ ih => exact .bind (ih hs)
  | cut => exact .cut

/-- **The pair's legality shape** (G2). -/
instance instLegalShape : LegalShape (Prod.L α β) :=
  ⟨LG, LG.weaken, .choice, .fail, .cut, .guard, .bind⟩

/-- A pair of legal fields is legal (the walker's constructor rule). -/
theorem mk_lg {S : TypingCtx} {Γ : Scope} {x : α} {y : β} (hx : LegalS S Γ x) (hy : LegalS S Γ y) :
    LegalS S Γ (Prod.L.mk x y : Prod.L α β) :=
  LG.mk hx hy

/-- A pair hole in scope with the pair's type code is legal (the walker's hole rule). -/
theorem hole_lg {S : TypingCtx} {Γ : Scope} {i : ID} (hi : InScope Γ i)
    (hc : typeCodeOf S i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    LegalS S Γ (NonDet.hole i : Prod.L α β) :=
  LG.hole hi hc

/-- **The pair's `LegalHole`** (P12.4), so pairs nest as fields of a matched pair. -/
instance instLegalHole : LegalHole (Prod.L α β) (β := α' × β') := ⟨fun hi hc => LG.hole hi hc⟩

omit [LegalShape α] [LegalShape β] in
/-- A field of a hole of the pair's type code has the field's type code. -/
theorem typeCodeOf_fst {S : TypingCtx} {i : ID}
    (hc : typeCodeOf S i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    typeCodeOf S (.arg 0 i) = some (TermTyping.typeCode α) := by
  rw [typeCodeOf_arg, hc]; rfl

omit [LegalShape α] [LegalShape β] in
/-- The right field of a hole of the pair's type code. -/
theorem typeCodeOf_snd {S : TypingCtx} {i : ID}
    (hc : typeCodeOf S i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    typeCodeOf S (.arg 1 i) = some (TermTyping.typeCode β) := by
  rw [typeCodeOf_arg, hc]; rfl

/-- **Narrowing a pair hole** (P12.4 and P12.5, N5 and N7; R3, R5): legal when the hole is in
scope with **the pair's type code** (the scrutinee's type evidence) and the continuation is legal on
legal pairs in the scope extended by the narrowing's one alternative, of arity 2 (so the two
fields are in scope there). The two field holes are typed from the
pair's type code and are legal by their types' `LegalHole`. -/
theorem narrow_lg [LegalHole α (β := α')] [LegalHole β (β := β')] {R : Type} [NonDet R]
    [LegalShape R] {S : TypingCtx} {Γ : Scope} {i : ID} (hi : InScope Γ i)
    (hc : typeCodeOf S i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β)))
    {k : Prod.L α β → R} (hk : ∀ x, LG S ((i, 2) :: Γ) x → LegalS S ((i, 2) :: Γ) (k x)) :
    LegalS S Γ (Prod.L.narrow i k) := by
  refine LegalShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h =>
    cases h
    have hin : ∀ t, t < 2 → InScope ((i, 2) :: Γ) (.arg t i) :=
      fun t ht => ⟨InScope.cons _ hi, 2, List.mem_cons_self, ht⟩
    exact hk _ (.mk (LegalHole.hole (β := α') (hin 0 (by decide)) (typeCodeOf_fst hc))
      (LegalHole.hole (β := β') (hin 1 (by decide)) (typeCodeOf_snd hc)))

omit [LegalShape β] in
/-- **The open projection of a pair hole** (step G8.1): legal when the hole is in scope with the
pair's type code; the first field hole is legal under the decision by its type's `LegalHole`. -/
theorem fstO_hole_lg [LegalHole α (β := α')] {S : TypingCtx} {Γ : Scope} {i : ID}
    (hi : InScope Γ i)
    (hc : typeCodeOf S i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    LegalS S Γ (fstO (NonDet.hole i : Prod.L α β)) := by
  refine LegalShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h =>
    cases h
    exact LegalHole.hole (β := α') ⟨InScope.cons _ hi, 2, List.mem_cons_self, by decide⟩
      (typeCodeOf_fst hc)

omit [LegalShape α] in
/-- The second open projection of a pair hole. -/
theorem sndO_hole_lg [LegalHole β (β := β')] {S : TypingCtx} {Γ : Scope} {i : ID}
    (hi : InScope Γ i)
    (hc : typeCodeOf S i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    LegalS S Γ (sndO (NonDet.hole i : Prod.L α β)) := by
  refine LegalShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h =>
    cases h
    exact LegalHole.hole (β := β') ⟨InScope.cons _ hi, 2, List.mem_cons_self, by decide⟩
      (typeCodeOf_snd hc)

/-- **The open projection of a legal pair** (step G17.1). -/
theorem fstO_lg [LegalHole α (β := α')] {S : TypingCtx} {Γ : Scope} {p : Prod.L α β} (h : LegalS S Γ p) :
    LegalS S Γ (fstO p) := by
  change LG S Γ p at h
  induction h with
  | mk hx _ => exact hx
  | choice hi _ ih => exact LegalShape.choice hi ih
  | fail => exact LegalShape.fail
  | hole hi hc => exact fstO_hole_lg hi hc
  | guard ha _ ih => exact LegalShape.guard ha ih
  | bind _ ih => exact LegalShape.bind ih
  | cut => exact LegalShape.cut

/-- The second open projection of a legal pair. -/
theorem sndO_lg [LegalHole β (β := β')] {S : TypingCtx} {Γ : Scope} {p : Prod.L α β} (h : LegalS S Γ p) :
    LegalS S Γ (sndO p) := by
  change LG S Γ p at h
  induction h with
  | mk _ hy => exact hy
  | choice hi _ ih => exact LegalShape.choice hi ih
  | fail => exact LegalShape.fail
  | hole hi hc => exact sndO_hole_lg hi hc
  | guard ha _ ih => exact LegalShape.guard ha ih
  | bind _ ih => exact LegalShape.bind ih
  | cut => exact LegalShape.cut

end Prod.L

namespace Cleap.Std.ProdLegal

open KicsLean DecisionMap Cleap.Std.ProdInst Cleap.Std.ProdBranch

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [LegalShape α] [NonDet β] [Normalize β]
  [Semantics β β'] [Simulates β β'] [TermTyping β β'] [BranchTerm β β'] [LegalShape β]
  [LegalProbe α (β := α')] [LegalProbe β (β := β')]

/-- **G2. The probe of a legal pair** is prepared without refusal, in the probe's order. -/
theorem probe {S : TypingCtx} {b : Branch} (hV : b.Valid S) {Γ : Scope} {t : Prod.L α β}
    (hL : Prod.L.LG S Γ t) : ScopeIn b.map Γ → ∀ {g : ID} {a : LinAtom},
      (bprobe b t = .post g a ∨ bprobe b t = .clash g a) →
        ∃ D', preparePost S b.map a = .ok D' ∧ a.refsOK S D' = true := by
  induction hL with
  | mk hx hy =>
    rename_i x y
    intro hΓ g a h
    simp only [bprobe] at h
    cases hpx : BranchProbe.bprobe b x with
    | value v =>
      rw [hpx] at h
      simp only [bseq2] at h
      exact LegalProbe.probe (β := β') hy hV hΓ (BProbe.map_eq_postOrClash h)
    | post g' a' =>
      rw [hpx] at h
      simp only [bseq2] at h
      rcases h with h | h <;> cases h
      exact LegalProbe.probe (β := α') hx hV hΓ (.inl hpx)
    | clash g' a' =>
      rw [hpx] at h
      simp only [bseq2] at h
      rcases h with h | h <;> cases h
      exact LegalProbe.probe (β := α') hx hV hΓ (.inr hpx)
    | _ => rw [hpx] at h; simp [bseq2] at h
  | choice _ _ ih =>
    rename_i i ars alts _ _
    intro hΓ _ _ h
    simp only [bprobe] at h
    split at h
    · simp at h
    · rename_i d hd
      split at h
      · rename_i k hk
        obtain ⟨a, ha, hΓ'⟩ := hΓ.pick hd hk
        exact ih k a ha hΓ' h
      · simp at h
  | fail => intro _ _ _ h; simp [bprobe] at h
  | hole _ _ =>
    intro _ _ _ h
    simp only [bprobe] at h
    rcases h with h | h
    · exact absurd h BProbe.lift_ne_post
    · exact absurd h BProbe.lift_ne_clash
  | guard ha _ ih =>
    intro hΓ _ _ h
    simp only [bprobe] at h
    split at h
    · rcases h with h | h <;> cases h; exact AtomLegal.prepare hV hΓ ha
    · split at h
      · exact ih hΓ h
      · rcases h with h | h <;> cases h; exact AtomLegal.prepare hV hΓ ha
  | bind _ ih =>
    intro hΓ _ _ h
    simp only [bprobe] at h
    split at h
    · exact ih hΓ h
    all_goals simp at h
  | cut => intro _ _ _ h; simp [bprobe] at h

/-- **G2. `LegalProbe (Prod.L α β)`** over legal field types (M2). -/
instance instLegalProbe : LegalProbe (Prod.L α β) (β := α' × β') :=
  ⟨fun hL hV hΓ _ _ h => probe hV hL hΓ h⟩

end Cleap.Std.ProdLegal

/-- info: 'Cleap.Std.ProdLegal.instLegalProbe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdLegal.instLegalProbe
