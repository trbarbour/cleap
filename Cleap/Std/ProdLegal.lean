import Cleap.Std.ProdBranch
import KicsLean.Legal

/-!
# Cleap.Std.ProdLegal: legality of a pair, and its probe (step P11.1)

doc/TASK-P11.md P11.1, M2, G2; step S10's classes (`KicsLean.LegalShape`, `KicsLean.LegalProbe`).
The product owner's legality predicate, generic in the fields: a pair of legal fields; the pair's
own choices, guards and holes as for a scalar (a pair hole in scope). And its probe: a post or a
clash of a legal pair is prepared without refusal (`preparePost`), in the probe's order
(REPORT-P8 F3): a guard above the pair first, then the left field, then the right field once the
left is a value, each field by its own `LegalProbe`.

A pair hole's legality asks only that the hole be in scope: its probe is the binding probe, which
never posts (`bprobe` at `.hole`), so nothing about its fields is needed here.
-/

namespace Prod.L

open KicsLean

variable {α β : Type} [NonDet α] [NonDet β] [LegalShape α] [LegalShape β]

/-- **A legal pair** (G2): the fields' legality, and the scalar rules for the pair's own nodes. -/
inductive LG (S : TypingCtx) : Scope → Prod.L α β → Prop
  | mk {Γ : Scope} {x : α} {y : β} : LegalS S Γ x → LegalS S Γ y → LG S Γ (.mk x y)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : InScope Γ i →
      (∀ k a, ars[k]? = some a → LG S ((i, a) :: Γ) (alts k)) → LG S Γ (.choice i ars alts)
  | fail {Γ : Scope} : LG S Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → LG S Γ (.hole i)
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
  | hole hi => exact .hole (InScope.mono hs hi)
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

/-- A pair hole in scope is legal (the walker's hole rule). -/
theorem hole_lg {S : TypingCtx} {Γ : Scope} {i : ID} (hi : InScope Γ i) :
    LegalS S Γ (NonDet.hole i : Prod.L α β) :=
  LG.hole hi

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
  | hole =>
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
