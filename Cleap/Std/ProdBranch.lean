import Cleap.Std.ProdInst
import KicsLean.AltBound
import KicsLean.BranchRounds
library_module generator

/-!
# Cleap.Std.ProdBranch: the product owner's branch operations (step P8.2)

doc/TASK-P8.md M2, M3, M4, G2; doc/DESIGN.md D36, D41, D42. The branch search reads a lifted type
through `BranchProbe` and `BranchTerm` (`KicsLean.Branch`). This module gives the product those
instances, **written by hand** in the owner's package and generic in the field types (D42), so that
a pair program runs through the witness stream with no theorem special to pairs.

* **The probe (M4).** A pair is probed left field first, then right (`bseq2`, the branch form of
  `Probe.seq2`): a guard above the pair is probed before either field; a field's post, clash, demand
  or assumption is the pair's. A pair hole is probed as the search probes it (`Prod.L.probe`), with
  no atom: its fields are holes, and a hole has none (`BranchTerm.noAtom_hole`, added by this step).
* **Erasure, realisation, the joint meaning**: field by field, and at the pair's own guards as for
  `N.L`.
* **The laws** of `BranchTerm`, from the fields' laws. Goodness is the owner's
  (`Cleap.Std.ProdInst.Good`), which asks both fields to be good at the current scope; below a
  choice that scope is not empty, so `erase_good` and `realize_good` need the fields' laws at every
  scope (M1, `KicsLean.Branch`).
* **Refinement.** `LawfulBProbe` for pairs (the run theorems' premise), from the fields'.
* **M3, the bound.** `LawfulAlts` for pairs, from the bound of step P3 (`Prod.L.AW`) and the
  fields' `LawfulAlts`: a demand comes from a field or from the pair's own choice.

What the product's probe decides that a scalar's doesn't: **which field first** (left, as the
generated probe), and **what a pair hole asks** (nothing of the log: it is the binding probe of the
hole). See `doc/reports/REPORT-P8.md`.
-/

namespace Cleap.Std.ProdBranch


open KicsLean DecisionMap Cleap.Std.ProdJoint Cleap.Std.ProdInst

/-! ## Combining branch probes -/

/-- Two branch probes, left to right: the right one counts only when the left is a value (M4). -/
def bseq2 {α β γ : Type} (f : α → β → γ) : BProbe α → BProbe β → BProbe γ
  | .value a, q => q.map (f a)
  | .fail, _ => .fail
  | .cut, _ => .cut
  | .need i ars, _ => .need i ars
  | .assume i D', _ => .assume i D'
  | .post g a, _ => .post g a
  | .clash g a, _ => .clash g a

theorem bseq2_lift {α β γ : Type} (f : α → β → γ) (p : Probe α) (q : Probe β) :
    bseq2 f (.lift p) (.lift q) = .lift (Probe.seq2 f p q) := by
  cases p <;> cases q <;> rfl

theorem bseq2_lift_left {α β γ : Type} (f : α → β → γ) {p : Probe α} (hp : ∀ a, p ≠ .value a)
    (y : BProbe β) (q : Probe β) : bseq2 f (.lift p) y = .lift (Probe.seq2 f p q) := by
  cases p with
  | value a => exact absurd rfl (hp a)
  | _ => rfl

theorem map_eq_assume {α β : Type} {f : α → β} {q : BProbe α} {j : ID} {D' : DecisionMap}
    (h : q.map f = .assume j D') : q = .assume j D' := by
  cases q <;> simp_all [BProbe.map]

/-! ## The probe (M4) -/

section Probe

variable {α β : Type} [NonDet α] [Normalize α] [BranchProbe α] [NonDet β] [Normalize β]
  [BranchProbe β]

/-- **K7 for pairs.** The pair's own choices and guards as for `N.L`; a pair of fields, left then
right; a pair hole, the binding probe. -/
def bprobe (b : Branch) : Prod.L α β → BProbe (Prod.L α β)
  | .mk x y => bseq2 Prod.L.mk (BranchProbe.bprobe b x) (BranchProbe.bprobe b y)
  | .choice i ars alts =>
    let c := b.map.canon i
    match b.map.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => bprobe b (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => .lift (Prod.L.probe b.map (.hole i))
  | .guard _ (.bind bs) x => match checkConstraint b.map (.bind bs) with
    | .ok => bprobe b x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
  | .guard g (.atom a) x => match b.log.lookup g with
    | none => .post g a
    | some a' => if a' = a then bprobe b x else .clash g a
  | .cut => .cut

/-- **G2, the probe.** Needs of the fields only their probes, so that `LawfulAlts` reads it. -/
instance instBranchProbe : BranchProbe (Prod.L α β) := ⟨bprobe⟩

theorem bprobe_eq (b : Branch) (t : Prod.L α β) : BranchProbe.bprobe b t = bprobe b t := rfl

end Probe

/-! ## Erasure, realisation, the joint meaning -/

section Ops

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [iα : BranchTerm α α'] [NonDet β] [Normalize β] [Semantics β β']
  [Simulates β β'] [TermTyping β β'] [iβ : BranchTerm β β']

/-- Drop every atom guard: the pair's own, and its fields'. -/
def erase : Prod.L α β → Prod.L α β
  | .mk x y => .mk (BranchTerm.erase x) (BranchTerm.erase y)
  | .choice i ars alts => .choice i ars fun k => erase (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard g (.bind bs) x => .guard g (.bind bs) (erase x)
  | .guard _ (.atom _) x => erase x
  | .cut => .cut

/-- Interpret every atom guard under `σ`. -/
def realize (σ : Valuation) : Prod.L α β → Prod.L α β
  | .mk x y => .mk (BranchTerm.realize σ x) (BranchTerm.realize σ y)
  | .choice i ars alts => .choice i ars fun k => realize σ (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard g (.bind bs) x => .guard g (.bind bs) (realize σ x)
  | .guard _ (.atom a) x => if a.truth σ then realize σ x else .fail
  | .cut => .cut

/-- **The joint meaning of a pair**: both fields' joint meanings under the one valuation. -/
def semA (σ : Valuation) : Prod.L α β → Sem (α' × β')
  | .mk x y => Sem.seq2 Prod.mk (BranchTerm.semA σ x) (BranchTerm.semA σ y)
  | .choice i ars alts => match choose σ i ars with
    | some k => semA σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decodePair α β (σ i))
  | .guard _ (.bind bs) x => if (Constraint.bind bs).holds σ then semA σ x else .fail
  | .guard _ (.atom a) x => if a.truth σ then semA σ x else .fail
  | .cut => .cut

/-- A pair term without atom guards. -/
inductive NoAtom : Prod.L α β → Prop
  | mk {x : α} {y : β} : BranchTerm.NoAtom x → BranchTerm.NoAtom y → NoAtom (.mk x y)
  | choice {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : (∀ k, NoAtom (alts k)) →
      NoAtom (.choice i ars alts)
  | fail : NoAtom .fail
  | hole {i : ID} : NoAtom (.hole i)
  | guard {g : ID} {bs : Binds} {x : Prod.L α β} : NoAtom x → NoAtom (.guard g (.bind bs) x)
  | cut : NoAtom .cut

/-! ## The laws -/

theorem semA_realize (σ : Valuation) : ∀ t : Prod.L α β,
    semA σ t = ProdJoint.sem σ (realize σ t) := by
  intro t
  induction t with
  | mk x y =>
    simp only [semA, realize, ProdJoint.sem, BranchTerm.semA_realize]
  | choice i ars alts ih =>
    simp only [semA, realize, ProdJoint.sem]
    split <;> simp_all
  | fail => rfl
  | hole i => rfl
  | guard g c x ih =>
    cases c with
    | bind bs => simp only [semA, realize, ProdJoint.sem, Constraint.gate, ih]
    | atom a =>
      simp only [semA, realize]
      split
      · exact ih
      · rfl
  | cut => rfl

/-- A field's hole probes as the binding probe. -/
theorem field_hole_bprobe {γ γ' : Type} [NonDet γ] [Normalize γ] [Semantics γ γ'] [Simulates γ γ']
    [TermTyping γ γ'] [BranchTerm γ γ'] (b : Branch) (i : ID) :
    BranchProbe.bprobe b (NonDet.hole i : γ) = .lift (Normalize.probe b.map (NonDet.hole i)) :=
  BranchTerm.noAtom_bprobe b (BranchTerm.noAtom_hole i)

include iα iβ in
/-- The binding probe of a pair hole is never an assumption that does not extend the map: its
fields are holes, whose probes are their branch probes. -/
theorem hole_assume_extends (b : Branch) {i j : ID} {D' : DecisionMap}
    (h : Prod.L.probe b.map (.hole i : Prod.L α β) = .assume j D') : Extends D' b.map := by
  change Prod.L.resolve b.map (b.map.length + 1) i = _ at h
  rw [Prod.L.resolve.eq_2] at h
  split at h
  · cases h0 : Normalize.probe b.map (NonDet.hole (ID.child 0 i) : α) with
    | value a =>
      rw [h0] at h
      cases h1 : Normalize.probe b.map (NonDet.hole (ID.child 1 i) : β) <;>
        rw [h1] at h <;> simp [Probe.seq2, Probe.map] at h
      obtain ⟨rfl, rfl⟩ := h
      exact BranchTerm.assume_extends (α := β) b (t := NonDet.hole (ID.child 1 i))
        (by rw [field_hole_bprobe, h1]; rfl)
    | assume j' D₁ =>
      rw [h0] at h
      simp [Probe.seq2, Probe.map] at h
      obtain ⟨rfl, rfl⟩ := h
      exact BranchTerm.assume_extends (α := α) b (t := NonDet.hole (ID.child 0 i))
        (by rw [field_hole_bprobe, h0]; rfl)
    | _ => rw [h0] at h; simp [Probe.seq2, Probe.map] at h
  · cases h
  · cases h

theorem bprobe_cases (b : Branch) : ∀ t : Prod.L α β,
    (∃ g a, bprobe b t = .post g a ∧ b.log.lookup g = none) ∨
    (∃ g a a', bprobe b t = .clash g a ∧ b.log.lookup g = some a' ∧ a' ≠ a) ∨
    bprobe b t = .lift (Prod.L.probe b.map (erase t)) := by
  intro t
  induction t with
  | mk x y =>
    rcases BranchTerm.bprobe_cases b x with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, hl, hne⟩ | hx
    · exact .inl ⟨g, a, by simp [bprobe, h, bseq2], hl⟩
    · exact .inr (.inl ⟨g, a, a', by simp [bprobe, h, bseq2], hl, hne⟩)
    · refine (?_ : _ ∨ _ ∨ _)
      simp only [erase]
      rw [ProdStep.probe_mk]
      cases hp : Normalize.probe b.map (BranchTerm.erase x) with
      | value a₁ =>
        rcases BranchTerm.bprobe_cases b y with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, hl, hne⟩ | hy
        · exact .inl ⟨g, a, by simp [bprobe, hx, hp, h, bseq2, BProbe.lift, BProbe.map], hl⟩
        · exact .inr (.inl ⟨g, a, a', by simp [bprobe, hx, hp, h, bseq2, BProbe.lift, BProbe.map],
            hl, hne⟩)
        · refine .inr (.inr ?_)
          simp only [bprobe, hx, hp, hy]
          rw [bseq2_lift]
      | _ =>
        refine .inr (.inr ?_)
        simp only [bprobe, hx, hp]
        exact bseq2_lift_left _ (by intro a h; cases h) _ _
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => exact .inr (.inr (by simp [bprobe, erase, Prod.L.probe, hl, BProbe.lift]))
    | some d =>
      cases hk : d.pick ars with
      | none => exact .inr (.inr (by simp [bprobe, erase, Prod.L.probe, hl, hk, BProbe.lift]))
      | some k => simpa [bprobe, erase, Prod.L.probe, hl, hk] using ih k
  | fail => exact .inr (.inr rfl)
  | hole i => exact .inr (.inr rfl)
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => simpa [bprobe, erase, Prod.L.probe, hc] using ih
      | bad => exact .inr (.inr (by simp [bprobe, erase, Prod.L.probe, hc, BProbe.lift]))
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j D' => exact .inr (.inr (by simp [bprobe, erase, Prod.L.probe, hc, BProbe.lift]))
    | atom a =>
      cases hl : b.log.lookup g with
      | none => exact .inl ⟨g, a, by simp [bprobe, hl], hl⟩
      | some a' =>
        by_cases he : a' = a
        · subst he; simpa [bprobe, erase, hl] using ih
        · exact .inr (.inl ⟨g, a, a', by simp [bprobe, hl, he], hl, he⟩)
  | cut => exact .inr (.inr rfl)

theorem bprobe_realize {σ : Valuation} {b : Branch} (hA : b.log.AllTrue σ) : ∀ t : Prod.L α β,
    (∀ p, bprobe b t = .lift p → Prod.L.probe b.map (realize σ t) = p) ∧
    (∀ g a, bprobe b t = .post g a → a.truth σ = true ∨
      Prod.L.probe b.map (realize σ t) = .fail) := by
  intro t
  induction t with
  | mk x y =>
    obtain ⟨hx1, hx2⟩ := BranchTerm.bprobe_realize (α := α) hA x
    obtain ⟨hy1, hy2⟩ := BranchTerm.bprobe_realize (α := β) hA y
    simp only [realize]
    rw [ProdStep.probe_mk]
    rcases BranchTerm.bprobe_cases b x with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, hl, hne⟩ | hx
    · refine ⟨fun p hp => ?_, fun g' a' hp => ?_⟩
      · simp [bprobe, h, bseq2] at hp; exact absurd hp.symm BProbe.lift_ne_post
      · simp [bprobe, h, bseq2] at hp
        obtain ⟨rfl, rfl⟩ := hp
        rcases hx2 _ _ h with ht | hf
        · exact .inl ht
        · exact .inr (by rw [hf]; rfl)
    · apply BProbe.realize_of_clash (g := g) (a := a)
      simp [bprobe, h, bseq2]
    · have hr := hx1 _ hx
      rw [hr]
      cases hp : Normalize.probe b.map (BranchTerm.erase x) with
      | value a₁ =>
        refine ⟨fun p h' => ?_, fun g a h' => ?_⟩
        · simp only [bprobe, hx, hp, BProbe.lift, bseq2] at h'
          obtain ⟨p', h1, rfl⟩ := BProbe.map_eq_lift h'
          rw [hy1 p' h1]; rfl
        · simp only [bprobe, hx, hp, BProbe.lift, bseq2] at h'
          rcases hy2 g a (BProbe.map_eq_post h') with ht | hf
          · exact .inl ht
          · exact .inr (by rw [hf]; rfl)
      | _ =>
        refine ⟨fun p h' => ?_, fun g a h' => ?_⟩
        · simp only [bprobe, hx, hp, BProbe.lift, bseq2] at h'
          cases p <;> simp_all [BProbe.lift, Probe.seq2]
        · simp [bprobe, hx, hp, BProbe.lift, bseq2] at h'
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none =>
      apply BProbe.realize_of_eq (q := .need (b.map.canon i) ars)
      · simp [bprobe, hl, BProbe.lift]
      · simp [realize, Prod.L.probe, hl]
    | some d =>
      cases hk : d.pick ars with
      | none =>
        apply BProbe.realize_of_eq (q := .fail)
        · simp [bprobe, hl, hk, BProbe.lift]
        · simp [realize, Prod.L.probe, hl, hk]
      | some k => simpa [bprobe, realize, Prod.L.probe, hl, hk] using ih k
  | fail => apply BProbe.realize_of_eq (q := .fail) <;> rfl
  | hole i => apply BProbe.realize_of_eq (q := Prod.L.probe b.map (.hole i)) <;> rfl
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => simpa [bprobe, realize, Prod.L.probe, hc] using ih
      | bad =>
        apply BProbe.realize_of_eq (q := .fail)
        · simp [bprobe, hc, BProbe.lift]
        · simp [realize, Prod.L.probe, hc]
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j D' =>
        apply BProbe.realize_of_eq (q := .assume j D')
        · simp [bprobe, hc, BProbe.lift]
        · simp [realize, Prod.L.probe, hc]
    | atom a =>
      cases hl : b.log.lookup g with
      | none =>
        refine ⟨fun p h => by simp [bprobe, hl] at h; exact absurd h.symm BProbe.lift_ne_post,
          fun g' a' h => ?_⟩
        simp [bprobe, hl] at h
        obtain ⟨rfl, rfl⟩ := h
        cases ht : a.truth σ
        · exact .inr (by simp [realize, ht, Prod.L.probe])
        · exact Or.inl rfl
      | some a' =>
        by_cases he : a' = a
        · subst he
          have ht : a'.truth σ = true := hA (g, a') (AtomLog.mem_of_lookup hl)
          simpa [bprobe, realize, hl, ht] using ih
        · apply BProbe.realize_of_clash (g := g) (a := a)
          simp [bprobe, hl, he]
  | cut => apply BProbe.realize_of_eq (q := .cut) <;> rfl

theorem assume_extends (b : Branch) {j : ID} {D' : DecisionMap} : ∀ {t : Prod.L α β},
    bprobe b t = .assume j D' → Extends D' b.map := by
  intro t h
  induction t with
  | mk x y =>
    simp only [bprobe] at h
    cases hx : BranchProbe.bprobe b x with
    | value a =>
      rw [hx] at h
      simp only [bseq2] at h
      exact BranchTerm.assume_extends b (map_eq_assume h)
    | assume j' D₁ =>
      rw [hx] at h
      simp only [bseq2, BProbe.assume.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact BranchTerm.assume_extends b hx
    | _ => rw [hx] at h; simp [bseq2] at h
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => simp [bprobe, hl] at h
    | some d =>
      cases hk : d.pick ars with
      | none => simp [bprobe, hl, hk] at h
      | some k => exact ih k (by simpa [bprobe, hl, hk] using h)
  | fail => simp [bprobe] at h
  | hole i =>
    simp only [bprobe] at h
    cases hr : Prod.L.probe b.map (.hole i : Prod.L α β) <;> rw [hr] at h <;>
      simp [BProbe.lift] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hole_assume_extends b hr
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => exact ih (by simpa [bprobe, hc] using h)
      | bad => simp [bprobe, hc] at h
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j' D₁ =>
        simp [bprobe, hc] at h
        obtain ⟨rfl, rfl⟩ := h
        exact checkConstraint_missing_extends hc
    | atom a =>
      cases hl : b.log.lookup g with
      | none => simp [bprobe, hl] at h
      | some a' =>
        by_cases he : a' = a
        · subst he; exact ih (by simpa [bprobe, hl] using h)
        · simp [bprobe, hl, he] at h
  | cut => simp [bprobe] at h

/-- **M1 at work.** Erasure keeps a pair good at every scope: below a choice the fields are good
at the scope the choice extends, and the fields' law at that scope is what this case uses. -/
theorem erase_good : ∀ {Γ : Scope} {t : Prod.L α β}, Good Γ t → Good Γ (erase t) := by
  intro Γ t h
  induction h with
  | mk ha hb => exact .mk (BranchTerm.erase_good ha) (BranchTerm.erase_good hb)
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | @guard Γ g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a => exact ih
  | cut => exact .cut

theorem realize_good (σ : Valuation) : ∀ {Γ : Scope} {t : Prod.L α β}, Good Γ t →
    Good Γ (realize σ t) := by
  intro Γ t h
  induction h with
  | mk ha hb => exact .mk (BranchTerm.realize_good σ ha) (BranchTerm.realize_good σ hb)
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | @guard Γ g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a =>
      simp only [realize]
      split
      · exact ih
      · exact .fail
  | cut => exact .cut

theorem erase_typed {S : TypingCtx} : ∀ {t : Prod.L α β}, Prod.L.TY S t → Prod.L.TY S (erase t) := by
  intro t h
  induction h with
  | mk ha hb => exact .mk (BranchTerm.erase_typed ha) (BranchTerm.erase_typed hb)
  | choice hc _ ih => exact .choice hc ih
  | fail => exact .fail
  | hole hs => exact .hole hs
  | @guard g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a => exact ih
  | cut => exact .cut

theorem noAtom_bprobe (b : Branch) : ∀ {t : Prod.L α β}, NoAtom t →
    bprobe b t = .lift (Prod.L.probe b.map t) := by
  intro t h
  induction h with
  | @mk x y hx hy =>
    simp only [bprobe, BranchTerm.noAtom_bprobe b hx, BranchTerm.noAtom_bprobe b hy, bseq2_lift]
    rw [ProdStep.probe_mk]
  | @choice i ars alts _ ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => simp [bprobe, Prod.L.probe, hl, BProbe.lift]
    | some d =>
      cases hk : d.pick ars with
      | none => simp [bprobe, Prod.L.probe, hl, hk, BProbe.lift]
      | some k => simpa [bprobe, Prod.L.probe, hl, hk] using ih k
  | fail => rfl
  | hole => rfl
  | @guard g bs x _ ih =>
    cases hc : checkConstraint b.map (.bind bs) with
    | ok => simpa [bprobe, Prod.L.probe, hc] using ih
    | bad => simp [bprobe, Prod.L.probe, hc, BProbe.lift]
    | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
    | missing j D' => simp [bprobe, Prod.L.probe, hc, BProbe.lift]
  | cut => rfl

theorem noAtom_semA (σ : Valuation) : ∀ {t : Prod.L α β}, NoAtom t →
    semA σ t = ProdJoint.sem σ t := by
  intro t h
  induction h with
  | mk hx hy => simp only [semA, ProdJoint.sem, BranchTerm.noAtom_semA σ hx,
      BranchTerm.noAtom_semA σ hy]
  | @choice i ars alts _ ih =>
    cases hc : choose σ i ars with
    | none => simp [semA, ProdJoint.sem, hc]
    | some k => simpa [semA, ProdJoint.sem, hc] using ih k
  | fail => rfl
  | hole => rfl
  | guard _ ih => simp only [semA, ProdJoint.sem, Constraint.gate, ih]
  | cut => rfl

/-- **G2.** `BranchTerm` for pairs over field types that have it, with the laws at every scope. -/
instance instBranchTerm : BranchTerm (Prod.L α β) (α' × β') where
  bprobe := bprobe
  erase := erase
  realize := realize
  semA := semA
  NoAtom := NoAtom
  semA_realize := semA_realize
  bprobe_cases := bprobe_cases
  bprobe_realize hA := bprobe_realize hA
  erase_good h := erase_good h
  realize_good σ _ _ h := realize_good σ h
  erase_typed h := erase_typed h
  noAtom_bprobe b _ h := noAtom_bprobe b h
  noAtom_semA σ _ h := noAtom_semA σ h
  noAtom_hole _ := .hole
  assume_extends b _ _ _ h := assume_extends b h
  guard_logged b g a x h := by
    show bprobe b (.guard g (.atom a) x) = bprobe b x; simp [bprobe, h]
  guard_fresh b g a x h := by
    show bprobe b (.guard g (.atom a) x) = _; simp [bprobe, h]
  semA_guard _ _ _ _ := rfl

/-- The search's semantic classes see the pair's own operations. -/
theorem semA_eq (σ : Valuation) (t : Prod.L α β) : BranchTerm.semA σ t = semA σ t := rfl

/-- **The joint meaning of a pair** (step P11, Fable's ruling 2b): the search's own, so that a
query with a pair result states its source theorem jointly (`Cleap.Bridge.SourceLevelA`). -/
instance instJointSem : JointSem (Prod.L α β) (α' × β') := ⟨semA⟩

/-- The search agrees with the joint meaning of a pair, by definition. -/
instance instLawfulJoint : LawfulJoint (Prod.L α β) (α' × β') := ⟨fun _ _ => rfl⟩
theorem erase_eq (t : Prod.L α β) : BranchTerm.erase t = erase t := rfl

end Ops

/-! ## M3: the bound -/

section Alts

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [AltShape α] [LawfulAlts α] [NonDet β] [Normalize β]
  [Semantics β β'] [Simulates β β'] [TermTyping β β'] [BranchTerm β β'] [AltShape β]
  [LawfulAlts β]

/-- A field hole asks for no more alternatives than the bound. -/
theorem field_hole_need_le {γ γ' : Type} [NonDet γ] [Normalize γ] [Semantics γ γ'] [Simulates γ γ']
    [TermTyping γ γ'] [BranchTerm γ γ'] [AltShape γ] [LawfulAlts γ] {A : Nat} (b : Branch) (i : ID)
    {j : ID} {ars : List Nat} (h : Normalize.probe b.map (NonDet.hole i : γ) = .need j ars) :
    ars.length ≤ A :=
  LawfulAlts.need_le (α := γ) b (t := NonDet.hole i) (AltShape.hole (L := γ) (A := A)) (by rw [field_hole_bprobe, h]; rfl)

/-- **M3.** The branch probe of a pair with the bound of step P3 asks for at most `A`
alternatives. -/
theorem bprobe_need_le {A : Nat} (b : Branch) {t : Prod.L α β} (h : Prod.L.AW A t) {j : ID}
    {ars : List Nat} (hp : bprobe b t = .need j ars) : ars.length ≤ A := by
  induction h with
  | @mk x y hx hy =>
    simp only [bprobe] at hp
    cases h1 : BranchProbe.bprobe b x with
    | value a =>
      rw [h1] at hp
      exact LawfulAlts.need_le b hy (BProbe.map_eq_need hp)
    | need j' ars' =>
      rw [h1] at hp
      simp only [bseq2, BProbe.need.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact LawfulAlts.need_le b hx h1
    | _ => rw [h1] at hp; simp [bseq2] at hp
  | @choice i ars' alts hl _ ih =>
    simp only [bprobe] at hp
    split at hp
    · cases hp; exact hl
    · split at hp
      · exact ih _ (Decision.pick_lt (by assumption)) hp
      · cases hp
  | fail => simp [bprobe] at hp
  | @hole i =>
    simp only [bprobe] at hp
    have hr := BProbe.lift_eq_need hp
    change Prod.L.resolve b.map (b.map.length + 1) i = _ at hr
    rw [Prod.L.resolve.eq_2] at hr
    split at hr
    · cases h0 : Normalize.probe b.map (NonDet.hole (ID.child 0 i) : α) with
      | value a =>
        rw [h0] at hr
        cases h1 : Normalize.probe b.map (NonDet.hole (ID.child 1 i) : β) <;>
          rw [h1] at hr <;> simp [Probe.seq2, Probe.map] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact field_hole_need_le (γ := β) b _ h1
      | need j' ars' =>
        rw [h0] at hr
        simp [Probe.seq2, Probe.map] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact field_hole_need_le (γ := α) b _ h0
      | _ => rw [h0] at hr; simp [Probe.seq2, Probe.map] at hr
    · cases hr
    · cases hr
  | @guard g c x _ ih =>
    cases c with
    | bind bs =>
      simp only [bprobe] at hp
      split at hp <;> first | exact ih hp | cases hp
    | atom a =>
      simp only [bprobe] at hp
      split at hp
      · cases hp
      · split at hp
        · exact ih hp
        · cases hp
  | cut => simp [bprobe] at hp

/-- **M3.** `LawfulAlts` for pairs. -/
instance instLawfulAlts : LawfulAlts (Prod.L α β) :=
  ⟨@fun _ b _ _ _ h hp => bprobe_need_le b h hp⟩

end Alts

/-! ## Refinement: the probe is monotone in the approximation order

What the run theorems (`KicsLean.run_witnessed_any`) ask of a lifted type beyond `BranchTerm`: a
refined term probes as its approximation, unless that one is cut. From the fields' laws, under the
owner's order (step P3, `Prod.L.Approx`). -/

section Refine

variable {α β α' β' : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α α']
  [Simulates α α'] [TermTyping α α'] [BranchTerm α α'] [LawfulBProbe α] [NonDet β] [Normalize β]
  [ApproxOrder β] [Semantics β β'] [Simulates β β'] [TermTyping β β'] [BranchTerm β β']
  [LawfulBProbe β]

theorem bprobe_approx (b : Branch) {t t' : Prod.L α β} (h : Prod.L.Approx t t') :
    bprobe b t = .cut ∨ bprobe b t' = bprobe b t := by
  induction h with
  | cut => exact .inl rfl
  | @mk x x' y y' hx hy =>
    simp only [bprobe]
    rcases LawfulBProbe.bprobe_approx (α := α) (β := α') b hx with h1 | h1
    · exact .inl (by rw [h1]; rfl)
    · rw [h1]
      cases hpx : BranchProbe.bprobe b x with
      | value a =>
        rcases LawfulBProbe.bprobe_approx (α := β) (β := β') b hy with h2 | h2
        · exact .inl (by simp only [bseq2, h2]; rfl)
        · exact .inr (by rw [h2])
      | _ => exact .inr rfl
  | @choice i ars alts alts' _ ih =>
    simp only [bprobe]
    cases hl : b.map.lookup (b.map.canon i) with
    | none => exact .inr rfl
    | some d =>
      cases hk : d.pick ars with
      | none => exact .inr (by simp only [hk])
      | some k => simpa only [hk] using ih k
  | fail => exact .inr rfl
  | hole => exact .inr rfl
  | @guard g c x x' _ ih =>
    cases c with
    | bind bs =>
      simp only [bprobe]
      cases checkConstraint b.map (.bind bs) with
      | ok => exact ih
      | _ => exact .inr rfl
    | atom a =>
      simp only [bprobe]
      cases hl : b.log.lookup g with
      | none => exact .inr rfl
      | some a' =>
        by_cases he : a' = a
        · simp only [ite_eq_left he]; exact ih
        · simp only [ite_eq_right he]; exact .inr trivial

/-- `LawfulBProbe` for pairs. -/
instance instLawfulBProbe : LawfulBProbe (Prod.L α β) :=
  ⟨fun b _ _ h => bprobe_approx b h⟩

end Refine

end Cleap.Std.ProdBranch

/-! ## Axiom pins -/

/-- info: 'Cleap.Std.ProdBranch.instBranchTerm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdBranch.instBranchTerm
/-- info: 'Cleap.Std.ProdBranch.instLawfulAlts' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdBranch.instLawfulAlts
/-- info: 'Cleap.Std.ProdBranch.instLawfulBProbe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdBranch.instLawfulBProbe
