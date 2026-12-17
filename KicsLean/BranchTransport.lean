import KicsLean.Branch
import KicsLean.Transport

/-!
# Typed and branch instances by transport (step N1)

Fable's plan after step C3d (`doc/reports/REPORT-N1.md`). A generated lifted type (the `N.L`
that `deriving Lifted` makes for a user's Peano type) gets `Normalize`, `Semantics`, `Agrees`
and `Completes` by transport across its isomorphism with a reference type (step 3i, J1;
`KicsLean.Transport`). This module adds the two classes the well-typed and branch searches need:

* `Transport.termTyping`: `TermTyping` (Z11), with the reference's type code, typed terms the terms
  whose image is typed;
* `Transport.branchTerm`: `BranchTerm` (D37), with the branch probe, erasure, realisation and
  joint meaning computed on the image.

Besides the isomorphism, the laws need `toRef` to commute with the two `NonDet` constructors
that the classes name: `hole` (Z11) and `guard` (D37). For a generated type both are `rfl`.
-/

namespace KicsLean

/-- `toRef` commutes with holes and guards. -/
structure RefHom (α ρ : Type) [NonDet α] [NonDet ρ] (I : RefMaps α ρ) : Prop where
  hole : ∀ i, I.toRef (NonDet.hole i) = NonDet.hole i
  guard : ∀ g c x, I.toRef (NonDet.guard g c x) = NonDet.guard g c (I.toRef x)

namespace Transport

variable {α ρ β β' : Type}

theorem BProbe.map_map {γ δ ε : Type} (f : γ → δ) (g : δ → ε) (p : BProbe γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  cases p <;> rfl

theorem BProbe.map_id' {γ : Type} (f : γ → γ) (hf : ∀ x, f x = x) (p : BProbe γ) :
    p.map f = p := by
  cases p <;> simp [BProbe.map, hf]

theorem Probe.map_id'' {γ : Type} (f : γ → γ) (hf : ∀ x, f x = x) (p : Probe γ) :
    p.map f = p := by
  cases p <;> simp [Probe.map, hf]

theorem BProbe.map_eq_assume {γ δ : Type} {f : γ → δ} {q : BProbe γ} {j : ID} {D' : DecisionMap}
    (h : q.map f = .assume j D') : q = .assume j D' := by
  cases q <;> simp_all [BProbe.map]

section Typed

variable [NonDet α] [NonDet ρ] [Normalize ρ] [Semantics ρ β'] [TermTyping ρ β']
  (I : RefIso α ρ) (V : ValIso β β') (H : RefHom α ρ I.toRefMaps)

/-- **`TermTyping` by transport.** A term is typed when its image is. -/
def termTyping : @TermTyping α β _ (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd) :=
  @TermTyping.mk α β _ (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd)
    (TermTyping.typeCode ρ)
    (fun S t => TermTyping.Typed S (I.toRef t))
    (fun S a => TermTyping.ValTyped S (I.toRef a))
    (fun {Γ i} h => by
      show TermTyping.Typed Γ (I.toRef (NonDet.hole i))
      rw [H.hole]; exact TermTyping.hole_typed h)
    (fun {Γ D t} hC ht => by
      show ProbeOK Γ ((Normalize.probe D (I.toRef t)).map I.ofRef)
      exact ProbeOK.map (TermTyping.probe_ok hC ht))
    (fun {Γ D t a} hC ht h => by
      have h' : Normalize.probe D (I.toRef t) = .value (I.toRef a) := probe_value I h
      exact TermTyping.probe_value hC ht h')
    (fun {Γ σ a} hs ha => by
      obtain ⟨v, hv⟩ := TermTyping.sem_value hs ha
      exact ⟨V.fwd v, by show (Semantics.sem σ (I.toRef a)).map V.fwd = _; rw [hv]; rfl⟩)
    (fun {g} hg => by
      obtain ⟨v, hv⟩ := TermTyping.decode_wellTyped (α := ρ) hg
      exact ⟨V.fwd v, by show (Semantics.decode ρ g).map V.fwd = _; rw [hv]; rfl⟩)

end Typed

section Branch

variable [NonDet α] [NonDet ρ] [Normalize ρ] [Semantics ρ β'] [Agrees ρ β'] [Completes ρ β']
  [TermTyping ρ β'] [BranchTerm ρ β']
  (I : RefIso α ρ) (V : ValIso β β') (H : RefHom α ρ I.toRefMaps)

/-- **`BranchTerm` by transport.** Probe, erase, realise and read the image. -/
def branchTerm :
    @BranchTerm α β _ (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd) (agrees I V)
      (completes I V) (termTyping I V H) :=
  @BranchTerm.mk α β _ (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd) (agrees I V)
    (completes I V) (termTyping I V H)
    (fun b t => (BranchTerm.bprobe b (I.toRef t)).map I.ofRef)
    (fun t => I.ofRef (BranchTerm.erase (I.toRef t)))
    (fun σ t => I.ofRef (BranchTerm.realize σ (I.toRef t)))
    (fun σ t => (BranchTerm.semA σ (I.toRef t)).map V.fwd)
    (fun t => BranchTerm.NoAtom (I.toRef t))
    -- semA_realize
    (fun σ t => by
      try dsimp only
      show _ = (Semantics.sem σ (I.toRef (I.ofRef _))).map V.fwd
      rw [I.to_of, BranchTerm.semA_realize])
    -- bprobe_cases
    (fun b t => by
      try dsimp only
      rcases BranchTerm.bprobe_cases b (I.toRef t) with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, hl, hne⟩ | h
      · exact .inl ⟨g, a, by rw [h]; rfl, hl⟩
      · exact .inr (.inl ⟨g, a, a', by rw [h]; rfl, hl, hne⟩)
      · refine .inr (.inr ?_)
        show (BranchTerm.bprobe b (I.toRef t)).map I.ofRef =
          BProbe.lift ((Normalize.probe b.map (I.toRef (I.ofRef _))).map I.ofRef)
        rw [h, I.to_of, BProbe.lift_map])
    -- bprobe_realize
    (fun {σ b} hA t => by
      try dsimp only
      obtain ⟨h1, h2⟩ := BranchTerm.bprobe_realize (α := ρ) hA (I.toRef t)
      refine ⟨fun p hp => ?_, fun g a hp => ?_⟩
      · obtain ⟨p', hp', rfl⟩ := BProbe.map_eq_lift hp
        show (Normalize.probe b.map (I.toRef (I.ofRef _))).map I.ofRef = _
        rw [I.to_of, h1 p' hp']
      · have hp' : BranchTerm.bprobe b (I.toRef t) = .post g a := BProbe.map_eq_post hp
        rcases h2 g a hp' with h | h
        · exact .inl h
        · refine .inr ?_
          show (Normalize.probe b.map (I.toRef (I.ofRef _))).map I.ofRef = _
          rw [I.to_of, h]; rfl)
    -- erase_good
    (fun {t} h => by
      try dsimp only
      show Completes.Good (I.toRef (I.ofRef _))
      rw [I.to_of]; exact BranchTerm.erase_good h)
    -- realize_good
    (fun σ {t} h => by
      try dsimp only
      show Completes.Good (I.toRef (I.ofRef _))
      rw [I.to_of]; exact BranchTerm.realize_good σ h)
    -- erase_typed
    (fun {S t} h => by
      try dsimp only
      show TermTyping.Typed S (I.toRef (I.ofRef _))
      rw [I.to_of]; exact BranchTerm.erase_typed h)
    -- noAtom_bprobe
    (fun b {t} h => by
      try dsimp only
      show (BranchTerm.bprobe b (I.toRef t)).map I.ofRef = BProbe.lift ((Normalize.probe b.map
        (I.toRef t)).map I.ofRef)
      rw [BranchTerm.noAtom_bprobe b h, BProbe.lift_map])
    -- noAtom_semA
    (fun σ {t} h => by
      try dsimp only
      show _ = (Semantics.sem σ (I.toRef t)).map V.fwd
      rw [BranchTerm.noAtom_semA σ h])
    -- assume_extends
    (fun b {j D' t} h => by
      try dsimp only
      have h' : BranchTerm.bprobe b (I.toRef t) = .assume j D' := BProbe.map_eq_assume h
      exact BranchTerm.assume_extends b h')
    -- guard_logged
    (fun b {g a} x h => by
      try dsimp only
      show (BranchTerm.bprobe b (I.toRef (NonDet.guard g (.atom a) x))).map I.ofRef =
        (BranchTerm.bprobe b (I.toRef x)).map I.ofRef
      rw [H.guard, BranchTerm.guard_logged b _ h])
    -- guard_fresh
    (fun b {g a} x h => by
      try dsimp only
      show (BranchTerm.bprobe b (I.toRef (NonDet.guard g (.atom a) x))).map I.ofRef = _
      rw [H.guard, BranchTerm.guard_fresh b _ h]; rfl)
    -- semA_guard
    (fun σ g a x => by
      try dsimp only
      show (BranchTerm.semA σ (I.toRef (NonDet.guard g (.atom a) x))).map V.fwd =
        if a.truth σ then (BranchTerm.semA σ (I.toRef x)).map V.fwd else .fail
      rw [H.guard, BranchTerm.semA_guard]
      cases a.truth σ <;> rfl)

end Branch

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Transport.termTyping' depends on axioms: [propext] -/
#guard_msgs in #print axioms termTyping
/-- info: 'KicsLean.Transport.branchTerm' depends on axioms: [propext] -/
#guard_msgs in #print axioms branchTerm

end Transport

end KicsLean
