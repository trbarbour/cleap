import KicsLean.Derive

/-!
# KicsLean.DemandScoped: the demand bound's posts at every scope (step P10.1)

doc/TASK-P10.md P10.1; Fable's ruling 1 on P10 (`/mnt/project-files/p10/fable-ruling.md`).
`DemandBound` (`KicsLean.Derive`) states `posts_mem` for a term good at the empty scope. A pair's
goodness (`Cleap.Std.ProdInst.Good`) puts the alternatives of a choice above the pair at the scope
`(i, a) :: Γ`, so a field below such a choice is good only at a non-empty scope, where its
`DemandBound.posts_mem` doesn't apply. This is step P8's M1 again (there for `BranchTerm`).

`DemandBound.Scoped` is a mixin beside the class, not a second class of posts: one `posts` per
type, stated at every scope `Γ` that the valuation satisfies. `need_root` and `assume_spec` don't
mention a scope and are reused as they are. The scalar instances come from the lemmas the class
already specialised to `[]` (`N.L.posts_mem`, `Bool.L.posts_mem`); the product owner gives the pair
both instances from its fields' (`Cleap.Std.ProdDemand`), so pairs nest.
-/

namespace KicsLean

/-- **Posts on the σ-path at every scope** (P10.1): as `DemandBound.posts_mem`, for a term good at
any scope that the valuation satisfies. -/
class DemandBound.Scoped (α : Type) {β : Type} [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] [DemandBound α (β := β)] : Prop where
  posts_mem : ∀ {S : TypingCtx} {Γ : Scope} {σ : Valuation} {b : Branch} {t : α} {g : ID}
    {a : LinAtom}, Simulates.Good Γ t → ScopeSat σ Γ → b.Valid S → b.Holds S σ →
    (BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) →
    (g, a) ∈ DemandBound.posts (β := β) σ t

/-- The class's own `posts_mem` is the mixin's at the empty scope. -/
theorem DemandBound.Scoped.posts_mem_nil {α β : Type} [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] [DemandBound α (β := β)]
    [DemandBound.Scoped α (β := β)] {S : TypingCtx} {σ : Valuation} {b : Branch} {t : α}
    {g : ID} {a : LinAtom} (hG : Simulates.Good [] t) (hV : b.Valid S) (hH : b.Holds S σ)
    (h : BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) :
    (g, a) ∈ DemandBound.posts (β := β) σ t :=
  DemandBound.Scoped.posts_mem hG (fun _ _ h => nomatch h) hV hH h

instance instDemandScopedN : DemandBound.Scoped N.L where
  posts_mem hG hΓ hV hH h :=
    N.L.posts_mem (hV.ws.models hH.coherent hH.sat) hH.atoms (N.L.Good.scoped hG) hΓ h

instance instDemandScopedBool : DemandBound.Scoped Bool.L where
  posts_mem hG hΓ hV hH h :=
    Bool.L.posts_mem (hV.ws.models hH.coherent hH.sat) hH.atoms (Bool.L.Good.scoped hG) hΓ h


/-- **Transport** of the mixin to a lifted type whose branch probe is the reference's, mapped, and
whose goodness at every scope is the reference's (as `DemandBound.ofRef`, at every scope). -/
theorem DemandBound.Scoped.ofRef {α ρ β β' : Type} [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] [NonDet ρ] [Normalize ρ] [Semantics ρ β']
    [Simulates ρ β'] [TermTyping ρ β'] [BranchTerm ρ β'] [DemandBound ρ (β := β')]
    [DemandBound.Scoped ρ (β := β')] (toRef : α → ρ) (ofRef : ρ → α)
    (hb : ∀ (b : Branch) (t : α), BranchProbe.bprobe b t = (BranchProbe.bprobe b (toRef t)).map ofRef)
    (hG : ∀ {t : α}, Simulates.Good [] t → Simulates.Good [] (toRef t))
    (hGΓ : ∀ {Γ : Scope} {t : α}, Simulates.Good Γ t → Simulates.Good Γ (toRef t)) :
    @DemandBound.Scoped α β _ _ _ _ _ _ (DemandBound.ofRef toRef ofRef hb hG) :=
  @DemandBound.Scoped.mk α β _ _ _ _ _ _ (DemandBound.ofRef toRef ofRef hb hG)
    fun hg hΓ hV hH h => by
      rw [hb] at h
      exact DemandBound.Scoped.posts_mem (β := β') (hGΓ hg) hΓ hV hH (N.L.map_eq_post' h)

end KicsLean

/-- info: 'KicsLean.instDemandScopedN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.instDemandScopedN
/-- info: 'KicsLean.instDemandScopedBool' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.instDemandScopedBool
