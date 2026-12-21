import KicsLean.Proofs
theorem CleapLibraryModule.KicsLean.BoolUnifyMono.runtime : True := trivial

/-!
# KicsLean.BoolUnifyMono: `=:=` on `Bool.L` is monotone (step P3.3)

doc/TASK-P3.md, P3.3. `=:=` on `N.L` has its monotonicity lemma (`KicsLean.unify_mono`), which the
generator transports to every number-shaped connected type (`T.L.unify_mono`). The Boolean
reference had none, so no query over a Boolean-shaped type (`Bit`) that uses `=:=` got
generated refinement evidence: a gap found by P3.3 (`linkedFree`), not specific to pairs. This
module closes it with the same statement; `Cleap.Meta.Connect` names it as the Boolean
reference's lemma.
-/

namespace KicsLean

namespace Bool.L

theorem bindK_mono {b b' : Bool.L} (hb : b ⊑ᵇ b') :
    ∀ (i : ID) (bs : Binds) {k k' : UnifyK}, KMono k k' →
      Bool.L.bindK i b bs k ⊑ᵇ Bool.L.bindK i b' bs k' := by
  induction hb with
  | cut => intro _ _ _ _ _; exact .cut _
  | false => intro _ _ _ _ hk; exact hk _
  | true => intro _ _ _ _ hk; exact hk _
  | choice _ ih => intro i bs _ _ hk; exact .choice (fun u => ih u i bs hk)
  | fail => intro _ _ _ _ _; exact .fail
  | hole j =>
    intro i bs _ _ hk
    simp only [Bool.L.bindK]
    split <;> exact hk _
  | guard _ ih => intro i bs _ _ hk; exact .guard (ih i bs hk)

theorem unifyConst_mono (c : Nat) {b b' : Bool.L} (hb : b ⊑ᵇ b') :
    ∀ (bs : Binds) {k k' : UnifyK}, KMono k k' →
      Bool.L.unifyConst c b bs k ⊑ᵇ Bool.L.unifyConst c b' bs k' := by
  induction hb with
  | cut => intro _ _ _ _; exact .cut _
  | false =>
    intro bs _ _ hk
    simp only [Bool.L.unifyConst]
    split
    · exact hk _
    · exact .fail
  | true =>
    intro bs _ _ hk
    simp only [Bool.L.unifyConst]
    split
    · exact hk _
    · exact .fail
  | choice _ ih => intro bs _ _ hk; exact .choice (fun u => ih u bs hk)
  | fail => intro _ _ _ _; exact .fail
  | hole => intro _ _ _ hk; exact hk _
  | guard _ ih => intro bs _ _ hk; exact .guard (ih bs hk)

theorem unifyK_mono {a a' : Bool.L} (ha : a ⊑ᵇ a') :
    ∀ {b b' : Bool.L}, b ⊑ᵇ b' → ∀ (bs : Binds) {k k' : UnifyK}, KMono k k' →
      Bool.L.unifyK a b bs k ⊑ᵇ Bool.L.unifyK a' b' bs k' := by
  induction ha with
  | cut => intro _ _ _ _ _ _ _; exact .cut _
  | false => intro _ _ hb bs _ _ hk; exact unifyConst_mono 0 hb bs hk
  | true => intro _ _ hb bs _ _ hk; exact unifyConst_mono 1 hb bs hk
  | choice _ ih => intro _ _ hb bs _ _ hk; exact .choice (fun u => ih u hb bs hk)
  | fail => intro _ _ _ _ _ _ _; exact .fail
  | hole i => intro _ _ hb bs _ _ hk; exact bindK_mono hb i bs hk
  | guard _ ih => intro _ _ hb bs _ _ hk; exact .guard (ih hb bs hk)

/-- `=:=` on `Bool.L` takes no fuel; it is monotone in both arguments (the statement of
`KicsLean.unify_mono` for `N.L`). -/
theorem unify_mono (s : Supply) {a a' b b' : Bool.L} (ha : a ⊑ᵇ a') (hb : b ⊑ᵇ b') :
    unify s a b ⊑ᵇ unify s a' b' :=
  unifyK_mono ha hb [] (fun _ => .refl _)

end Bool.L

/-- info: 'KicsLean.Bool.L.unify_mono' does not depend on any axioms -/
#guard_msgs in #print axioms Bool.L.unify_mono

end KicsLean
