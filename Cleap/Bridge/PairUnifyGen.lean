import Cleap.Bridge.PairUnify
import Cleap.Bridge.PairRecGen
import Cleap.Bridge.PairChecked

/-!
# Cleap.Bridge.PairUnifyGen: `=:=` beside an atom, paired from the rules (V2.3: T6, V6, V8)

doc/TASK-V2.md. `t6` binds two unknowns, constrains them with a bind guard `x =:= succ y` and
an atom `x ≤ 2`, and returns `y`:

* **T6** (`t6_answers`): its joint answers are exactly `0` and `1`.
* **V6** (`t6_paired`): the joint pairing with `source% t6`, from the rules (`Snd.unify`,
  `Cmp.unify` beside `Snd.atom`, `Cmp.atom`), through `paired_ofFT`: soundness is asked only
  under well-typed valuations, which give the bind guard's operand a number.
* **V8** (`t6M_unpaired`): the mutant that drops the bind guard and keeps the atom answers `2`,
  which `t6` does not observe, so it is not paired with `t6`'s source.
* **V4** (`sumTwo_pairedA`): `sumTo` at target 2 (`Milestone.sumTwo`, `x + y =:= 2`), whose
  bind guard reads a recursion, paired with `sumToT 2` from the rules.
-/

namespace Cleap.Bridge.PairUnifyGen

open Cleap.Source (Obs Val Tm Total Derives Env Var Le)
open KicsLean (Valuation Coherent ID)
open Cleap.Std (N)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete PairCompleteF PairUnify
open Cleap.Bridge.AtomPairedGen (s₀ hl)

@[logic] def t6 : N := let x : N := free; let y : N := free; (x =:= N.succ y) &> atom!(x ≤ 2) &> y

theorem t6_toRef (n : Nat) : (t6.L n s₀).toRef =
    KicsLean.ensure.L n (KicsLean.unify (Cleap.Supply.site 2 s₀) (hl 0) (.succ (hl 1)))
      (KicsLean.ensure.L n (KicsLean.linAtom (Cleap.Supply.site 3 s₀) .le [(1, hl 0)] (-2)) (hl 1)) := by
  simp only [t6.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef,
    Cleap.Tests.Milestone.unify_eq]
  rfl

theorem t6_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ)
    (hw : KicsLean.WellTypedValuation t6.ctx σ) :
    Snd σ .nil (source% t6) (t6.L n s₀).toRef := by
  rw [t6_toRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free (Snd.let_ (t₁ := hl 1) Snd.free
    (Snd.unify hσ .hole (.succ .hole) (natHoles_hole hw (by decide)).decOK
      (Snd.var (by rfl)) (Snd.succ (Snd.var (by rfl)))
      (Snd.atom (rel := .le) (.cons ⟨rfl, by rfl⟩ .nil) (Snd.var (by rfl)))))

theorem t6_cmp (n : Nat) : Cmp t6.ctx [] .nil (source% t6) (t6.L n s₀).toRef := by
  rw [t6_toRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.let_ [[1]] (Cmp.free (p := [1]) rfl (by decide)) (.hole (by decide))
      (Cmp.unify (Cmp.var (.there .here)) (Cmp.succ (Cmp.var .here))
        (Cmp.atom (Cmp.var .here)) (fun _ => .hole (by decide)) (fun _ => .succ (.hole (by decide)))
        .hole (.succ .hole)))

theorem t6_paired : AtomPaired.SourceLevelA t6.ctx (source% t6) AtomPaired.encNat
    fun n s => (t6.L n s).toRef :=
  paired_ofFT (fun n σ hσ hw => t6_snd n σ hσ hw)
    (Cmp.toF (T := fun n => (t6.L n KicsLean.Supply.root).toRef) (t6_cmp 0))
    (by natOnly_tac t6.ctx t6.ctxR)

/-- `t6`'s observations: `y` with `x = y + 1 ≤ 2`. -/
theorem t6_obs_le {b : Nat} (h : Obs (source% t6) (Val.ofNat b)) : b ≤ 1 := by
  obtain ⟨hb, h⟩ := h
  obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
  obtain ⟨u', -, h⟩ := Derives.let_iff.mp h
  rcases Derives.guard_iff.mp h with e | ⟨hc, h⟩
  · cases b <;> cases e
  rcases Derives.guard_iff.mp h with e | ⟨ha, hv⟩
  · cases b <;> cases e
  obtain ⟨w, hw, d₁, d₂⟩ := Derives.eq_one_iff.mp hc
  have hu' : u' = Val.ofNat b := (hb.le_eq (Derives.var_iff.mp hv)).symm
  rcases Derives.succ_iff.mp d₂ with rfl | ⟨w', rfl, d₃⟩
  · cases hw
  have hw' : Total w' := by cases hw; assumption
  have d₂' := Derives.var_iff.mp d₃
  have e' : w' = Val.ofNat b := by rw [← hu']; exact hw'.le_eq d₂'
  subst e'
  have hu : u = Val.ofNat (b + 1) := (hw.le_eq (Derives.var_iff.mp d₁)).symm
  subst hu hu'
  rcases Derives.atom_iff.mp ha with e | ⟨-, s, hs, ht⟩
  · cases e
  simp only [Cleap.Source.linVal, Env.get, PairSound.num?_ofNat] at hs
  cases hs
  simp only [Cleap.Source.Rel.test, decide_eq_true_eq] at ht
  have e1 : (Int.ofNat 1) = 1 := rfl
  rw [e1, Int.one_mul] at ht
  omega

theorem t6_obs {b : Nat} (hb : b ≤ 1) : Obs (source% t6) (Val.ofNat b) := by
  refine ⟨Total.ofNat b, .let_ (u := Val.ofNat (b + 1)) .free (.let_ (u := Val.ofNat b) .free
    (.guard (.eq (w := Val.ofNat (b + 1)) (Total.ofNat _) (.var (Le.refl _))
      (.succ (.var (Le.refl _)))) (.guard ?_ (.var (Le.refl _)))))⟩
  refine Derives.atom_iff.mpr (.inr ⟨rfl, b + 1, ?_, ?_⟩)
  · simp only [Cleap.Source.linVal, Env.get, PairSound.num?_ofNat]
    have e1 : (Int.ofNat 1) = 1 := rfl
    rw [e1, Int.one_mul, Int.add_zero]; rfl
  · simp only [Cleap.Source.Rel.test, decide_eq_true_eq]; omega

/-- **T6, the answers of `=:=` beside an atom**: exactly `0` and `1`. -/
theorem t6_answers {b : Nat} :
    KicsLean.answersA t6.ctx (fun n s => (t6.L n s).toRef) b ↔ b ≤ 1 := by
  have h := t6_paired b
  rw [PairComplete.encNat_eq] at h
  exact ⟨fun ha => t6_obs_le (h.mpr ha), fun hb => h.mp (t6_obs hb)⟩

/-! ## V8: the mutant that drops the bind guard and keeps the atom -/

@[logic] def t6M : N := let x : N := free; let y : N := free; atom!(x ≤ 2) &> y

theorem t6M_cmp (n : Nat) : Cmp t6M.ctx [] .nil (source% t6M) (t6M.L n s₀).toRef := by
  simp only [t6M.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.let_ [[1]] (Cmp.free (p := [1]) rfl (by decide)) (.hole (by decide))
      (Cmp.atom (Cmp.var .here)))

/-- The mutant answers `2` (`x = 0`, `y = 2`). -/
theorem t6M_answers_two : KicsLean.answersA t6M.ctx (fun n s => (t6M.L n s).toRef) 2 := by
  refine PairComplete.answersA_complete (P := fun n s => (t6M.L n s).toRef) (n := 0) (t6M_cmp 0)
    (by natOnly_tac t6M.ctx t6M.ctxR) ⟨Total.ofNat 2, .let_ (u := Val.ofNat 0) .free
      (.let_ (u := Val.ofNat 2) .free
        (.guard (Derives.atom_iff.mpr (.inr ⟨rfl, 0, rfl, rfl⟩)) (.var (x := .here) (Le.refl _))))⟩

/-- **V8.** Dropping the bind guard while keeping the atom breaks the pairing with `t6`'s
source: the mutant answers `2`, which `t6` does not observe. -/
theorem t6M_unpaired : ¬ AtomPaired.SourceLevelA t6M.ctx (source% t6) AtomPaired.encNat
    fun n s => (t6M.L n s).toRef := fun h => by
  have h2 := h 2
  rw [PairComplete.encNat_eq] at h2
  exact absurd (t6_obs_le (h2.mpr t6M_answers_two)) (by decide)

/-! ## V4: `sumTo` (target 2) paired from the rules

The bind guard's left operand is `add x y`, a recursion whose term depends on the fuel
(`CmpF.unifyL`); the right operand is the literal `2`, which decodes under every valuation, so
soundness needs no typing (`Snd.unifyR`). -/

section SumTo

open KicsLean.N.L (NoAtom)
open PairRec PairRecGen

theorem NoAtom.recG {k : KicsLean.N.L → KicsLean.N.L} {z : KicsLean.N.L}
    {st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hk : ∀ y, NoAtom y → NoAtom (k y))
    (hz : NoAtom z) (hst : ∀ p q, NoAtom p → NoAtom q → NoAtom (st p q)) :
    ∀ {x : KicsLean.N.L}, NoAtom x → NoAtom (recG k z st x)
  | _, .zero => hz
  | _, .succ hp => hst _ _ hp (NoAtom.recG hk hz hst hp)
  | _, .choice ha => .choice fun j => NoAtom.recG hk hz hst (ha j)
  | _, .fail => .fail
  | _, .hole => .choice fun
      | 0 => hk _ .zero
      | 1 => hk _ (.succ .hole)
      | _ + 2 => .fail
  | _, .guard h => .guard (NoAtom.recG hk hz hst h)
  | _, .cut => .cut

theorem NoAtom.recL {tz : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hzs : ∀ n, NoAtom (tz n))
    (hfs : ∀ n p q, NoAtom p → NoAtom q → NoAtom (st n p q)) :
    ∀ (n : Nat) {x : KicsLean.N.L}, NoAtom x → NoAtom (recL tz st n x)
  | 0, _, h => NoAtom.recG (fun _ _ => .cut) (hzs 0) (hfs 0) h
  | n + 1, _, h => NoAtom.recG (fun _ hy => NoAtom.recL hzs hfs n hy) (hzs _) (hfs _) h

theorem NoAtom.addR (n : Nat) {p q : KicsLean.N.L} (hp : NoAtom p) (hq : NoAtom q) :
    NoAtom (addR n p q) :=
  NoAtom.recL (fun _ => hq) (fun _ _ _ _ h => .succ h) n hp


theorem sumTwo_toRef (n : Nat) : (Cleap.Tests.Milestone.sumTwo.L n s₀).toRef =
    KicsLean.ensure.L n (KicsLean.unify (Cleap.Supply.site 2 s₀) (addR n (hl 0) (hl 1))
      (.succ (.succ .zero))) (hl 0) := by
  simp only [Cleap.Tests.Milestone.sumTwo.L, Cleap.Tests.Milestone.toRef_hom.ensure_L,
    _root_.Bool.L.toRef_ofRef, Cleap.Tests.Milestone.unify_eq, add_toRef]
  rfl

theorem sumTwo_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (Cleap.Source.Recursion.sumToT (Val.ofNat 2))
      (Cleap.Tests.Milestone.sumTwo.L n s₀).toRef := by
  rw [sumTwo_toRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free (Snd.let_ (t₁ := hl 1) Snd.free
    (Snd.unifyR hσ (NoAtom.addR n .hole .hole) (.succ (.succ .zero))
      (NatHoles.succ (.succ .zero)).decOK (add_snd hσ n (hl 0) (hl 1))
      (Snd.succ (Snd.succ Snd.nzero)) (Snd.var (by rfl))))

theorem sumTwo_cmpF : CmpF Cleap.Tests.Milestone.sumTwo.ctx [] .nil
    (Cleap.Source.Recursion.sumToT (Val.ofNat 2))
    fun n => (Cleap.Tests.Milestone.sumTwo.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (Cleap.Tests.Milestone.sumTwo.L n KicsLean.Supply.root).toRef) =
      fun n => KicsLean.ensure.L n (KicsLean.unify (Cleap.Supply.site 2 s₀) (addR n (hl 0) (hl 1))
        (.succ (.succ .zero))) (hl 0) := funext sumTwo_toRef
  rw [e]
  exact PairChecked.CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (PairChecked.CmpF.let_ [[1]] (Cmp.free (p := [1]) rfl (by decide)) (.hole (by decide))
      (CmpF.unifyL (add_cmpF (hl 0) (hl 1)) (Cmp.succ (Cmp.succ Cmp.nzero))
        (Cmp.var (.there .here))
        (fun _ k => Supp.addR k (.hole (by decide)) (.hole (by decide)))
        (fun _ => .succ (.succ .zero)) (fun k => NoAtom.addR k .hole .hole) (.succ (.succ .zero))))

theorem sumTwo_pairedA : AtomPaired.SourceLevelA Cleap.Tests.Milestone.sumTwo.ctx
    (Cleap.Source.Recursion.sumToT (Val.ofNat 2)) AtomPaired.encNat
    fun n s => (Cleap.Tests.Milestone.sumTwo.L n s).toRef :=
  paired_ofFT (fun n σ hσ _ => sumTwo_snd n σ hσ) sumTwo_cmpF
    (by natOnly_tac Cleap.Tests.Milestone.sumTwo.ctx Cleap.Tests.Milestone.sumTwo.ctxR)

end SumTo

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairUnifyGen.t6_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_paired
/-- info: 'Cleap.Bridge.PairUnifyGen.t6_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_answers
/-- info: 'Cleap.Bridge.PairUnifyGen.t6M_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M_unpaired
/-- info: 'Cleap.Bridge.PairUnifyGen.sumTwo_pairedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTwo_pairedA

end Cleap.Bridge.PairUnifyGen
