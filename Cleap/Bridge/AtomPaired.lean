import Cleap.Tests.AtomSurface
import Cleap.Bridge.Statement
import Cleap.Bridge.Extract

/-!
# Cleap.Bridge.AtomPaired: atoms paired with the source (step C3d, part 2)

Fable's design review before C3d (`doc/reports/REPORT-C3d.md`).

* `SourceLevelA`: the source observes exactly the encoded answers of the **joint** denotation
  `KicsLean.answersA` (atoms read by their truth). `SourceLevelRaw` is stated over `answersRaw`, which
  reads an atom guard as a cut, so it cannot hold of a program with atoms.
* **X1.** `source% twoGuards` is the source term with two atoms, by `rfl`.
* **Pairing.** Astra's two branches `(atom!(x ≤ 0) &> x) <|> (atom!(x = 1) &> succ (succ x))`:
  the source observes exactly 0 and 3 (`two_obs`), the program answers exactly 0 and 3 under the
  joint denotation (`two_answersA`), so `SourceLevelA` holds (`two_paired`). The two truth rules,
  `linVal` and `Rel.test` in the source and `LinAtom.truth` in the runtime, are written
  independently and meet only here.
* **Mutants.** The same program with the relation flipped (`≤` read as `≥`) answers 1 at the
  first branch, which the source excludes: no pairing holds for it (`flipped_unpaired`).
-/

namespace Cleap.Bridge.AtomPaired

open Cleap.Source (Obs Val Ty Tm Total Derives Env Le Var Rel linVal)
open KicsLean (Valuation Coherent WellTypedValuation TypingCtx answersA choose)
open Cleap.Tests.AtomSurface

/-- **Capability `source`, joint.** `e` observes exactly the encoded answers of `P` under the
joint denotation. -/
def SourceLevelA {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
    [KicsLean.Agrees α β] [KicsLean.Completes α β] [KicsLean.TermTyping α β]
    [KicsLean.BranchTerm α β] {a : Ty} (S : TypingCtx) (e : Tm [] a) (enc : β → Val a)
    (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ answersA S P b

/-! ## Numbers in the source -/

/-- The source value of a natural number. -/
def encNat : Nat → Val .nat
  | 0 => .nzero
  | n + 1 => .succ (encNat n)

theorem encNat_total : ∀ n, Total (encNat n)
  | 0 => .nzero
  | n + 1 => .succ (encNat_total n)

theorem encNat_injective : ∀ {m n : Nat}, encNat m = encNat n → m = n
  | 0, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg (· + 1) (encNat_injective (Val.succ.inj h))
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h

theorem num_encNat : ∀ {u : Val .nat} {n : Nat}, u.num? = some n → u = encNat n
  | .bot, _, h => nomatch h
  | .nzero, n, h => by cases h; rfl
  | .succ u, n, h => by
    simp only [Val.num?] at h
    cases hu : u.num? with
    | none => rw [hu] at h; cases h
    | some m =>
      rw [hu] at h; cases h
      rw [num_encNat hu]; rfl

theorem encNat_num : ∀ n, (encNat n).num? = some n
  | 0 => rfl
  | n + 1 => by simp only [encNat, Val.num?, encNat_num n]; rfl

/-- One term with coefficient 1 over the innermost variable. -/
theorem lin1 (u : Val .nat) (s : Int) :
    linVal (Env.cons u .nil) [(1, Var.here)] = some s ↔ ∃ n : Nat, u.num? = some n ∧ s = n := by
  simp only [linVal, Env.get]
  cases u.num? with
  | none => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | some n =>
    simp only [Option.some.injEq]
    constructor
    · intro h; exact ⟨n, rfl, by omega⟩
    · rintro ⟨m, hm, rfl⟩; cases hm; omega

/-! ## X1 -/

/-- The source term of Astra's two branches. -/
def twoT : Tm [] .nat :=
  .let_ .free (.choice (.guard (.atom .le [(1, .here)] 0) (.var .here))
    (.guard (.atom .eq [(1, .here)] (-1)) (.succ (.succ (.var .here)))))

theorem x1_two : source% twoGuards = twoT := rfl

/-! ## The source side -/

/-- **The source observes exactly 0 and 3.** -/
theorem two_obs (b : Nat) : Obs twoT (encNat b) ↔ b = 0 ∨ b = 3 := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
    rcases Derives.choice_iff.mp hb with h | h
    · rcases Derives.guard_iff.mp h with h | ⟨ha, hv⟩
      · exact absurd h ht.ne_bot
      · obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
        obtain ⟨n, hn, rfl⟩ := (lin1 u s).mp hs
        have hn0 : n = 0 := by have := of_decide_eq_true hr; omega
        subst hn0
        have hu := num_encNat hn
        have := ht.le_eq (Derives.var_iff.mp hv)
        exact .inl (encNat_injective (this.trans hu))
    · rcases Derives.guard_iff.mp h with h | ⟨ha, hv⟩
      · exact absurd h ht.ne_bot
      · obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
        obtain ⟨n, hn, rfl⟩ := (lin1 u s).mp hs
        have hn1 : n = 1 := by have := of_decide_eq_true hr; omega
        subst hn1
        have hu := num_encNat hn
        match b, ht, hv with
        | 0, _, hv => rcases Derives.succ_iff.mp hv with h | ⟨_, h, _⟩ <;> cases h
        | 1, _, hv =>
          rcases Derives.succ_iff.mp hv with h | ⟨_, h, h'⟩
          · cases h
          · cases h
            rcases Derives.succ_iff.mp h' with h | ⟨_, h, _⟩ <;> cases h
        | b + 2, ht, hv =>
          have hv' := Derives.succ_succ_iff.mp (Derives.succ_succ_iff.mp hv)
          have ht' : Total (encNat b) := encNat_total b
          have := ht'.le_eq (Derives.var_iff.mp hv')
          have hb := encNat_injective (this.trans hu)
          exact .inr (by omega)
  · rintro (rfl | rfl)
    · refine ⟨encNat_total 0, .let_ (u := encNat 0) .free (.choiceL (.guard ?_ (.var (Le.refl _))))⟩
      exact .atom (s := 0) rfl rfl
    · refine ⟨encNat_total 3, .let_ (u := encNat 1) .free (.choiceR (.guard ?_
        (.succ (.succ (.var (Le.refl _))))))⟩
      exact .atom (s := 1) rfl rfl

/-! ## The target side -/

/-- The program, read in the reference. -/
def twoP : KicsLean.Program KicsLean.N.L := fun n s => (twoGuards.L n s).toRef

/-- **The generated typing context** (step N1): `x` (path `[0]`) is a number, the program choice
(path `[3]`) a branch site, and no other root has a type code. -/
theorem ctx_two : twoGuards.ctx [0] = some (.data .nat) ∧ twoGuards.ctx [3] = some .branch ∧
    twoGuards.ctx [1] = none ∧ twoGuards.ctx [2] = none := ⟨rfl, rfl, rfl, rfl⟩

/-- The only data root of the generated context is `x`, a number. -/
theorem ctx_data {p : List Nat} {s : KicsLean.TypeCode}
    (h : twoGuards.ctx p = some (.data s)) : p = [0] ∧ s = .nat := by
  have hp : p = p.reverse.reverse := (List.reverse_reverse p).symm
  simp only [twoGuards.ctx] at h
  generalize p.reverse = q at h hp
  subst hp
  unfold twoGuards.ctxR at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
    · cases h

/-- `x` is `n`, the program choice picks branch `c`, every other root is zero. -/
def σT (n c : Nat) : Valuation :=
  val fun p => if p = [0] then gn n else if p = [3] then .app c [] else gn 0

theorem coherent_val (r : List Nat → KicsLean.GTerm) : Coherent (val r) := by
  intro i t h
  show _ = ((val r i).args[t]?).getD (gn 0)
  rw [List.getElem?_eq_getElem]
  rfl

theorem matchesTypeCode_gn : ∀ m, KicsLean.matchesTypeCode .nat (gn m) = true
  | 0 => rfl
  | m + 1 => matchesTypeCode_gn m

theorem typeCodeOf_two : ∀ (i : KicsLean.ID) (s : KicsLean.TypeCode), KicsLean.typeCodeOf twoGuards.ctx i = some s →
    s = .nat ∧ ∀ n c, ∃ m, σT n c i = gn m
  | .prog p, s, h => by
    have hd : twoGuards.ctx p = some (.data s) := by
      revert h; simp only [KicsLean.typeCodeOf]; split
      · intro h; cases h; assumption
      · intro h; cases h
    obtain ⟨rfl, rfl⟩ := ctx_data hd
    exact ⟨rfl, fun n _ => ⟨n, rfl⟩⟩
  | .arg t i, s, h => by
    rw [KicsLean.typeCodeOf_arg] at h
    cases hi : KicsLean.typeCodeOf twoGuards.ctx i with
    | none => rw [hi] at h; cases h
    | some s0 =>
      rw [hi] at h
      obtain ⟨rfl, hm⟩ := typeCodeOf_two i s0 hi
      cases t with
      | zero =>
        cases h
        refine ⟨rfl, fun n c => ?_⟩
        obtain ⟨m, hm⟩ := hm n c
        show ∃ m', ((σT n c i).args[0]?).getD (gn 0) = gn m'
        rw [hm]
        cases m with
        | zero => exact ⟨0, rfl⟩
        | succ m => exact ⟨m, rfl⟩
      | succ t => cases h

theorem wellTyped_σT (n c : Nat) : WellTypedValuation twoGuards.ctx (σT n c) := by
  intro i s h
  obtain ⟨rfl, hm⟩ := typeCodeOf_two i s h
  obtain ⟨m, hm⟩ := hm n c
  rw [hm]; exact matchesTypeCode_gn m

/-- The program's meaning, by the branch its choice takes. -/
theorem twoP_semA (n : Nat) (σ : Valuation) : KicsLean.N.L.semA σ (twoP n KicsLean.Supply.root) =
    match choose σ (.prog [3]) [0, 0] with
    | some 0 => KicsLean.N.L.semA σ (KicsLean.ensure.L n
        (KicsLean.linAtom (Cleap.Supply.site 1 KicsLean.Supply.root) .le [(1, .hole (.prog [0]))] 0)
        (.hole (.prog [0])))
    | some 1 => KicsLean.N.L.semA σ (KicsLean.ensure.L n
        (KicsLean.linAtom (Cleap.Supply.site 2 KicsLean.Supply.root) .eq [(1, .hole (.prog [0]))] (-1))
        (.succ (.succ (.hole (.prog [0])))))
    | _ => .fail := by
  simp only [twoP, twoGuards.L, Cleap.choice2, Cleap.Tests.Milestone.toRef_hom.choice]
  have hc : ∀ (i : KicsLean.ID) (ars : List Nat) (alts : Nat → KicsLean.N.L),
      KicsLean.N.L.semA σ (KicsLean.NonDet.choice i ars alts) =
        match choose σ i ars with
        | some k => KicsLean.N.L.semA σ (alts k)
        | none => .fail := by
    intro i ars alts
    simp only [KicsLean.NonDet.choice, KicsLean.N.L.semA]
    cases choose σ i ars <;> rfl
  rw [hc]
  have h3 : Cleap.Supply.idAt 3 KicsLean.Supply.root = .prog [3] := rfl
  rw [h3]
  rcases choose σ (.prog [3]) [0, 0] with _ | _ | _ | k
  · rfl
  · simp only [Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]; rfl
  · simp only [Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]; rfl
  · show KicsLean.N.L.semA σ KicsLean.NonDet.fail = _; rfl

/-- One guarded branch: its value is `x`'s, with `x` satisfying the atom. -/
theorem branch_value {σ : Valuation} {n : Nat} {s : KicsLean.Supply} {rel : KicsLean.LinRel}
    {k : Int} {body : KicsLean.N.L} {v : Nat}
    (h : KicsLean.N.L.semA σ (KicsLean.ensure.L n
      (KicsLean.linAtom s rel [(1, .hole (.prog [0]))] k) body) = .value v) :
    ∃ m : Nat, KicsLean.N.L.decode (σ (.prog [0])) = some m ∧
      KicsLean.LinAtom.relHolds rel (m + k) = true ∧ KicsLean.N.L.semA σ body = .value v := by
  rw [KicsLean.ensureL_semA σ n body (KicsLean.linAtom_holeFree s rel _ k)] at h
  cases ha : KicsLean.Bool.L.semA σ (KicsLean.linAtom s rel [(1, .hole (.prog [0]))] k) with
  | value t =>
    rw [ha] at h
    obtain ⟨rfl, w, hw, hr⟩ := (KicsLean.linAtom_semA σ s rel _ k t).mp ha
    simp only at h
    simp only [KicsLean.opsVal, KicsLean.N.L.semA] at hw
    cases hd : KicsLean.N.L.decode (σ (.prog [0])) with
    | none => rw [hd] at hw; cases hw
    | some m =>
      rw [hd] at hw
      simp only [KicsLean.Sem.ofOption, Option.some.injEq] at hw
      refine ⟨m, rfl, ?_, h⟩
      rw [← hw] at hr
      simpa using hr
  | fail => rw [ha] at h; cases h
  | cut => rw [ha] at h; cases h

/-- **Exactness for every valuation** (the tagged form of `two_exact`, which checks a grid): the
program gives a value only on the first branch with `x = 0`, returning 0, or on the second with
`x = 1`, returning 3. The crossed assignments give nothing. -/
theorem two_exact_all (n : Nat) (σ : Valuation) (v : Nat)
    (h : KicsLean.N.L.semA σ (twoP n KicsLean.Supply.root) = .value v) :
    ∃ m : Nat, KicsLean.N.L.decode (σ (.prog [0])) = some m ∧
      ((choose σ (.prog [3]) [0, 0] = some 0 ∧ m = 0 ∧ v = 0) ∨
        (choose σ (.prog [3]) [0, 0] = some 1 ∧ m = 1 ∧ v = 3)) := by
  rw [twoP_semA] at h
  rcases hq : choose σ (.prog [3]) [0, 0] with _ | _ | _ | q
  · rw [hq] at h; cases h
  · rw [hq] at h
    obtain ⟨m, hd, hr, hv⟩ := branch_value h
    have hr' := of_decide_eq_true hr
    simp only [KicsLean.N.L.semA, hd, KicsLean.Sem.ofOption, KicsLean.Sem.value.injEq] at hv
    exact ⟨m, hd, .inl ⟨rfl, by omega, by omega⟩⟩
  · rw [hq] at h
    obtain ⟨m, hd, hr, hv⟩ := branch_value h
    have hr' := of_decide_eq_true hr
    simp only [KicsLean.N.L.semA, hd, KicsLean.Sem.ofOption, KicsLean.Sem.map] at hv
    simp at hv
    exact ⟨m, hd, .inr ⟨rfl, by omega, by omega⟩⟩
  · rw [hq] at h; cases h

/-- **The program answers exactly 0 and 3 under the joint denotation.** -/
theorem two_answersA (b : Nat) : answersA twoGuards.ctx twoP b ↔ b = 0 ∨ b = 3 := by
  constructor
  · rintro ⟨n, σ, -, -, h⟩
    change KicsLean.N.L.semA σ (twoP n KicsLean.Supply.root) = .value b at h
    rw [twoP_semA] at h
    rcases hq : choose σ (.prog [3]) [0, 0] with _ | _ | _ | q
    · rw [hq] at h; cases h
    · rw [hq] at h
      obtain ⟨m, hd, hr, hv⟩ := branch_value h
      have hr' := of_decide_eq_true hr
      simp only [KicsLean.N.L.semA, hd, KicsLean.Sem.ofOption, KicsLean.Sem.value.injEq] at hv
      omega
    · rw [hq] at h
      obtain ⟨m, hd, hr, hv⟩ := branch_value h
      have hr' := of_decide_eq_true hr
      simp only [KicsLean.N.L.semA, hd, KicsLean.Sem.ofOption, KicsLean.Sem.map] at hv
      simp at hv
      omega
    · rw [hq] at h; cases h
  · rintro (rfl | rfl)
    · exact ⟨3, σT 0 0, coherent_val _, wellTyped_σT 0 0, by decide +kernel⟩
    · exact ⟨3, σT 1 1, coherent_val _, wellTyped_σT 1 1, by decide +kernel⟩

/-- **The pairing holds**: the source observes exactly the joint answers of the program. -/
theorem two_paired : SourceLevelA twoGuards.ctx twoT encNat twoP :=
  fun b => (two_obs b).trans (two_answersA b).symm

/-! ## Without `toRef`: the generated type (step N1)

The generated `N.L` has the well-typed and branch instances by transport, so the program is read
at its own type, with its own values (`N`), under its generated context. -/

/-- The source value of a generated number. -/
def encN (b : Cleap.Tests.N) : Val .nat := encNat (Cleap.Tests.N.L.toVal b)

/-- **The program at the generated type answers exactly 0 and 3.** -/
theorem two_answersA_L (b : Cleap.Tests.N) :
    answersA twoGuards.ctx twoGuards.L b ↔
      Cleap.Tests.N.L.toVal b = 0 ∨ Cleap.Tests.N.L.toVal b = 3 := by
  refine (KicsLean.Transport.answersA_iff Cleap.Tests.N.L.refIso Cleap.Tests.N.L.valIso
    Cleap.Tests.N.L.refHom _ _ _).trans ?_
  constructor
  · rintro ⟨v', h, rfl⟩
    have e : Cleap.Tests.N.L.toVal (Cleap.Tests.N.L.valIso.fwd v') = v' :=
      Cleap.Tests.N.L.valIso.bwd_fwd v'
    rw [e]
    exact (two_answersA v').1 h
  · intro h
    exact ⟨_, (two_answersA _).2 h, Cleap.Tests.N.L.valIso.fwd_bwd b⟩

/-- **The pairing at the generated type.** -/
theorem two_paired_L : SourceLevelA twoGuards.ctx twoT encN twoGuards.L :=
  fun b => (two_obs _).trans (two_answersA_L b).symm

/-! ## A mutant -/

open Cleap.Tests in
/-- The first relation flipped: `x ≥ 0` in place of `x ≤ 0`. -/
@[logic] def flipped : N :=
  let x : N := free
  (atom!(x ≥ 0) &> x) <|> (atom!(x = 1) &> N.succ (N.succ x))

/-- The mutant, read in the reference. -/
def flipP : KicsLean.Program KicsLean.N.L := fun n s => (flipped.L n s).toRef

/-- **The mutant is unpaired**: it answers 1 (first branch, `x = 1`), which the source excludes. -/
theorem flipped_unpaired : ¬ SourceLevelA twoGuards.ctx twoT encNat flipP := fun h =>
  absurd ((two_obs 1).1 ((h 1).2 ⟨3, σT 1 0, coherent_val _, wellTyped_σT 1 0, by decide +kernel⟩))
    (by decide)

/-! ## Operands must be variables -/

open Cleap.Tests in
@[logic] def nonVar : N := atom!((N.succ N.zero) ≤ 1) &> N.zero

/--
error: source%: an `atom!` operand must be a variable (bind it with `let`)
  Tests.N.zero.succ
-/
#guard_msgs in
example : Tm [] .nat := source% nonVar

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.AtomPaired.two_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_paired
/-- info: 'Cleap.Bridge.AtomPaired.flipped_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flipped_unpaired
/-- info: 'Cleap.Bridge.AtomPaired.two_exact_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_exact_all
/-- info: 'Cleap.Bridge.AtomPaired.two_paired_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_paired_L
/-- info: 'Cleap.Bridge.AtomPaired.x1_two' does not depend on any axioms -/
#guard_msgs in #print axioms x1_two

end Cleap.Bridge.AtomPaired
