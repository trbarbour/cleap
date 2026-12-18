import Cleap.Bridge.PairLetF
import Cleap.Bridge.CallReading

/-!
# Cleap.Bridge.LetFuelCall: calls that bind a recursion (steps V3.0, V3.2, V3.3)

doc/TASK-V3.md. The reader reads `f a b := add a (add b b)` as `let t := add b b; add a t`
(`Cleap.Bridge.Extract.recCallOf` binds a non-variable argument of a recursion by `let`), and the
lifter shares one fuel between the call and its argument: the target at fuel `k` is
`addR k a (addR k b b)`, the body at `k` over the bound recursion at `k`.

* **V3.0, the gap** (`call3_reads`, `bound_not_cmp`). The reader's term is the `let`; the rule of
  step V2 (`PairChecked.CmpF.let_`) takes the bound term's completeness at one target term
  (`Cmp`), and no rule gives `Cmp` for a recursion. Over an unknown no single fuel serves:
  `add b b` with `b` free is `Cmp`-related to `addR n b b` at **no** `n` (`bound_not_cmp`), since
  the run at fuel `n` reaches no value of `b` above `n` (`addR_hole_total`).
* **V3.2, G3** (`call3_paired`): `f3 (0 ? 1) (2 ? 3)` paired from the rules, through
  `PairLetF.CmpF.letF`.
* **V3.2, G4** (`call4M_unpaired`): `dbl (add (1 ? 2) 1)`, with `dbl a := add a a`, is paired
  (`call4_paired`); the mutant that evaluates the bound recursion twice, each copy with its own
  choice, answers `5 = (1 + 1) + (2 + 1)`, which the call never observes.
* **R1** (`call5_paired`, `call5_bound_exposes`, `call5_no_two`): `let b := free; dbl (add b b)`.
  The bound target at fuel `1` exposes a value that fuel `0` cut; the pairing holds, and the body
  sees one shared value: the call observes exactly the multiples of 4, so no run answers `2`.
* **R2** (`loopArg_paired`, `loop_bound_unfinished`): `konst` ignores its argument; with an
  argument whose target has no total value at any fuel, or one that fails (`callKonst`), the call
  pairs through `PairLetF.CmpF.letDrop`, with no premise on the argument.
* **V3.3, G5** (`atomArg_paired`, `atomDbl_paired`): an argument carrying an atom,
  `let x := free; atom!(x ≤ 1) &> x`. Ignored, it pairs with no premise on it; demanded twice
  (`dbl`), it pairs under the premises of the rules it goes through: the unknown's typing and
  freshness (`Cmp.free`) and the support of the guarded term (`Supp`). No `NoAtom` and no
  `DecOK` (Y5): only a unification rule needs them.
-/

namespace Cleap.Bridge.LetFuelCall

open Cleap.Source (Obs Val Tm Total Derives Env Var Le)
open KicsLean (Valuation Coherent ID GTerm)
open KicsLean.N.L (Approx)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface (val gn)
open PVal PairSound PairComplete PairCompleteF PairRec PairRecGen PairLetF
open Cleap.Bridge.AtomPairedGen (s₀ hl toRef_choice2 ops1)
open Cleap.Bridge.CallReading (aT bT aT_supp bT_supp zeroOne twoThree)
open Cleap.Source.Unknowns (var_self)

/-! ## `add` over two variables -/

variable {Γ : Cleap.Source.Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)}

theorem suppEnv_get : ∀ {Γ : Cleap.Source.Ctx} {τ : TEnv Γ}, SuppEnv R τ → ∀ x : Var Γ .nat,
    Supp R (τ.get x)
  | _, .cons _ _, h, .here => h.1
  | _, .cons _ _, h, .there x => suppEnv_get h.2 x

/-- `add x y` over two variables of the environment, complete against `addR`. -/
theorem addV_cmpF {τ : TEnv Γ} (x y : Var Γ .nat) :
    CmpF S R τ (Tm.add (.var x) (.var y)) fun n => addR n (τ.get x) (τ.get y) :=
  CmpF.recNat [] (Cmp.var x) (fun h => suppEnv_get h x)
    (Cmp.toF (T := fun _ => τ.get y) (n := 0) (Cmp.var y)) (fun _ => Approx.refl _)
    (fun h _ => suppEnv_get h y)
    (fun _ q' => CmpF.succ (Cmp.toF (T := fun _ => q') (n := 0) (Cmp.var .here)))
    (fun _ _ _ _ _ h => .succ h) (fun {_ _} _ {_ _} _ hq => .succ hq)

/-- `add x y` over two variables, sound against `addR` at every fuel. -/
theorem addV_snd {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} (n : Nat) {x y : Var Γ .nat}
    {tx ty : KicsLean.N.L} (hx : ρ.get x = pval σ tx) (hy : ρ.get y = pval σ ty) :
    Snd σ ρ (Tm.add (.var x) (.var y)) (addR n tx ty) :=
  Snd.recNat hσ n (Snd.var hx) (fun _ => Snd.var hy) (fun _ _ _ => Snd.succ (Snd.var rfl))

/-- The comparison of Y2 for a body `add` over the bound term, from monotonicity. -/
theorem letCmp_add₁ (a : KicsLean.N.L) {A : Nat → KicsLean.N.L} (hA : Refines A) :
    LetCmp S A fun j x => addR j a x :=
  LetCmp.of_mono hA fun hjk hxy => addR_mono₂ hjk (Approx.refl _) hxy

/-- The comparison of Y2 for a body that adds the bound term to itself. -/
theorem letCmp_add₂ {A : Nat → KicsLean.N.L} (hA : Refines A) :
    LetCmp S A fun j x => addR j x x :=
  LetCmp.of_mono hA fun hjk hxy => addR_mono₂ hjk hxy hxy

/-! ## V3.0: the gap -/

/-- `f a b = a + 2b`, written with a recursion as an argument. -/
@[logic] def f3 (a b : N) : N := Cleap.Tests.Constraints.add a (Cleap.Tests.Constraints.add b b)

@[logic] def call3 : N :=
  f3 (N.zero <|> N.succ N.zero) (N.succ (N.succ N.zero) <|> N.succ (N.succ (N.succ N.zero)))

/-- The bound term: `add b b`, over `[b, a]`. -/
def addBB : Tm [.nat, .nat] .nat := Tm.add (.var .here) (.var .here)

/-- The body: `add a t`, over `[t, b, a]`. -/
def f3Body : Tm [.nat, .nat, .nat] .nat := Tm.add (.var (.there (.there .here))) (.var .here)

/-- **V3.0, the reading.** The argument `add b b` is bound by `let` before the call of `add`. -/
theorem call3_reads : source% call3 = .let_ zeroOne (.let_ twoThree (.let_ addBB f3Body)) := rfl

theorem gval_gn : ∀ m : Nat, gval (gn m) = Val.ofNat m
  | 0 => rfl
  | m + 1 => congrArg Val.succ (gval_gn m)

theorem ofNat_ne_bot : ∀ {a : Nat}, Val.ofNat a ≠ (Val.bot : Val .nat)
  | 0, h => nomatch h
  | _ + 1, h => nomatch h

theorem ofNat_eq_succ : ∀ {a : Nat} {w : Val .nat}, Val.ofNat a = .succ w →
    ∃ a', a = a' + 1 ∧ w = Val.ofNat a'
  | 0, _, h => nomatch h
  | a + 1, _, h => ⟨a, rfl, (Val.succ.inj h).symm⟩

theorem ofNat_eq_nzero : ∀ {a : Nat}, Val.ofNat a = .nzero → a = 0
  | 0, _ => rfl
  | _ + 1, h => nomatch h

/-- **The run at fuel `n` stops at `n`.** A total value of `addR n (hole i) q` reads a value of
the hole below `n`: the recursion narrows one level of the hole per unit of fuel. -/
theorem addR_hole_total {σ : Valuation} (hσ : Coherent σ) {q : KicsLean.N.L} :
    ∀ (n : Nat) (i : ID) (a : Nat), pval σ (addR n (.hole i) q) = Val.ofNat a →
      ∃ m c, m < n ∧ pval σ (.hole i) = Val.ofNat m ∧ pval σ q = Val.ofNat c ∧ a = m + c
  | 0, i, a, h => by
    change pval σ (KicsLean.N.L.narrow i fun _ => .cut) = _ at h
    rcases pval_narrow hσ i (fun _ => .cut) with e | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
    · exact absurd h.symm ofNat_ne_bot
    · exact absurd h.symm ofNat_ne_bot
    · exact absurd h.symm ofNat_ne_bot
  | n + 1, i, a, h => by
    change pval σ (KicsLean.N.L.narrow i (recL (fun _ => q) (fun _ _ r => .succ r) n)) = _ at h
    rcases pval_narrow hσ i (recL (fun _ => q) (fun _ _ r => .succ r) n) with e | ⟨hz, e⟩ | ⟨hs, e⟩ <;>
      rw [e] at h
    · exact absurd h.symm ofNat_ne_bot
    · rw [recL_zero] at h
      exact ⟨0, a, Nat.succ_pos n, hz, h, (Nat.zero_add a).symm⟩
    · rw [recL_succ] at h
      obtain ⟨a', rfl, h'⟩ := ofNat_eq_succ h.symm
      obtain ⟨m, c, hm, hi, hq, rfl⟩ := addR_hole_total hσ n (.arg 0 i) a' (by exact h')
      refine ⟨m + 1, c, Nat.succ_lt_succ hm, ?_, hq, by omega⟩
      rw [hs, hi]; rfl

/-- `b + b` over the innermost variable. -/
def addVV {Γ : Cleap.Source.Ctx} : Tm (.nat :: Γ) .nat := Tm.add (.var .here) (.var .here)

/-- **V3.0, the gap.** Over an unknown, the bound recursion is `Cmp`-related to its target at no
single fuel: the source derives `2(n + 1)` at `b = n + 1`, which the run at fuel `n` never
reaches. So `PairChecked.CmpF.let_`, which needs `Cmp` for the bound term, cannot pair a call
that binds it. -/
theorem bound_not_cmp (hS : NatOnly S) (p : List Nat) (n : Nat) :
    ¬ Cmp S [p] (.cons (.hole (.prog p)) .nil) addVV
      (addR n (.hole (.prog p)) (.hole (.prog p))) := by
  intro h
  have hr : RootsOK S fun _ => gn (n + 1) := fun q s hq => ⟨hS q s hq, n + 1, rfl⟩
  have hρ : Env.Le (.cons (Val.ofNat (n + 1)) .nil)
      (envOf (val fun _ => gn (n + 1)) (.cons (.hole (.prog p)) .nil)) := by
    refine Env.Le.cons ?_ (fun _ x => nomatch x)
    show Val.ofNat (n + 1) ⊑ gval (gn (n + 1))
    rw [gval_gn]; exact Le.refl _
  have hd : Derives (.cons (Val.ofNat (n + 1)) .nil) addVV (Val.ofNat ((n + 1) + (n + 1))) :=
    Cleap.Source.Recursion.add_derives (var_self _) (var_self _)
  obtain ⟨r', _, -, hle⟩ := h ⟨.hole (List.mem_singleton_self p), trivial⟩ _ _ _ hr hρ hd
  have e := (Total.ofNat _).le_eq hle
  obtain ⟨m, c, hm, hi, hq, he⟩ :=
    addR_hole_total (AtomPaired.coherent_val r') n (.prog p) _ e.symm
  rw [hi] at hq
  have := Cleap.Source.Val.ofNat_injective hq
  omega

/-! ## V3.2, G3: `add a (add b b)` paired -/

theorem call3_toRef (n : Nat) : (call3.L n s₀).toRef = addR n aT (addR n bT bT) := by
  simp only [call3.L, f3.L, add_toRef, toRef_choice2]
  rfl

theorem call3_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% call3) (call3.L n s₀).toRef := by
  rw [call3_toRef]
  exact Snd.let_ (t₁ := aT) (Snd.choice Snd.nzero (Snd.succ Snd.nzero))
    (Snd.let_ (t₁ := bT) (Snd.choice (Snd.succ (Snd.succ Snd.nzero))
      (Snd.succ (Snd.succ (Snd.succ Snd.nzero))))
      (Snd.let_ (t₁ := addR n bT bT) (addV_snd hσ n rfl rfl) (addV_snd hσ n rfl rfl)))

/-- The completeness half: the two choices by the rule of step V2 (each target is one term), the
bound recursion by `CmpF.letF`. -/
theorem call3_cmpF : CmpF call3.ctx [] .nil (source% call3)
    fun n => (call3.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (call3.L n KicsLean.Supply.root).toRef) = fun n => addR n aT (addR n bT bT) :=
    funext call3_toRef
  rw [e]
  exact PairChecked.CmpF.let_ [[0]]
    (Cmp.choice (c := [0]) rfl (by decide) Cmp.nzero (Cmp.succ Cmp.nzero)) aT_supp
    (PairChecked.CmpF.let_ [[1]]
      (Cmp.choice (c := [1]) rfl (by decide) (Cmp.succ (Cmp.succ Cmp.nzero))
        (Cmp.succ (Cmp.succ (Cmp.succ Cmp.nzero)))) bT_supp
      (CmpF.letF (A := fun n => addR n bT bT) (B := fun j x => addR j aT x) []
        (addV_cmpF .here .here) (fun h i => Supp.addR i h.1 h.1)
        (fun _ => addV_cmpF (.there (.there .here)) .here)
        (letCmp_add₁ aT (addR_refines bT bT))))

/-- **G3.** `f3 (0 ? 1) (2 ? 3)` pairs with the reader's term, from the rules. -/
theorem call3_paired : AtomPaired.SourceLevelA call3.ctx (source% call3) AtomPaired.encNat
    fun n s => (call3.L n s).toRef :=
  paired_ofF (fun n σ hσ => call3_snd n σ hσ) call3_cmpF (by natOnly_tac call3.ctx call3.ctxR)

/-! ## V3.2, G4: the bound recursion evaluated twice -/

/-- `a + a`: the argument is demanded twice. -/
@[logic] def dbl (a : N) : N := Cleap.Tests.Constraints.add a a

/-- The bound recursion `add (1 ? 2) 1` has a choice inside it. -/
@[logic] def call4 : N :=
  dbl (Cleap.Tests.Constraints.add (N.succ N.zero <|> N.succ (N.succ N.zero)) (N.succ N.zero))

/-- **The mutant**: the bound recursion written out at each use, so each copy has its own choice. -/
@[logic] def call4M : N :=
  Cleap.Tests.Constraints.add
    (Cleap.Tests.Constraints.add (N.succ N.zero <|> N.succ (N.succ N.zero)) (N.succ N.zero))
    (Cleap.Tests.Constraints.add (N.succ N.zero <|> N.succ (N.succ N.zero)) (N.succ N.zero))

/-- The choice inside the bound recursion. -/
abbrev cT : KicsLean.N.L :=
  Cleap.choice2 (.prog [0]) (fun _ => .succ .zero) fun _ => .succ (.succ .zero)

theorem cT_supp : Supp [[0]] cT :=
  .choice (by decide) fun
    | 0 => .succ .zero
    | 1 => .succ (.succ .zero)
    | _ + 2 => .fail

/-- The bound family. -/
abbrev A4 (n : Nat) : KicsLean.N.L := addR n cT (.succ .zero)

theorem call4_toRef (n : Nat) : (call4.L n s₀).toRef = addR n (A4 n) (A4 n) := by
  simp only [call4.L, dbl.L, add_toRef, toRef_choice2]
  rfl

/-- The bound term in the source: `let c := 1 ? 2; let o := 1; add c o`. -/
def bound4 : Tm [] .nat :=
  .let_ (.choice (.succ .nzero) (.succ (.succ .nzero)))
    (.let_ (.succ .nzero) (Tm.add (.var (.there .here)) (.var .here)))

theorem call4_reads : source% call4 = .let_ bound4 addVV := rfl

theorem call4_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% call4) (call4.L n s₀).toRef := by
  rw [call4_toRef]
  exact Snd.let_ (t₁ := A4 n)
    (Snd.let_ (t₁ := cT) (Snd.choice (Snd.succ Snd.nzero) (Snd.succ (Snd.succ Snd.nzero)))
      (Snd.let_ (t₁ := .succ .zero) (Snd.succ Snd.nzero) (addV_snd hσ n rfl rfl)))
    (addV_snd hσ n rfl rfl)

theorem call4_cmpF : CmpF call4.ctx [] .nil (source% call4)
    fun n => (call4.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (call4.L n KicsLean.Supply.root).toRef) = fun n => addR n (A4 n) (A4 n) :=
    funext call4_toRef
  rw [e]
  exact CmpF.letF (A := A4) (B := fun j x => addR j x x) [[0]]
    (PairChecked.CmpF.let_ [[0]]
      (Cmp.choice (c := [0]) rfl (by decide) (Cmp.succ Cmp.nzero) (Cmp.succ (Cmp.succ Cmp.nzero)))
      cT_supp
      (PairChecked.CmpF.let_ [] (Cmp.succ Cmp.nzero) (.succ .zero) (addV_cmpF (.there .here) .here)))
    (fun _ i => Supp.addR i cT_supp (.succ .zero)) (fun _ => addV_cmpF .here .here)
    (letCmp_add₂ (addR_refines cT _))

/-- The call, with the bound recursion shared, pairs. -/
theorem call4_paired : AtomPaired.SourceLevelA call4.ctx (source% call4) AtomPaired.encNat
    fun n s => (call4.L n s).toRef :=
  paired_ofF (fun n σ hσ => call4_snd n σ hσ) call4_cmpF (by natOnly_tac call4.ctx call4.ctxR)

/-- The call doubles one value of the bound term: it never observes an odd number. -/
theorem call4_not_obs_odd (k : Nat) : ¬ Obs (source% call4) (Val.ofNat (2 * k + 1)) := by
  rintro ⟨ht, h⟩
  obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
  obtain ⟨a, b, ha, hb, e⟩ := Cleap.Source.Recursion.add_total h ht
  have ea := (Total.ofNat a).le_eq (Derives.var_iff.mp ha)
  have eb := (Total.ofNat b).le_eq (Derives.var_iff.mp hb)
  have := Cleap.Source.Val.ofNat_injective (ea.trans eb.symm)
  have := Cleap.Source.Val.ofNat_injective e
  omega

/-- The mutant answers `5`: the first copy chooses `1`, the second `2`. -/
theorem call4M_answers_five :
    KicsLean.answersA call4M.ctx (fun n s => (call4M.L n s).toRef) 5 :=
  ⟨6, val (upd (fun _ => gn 0) [1] (.app 1 [])), AtomPaired.coherent_val _,
    wellTyped_val ((rootsOK_zero (by natOnly_tac call4M.ctx call4M.ctxR)).upd_branch rfl _),
    by decide +kernel⟩

/-- **G4.** The mutant that evaluates the bound recursion twice does not pair with the call's
term. -/
theorem call4M_unpaired : ¬ AtomPaired.SourceLevelA call4M.ctx (source% call4) AtomPaired.encNat
    fun n s => (call4M.L n s).toRef := fun h =>
  call4_not_obs_odd 2 (by rw [← encNat_eq]; exact (h 5).mpr call4M_answers_five)

/-! ## R1: a later approximation exposes more of the bound term -/

/-- `b + b` over an unknown, then doubled: the bound recursion narrows `b`. -/
@[logic] def call5 : N := let b : N := free; dbl (Cleap.Tests.Constraints.add b b)

theorem call5_reads : source% call5 = .let_ .free (.let_ addVV addVV) := rfl

/-- The bound family: `b + b` with `b` the root hole. -/
abbrev A5 (n : Nat) : KicsLean.N.L := addR n (hl 0) (hl 0)

theorem call5_toRef (n : Nat) : (call5.L n s₀).toRef = addR n (A5 n) (A5 n) := by
  simp only [call5.L, dbl.L, add_toRef]
  rfl

/-- **R1.** At `b = 0`, the bound target at fuel `0` is cut and at fuel `1` is `0`: the larger
approximation exposes the branch of the choice that narrows `b`, which the smaller one cut. -/
theorem call5_bound_exposes :
    pval (val fun _ => gn 0) (A5 0) = .bot ∧ pval (val fun _ => gn 0) (A5 1) = Val.ofNat 0 :=
  ⟨rfl, rfl⟩

theorem call5_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% call5) (call5.L n s₀).toRef := by
  rw [call5_toRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.let_ (t₁ := A5 n) (addV_snd hσ n rfl rfl) (addV_snd hσ n rfl rfl))

theorem call5_cmpF : CmpF call5.ctx [] .nil (source% call5)
    fun n => (call5.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (call5.L n KicsLean.Supply.root).toRef) = fun n => addR n (A5 n) (A5 n) :=
    funext call5_toRef
  rw [e]
  exact PairChecked.CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (CmpF.letF (A := A5) (B := fun j x => addR j x x) [] (addV_cmpF .here .here)
      (fun h i => Supp.addR i h.1 h.1) (fun _ => addV_cmpF .here .here)
      (letCmp_add₂ (addR_refines _ _)))

/-- **R1, the pairing.** -/
theorem call5_paired : AtomPaired.SourceLevelA call5.ctx (source% call5) AtomPaired.encNat
    fun n s => (call5.L n s).toRef :=
  paired_ofF (fun n σ hσ => call5_snd n σ hσ) call5_cmpF (by natOnly_tac call5.ctx call5.ctxR)

/-- Two total values below one value are equal. -/
theorem ofNat_le_same {a b : Nat} {u : Val .nat} (ha : Val.ofNat a ⊑ u) (hb : Val.ofNat b ⊑ u) :
    a = b :=
  Cleap.Source.Val.ofNat_injective (((Total.ofNat a).le_eq ha).trans ((Total.ofNat b).le_eq hb).symm)

/-- **R1, one shared value.** The call observes exactly `(m + m) + (m + m)`: the body adds the
one value of `b + b` to itself. -/
theorem call5_obs (v : Val .nat) :
    Obs (source% call5) v ↔ ∃ m, v = Val.ofNat ((m + m) + (m + m)) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨ub, -, h⟩ := Derives.let_iff.mp h
    obtain ⟨ut, hut, h⟩ := Derives.let_iff.mp h
    obtain ⟨x, y, hx, hy, rfl⟩ := Cleap.Source.Recursion.add_total h ht
    have lx : Val.ofNat x ⊑ ut := Derives.var_iff.mp hx
    have ly : Val.ofNat y ⊑ ut := Derives.var_iff.mp hy
    obtain rfl := ofNat_le_same lx ly
    have et := ((Total.ofNat x).le_eq lx).symm
    rw [et] at hut
    obtain ⟨p, q, hp, hq, ex⟩ := Cleap.Source.Recursion.add_total hut (Total.ofNat x)
    obtain rfl := ofNat_le_same (Derives.var_iff.mp hp) (Derives.var_iff.mp hq)
    obtain rfl := Cleap.Source.Val.ofNat_injective ex
    exact ⟨p, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Total.ofNat _, .let_ (u := Val.ofNat m) .free
      (.let_ (u := Val.ofNat (m + m)) (Cleap.Source.Recursion.add_derives (var_self _) (var_self _))
        (Cleap.Source.Recursion.add_derives (var_self _) (var_self _)))⟩

/-- **R1, in the target.** No run of the call answers `2`: a body that saw two values of `b + b`
(say `0` and `2`) would. -/
theorem call5_no_two :
    ¬ KicsLean.answersA call5.ctx (fun n s => (call5.L n s).toRef) 2 := fun h => by
  have ho := (call5_paired 2).mpr h
  rw [encNat_eq, call5_obs] at ho
  obtain ⟨m, e⟩ := ho
  have := Cleap.Source.Val.ofNat_injective e
  omega

/-! ## R2: a body that never forces its argument -/

/-- An argument whose target has no total value at any fuel: `b + b` over an unknown. -/
@[logic] def loopArg : N := Cleap.Bridge.CallReading.konst (let b : N := free; Cleap.Tests.Constraints.add b b)

theorem loopArg_reads : source% loopArg = .let_ (.let_ .free addVV) .nzero := rfl

/-- **R2, the argument does not end at any fuel.** At every fuel some valuation leaves the bound
term's target without a total value. -/
theorem loop_bound_unfinished (n : Nat) :
    ¬ ∃ a, pval (val fun _ => gn (n + 1)) (A5 n) = Val.ofNat a := by
  rintro ⟨a, h⟩
  obtain ⟨m, c, hm, hi, -, -⟩ := addR_hole_total (AtomPaired.coherent_val _) n _ a h
  have e : Val.ofNat (n + 1) = Val.ofNat m := by
    rw [← hi]; show Val.ofNat (n + 1) = gval (gn (n + 1)); rw [gval_gn]
  have := Cleap.Source.Val.ofNat_injective e
  omega

theorem loopArg_L (n : Nat) : (loopArg.L n s₀).toRef = .zero := rfl

/-- The source observes the body's value. -/
theorem loopArg_obs : Obs (source% loopArg) (Val.ofNat 0) :=
  ⟨Total.ofNat _, .let_ (u := .bot) Derives.bot .nzero⟩

/-- The pairing of a call whose callee ignores its argument: no premise on the argument. -/
theorem konst_cmpF {e₁ : Tm [] .nat} :
    CmpF S [] .nil (.let_ e₁ .nzero) fun _ => (.zero : KicsLean.N.L) :=
  CmpF.letDrop Demandless.nzero (Cmp.toF (T := fun _ => .zero) (n := 0) Cmp.nzero)

theorem konst_snd {σ : Valuation} {e₁ : Tm [] .nat} : Snd σ .nil (.let_ e₁ .nzero) .zero :=
  Snd.letDrop Snd.nzero

/-- **R2.** The call pairs though its argument never ends. -/
theorem loopArg_paired : AtomPaired.SourceLevelA loopArg.ctx (source% loopArg) AtomPaired.encNat
    fun n s => (loopArg.L n s).toRef :=
  paired_ofF (fun n _ _ => by rw [loopArg_L n]; exact konst_snd) (by
      have e : (fun n => (loopArg.L n KicsLean.Supply.root).toRef) = fun _ => .zero :=
        funext loopArg_L
      rw [e]; exact konst_cmpF)
    (by natOnly_tac loopArg.ctx loopArg.ctxR)

/-- **R2, a failing argument** (`CallReading.callKonst`): the same rule. -/
theorem callKonst_paired : AtomPaired.SourceLevelA CallReading.callKonst.ctx
    (source% CallReading.callKonst) AtomPaired.encNat
    fun n _ => (CallReading.callKonst.L n).toRef :=
  paired_ofF (fun _ _ _ => konst_snd) konst_cmpF (by
    intro p s h
    simp only [CallReading.callKonst.ctx, CallReading.callKonst.ctxR] at h
    repeat' split at h
    all_goals first | (cases h; rfl) | cases h)

/-! ## V3.3, G5: an argument carrying an atom -/

/-- Ignored: `konst (let x := free; atom!(x ≤ 1) &> x)`. -/
@[logic] def atomArg : N := Cleap.Bridge.CallReading.konst (let x : N := free; atom!(x ≤ 1) &> x)

/-- Demanded twice: `dbl (let x := free; atom!(x ≤ 1) &> x)`. -/
@[logic] def atomDbl : N := dbl (let x : N := free; atom!(x ≤ 1) &> x)

/-- The argument in the source. -/
def atomS : Tm [] .nat :=
  .let_ .free (.guard (.atom .le [(1, .here)] (-1)) (.var .here))

theorem atomArg_reads : source% atomArg = .let_ atomS .nzero := rfl
theorem atomDbl_reads : source% atomDbl = .let_ atomS addVV := rfl

theorem atomArg_L (n : Nat) : (atomArg.L n s₀).toRef = .zero := rfl

/-- **G5, ignored.** No premise on the argument: no `NoAtom`, `DecOK`, support or freshness. -/
theorem atomArg_paired : AtomPaired.SourceLevelA atomArg.ctx (source% atomArg) AtomPaired.encNat
    fun n s => (atomArg.L n s).toRef :=
  paired_ofF (fun n _ _ => by rw [atomArg_L n]; exact konst_snd) (by
      have e : (fun n => (atomArg.L n KicsLean.Supply.root).toRef) = fun _ => .zero :=
        funext atomArg_L
      rw [e]; exact konst_cmpF)
    (by natOnly_tac atomArg.ctx atomArg.ctxR)

/-- The argument's target: a guard on the atom over the unknown's hole. It doesn't depend on
fuel (the atom has no holes to narrow). -/
abbrev atomT : KicsLean.N.L :=
  KicsLean.ensure.L 0 (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, hl 0)] (-1)) (hl 0)

theorem atomT_fuel (n : Nat) :
    KicsLean.ensure.L n (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, hl 0)] (-1)) (hl 0) =
      atomT := by
  cases n <;> rfl

theorem atomDbl_toRef (n : Nat) : (atomDbl.L n s₀).toRef = addR n atomT atomT := by
  simp only [atomDbl.L, dbl.L, add_toRef, Cleap.Tests.Milestone.toRef_hom.ensure_L,
    _root_.Bool.L.toRef_ofRef]
  rw [← atomT_fuel n]
  rfl

theorem atomT_supp : Supp [[0]] atomT :=
  .guard ⟨by decide, trivial⟩ (.hole (by decide))

theorem atomDbl_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% atomDbl) (atomDbl.L n s₀).toRef := by
  rw [atomDbl_toRef]
  exact Snd.let_ (t₁ := atomT)
    (Snd.let_ (t₁ := hl 0) Snd.free (Snd.atom (n := 0) (rel := .le) (ops1 1 (by rfl)) (Snd.var (by rfl))))
    (addV_snd hσ n rfl rfl)

/-- **G5, demanded twice**, under the premises of the rules it goes through: `Cmp.free` (the
unknown's root typed as a number, fresh) and the support of the guarded term. -/
theorem atomDbl_cmpF : CmpF atomDbl.ctx [] .nil (source% atomDbl)
    fun n => (atomDbl.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (atomDbl.L n KicsLean.Supply.root).toRef) = fun n => addR n atomT atomT :=
    funext atomDbl_toRef
  rw [e]
  exact PairChecked.CmpF.let_ [[0]]
    (Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
      (Cmp.atom (n := 0) (Cmp.var .here)))
    atomT_supp (addV_cmpF .here .here)

theorem atomDbl_paired : AtomPaired.SourceLevelA atomDbl.ctx (source% atomDbl) AtomPaired.encNat
    fun n s => (atomDbl.L n s).toRef :=
  paired_ofF (fun n σ hσ => atomDbl_snd n σ hσ) atomDbl_cmpF (by natOnly_tac atomDbl.ctx atomDbl.ctxR)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.LetFuelCall.bound_not_cmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound_not_cmp

/-- info: 'Cleap.Bridge.LetFuelCall.call3_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call3_paired

/-- info: 'Cleap.Bridge.LetFuelCall.call4M_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call4M_unpaired

/-- info: 'Cleap.Bridge.LetFuelCall.call5_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call5_paired

/-- info: 'Cleap.Bridge.LetFuelCall.call5_no_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call5_no_two

/-- info: 'Cleap.Bridge.LetFuelCall.loopArg_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms loopArg_paired

/-- info: 'Cleap.Bridge.LetFuelCall.atomArg_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms atomArg_paired

/-- info: 'Cleap.Bridge.LetFuelCall.atomDbl_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms atomDbl_paired

end Cleap.Bridge.LetFuelCall
