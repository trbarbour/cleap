import Cleap.Bridge.SumToOpen

/-!
# Cleap.Bridge.CallReading: the reading of a call (step B2, B2.4)

doc/TASK-B2.md, M4 and M5; Astra's `doc/REVIEW-107-116.md` §4.

Since step B2 the reader reads a call `f a₁ … aₙ` of a non-recursive `@[logic]` declaration `f`
as `let x₁ := a₁; …; let xₙ := aₙ; body` (`Cleap.Bridge.Extract.callOf`): each argument is bound
once, in the order of `f`'s open context (`source% f : Tm [tₙ, …, t₁] a`, the last parameter
innermost), so the open pairing of `f` applies under those bindings.

* **D1** (`call1_reads`, `call2_reads`): the reader's term of a call is the `let`-chain over the
  callee's open term, by `rfl`, for a one-argument and a two-argument callee.
* **D2** (`call2_paired`): the joint pairing of `call2 = f2 (0 ? 1) (2 ? 3)`, with
  `f2 a b := a + 2b` (as `aff b a`, a recursion), from `f2`'s open pairing (`f2_open_snd`,
  `f2_open_cmpF`) by `Snd.let_` and `CmpF.let_`. The two arguments are distinguishable: `call2`
  observes exactly `4, 5, 6, 7` (`call2_obs`).
* **D3** (`call1_obs`): `g (1 ? 2)` with `g a := a + a` uses one choice twice; it observes exactly
  the doubled values `2` and `4`.
* **D4**, two mutants of the reader, each caught by a test the other passes:
  - `call2Rev`, the binders reversed: observes `2` (`call2Rev_obs_two`), which `call2` excludes;
    on `call1`, with one argument, reversal changes nothing (`call1Rev_eq`);
  - `call1Dup`, the argument substituted at each use instead of bound: observes `3`
    (`call1Dup_obs_three`), which `call1` excludes; on `call2`, whose callee uses each parameter
    once, duplication observes the same values (`call2Dup_obs`).
* **J7** (`sumToCall_reads`): `source% sumToCall` is read, and is the term of `sumChoice` that
  the open pairing of `sumTo` already uses.
-/

namespace Cleap.Bridge.CallReading

open Cleap.Source (Obs Val Tm Total Derives Env Var Le Iter)
open KicsLean (Valuation Coherent ID)
open Cleap.Tests (N)
open PVal PairSound PairComplete PairCompleteF PairRec PairRecGen
open Cleap.Bridge.AtomPairedGen (s₀ toRef_choice2)

/-! ## The declarations -/

/-- `aff p q = 2p + q`, by recursion on `p`. -/
@[logic] def aff : N → N → N
  | .zero, q => q
  | .succ p, q => N.succ (N.succ (aff p q))

/-- `f2 a b = a + 2b`: the two arguments play different parts. -/
@[logic] def f2 (a b : N) : N := aff b a

/-- `g a = a + a`: the argument is used twice. -/
@[logic] def g (a : N) : N := Cleap.Tests.Constraints.add a a

@[logic] def call1 : N := g (N.succ N.zero <|> N.succ (N.succ N.zero))

@[logic] def call2 : N :=
  f2 (N.zero <|> N.succ N.zero) (N.succ (N.succ N.zero) <|> N.succ (N.succ (N.succ N.zero)))

/-! ## D1: the reader's term of a call -/

/-- The source choices. -/
def oneTwo : Tm [] .nat := .choice (.succ .nzero) (.succ (.succ .nzero))
def zeroOne : Tm [] .nat := .choice .nzero (.succ .nzero)
def twoThree : Tm [.nat] .nat := .choice (.succ (.succ .nzero)) (.succ (.succ (.succ .nzero)))

/-- `f2`'s open term: `aff b a` over `[b, a]`. -/
def f2Open : Tm [.nat, .nat] .nat := .recNat (.var .here) (.var (.there .here)) (.succ (.succ (.var .here)))

/-- `g`'s open term. -/
def gOpen : Tm [.nat] .nat := Tm.add (.var .here) (.var .here)

theorem f2_source : source% f2 = f2Open := rfl
theorem g_source : source% g = gOpen := rfl

/-- **D1, one argument.** -/
theorem call1_reads : source% call1 = .let_ oneTwo (source% g) := rfl

/-- **D1, two arguments**: `a` bound first, `b` innermost, as in `f2`'s open context. -/
theorem call2_reads : source% call2 = .let_ zeroOne (.let_ twoThree (source% f2)) := rfl

/-- **J7.** The call `sumTo (1 ? 2)` is read, as the term of `sumChoice`. -/
theorem sumToCall_reads : source% SumToOpen.sumToCall = source% SumChoice.sumChoice := rfl

theorem sumToCall_reads_open :
    source% SumToOpen.sumToCall = .let_ SumToOpen.kS (source% Cleap.Tests.SumTo.sumTo) := rfl

/-! ## The target of `aff` -/

/-- The reference recursion of `aff`. -/
def affR (n : Nat) (p q : KicsLean.N.L) : KicsLean.N.L :=
  recL (fun _ => q) (fun _ _ r => .succ (.succ r)) n p

/-- One level of `aff` at a fixed second argument. -/
abbrev affG (b : N.L) (k : N.L → N.L) (n : Nat) (a : N.L) : N.L :=
  aff.G (fun _ => k) n b a

theorem aff_rec (b : N.L) : IsRecG (affG b) (fun _ => b) (fun _ _ r => .succ (.succ r)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem affG_congr (b : N.L) {k₁ k₂ : N.L → N.L → N.L} (hk : k₁ b = k₂ b) (n : Nat) :
    ∀ a, aff.G k₁ n b a = aff.G k₂ n b a
  | .zero => rfl
  | .succ p => congrArg (fun x => N.L.succ (N.L.succ x)) (affG_congr b hk n p)
  | .choice i ars alts => by
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact affG_congr b hk n (alts j)
  | .fail => rfl
  | .hole i => by
    show N.L.narrow i (k₁ b) = N.L.narrow i (k₂ b)
    rw [hk]
  | .guard g c x => by
    show KicsLean.NonDet.guard g c _ = KicsLean.NonDet.guard g c _
    rw [affG_congr b hk n x]
  | .cut => rfl

theorem aff_recL (b : N.L) : IsRecL (fun n a => aff.L n a b) (affG b) :=
  ⟨fun _ => rfl, fun n x => by
    show aff.G (fun p t => aff.L n t p) (n + 1) b x = _
    exact affG_congr b (k₁ := fun p t => aff.L n t p) (k₂ := fun _ t => aff.L n t b) rfl _ x⟩

theorem aff_toRef (n : Nat) (a b : N.L) : (aff.L n a b).toRef = affR n a.toRef b.toRef :=
  (aff_recL b).toRef (aff_rec b) (fun _ => rfl) (fun _ _ _ => rfl) n a

/-! ## D2: `f2`'s open pairing -/

variable {Γ : Cleap.Source.Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)}

/-- **Open soundness of `f2`**, at every fuel, for every pair of argument targets. -/
theorem f2_open_snd {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} (n : Nat) (ta tb : KicsLean.N.L) :
    Snd σ (.cons (pval σ tb) (.cons (pval σ ta) ρ))
      (.recNat (.var .here) (.var (.there .here)) (.succ (.succ (.var .here)))) (affR n tb ta) :=
  Snd.recNat hσ n (Snd.var rfl) (fun _ => Snd.var rfl)
    (fun _ _ _ => Snd.succ (Snd.succ (Snd.var rfl)))

theorem affR_mono {n m : Nat} (hnm : n ≤ m) (p : KicsLean.N.L) {q q' : KicsLean.N.L}
    (hq : KicsLean.N.L.Approx q q') : KicsLean.N.L.Approx (affR n p q) (affR m p q') := by
  have h₁ : ∀ k x, KicsLean.N.L.Approx (recL (fun _ => q) (fun _ _ r => .succ (.succ r)) k x)
      (recL (fun _ => q') (fun _ _ r => .succ (.succ r)) k x) := by
    intro k
    induction k with
    | zero => exact recG_mono (fun _ => .cut _) hq (fun _ _ _ h => .succ (.succ h))
    | succ k ih => exact recG_mono (ih ·) hq (fun _ _ _ h => .succ (.succ h))
  exact (h₁ n p).trans (recL_mono (fun _ => KicsLean.N.L.Approx.refl _)
    (fun {_ _} _ {_ _} _ hq => .succ (.succ hq)) hnm p)

/-- **Open completeness of `f2`**, for every pair of argument targets. -/
theorem f2_open_cmpF {τ : TEnv Γ} (ta tb : KicsLean.N.L) :
    CmpF S R (.cons tb (.cons ta τ))
      (.recNat (.var .here) (.var (.there .here)) (.succ (.succ (.var .here))))
      fun n => affR n tb ta :=
  CmpF.recNat [] (Cmp.var .here) (fun h => h.1)
    (Cmp.toF (T := fun _ => ta) (n := 0) (Cmp.var (.there .here)))
    (fun _ => KicsLean.N.L.Approx.refl _)
    (fun h _ => h.2.1)
    (fun _ q' => CmpF.succ (CmpF.succ (Cmp.toF (T := fun _ => q') (n := 0) (Cmp.var .here))))
    (fun _ _ _ _ _ h => .succ (.succ h)) (fun {_ _} _ {_ _} _ hq => .succ (.succ hq))

/-- The reader's open term of `f2` has that pairing. -/
theorem f2_source_snd {σ : Valuation} (hσ : Coherent σ) (n : Nat) (ta tb : KicsLean.N.L) :
    Snd σ (.cons (pval σ tb) (.cons (pval σ ta) .nil)) (source% f2) (affR n tb ta) :=
  f2_open_snd hσ n ta tb

/-! ## D2: the call, from the open pairing -/

/-- The targets of the two arguments. -/
abbrev aT : KicsLean.N.L := Cleap.choice2 (.prog [0]) (fun _ => .zero) fun _ => .succ .zero
abbrev bT : KicsLean.N.L :=
  Cleap.choice2 (.prog [1]) (fun _ => .succ (.succ .zero)) fun _ => .succ (.succ (.succ .zero))

theorem call2_toRef (n : Nat) : (call2.L n s₀).toRef = affR n bT aT := by
  simp only [call2.L, f2.L, aff_toRef, toRef_choice2]
  rfl

theorem call2_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% call2) (call2.L n s₀).toRef := by
  rw [call2_toRef]
  exact Snd.let_ (t₁ := aT) (Snd.choice Snd.nzero (Snd.succ Snd.nzero))
    (Snd.let_ (t₁ := bT) (Snd.choice (Snd.succ (Snd.succ Snd.nzero))
      (Snd.succ (Snd.succ (Snd.succ Snd.nzero)))) (f2_open_snd hσ n aT bT))

theorem aT_supp : Supp [[0]] aT :=
  .choice (by decide) fun
    | 0 => .zero
    | 1 => .succ .zero
    | _ + 2 => .fail

theorem bT_supp : Supp [[1], [0]] bT :=
  .choice (by decide) fun
    | 0 => .succ (.succ .zero)
    | 1 => .succ (.succ (.succ .zero))
    | _ + 2 => .fail

theorem call2_cmpF : CmpF call2.ctx [] .nil (source% call2)
    fun n => (call2.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (call2.L n KicsLean.Supply.root).toRef) = fun n => affR n bT aT :=
    funext call2_toRef
  rw [e]
  exact PairChecked.CmpF.let_ [[0]]
    (Cmp.choice (c := [0]) rfl (by decide) Cmp.nzero (Cmp.succ Cmp.nzero)) aT_supp
    (PairChecked.CmpF.let_ [[1]]
      (Cmp.choice (c := [1]) rfl (by decide) (Cmp.succ (Cmp.succ Cmp.nzero))
        (Cmp.succ (Cmp.succ (Cmp.succ Cmp.nzero)))) bT_supp
      (f2_open_cmpF aT bT))

/-- **D2.** The joint pairing of the call, at the reader's term, from `f2`'s open pairing. -/
theorem call2_paired : AtomPaired.SourceLevelA call2.ctx (source% call2) AtomPaired.encNat
    fun n s => (call2.L n s).toRef :=
  paired_ofF (fun n σ hσ => call2_snd n σ hσ) call2_cmpF (by natOnly_tac call2.ctx call2.ctxR)

/-! ## D2, D3: the observations of the calls -/

open Cleap.Source.Unknowns (var_self v0_total succ_total)
open SumToOpen (ofNat_le_ofNat)

/-- The recursor of `aff` with a total result: the recursion argument is the numeral `a`, the
base derives the numeral `b`, and the result is `b + 2a`. -/
theorem iter_aff_total {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {e₂ : Tm Γ .nat} {n v : Val .nat}
    (h : Iter ρ e₂ (.succ (.succ (.var .here))) n v) (ht : Total v) :
    ∃ a b, n = Val.ofNat a ∧ Derives ρ e₂ (Val.ofNat b) ∧ v = Val.ofNat (b + 2 * a) := by
  induction h with
  | bot => exact absurd rfl ht.ne_bot
  | zero hz =>
    obtain ⟨b, rfl⟩ := ht.exists_ofNat
    exact ⟨0, b, rfl, hz, rfl⟩
  | succ _ hf ih =>
    obtain ⟨w', rfl, tw', hw'⟩ := succ_total ht hf
    obtain ⟨w'', rfl, tw'', hw''⟩ := succ_total tw' hw'
    have e := v0_total tw'' hw''
    subst e
    obtain ⟨a, b, rfl, hb, rfl⟩ := ih tw''
    exact ⟨a + 1, b, rfl, hb, by rw [Nat.mul_succ]; rfl⟩

/-- The recursor of `aff` at numerals. -/
theorem iter_aff_of {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {e₂ : Tm Γ .nat} {b : Nat}
    (hb : Derives ρ e₂ (Val.ofNat b)) :
    ∀ a, Iter ρ e₂ (.succ (.succ (.var .here))) (Val.ofNat a) (Val.ofNat (b + 2 * a))
  | 0 => .zero hb
  | a + 1 => by
    rw [Nat.mul_succ]
    exact .succ (iter_aff_of hb a) (.succ (.succ (var_self _)))

/-- `aff` on total values: `b + 2a`. -/
theorem aff_total {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {e₁ e₂ : Tm Γ .nat} {v : Val .nat}
    (h : Derives ρ (.recNat e₁ e₂ (.succ (.succ (.var .here)))) v) (ht : Total v) :
    ∃ a b, Derives ρ e₁ (Val.ofNat a) ∧ Derives ρ e₂ (Val.ofNat b) ∧ v = Val.ofNat (b + 2 * a) := by
  obtain ⟨n, hn, hi⟩ := Derives.recNat_iff.mp h
  obtain ⟨a, b, rfl, hb, rfl⟩ := iter_aff_total hi ht
  exact ⟨a, b, hn, hb, rfl⟩

theorem aff_derives {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {e₁ e₂ : Tm Γ .nat} {a b : Nat}
    (h₁ : Derives ρ e₁ (Val.ofNat a)) (h₂ : Derives ρ e₂ (Val.ofNat b)) :
    Derives ρ (.recNat e₁ e₂ (.succ (.succ (.var .here)))) (Val.ofNat (b + 2 * a)) :=
  Derives.recNat_iff.mpr ⟨_, h₁, iter_aff_of h₂ a⟩

/-- A numeral below a numeral is that numeral. -/
theorem ofNat_le_trans {k m : Nat} {u : Val .nat} (h₁ : Val.ofNat k ⊑ u) (h₂ : u ⊑ Val.ofNat m) :
    k = m :=
  ofNat_le_ofNat (Le.trans h₁ h₂)

/-- A value of a choice between two numerals is below one of them. -/
theorem choice_le {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {u : Val .nat} {m k : Nat}
    (h : Derives ρ (.choice (Val.ofNat m).quote (Val.ofNat k).quote) u) :
    u ⊑ Val.ofNat m ∨ u ⊑ Val.ofNat k := by
  rcases Derives.choice_iff.mp h with h | h
  · exact .inl (Derives.quote_iff.mp h)
  · exact .inr (Derives.quote_iff.mp h)

theorem choice_of_left {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {m k : Nat} :
    Derives ρ (.choice (Val.ofNat m).quote (Val.ofNat k).quote) (Val.ofNat m) :=
  .choiceL (Derives.quote_iff.mpr (Le.refl _))

theorem choice_of_right {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {m k : Nat} :
    Derives ρ (.choice (Val.ofNat m).quote (Val.ofNat k).quote) (Val.ofNat k) :=
  .choiceR (Derives.quote_iff.mpr (Le.refl _))

/-- **D2, distinguishable arguments.** `call2` observes exactly `a + 2b` for `a ∈ {0, 1}` and
`b ∈ {2, 3}`: `4, 5, 6, 7`. -/
theorem call2_obs (v : Val .nat) :
    Obs (source% call2) v ↔ ∃ a b, (a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3) ∧ v = Val.ofNat (a + 2 * b) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨ua, ha, h⟩ := Derives.let_iff.mp h
    obtain ⟨ub, hb, h⟩ := Derives.let_iff.mp h
    obtain ⟨b, a, hb', ha', rfl⟩ := aff_total h ht
    have lb := Derives.var_iff.mp hb'
    have la := Derives.var_iff.mp ha'
    refine ⟨a, b, ?_, ?_, rfl⟩
    · rcases choice_le (m := 0) (k := 1) ha with h | h
      · exact .inl (ofNat_le_trans la h)
      · exact .inr (ofNat_le_trans la h)
    · rcases choice_le (m := 2) (k := 3) hb with h | h
      · exact .inl (ofNat_le_trans lb h)
      · exact .inr (ofNat_le_trans lb h)
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨Total.ofNat _, .let_ (u := Val.ofNat a) ?_ (.let_ (u := Val.ofNat b) ?_
      (aff_derives (var_self _) (var_self _)))⟩
    · rcases ha with rfl | rfl
      · exact choice_of_left (m := 0) (k := 1)
      · exact choice_of_right (m := 0) (k := 1)
    · rcases hb with rfl | rfl
      · exact choice_of_left (m := 2) (k := 3)
      · exact choice_of_right (m := 2) (k := 3)

theorem call2_not_obs_two : ¬ Obs (source% call2) (Val.ofNat 2) := by
  rw [call2_obs]
  rintro ⟨a, b, ha, hb, h⟩
  have := Cleap.Source.Val.ofNat_injective h
  omega

/-- **D3.** `g (1 ? 2)` binds the choice once and uses it twice: it observes exactly the doubled
values. -/
theorem call1_obs (v : Val .nat) :
    Obs (source% call1) v ↔ ∃ k, (k = 1 ∨ k = 2) ∧ v = Val.ofNat (k + k) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, h⟩ := Derives.let_iff.mp h
    obtain ⟨a, b, ha, hb, rfl⟩ := Cleap.Source.Recursion.add_total h ht
    have la := Derives.var_iff.mp ha
    have lb := Derives.var_iff.mp hb
    rcases choice_le (m := 1) (k := 2) hu with hc | hc
    · obtain rfl := ofNat_le_trans la hc
      obtain rfl := ofNat_le_trans lb hc
      exact ⟨1, .inl rfl, rfl⟩
    · obtain rfl := ofNat_le_trans la hc
      obtain rfl := ofNat_le_trans lb hc
      exact ⟨2, .inr rfl, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Total.ofNat _, .let_ (u := Val.ofNat k) ?_
      (Cleap.Source.Recursion.add_derives (var_self _) (var_self _))⟩
    rcases hk with rfl | rfl
    · exact choice_of_left (m := 1) (k := 2)
    · exact choice_of_right (m := 1) (k := 2)

theorem call1_not_obs_three : ¬ Obs (source% call1) (Val.ofNat 3) := by
  rw [call1_obs]
  rintro ⟨k, hk, h⟩
  have := Cleap.Source.Val.ofNat_injective h
  omega

/-! ## D4: two mutants of the reader -/

/-- The choices at other contexts. -/
def twoThree₀ : Tm [] .nat := .choice (.succ (.succ .nzero)) (.succ (.succ (.succ .nzero)))
def zeroOne₁ : Tm [.nat] .nat := .choice .nzero (.succ .nzero)

/-- **Mutant 1, binders reversed**: the reader binds the second argument first, so `f2`'s `a`
receives `2 ? 3` and `b` receives `0 ? 1`. -/
def call2Rev : Tm [] .nat := .let_ twoThree₀ (.let_ zeroOne₁ f2Open)

/-- With one argument there is nothing to reverse. -/
def call1Rev : Tm [] .nat := .let_ oneTwo gOpen
theorem call1Rev_eq : call1Rev = source% call1 := rfl

/-- The reversed reader observes `2 = 2 + 2·0`, which the call excludes. -/
theorem call2Rev_obs_two : Obs call2Rev (Val.ofNat 2) :=
  ⟨Total.ofNat _, .let_ (u := Val.ofNat 2) (choice_of_left (m := 2) (k := 3))
    (.let_ (u := Val.ofNat 0) (choice_of_left (m := 0) (k := 1))
      (aff_derives (a := 0) (b := 2) (var_self _) (var_self _)))⟩

theorem call2Rev_caught : Obs call2Rev (Val.ofNat 2) ∧ ¬ Obs (source% call2) (Val.ofNat 2) :=
  ⟨call2Rev_obs_two, call2_not_obs_two⟩

/-- **Mutant 2, an argument duplicated**: the reader substitutes the argument at each use instead
of binding it once. -/
def call1Dup : Tm [] .nat := Tm.add oneTwo oneTwo

/-- The duplicating reader observes the mixed value `3 = 2 + 1`, which the call excludes. -/
theorem call1Dup_obs_three : Obs call1Dup (Val.ofNat 3) :=
  ⟨Total.ofNat _, Cleap.Source.Recursion.add_derives (a := 1) (b := 2)
    (choice_of_left (m := 1) (k := 2)) (choice_of_right (m := 1) (k := 2))⟩

theorem call1Dup_caught : Obs call1Dup (Val.ofNat 3) ∧ ¬ Obs (source% call1) (Val.ofNat 3) :=
  ⟨call1Dup_obs_three, call1_not_obs_three⟩

/-- On `call2` duplication is harmless: `f2` uses each parameter once. -/
def call2Dup : Tm [] .nat := .recNat twoThree₀ zeroOne₀ (.succ (.succ (.var .here)))
where zeroOne₀ : Tm [] .nat := .choice .nzero (.succ .nzero)

theorem call2Dup_obs (v : Val .nat) : Obs call2Dup v ↔ Obs (source% call2) v := by
  rw [call2_obs]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨b, a, hb, ha, rfl⟩ := aff_total h ht
    refine ⟨a, b, ?_, ?_, rfl⟩
    · rcases choice_le (m := 0) (k := 1) ha with h | h
      · exact .inl (ofNat_le_ofNat h)
      · exact .inr (ofNat_le_ofNat h)
    · rcases choice_le (m := 2) (k := 3) hb with h | h
      · exact .inl (ofNat_le_ofNat h)
      · exact .inr (ofNat_le_ofNat h)
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨Total.ofNat _, aff_derives ?_ ?_⟩
    · rcases hb with rfl | rfl
      · exact choice_of_left (m := 2) (k := 3)
      · exact choice_of_right (m := 2) (k := 3)
    · rcases ha with rfl | rfl
      · exact choice_of_left (m := 0) (k := 1)
      · exact choice_of_right (m := 0) (k := 1)

/-- The reversal is not caught by the one-argument test, nor duplication by the two-argument
one: the two mutants fail independently. -/
theorem mutants_independent :
    call1Rev = source% call1 ∧ (∀ v, Obs call2Dup v ↔ Obs (source% call2) v) :=
  ⟨call1Rev_eq, call2Dup_obs⟩

/-! ## Demand: an argument bound by `let` is not forced -/

/-- A callee that ignores its parameter. -/
@[logic] def konst (_a : N) : N := N.zero

/-- A call whose argument fails. -/
@[logic] def callKonst : N := konst failed

theorem callKonst_reads : source% callKonst = .let_ (a := .nat) .failed .nzero := rfl

/-- The source `let` doesn't demand its value: the call observes `0` though its argument fails. -/
theorem callKonst_obs : Obs (source% callKonst) (Val.ofNat 0) :=
  ⟨Total.ofNat _, .let_ (u := .bot) (Derives.bot) .nzero⟩

/-- Nor does the target: the lifted call is `0` at every fuel. -/
theorem callKonst_L (n : Nat) : callKonst.L n = N.L.zero := rfl

/-! ## A chain of calls is read in linear time (Codex on PR 122) -/

/-- Thirty aliases, each calling the one before. A reader that validates a callee by a separate
read before reading the call visits `2 ^ 30` bodies here; the reader reads each body once. -/
@[logic] def alias0 : N := N.zero
@[logic] def alias1 : N := alias0
@[logic] def alias2 : N := alias1
@[logic] def alias3 : N := alias2
@[logic] def alias4 : N := alias3
@[logic] def alias5 : N := alias4
@[logic] def alias6 : N := alias5
@[logic] def alias7 : N := alias6
@[logic] def alias8 : N := alias7
@[logic] def alias9 : N := alias8
@[logic] def alias10 : N := alias9
@[logic] def alias11 : N := alias10
@[logic] def alias12 : N := alias11
@[logic] def alias13 : N := alias12
@[logic] def alias14 : N := alias13
@[logic] def alias15 : N := alias14
@[logic] def alias16 : N := alias15
@[logic] def alias17 : N := alias16
@[logic] def alias18 : N := alias17
@[logic] def alias19 : N := alias18
@[logic] def alias20 : N := alias19
@[logic] def alias21 : N := alias20
@[logic] def alias22 : N := alias21
@[logic] def alias23 : N := alias22
@[logic] def alias24 : N := alias23
@[logic] def alias25 : N := alias24
@[logic] def alias26 : N := alias25
@[logic] def alias27 : N := alias26
@[logic] def alias28 : N := alias27
@[logic] def alias29 : N := alias28
@[logic] def alias30 : N := alias29

theorem alias30_reads : source% alias30 = (.nzero : Tm [] .nat) := rfl

/-! ## J8: what stays out (M5) -/

/-- A higher-order callee. -/
@[logic] def hof (h : N → N) (x : N) : N := h x
@[logic] def callHof : N := hof g N.zero

/--
error: source%: the call of `Cleap.Bridge.CallReading.hof` is not in the fragment: its parameter `h` has a function type, so the call takes a higher-order argument
  LogicSkel.Cleap.Bridge.CallReading.hof LogicSkel.Cleap.Bridge.CallReading.g N.zero
-/
#guard_msgs in example : Tm [] .nat := source% callHof

/-- An unsaturated application, bound to a name and applied later. -/
@[logic] def unsatApp : N := let h : N → N := f2 N.zero; h N.zero

/--
error: source%: an unsaturated application of `Cleap.Bridge.CallReading.f2` (1 of its 2 arguments) is not in the fragment
  LogicSkel.Cleap.Bridge.CallReading.f2 N.zero
-/
#guard_msgs in example : Tm [] .nat := source% unsatApp

/-- A callee the reader refuses to read open: its body binds a function. -/
@[logic] def lamBody (a : N) : N := let h : N → N := fun _ => a; h a
@[logic] def callLamBody : N := lamBody N.zero

/--
error: source%: the call of `Cleap.Bridge.CallReading.lamBody` is not in the fragment: the reader can't read `Cleap.Bridge.CallReading.lamBody` open: source%: unsupported type
  N → N
(only a type with two constants, a Peano-shaped type, and pairs of such types)
-/
#guard_msgs in example : Tm [] .nat := source% callLamBody

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.CallReading.call2_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call2_paired

/-- info: 'Cleap.Bridge.CallReading.f2_open_cmpF' depends on axioms: [propext] -/
#guard_msgs in #print axioms f2_open_cmpF

/-- info: 'Cleap.Bridge.CallReading.call2_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms call2_obs

/-- info: 'Cleap.Bridge.CallReading.call1_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms call1_obs

/-- info: 'Cleap.Bridge.CallReading.call2Rev_caught' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call2Rev_caught

/-- info: 'Cleap.Bridge.CallReading.call1Dup_caught' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call1Dup_caught

/-- info: 'Cleap.Bridge.CallReading.mutants_independent' depends on axioms: [propext] -/
#guard_msgs in #print axioms mutants_independent

/-- info: 'Cleap.Bridge.CallReading.call2_reads' does not depend on any axioms -/
#guard_msgs in #print axioms call2_reads


end Cleap.Bridge.CallReading
