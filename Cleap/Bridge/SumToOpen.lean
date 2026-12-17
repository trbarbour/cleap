import Cleap.Bridge.SumChoice
import Cleap.Tests.SumTo
import Cleap.Source.Recursion

/-!
# Cleap.Bridge.SumToOpen: the open pairing of `sumTo` and its instantiation (after K2, H13)

doc/REVIEW-K2-DESIGN.md H13 (Astra's review of step K2, accepted 17 December).

`sumTo k` has a parameter, so its body is a term with one free variable: `sumToOpen : Tm [.nat]
.nat`, `let x := free; let y := free; (add x y =:= #k) &> x`. The pairing is stated *open*,
over a typed environment that binds `#k` to a target term `kt`:

* `sumTo_open_snd`: soundness, for every `kt` with no atom whose holes decide (`DecOK`);
* `sumTo_open_cmpF`: completeness, under the support and freshness side conditions the rules
  need: the two unknowns' roots are typed as numbers and are not among the roots `R` the
  environment reads;
* `sumToCall_paired`: the instantiation. `sumToCall := sumTo (1 ? 2)` pairs with
  `let k := 1 ? 2; sumToOpen`, by `Snd.let_` and `CmpF.let_` over the open results. That term is
  the reader's term of `sumChoice` (`sumChoice_open`, by `rfl`), so the call and the inlined body
  pair with the same source term;
* `sumTo_source` (the reader half): `source% sumTo` is read open in its parameter, and is
  `sumToOpen` by `rfl`, so the open pairing is the pairing of the reader's term of `sumTo`
  (`sumTo_source_snd`, `sumTo_source_cmpF`, `sumToCall_paired_source`). Reading a *call* of a
  parameterised declaration (`source% sumToCall`) stays outside the fragment.

**The `(k, x)` regression.** Returning the choice beside the answer shows whether `k` is shared:
`let k := 1 ? 2; (k, sumToOpen)` observes exactly `(1, 0), (1, 1), (2, 0), (2, 1), (2, 2)`
(`kx_obs`), and the target `kxT` finds exactly those five, exhaustively (`kxT_rows`). Two mutants
are told apart: `k` fixed at `2` loses `(1, 0)` and `(1, 1)` (`kFixed_not_obs`), and an
independent second choice admits `(1, 2)` (`indep_obs`), which `kx` excludes
(`kx_not_obs_one_two`); their targets agree (`kFixedT_rows`, `indepT_rows`). The pair-valued
pairing of `kx` itself (a joint relation on pairs) is step P1.4's.
-/

namespace Cleap.Bridge.SumToOpen

open Cleap.Source (Obs Val Tm Total Derives Env Var Le)
open KicsLean (Valuation Coherent ID)
open Cleap.Tests (N)
open PVal PairSound PairComplete PairCompleteF PairUnify PairRec PairRecGen PairUnifyGen
open Cleap.Bridge.AtomPairedGen (s₀ hl toRef_choice2)
open Cleap.Bridge.SumChoice
open KicsLean.N.L (NoAtom)

/-! ## The open term and its target -/

/-- `sumTo`'s body, open in its target `#k`. -/
def sumToOpen : Tm [.nat] .nat :=
  .let_ .free (.let_ .free
    (.guard (.eq (Tm.add Cleap.Source.Unknowns.v1 Cleap.Source.Examples.v0) (.var (.there (.there .here))))
      (.var (.there .here))))

/-- The choice of targets in the source. -/
def kS : Tm [] .nat := .choice (.succ .nzero) (.succ (.succ .nzero))

/-- **The anchor.** The reader's term of `sumChoice` is the open body under `let k := 1 ? 2`. -/
theorem sumChoice_open : source% sumChoice = .let_ kS sumToOpen := rfl

/-- The reference target of `sumTo` at supply `s` and target term `kt`. -/
def sumToR (n : Nat) (s : KicsLean.Supply) (kt : KicsLean.N.L) : KicsLean.N.L :=
  KicsLean.ensure.L n
    (KicsLean.unify (Cleap.Supply.site 2 s)
      (addR n (.hole (Cleap.Supply.idAt 0 s)) (.hole (Cleap.Supply.idAt 1 s))) kt)
    (.hole (Cleap.Supply.idAt 0 s))

theorem sumTo_toRef (n : Nat) (s : KicsLean.Supply) (k : N.L) :
    (Cleap.Tests.SumTo.sumTo.L n s k).toRef = sumToR n s k.toRef := by
  simp only [Cleap.Tests.SumTo.sumTo.L, Cleap.Tests.Milestone.toRef_hom.ensure_L,
    _root_.Bool.L.toRef_ofRef, Cleap.Tests.Milestone.unify_eq, add_toRef]
  rfl

/-! ## The open pairing -/

/-- **Open soundness.** For every target term `kt` with no atom whose holes decide. -/
theorem sumTo_open_snd {σ : Valuation} (hσ : Coherent σ) (n : Nat) (s : KicsLean.Supply)
    {kt : KicsLean.N.L} (hna : NoAtom kt) (hdec : DecOK σ kt) :
    Snd σ (.cons (pval σ kt) .nil) sumToOpen (sumToR n s kt) :=
  Snd.let_ (t₁ := .hole (Cleap.Supply.idAt 0 s)) Snd.free
    (Snd.let_ (t₁ := .hole (Cleap.Supply.idAt 1 s)) Snd.free
      (Snd.unifyR hσ (NoAtom.addR n .hole .hole) hna hdec
        (add_snd hσ n _ _) (Snd.var (by rfl)) (Snd.var (by rfl))))

/-- **Open completeness.** The unknowns' roots `0 :: s` and `1 :: s` are typed as numbers and
fresh: not among the roots `R` the environment reads (and distinct). -/
theorem sumTo_open_cmpF {S : KicsLean.TypingCtx} {R : List (List Nat)} (s : KicsLean.Supply)
    {kt : KicsLean.N.L} (hS₀ : S (0 :: s) = some (.data .nat)) (hS₁ : S (1 :: s) = some (.data .nat))
    (h₀ : (0 :: s) ∉ R) (h₁ : (1 :: s) ∉ R) (hna : NoAtom kt) :
    CmpF S R (.cons kt .nil) sumToOpen fun n => sumToR n s kt := by
  have h₁' : (1 :: s) ∉ [0 :: s] ++ R := by
    intro h
    rcases List.mem_append.mp h with h | h
    · simp at h
    · exact h₁ h
  have m₀ : (0 :: s) ∈ [1 :: s] ++ ([0 :: s] ++ R) := by simp
  have m₁ : (1 :: s) ∈ [1 :: s] ++ ([0 :: s] ++ R) := by simp
  exact PairChecked.CmpF.let_ [0 :: s] (Cmp.free (p := 0 :: s) hS₀ h₀) (.hole (by simp [rootOf]))
    (PairChecked.CmpF.let_ [1 :: s] (Cmp.free (p := 1 :: s) hS₁ h₁') (.hole (by simp [rootOf]))
      (CmpF.unifyL (add_cmpF (.hole (Cleap.Supply.idAt 0 s)) (.hole (Cleap.Supply.idAt 1 s)))
        (Cmp.var (.there (.there .here))) (Cmp.var (.there .here))
        (fun _ k => Supp.addR k (.hole m₀) (.hole m₁))
        (fun h => h.2.2.1) (fun k => NoAtom.addR k .hole .hole) hna))

/-! ## The instantiation: `sumTo (1 ? 2)` -/

@[logic] def sumToCall : N :=
  Cleap.Tests.SumTo.sumTo (N.succ N.zero <|> N.succ (N.succ N.zero))

theorem sumToCall_toRef (n : Nat) : (sumToCall.L n s₀).toRef = sumToR n [1] kT := by
  simp only [sumToCall.L, sumTo_toRef, toRef_choice2]
  rfl

theorem sumToCall_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (.let_ kS sumToOpen) (sumToCall.L n s₀).toRef := by
  rw [sumToCall_toRef]
  exact Snd.let_ (t₁ := kT) (Snd.choice (Snd.succ Snd.nzero) (Snd.succ (Snd.succ Snd.nzero)))
    (sumTo_open_snd hσ n [1] kT_noAtom (kT_natHoles σ).decOK)

theorem sumToCall_cmpF : CmpF sumToCall.ctx [] .nil (.let_ kS sumToOpen)
    fun n => (sumToCall.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (sumToCall.L n KicsLean.Supply.root).toRef) = fun n => sumToR n [1] kT :=
    funext sumToCall_toRef
  rw [e]
  exact PairChecked.CmpF.let_ [[0]]
    (Cmp.choice (c := [0]) rfl (by decide) (Cmp.succ Cmp.nzero) (Cmp.succ (Cmp.succ Cmp.nzero))) kT_supp
    (sumTo_open_cmpF [1] rfl rfl (by decide) (by decide) kT_noAtom)

/-- **H13, the instantiation.** The call `sumTo (1 ? 2)` pairs with the open body under
`let k := 1 ? 2`, from the open pairing. -/
theorem sumToCall_paired : AtomPaired.SourceLevelA sumToCall.ctx (.let_ kS sumToOpen)
    AtomPaired.encNat fun n s => (sumToCall.L n s).toRef :=
  paired_ofFT (fun n σ hσ _ => sumToCall_snd n σ hσ) sumToCall_cmpF
    (by
      intro p s h
      simp only [sumToCall.ctx, sumToCall.ctxR, Cleap.Tests.SumTo.sumTo.ctxR] at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h)

/-- The call and the inlined body (`sumChoice`) pair with the same source term, the reader's
term of `sumChoice`. -/
theorem sumToCall_paired_reader : AtomPaired.SourceLevelA sumToCall.ctx (source% sumChoice)
    AtomPaired.encNat fun n s => (sumToCall.L n s).toRef := by
  rw [sumChoice_open]; exact sumToCall_paired

/-! ## The reader's open term -/

/-- **H13, the reader half.** The reader reads `sumTo` open in its parameter. -/
theorem sumTo_source : source% Cleap.Tests.SumTo.sumTo = sumToOpen := rfl

/-- The open pairing at the reader's term of `sumTo`. -/
theorem sumTo_source_snd {σ : Valuation} (hσ : Coherent σ) (n : Nat) (s : KicsLean.Supply)
    {kt : KicsLean.N.L} (hna : NoAtom kt) (hdec : DecOK σ kt) :
    Snd σ (.cons (pval σ kt) .nil) (source% Cleap.Tests.SumTo.sumTo) (sumToR n s kt) :=
  sumTo_open_snd hσ n s hna hdec

theorem sumTo_source_cmpF {S : KicsLean.TypingCtx} {R : List (List Nat)} (s : KicsLean.Supply)
    {kt : KicsLean.N.L} (hS₀ : S (0 :: s) = some (.data .nat)) (hS₁ : S (1 :: s) = some (.data .nat))
    (h₀ : (0 :: s) ∉ R) (h₁ : (1 :: s) ∉ R) (hna : NoAtom kt) :
    CmpF S R (.cons kt .nil) (source% Cleap.Tests.SumTo.sumTo) fun n => sumToR n s kt :=
  sumTo_open_cmpF s hS₀ hS₁ h₀ h₁ hna

/-- The call `sumTo (1 ? 2)` pairs with the reader's open term of `sumTo` under `let`. -/
theorem sumToCall_paired_source : AtomPaired.SourceLevelA sumToCall.ctx
    (.let_ kS (source% Cleap.Tests.SumTo.sumTo)) AtomPaired.encNat
    fun n s => (sumToCall.L n s).toRef :=
  sumToCall_paired

/-! ## The open term in the source -/

open Cleap.Source.Unknowns (v1_total var_self guard_total) in
/-- A total value of the open body is an `x` with `x + y` below the target. -/
theorem sumToOpen_total {u v : Val .nat} (ht : Total v)
    (h : Derives (.cons u .nil) sumToOpen v) : ∃ a b, Val.ofNat (b + a) ⊑ u ∧ v = Val.ofNat a := by
  obtain ⟨ux, -, h⟩ := Derives.let_iff.mp h
  obtain ⟨uy, -, hb⟩ := Derives.let_iff.mp h
  obtain ⟨hc, hx⟩ := guard_total ht hb
  obtain ⟨w, tw, hw₁, hw₂⟩ := Derives.eq_one_iff.mp hc
  have hwu : w ⊑ u := Derives.var_iff.mp hw₂
  obtain ⟨a, b, ha, -, rfl⟩ := Cleap.Source.Recursion.add_total hw₁ tw
  have e₁ := v1_total (Total.ofNat a) ha
  have e₂ := v1_total ht hx
  exact ⟨a, b, hwu, e₂.trans e₁.symm⟩

open Cleap.Source.Unknowns (var_self) in
/-- Every solution of `x + y = k` is a value of the open body at `k`. -/
theorem sumToOpen_derives (a b : Nat) :
    Derives (.cons (Val.ofNat (a + b)) .nil) sumToOpen (Val.ofNat a) := by
  refine .let_ (u := Val.ofNat a) .free (.let_ (u := Val.ofNat b) .free
    (.guard (.eq (w := Val.ofNat (a + b)) (Total.ofNat _) ?_ (Derives.var_iff.mpr (Le.refl _)))
      (var_self _)))
  rw [Nat.add_comm a b]
  exact Cleap.Source.Recursion.add_derives (var_self _) (var_self _)

/-- The source choice of targets gives a value below `1` or below `2`. -/
theorem kS_le {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {u : Val .nat}
    (h : Derives ρ (.choice (.succ .nzero) (.succ (.succ .nzero))) u) :
    u ⊑ Val.ofNat 1 ∨ u ⊑ Val.ofNat 2 := by
  rcases Derives.choice_iff.mp h with h | h
  · exact .inl ((Derives.quote_iff (u := Val.ofNat 1)).mp h)
  · exact .inr ((Derives.quote_iff (u := Val.ofNat 2)).mp h)

theorem ofNat_le_ofNat {m n : Nat} (h : Val.ofNat m ⊑ Val.ofNat n) : m = n :=
  Cleap.Source.Val.ofNat_injective ((Total.ofNat m).le_eq h)

/-! ## The `(k, x)` regression -/

/-- `let k := 1 ? 2; (k, sumTo k)`, with `sumTo k` as the open body. -/
def kxS : Tm [] (.pair .nat .nat) := .let_ kS (.pair (.var .here) sumToOpen)

/-- The mutant with `k` fixed at `2`. -/
def kFixedS : Tm [] (.pair .nat .nat) := .let_ (.succ (.succ .nzero)) (.pair (.var .here) sumToOpen)

/-- The mutant with an independent second choice. -/
def indepS : Tm [] (.pair .nat .nat) := .pair kS (.let_ kS sumToOpen)

/-- A pair of numerals. -/
abbrev P (a b : Nat) : Val (.pair .nat .nat) := .pair (Val.ofNat a) (Val.ofNat b)

open Cleap.Source.Unknowns (var_self) in
/-- **The joint relation in the source.** `kx` observes `(k, x)` exactly when `k` is `1` or `2`
and `x + y = k` for some `y`: the `k` returned is the one the answer solved. -/
theorem kx_obs (v : Val (.pair .nat .nat)) :
    Obs kxS v ↔ ∃ a b, (a + b = 1 ∨ a + b = 2) ∧ v = P (a + b) a := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    rcases Derives.pair_iff.mp hb with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      have e₁ : v₁ = u := t₁.le_eq (Derives.var_iff.mp h₁)
      subst e₁
      obtain ⟨a, b, hle, rfl⟩ := sumToOpen_total t₂ h₂
      have e₂ : Val.ofNat (b + a) = v₁ := (Total.ofNat _).le_eq hle
      subst e₂
      refine ⟨a, b, ?_, by rw [Nat.add_comm a b]⟩
      rcases kS_le hu with h | h
      · exact .inl (by have := ofNat_le_ofNat h; omega)
      · exact .inr (by have := ofNat_le_ofNat h; omega)
  · rintro ⟨a, b, hk, rfl⟩
    refine ⟨.pair (Total.ofNat _) (Total.ofNat _),
      .let_ (u := Val.ofNat (a + b)) ?_ (.pair (var_self _) (sumToOpen_derives a b))⟩
    rcases hk with hk | hk <;> rw [hk]
    · exact .choiceL ((Derives.quote_iff (u := Val.ofNat 1)).mpr (Le.refl _))
    · exact .choiceR ((Derives.quote_iff (u := Val.ofNat 2)).mpr (Le.refl _))

/-- **The `(k, x)` regression, written out**: exactly five pairs. -/
theorem kx_obs_five (v : Val (.pair .nat .nat)) :
    Obs kxS v ↔ v = P 1 0 ∨ v = P 1 1 ∨ v = P 2 0 ∨ v = P 2 1 ∨ v = P 2 2 := by
  rw [kx_obs]
  constructor
  · rintro ⟨a, b, hk | hk, rfl⟩ <;> rw [hk]
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, .inl rfl, rfl⟩
    · exact ⟨1, 0, .inl rfl, rfl⟩
    · exact ⟨0, 2, .inr rfl, rfl⟩
    · exact ⟨1, 1, .inr rfl, rfl⟩
    · exact ⟨2, 0, .inr rfl, rfl⟩

/-- `kx` does not observe `(1, 2)`. -/
theorem kx_not_obs_one_two : ¬ Obs kxS (P 1 2) := by
  rw [kx_obs]
  rintro ⟨a, b, hk, h⟩
  simp only [P, Val.pair.injEq] at h
  have h₁ := Cleap.Source.Val.ofNat_injective h.1
  have h₂ := Cleap.Source.Val.ofNat_injective h.2
  omega

/-- **Mutant: `k` fixed at `2`.** Every observation has first component `2`, so `(1, 0)` and
`(1, 1)` are lost. -/
theorem kFixed_fst {x y : Val .nat} (h : Obs kFixedS (.pair x y)) : x = Val.ofNat 2 := by
  obtain ⟨ht, h⟩ := h
  obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
  rcases Derives.pair_iff.mp hb with he | ⟨v₁, v₂, he, h₁, -⟩
  · cases he
  · simp only [Val.pair.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨t₁, -⟩ := Total.pair_iff.mp ht
    have e₁ : x = u := t₁.le_eq (Derives.var_iff.mp h₁)
    subst e₁
    exact t₁.le_eq ((Derives.quote_iff (u := Val.ofNat 2)).mp hu)

theorem kFixed_not_obs : ¬ Obs kFixedS (P 1 0) ∧ ¬ Obs kFixedS (P 1 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    exact absurd (Cleap.Source.Val.ofNat_injective (kFixed_fst h)) (by decide)

/-- **Mutant: an independent second choice** admits `(1, 2)`. -/
theorem indep_obs : Obs indepS (P 1 2) :=
  ⟨.pair (Total.ofNat _) (Total.ofNat _),
    .pair (.choiceL ((Derives.quote_iff (u := Val.ofNat 1)).mpr (Le.refl _)))
      (.let_ (u := Val.ofNat (2 + 0)) (.choiceR ((Derives.quote_iff (u := Val.ofNat 2)).mpr (Le.refl _)))
        (sumToOpen_derives 2 0))⟩

/-! ## The `(k, x)` regression in the target -/

@[logic] def kxT : N × N :=
  let k : N := N.succ N.zero <|> N.succ (N.succ N.zero)
  (k, Cleap.Tests.SumTo.sumTo k)

@[logic] def kFixedT : N × N :=
  let k : N := N.succ (N.succ N.zero)
  (k, Cleap.Tests.SumTo.sumTo k)

@[logic] def indepT : N × N :=
  (N.succ N.zero <|> N.succ (N.succ N.zero),
    Cleap.Tests.SumTo.sumTo (N.succ N.zero <|> N.succ (N.succ N.zero)))

/-- Ground pairs of a search result, and whether it is exhaustive. -/
def pairs (r : KicsLean.Result (_root_.Prod.L N.L N.L)) : List (Option (Option Nat × Option Nat)) × Bool :=
  (r.answers.map fun a => match a.value with
    | .mk x y => some (Cleap.Tests.Milestone.toNat? x, Cleap.Tests.Milestone.toNat? y)
    | _ => none, r.flags.exhaustive)

/-- **The joint relation in the target.** `kxT` finds exactly the five pairs of `kx_obs_five`,
exhaustively. -/
theorem kxT_rows : pairs (KicsLean.searchAt kxT.L 8) =
    ([some (some 1, some 0), some (some 2, some 0), some (some 1, some 1), some (some 2, some 1),
      some (some 2, some 2)], true) := by
  decide +kernel

/-- The mutants' targets: `k` fixed at `2` finds only first component `2`; the independent
choice finds `(1, 2)`. -/
theorem kFixedT_rows : pairs (KicsLean.searchAt kFixedT.L 8) =
    ([some (some 2, some 0), some (some 2, some 1), some (some 2, some 2)], true) := by
  decide +kernel

theorem indepT_rows : (some (some 1, some 2)) ∈ (pairs (KicsLean.searchAt indepT.L 8)).1 ∧
    (pairs (KicsLean.searchAt indepT.L 8)).2 = true := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.SumToOpen.sumTo_open_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTo_open_snd

/-- info: 'Cleap.Bridge.SumToOpen.sumTo_open_cmpF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTo_open_cmpF

/-- info: 'Cleap.Bridge.SumToOpen.sumToCall_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumToCall_paired

/-- info: 'Cleap.Bridge.SumToOpen.sumToCall_paired_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumToCall_paired_reader

/-- info: 'Cleap.Bridge.SumToOpen.kx_obs_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kx_obs_five

/-- info: 'Cleap.Bridge.SumToOpen.kx_not_obs_one_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kx_not_obs_one_two

/-- info: 'Cleap.Bridge.SumToOpen.kFixed_not_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms kFixed_not_obs

/-- info: 'Cleap.Bridge.SumToOpen.indep_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms indep_obs

/-- info: 'Cleap.Bridge.SumToOpen.indepT_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms indepT_rows

/-- info: 'Cleap.Bridge.SumToOpen.sumToCall_paired_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumToCall_paired_source

/-- info: 'Cleap.Bridge.SumToOpen.kxT_rows' does not depend on any axioms -/
#guard_msgs in #print axioms kxT_rows

/-- info: 'Cleap.Bridge.SumToOpen.kFixedT_rows' does not depend on any axioms -/
#guard_msgs in #print axioms kFixedT_rows

end Cleap.Bridge.SumToOpen
