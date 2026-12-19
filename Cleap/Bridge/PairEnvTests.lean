import Cleap.Bridge.PairEnv
import Cleap.Bridge.PairSourceNest

/-!
# Cleap.Bridge.PairEnvTests: the environment rule on examples (steps P9.3, P9.5)

doc/TASK-P9.md G5, C1–C3. Every `SourceLevel` here is proved by the environment rule
(`Cleap.Bridge.PairEnv.SourceLevel.env_rule`) from statements about one field at a time; no joint
relation of two fields is proved by hand.

* `nest_rule`: `let x := free; let y := free; (x, (x, y))` for any faithful type, from a
  realisation of the two unknowns by two runtime terms. Its observations are the triples whose
  first two positions agree (`obs_nest_iff`).
* **G5** `nestQ_source_env`: step P7's `nestQ_source` again, by `nest_rule`.
* **C1** (`c1_four`): the same over bits: exactly four observations. Independent ranges for the
  three positions would give eight (`c1_not_indep`, naming `(false, (true, false))`), conflating
  `x` with `y` two (`c1_not_conflated`, naming `(false, (false, true))`).
* **C2** (`c2_eight`): a private unknown inside the first field only multiplies the count by two
  for that field alone. Its fields extend the realisation at a private root, and merge by roots
  (step P9.2).
* **C3** (`c3_source`): `let z := failed; (0, 1)` pairs: the rule doesn't demand the binding (J6).
  A rule that asked for a total value of every shared binding would refuse it (`c3_no_total`).
-/

namespace Cleap.Bridge.PairEnvTests

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx Var)
open Cleap.Bridge.PairSourceLemma
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv

/-! ## `(x, (x, y))` for any faithful type -/

section Nest

variable {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]

/-- The shared bindings `x := free; y := free`. -/
def nestBinds (a : Ty) : Binds [a, a] := .snoc (.snoc .nil .free) .free

/-- `x`, under the bindings. -/
def nx {a : Ty} : Tm [a, a] a := .var (.there .here)

/-- `y`, under the bindings. -/
def ny {a : Ty} : Tm [a, a] a := .var .here

/-- `let x := free; let y := free; (x, (x, y))`. -/
def nestTm (a : Ty) : Tm [] (.pair a (.pair a a)) := lets (nestBinds a) (.pair nx (.pair nx ny))

/-- The realisation of `x` and `y` by the runtime terms `tx` and `ty`. -/
def nestEnv (tx ty : α) : Nat → Valuation → Env [a, a] :=
  fun _ σ => .cons (valOf σ ty) (.cons (valOf σ tx) .nil)

theorem var_sound {Γ : Ctx} {ρ : Env Γ} {x : Var Γ a} {σ : Valuation} {t : α} {u : β}
    (he : ρ.get x = valOf σ t) (h : Instance σ t u) : Derives ρ (.var x) (Faithful.enc u) :=
  Derives.var_iff.mpr (by rw [he, valOf_of_instance h]; exact Cleap.Source.Le.refl _)

theorem var_complete {Γ : Ctx} {ρ : Env Γ} {x : Var Γ a} {σ : Valuation} {t : α} {u : β}
    (he : ρ.get x = valOf σ t) (h : Derives ρ (.var x) (Faithful.enc u)) : Instance σ t u :=
  instance_of_le_valOf (he ▸ Derives.var_iff.mp h)

/-- **`(x, (x, y))` by the environment rule.** The fields `tx` and `mk tx ty` keep the
realisation (no private choice); every pair of approximate values of `x` and `y` is realised. -/
theorem nest_rule {S : TypingCtx} {P : Program (Prod.L α (Prod.L α α))} {tx ty : α}
    (hP : ∀ n, P n Supply.root = .mk tx (.mk tx ty))
    (hreal : ∀ wx wy : Val a, ∃ σ, OK S σ ∧ wx ⊑ valOf σ tx ∧ wy ⊑ valOf σ ty) :
    SourceLevel S (nestTm a) Faithful.enc P := by
  refine SourceLevel.env_rule hP (nestBinds a) nx (.pair nx ny) (nestEnv tx ty) extSame
    (fun _ _ _ => ⟨⟨trivial, .free⟩, .free⟩) ?_ ?_ ?_ ?_ ?_ merge_same
  · rintro (_ | ⟨wy, _ | ⟨wx, ⟨⟩⟩⟩) - - - - -
    obtain ⟨σ, hσ, hx, hy⟩ := hreal wx wy
    exact ⟨0, σ, hσ, Cleap.Source.Env.Le.cons hy (Cleap.Source.Env.Le.cons hx fun _ x => nomatch x)⟩
  · intro n σ u _ i
    exact var_sound rfl i
  · rintro n σ ⟨v, w⟩ _ i
    obtain ⟨iv, iw⟩ := (Cleap.Std.ProdJoint.joint_instance σ tx ty v w).1 i
    exact Derives.pair_pair_iff.mpr ⟨var_sound rfl iv, var_sound rfl iw⟩
  · intro n₀ σ₀ u h₀ d
    exact ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, var_complete rfl d⟩
  · rintro n₀ σ₀ ⟨v, w⟩ h₀ d
    obtain ⟨dv, dw⟩ := Derives.pair_pair_iff.mp d
    exact ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩,
      (Cleap.Std.ProdJoint.joint_instance σ₀ tx ty v w).2 ⟨var_complete rfl dv, var_complete rfl dw⟩⟩

/-- The observations of `(x, (x, y))`: the first two positions agree. -/
theorem obs_nest_iff (u v w : β) :
    Obs (nestTm a) (Faithful.enc (u, (v, w))) ↔ u = v := by
  show Obs (nestTm a) (.pair (Faithful.enc u) (.pair (Faithful.enc v) (Faithful.enc w))) ↔ u = v
  unfold nestTm
  rw [obs_lets_pair_iff]
  constructor
  · rintro ⟨-, -, (_ | ⟨wy, _ | ⟨wx, ⟨⟩⟩⟩), -, d₁, d₂⟩
    obtain ⟨d₃, -⟩ := Derives.pair_pair_iff.mp d₂
    have e₁ := (Faithful.total u).le_eq (Derives.var_iff.mp d₁)
    have e₂ := (Faithful.total v).le_eq (Derives.var_iff.mp d₃)
    exact Faithful.injective (e₁.trans e₂.symm)
  · rintro rfl
    refine ⟨Faithful.total u, Total.pair (Faithful.total u) (Faithful.total w),
      .cons (Faithful.enc w) (.cons (Faithful.enc u) .nil), ⟨⟨trivial, .free⟩, .free⟩, ?_, ?_⟩
    · exact .var (Cleap.Source.Le.refl _)
    · exact Derives.pair_pair_iff.mpr ⟨.var (Cleap.Source.Le.refl _), .var (Cleap.Source.Le.refl _)⟩

end Nest

/-! ## G5: `nestQ` by the rule -/

section NestQ

open Cleap.Tests (N)
open Cleap.Bridge.PairSourceNest

/-- The Peano number of a natural number. -/
def peN : Nat → N
  | 0 => .zero
  | k + 1 => .succ (peN k)

/-- An approximate number is below the numeral of its successor count. -/
theorem le_encN : ∀ (v : Val .nat), v ⊑ encN (peN (PairComplete.totN v)) := by
  suffices ∀ k (v : Val .nat), PairComplete.totN v = k → v ⊑ encN (peN k) from
    fun v => this _ v rfl
  intro k
  induction k with
  | zero => intro v hv; cases v with
    | bot => exact .bot
    | nzero => exact .nzero
    | succ u => exact absurd hv (Nat.succ_ne_zero _)
  | succ k ih => intro v hv; cases v with
    | bot => exact .bot
    | nzero => exact absurd hv.symm (Nat.succ_ne_zero _)
    | succ u => exact .succ (ih u (Nat.succ.inj hv))

/-- **G5.** `nestQ_source` of step P7, by the environment rule: no joint relation is proved by
hand. -/
theorem nestQ_source_env : SourceLevel nestQ.ctx (source% nestQ) Faithful.enc nestQ.L := by
  rw [x1_nestQ]
  refine nest_rule (tx := hx) (ty := hy) nestQ_root fun wx wy => ?_
  refine ⟨σof (peN (PairComplete.totN wx)) (peN (PairComplete.totN wy)), σof_ok _ _, ?_, ?_⟩
  · rw [valOf_of_instance (hx_inst _ _)]; exact le_encN wx
  · rw [valOf_of_instance (hy_inst _ _)]; exact le_encN wy

end NestQ

/-! ## Bits -/

/-- The ground term of a bit. -/
def bitG : Bool → GTerm
  | false => .app 0 []
  | true => .app 1 []

/-- The bit above an approximate bit. -/
def bitOf : Val .bit → Bool
  | .one => true
  | _ => false

theorem le_bitOf : ∀ w : Val .bit, w ⊑ Faithful.enc (bitOf w)
  | .bot => .bot
  | .zero => .zero
  | .one => .one

theorem matches_bitG (b : Bool) : matchesTypeCode .bool (bitG b) = true := by cases b <;> rfl

theorem sem_hole_bitG {σ : Valuation} {i : ID} {b : Bool} (h : σ i = bitG b) :
    Instance σ (KicsLean.Bool.L.hole i) b := by
  show Sem.ofOption (Bool.L.decode (σ i)) = _
  rw [h]; cases b <;> rfl

/-- Three bit roots, `[0]`, `[1]` and `[2]`. -/
def S3 : TypingCtx := fun p => if p = [0] ∨ p = [1] ∨ p = [2] then some (.data .bool) else none

/-- Bits `x`, `y`, `z` at roots `[0]`, `[1]`, `[2]`. -/
def σbits (x y z : Bool) : Valuation :=
  Valuation.ofRoots fun p => if p = [0] then bitG x else if p = [1] then bitG y else bitG z

theorem σbits_ok (x y z : Bool) : OK S3 (σbits x y z) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun p s h => ?_⟩
  unfold S3 at h
  split at h
  · cases h
    show matchesTypeCode .bool (if p = [0] then bitG x else if p = [1] then bitG y else bitG z) = true
    split
    · exact matches_bitG _
    · split <;> exact matches_bitG _
  · cases h

/-- The hole of a bit root. -/
abbrev hb (k : Nat) : KicsLean.Bool.L := .hole (.prog [k])

theorem hb_reads (k : Nat) : Reads S3 [[k]] (hb k) := reads_B (.hole (List.mem_singleton_self _))

/-! ## C1: `(x, (x, y))` over bits -/

/-- C1's program: `x` at root `[0]`, `y` at root `[1]`. -/
def c1P : Program (Prod.L KicsLean.Bool.L (Prod.L KicsLean.Bool.L KicsLean.Bool.L)) :=
  fun _ _ => .mk (hb 0) (.mk (hb 0) (hb 1))

theorem c1_source : SourceLevel S3 (nestTm .bit) Faithful.enc c1P := by
  refine nest_rule (tx := hb 0) (ty := hb 1) (fun _ => rfl) fun wx wy => ?_
  refine ⟨σbits (bitOf wx) (bitOf wy) false, σbits_ok _ _ _, ?_, ?_⟩
  · rw [valOf_of_instance (sem_hole_bitG rfl)]; exact le_bitOf wx
  · rw [valOf_of_instance (sem_hole_bitG rfl)]; exact le_bitOf wy

theorem c1_answers_iff (u v w : Bool) : answers S3 c1P (u, (v, w)) ↔ u = v := by
  rw [← c1_source, obs_nest_iff]

/-- The four observations of C1. -/
def c1Obs : List (Bool × (Bool × Bool)) :=
  [(false, (false, false)), (false, (false, true)), (true, (true, false)), (true, (true, true))]

/-- **C1.** Exactly four observations. -/
theorem c1_four (p : Bool × (Bool × Bool)) : answers S3 c1P p ↔ p ∈ c1Obs := by
  obtain ⟨u, v, w⟩ := p
  rw [c1_answers_iff]
  cases u <;> cases v <;> cases w <;> decide

/-- **C1.** Not independent ranges for the three positions (which would give eight). -/
theorem c1_not_indep : ¬ answers S3 c1P (false, (true, false)) := by
  rw [c1_answers_iff]; decide

/-- **C1.** Not `x` conflated with `y` (which would give two). -/
theorem c1_not_conflated : answers S3 c1P (false, (false, true)) := by
  rw [c1_answers_iff]

/-! ## C2: a private unknown inside one field -/

/-- The first field of C2: `let z := free; (x, z)`, with `z` private to it. -/
def c2A : Tm [.bit, .bit] (.pair .bit .bit) := .let_ .free (.pair (.var (.there (.there .here))) (.var .here))

/-- `let x := free; let y := free; (let z := free; (x, z), (x, y))`. -/
def c2Tm : Tm [] (.pair (.pair .bit .bit) (.pair .bit .bit)) := lets (nestBinds .bit) (.pair c2A (.pair nx ny))

/-- C2's program: the private `z` at root `[2]`, read by the first field only. -/
def c2P : Program (Prod.L (Prod.L KicsLean.Bool.L KicsLean.Bool.L) (Prod.L KicsLean.Bool.L KicsLean.Bool.L)) :=
  fun _ _ => .mk (.mk (hb 0) (hb 2)) (.mk (hb 0) (hb 1))

theorem c2_root (n : Nat) : c2P n Supply.root = .mk (.mk (hb 0) (hb 2)) (.mk (hb 0) (hb 1)) := rfl

/-- The shared roots of C2. -/
abbrev c2X : Roots := [[0], [1]]

theorem c2_merge : MergeExt (β₁ := Bool × Bool) (β₂ := Bool × Bool) S3 (extAgree c2X)
    (fun _ => Prod.L.mk (hb 0) (hb 2)) (fun _ => Prod.L.mk (hb 0) (hb 1)) :=
  merge_of_mergeOn (MergeOn.of_reads (fun _ => [[0], [2]]) (fun _ => [[0], [1]])
    (fun _ => reads_mk ((hb_reads 0).mono (by decide : ∀ p, p ∈ [[0]] → p ∈ [[0], [2]]))
      ((hb_reads 2).mono (by decide : ∀ p, p ∈ [[2]] → p ∈ [[0], [2]])))
    (fun _ => reads_mk ((hb_reads 0).mono (by decide : ∀ p, p ∈ [[0]] → p ∈ c2X))
      ((hb_reads 1).mono (by decide : ∀ p, p ∈ [[1]] → p ∈ c2X)))
    (fun _ _ _ h => h) (Mono.const _ _) (Mono.const _ _))

/-- **C2, by the rule.** The first field extends the realisation at its private root `[2]`; the
extensions keep the shared roots and merge by roots. -/
theorem c2_source : SourceLevel S3 c2Tm Faithful.enc c2P := by
  refine SourceLevel.env_rule c2_root (nestBinds .bit) c2A (.pair nx ny)
    (nestEnv (hb 0) (hb 1)) (extAgree c2X) (fun _ _ _ => ⟨⟨trivial, .free⟩, .free⟩) ?_ ?_ ?_ ?_ ?_
    c2_merge
  · rintro (_ | ⟨wy, _ | ⟨wx, ⟨⟩⟩⟩) - - - - -
    refine ⟨0, σbits (bitOf wx) (bitOf wy) false, σbits_ok _ _ _, Cleap.Source.Env.Le.cons ?_
      (Cleap.Source.Env.Le.cons ?_ fun _ x => nomatch x)⟩
    · rw [valOf_of_instance (sem_hole_bitG rfl)]; exact le_bitOf wy
    · rw [valOf_of_instance (sem_hole_bitG rfl)]; exact le_bitOf wx
  · rintro n σ ⟨u, c⟩ _ i
    obtain ⟨iu, ic⟩ := (Cleap.Std.ProdJoint.joint_instance σ (hb 0) (hb 2) u c).1 i
    exact Derives.let_iff.mpr ⟨Faithful.enc c, .free,
      Derives.pair_pair_iff.mpr ⟨var_sound rfl iu, .var (Cleap.Source.Le.refl _)⟩⟩
  · rintro n σ ⟨v, w⟩ _ i
    obtain ⟨iv, iw⟩ := (Cleap.Std.ProdJoint.joint_instance σ (hb 0) (hb 1) v w).1 i
    exact Derives.pair_pair_iff.mpr ⟨var_sound rfl iv, var_sound rfl iw⟩
  · rintro n₀ σ₀ ⟨u, c⟩ h₀ d
    obtain ⟨wz, -, d'⟩ := Derives.let_iff.mp d
    obtain ⟨dx, -⟩ := Derives.pair_pair_iff.mp d'
    have iu : Instance σ₀ (hb 0) u := var_complete rfl dx
    -- The private choice: root `[2]` set to `c`, every other root kept.
    let σ := merge [[2]] (σbits c c c) σ₀
    have hσ : OK S3 σ := merge_ok (σbits_ok c c c) h₀
    have hk : AgreeRoots c2X σ σ₀ := merge_right (by decide) _ _
    refine ⟨n₀, σ, hσ, hk, (Cleap.Std.ProdJoint.joint_instance σ (hb 0) (hb 2) u c).2 ⟨?_, ?_⟩⟩
    · exact (hb_reads 0).instance h₀ hσ (hk.symm.mono (by decide)) iu
    · exact sem_hole_bitG rfl
  · rintro n₀ σ₀ ⟨v, w⟩ h₀ d
    obtain ⟨dv, dw⟩ := Derives.pair_pair_iff.mp d
    exact ⟨n₀, σ₀, h₀, AgreeRoots.refl _ _,
      (Cleap.Std.ProdJoint.joint_instance σ₀ (hb 0) (hb 1) v w).2 ⟨var_complete rfl dv, var_complete rfl dw⟩⟩

theorem c2_obs_iff (u c v w : Bool) : Obs c2Tm (Faithful.enc ((u, c), (v, w))) ↔ u = v := by
  show Obs c2Tm (.pair (.pair (Faithful.enc u) (Faithful.enc c))
    (.pair (Faithful.enc v) (Faithful.enc w))) ↔ u = v
  unfold c2Tm
  rw [obs_lets_pair_iff]
  constructor
  · rintro ⟨-, -, (_ | ⟨wy, _ | ⟨wx, ⟨⟩⟩⟩), -, d₁, d₂⟩
    obtain ⟨_, -, d'⟩ := Derives.let_iff.mp d₁
    obtain ⟨dx, -⟩ := Derives.pair_pair_iff.mp d'
    obtain ⟨d₃, -⟩ := Derives.pair_pair_iff.mp d₂
    have e₁ := (Faithful.total u).le_eq (Derives.var_iff.mp dx)
    have e₂ := (Faithful.total v).le_eq (Derives.var_iff.mp d₃)
    exact Faithful.injective (e₁.trans e₂.symm)
  · rintro rfl
    refine ⟨Total.pair (Faithful.total u) (Faithful.total c),
      Total.pair (Faithful.total u) (Faithful.total w),
      .cons (Faithful.enc w) (.cons (Faithful.enc u) .nil), ⟨⟨trivial, .free⟩, .free⟩, ?_, ?_⟩
    · exact Derives.let_iff.mpr ⟨Faithful.enc c, .free, Derives.pair_pair_iff.mpr
        ⟨.var (Cleap.Source.Le.refl _), .var (Cleap.Source.Le.refl _)⟩⟩
    · exact Derives.pair_pair_iff.mpr ⟨.var (Cleap.Source.Le.refl _), .var (Cleap.Source.Le.refl _)⟩

/-- The eight observations of C2: C1's four, times the two values of the private `z`. -/
def c2Obs : List ((Bool × Bool) × (Bool × Bool)) :=
  [((false, false), (false, false)), ((false, false), (false, true)),
   ((false, true), (false, false)), ((false, true), (false, true)),
   ((true, false), (true, false)), ((true, false), (true, true)),
   ((true, true), (true, false)), ((true, true), (true, true))]

/-- **C2.** Exactly eight observations: the private unknown multiplies the count for its field
alone. -/
theorem c2_eight (p : (Bool × Bool) × (Bool × Bool)) : answers S3 c2P p ↔ p ∈ c2Obs := by
  obtain ⟨⟨u, c⟩, ⟨v, w⟩⟩ := p
  rw [← c2_source, c2_obs_iff]
  cases u <;> cases c <;> cases v <;> cases w <;> decide

/-! ## C3: an unused binding that fails -/

/-- `let z := failed; (0, 1)`: the binding is a number with no value, and unused. -/
def c3Tm : Tm [] (.pair .bit .bit) := lets (.snoc .nil (.failed : Tm [] .nat)) (.pair .zero .one)

/-- C3's program: the two constants. -/
def c3P : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) := fun _ _ => .mk .false .true

theorem c3_root (n : Nat) : c3P n Supply.root = .mk .false .true := rfl

/-- No roots. -/
def S0 : TypingCtx := fun _ => none

theorem ok_S0 : OK S0 (Valuation.ofRoots fun _ => .app 0 []) :=
  ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun _ _ h => nomatch h⟩

theorem inst_false {σ : Valuation} {u : Bool} (h : Instance σ KicsLean.Bool.L.false u) : u = false := by
  cases h; rfl

theorem inst_true {σ : Valuation} {u : Bool} (h : Instance σ KicsLean.Bool.L.true u) : u = true := by
  cases h; rfl

/-- **C3.** A pair of constants under a failing, unused binding pairs: the binding is realised by
`⊥`, which it derives (J6). -/
theorem c3_source : SourceLevel S0 c3Tm Faithful.enc c3P := by
  refine SourceLevel.env_rule c3_root (.snoc .nil (.failed : Tm [] .nat)) .zero .one
    (fun _ _ => .cons .bot .nil) extSame (fun _ _ _ => ⟨trivial, .bot⟩) ?_ ?_ ?_ ?_ ?_ merge_same
  · rintro (_ | ⟨w, ⟨⟩⟩) - - ⟨-, dw⟩ - -
    rw [Derives.failed_iff.mp dw]
    exact ⟨0, _, ok_S0, Cleap.Source.Env.Le.cons .bot fun _ x => nomatch x⟩
  · intro _ _ u _ i; rw [inst_false i]; exact .zero
  · intro _ _ v _ i; rw [inst_true i]; exact .one
  · intro n₀ σ₀ u h₀ d
    have hu : u = false := by
      cases u
      · rfl
      · have := Derives.zero_iff.mp d; cases this
    subst hu; exact ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, rfl⟩
  · intro n₀ σ₀ v h₀ d
    have hv : v = true := by
      cases v
      · have := Derives.one_iff.mp d; cases this
      · rfl
    subst hv; exact ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, rfl⟩

/-- **C3, discriminator.** A rule that asked every shared binding for a total value before either
field runs would refuse C3: the binding has none. -/
theorem c3_no_total : ¬ ∃ w : Val .nat, Total w ∧ Derives .nil (.failed : Tm [] .nat) w := by
  rintro ⟨w, hw, d⟩
  rw [Derives.failed_iff.mp d] at hw
  cases hw

end Cleap.Bridge.PairEnvTests

/-! ## Axioms (pinned; C6) -/

/-- info: 'Cleap.Bridge.PairEnvTests.nestQ_source_env' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvTests.nestQ_source_env
/-- info: 'Cleap.Bridge.PairEnvTests.c1_four' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvTests.c1_four
/-- info: 'Cleap.Bridge.PairEnvTests.c2_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvTests.c2_eight
/-- info: 'Cleap.Bridge.PairEnvTests.c3_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvTests.c3_source
