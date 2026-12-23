import Cleap.Bridge.PairEnvTests

/-!
# Cleap.Bridge.PairFrameTests: the discriminators of read sets, raising fuel and `Glue` (P9.5)

doc/TASK-P9.md G1, C5, J1, J4.

* **G1, an instance** (`glue_bit`, `bc_reads_root`): a field that reads one bit and returns a
  constant glues with itself, though every read set of it contains the bit's root. `Glue` is not
  independence.
* **C5** (`c5_refused`, `c5_source`): two fields that are the projections of one pair root have
  overlapping read sets at root granularity, so G3's hypothesis refuses them (J4); the environment
  rule pairs them with `let z := free; (fst z, snd z)`.
* **J1** (`j1_counterexample`): two fields that each answer `0` under **one** valuation, at fuels
  `0` and `1`, where the first answers `0` at every fuel (under other valuations), have no joint
  answer `(0, 0)`. Raising the first field's fuel by choosing a new valuation would claim one.
-/

namespace Cleap.Bridge.PairFrameTests

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env)
open Cleap.Bridge.PairComplete (rootOf)
open Cleap.Bridge.PairSourceLemma
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv
open Cleap.Bridge.PairEnvTests

/-- A valuation built from roots reads, at each ID, only its root's value. -/
theorem ofRoots_agree {r r' : List Nat → GTerm} :
    ∀ (i : ID), r (rootOf i) = r' (rootOf i) → Valuation.ofRoots r i = Valuation.ofRoots r' i
  | .prog _, h => h
  | .arg t i, h => by
    show KicsLean.nthD (Valuation.ofRoots r i).args t _ = KicsLean.nthD (Valuation.ofRoots r' i).args t _
    rw [ofRoots_agree i h]

/-- Two root assignments that differ only at `q` give valuations that agree on any `K` without
`q`. -/
theorem agree_off {K : Roots} {q : List Nat} (hq : q ∉ K) (g g' : GTerm) (r : List Nat → GTerm) :
    AgreeRoots K (Valuation.ofRoots fun p => if p = q then g else r p)
      (Valuation.ofRoots fun p => if p = q then g' else r p) := by
  intro i hi
  apply ofRoots_agree
  have hne : rootOf i ≠ q := fun e => hq (e ▸ hi)
  simp only [ite_eq_right hne]

/-! ## G1: a field reading one shared bit, returning a constant -/

/-- One branch root `[0]`. -/
def S1 : TypingCtx := fun p => if p = [0] then some .branch else none

theorem ok_S1 (r : List Nat → GTerm) : OK S1 (Valuation.ofRoots r) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun p s h => ?_⟩
  unfold S1 at h; split at h <;> cases h

/-- Reads the bit at root `[0]` and returns `false` on both sides. -/
def bc : KicsLean.Bool.L := .choice (.prog [0]) [0, 0] fun _ => .false

theorem bc_value {σ : Valuation} {u : Bool} (h : Instance σ bc u) : u = false := by
  revert h
  show Bool.L.sem σ bc = _ → _
  simp only [bc, Bool.L.sem]
  split <;> intro h <;> cases h; rfl

/-- **G1, an instance.** The field glues with itself (`glue_const`). -/
theorem glue_bit : Glue (β₁ := Bool) (β₂ := Bool) S1 (fun _ => bc) (fun _ => bc) :=
  glue_const S1 (fun _ => bc) false fun _ _ _ h => bc_value h

/-- **G1, the discriminator.** Every read set of the field contains the bit's root: the two
copies share it, and still glue. -/
theorem bc_reads_root (K : Roots) (h : Reads S1 K bc) : [0] ∈ K := by
  by_cases hK : [0] ∈ K
  · exact hK
  · have e := h _ _ (ok_S1 _) (ok_S1 _) (agree_off hK (.app 0 []) (.app 5 []) fun _ => .app 0 [])
    exact absurd e (by decide)

/-! ## C5: the projections of one pair root -/

/-- One root `[0]`, a pair of bits. -/
def S5 : TypingCtx := fun p => if p = [0] then some (.data (.prod .bool .bool)) else none

/-- The root's ground pair. -/
def gpair (b₁ b₂ : Bool) : GTerm := .app 0 [bitG b₁, bitG b₂]

theorem ok_S5 (b₁ b₂ : Bool) (r : List Nat → GTerm) :
    OK S5 (Valuation.ofRoots fun p => if p = [0] then gpair b₁ b₂ else r p) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun p s h => ?_⟩
  unfold S5 at h
  split at h
  · rename_i hp; cases h; subst hp
    show matchesTypeCode _ (if [0] = [0] then gpair b₁ b₂ else r [0]) = true
    rw [ite_eq_left rfl]; cases b₁ <;> cases b₂ <;> rfl
  · cases h

/-- The first projection: the root's first argument hole. -/
abbrev pa : KicsLean.Bool.L := .hole (.arg 0 (.prog [0]))
/-- The second projection. -/
abbrev pb : KicsLean.Bool.L := .hole (.arg 1 (.prog [0]))
/-- The pair root itself. -/
abbrev zh : Prod.L KicsLean.Bool.L KicsLean.Bool.L := .hole (.prog [0])

/-- A read set of either projection contains the pair's root. -/
theorem proj_reads_root (K : Roots) (t : Nat) (ht : t < 2)
    (h : Reads S5 K (KicsLean.Bool.L.hole (.arg t (.prog [0])))) : [0] ∈ K := by
  by_cases hK : [0] ∈ K
  · exact hK
  · have e := h _ _ (ok_S5 false false fun _ => gpair false false)
      (ok_S5 true true fun _ => gpair false false)
      (agree_off hK (gpair false false) (gpair true true) fun _ => gpair false false)
    match t, ht with
    | 0, _ => exact absurd e (by decide)
    | 1, _ => exact absurd e (by decide)

/-- **C5.** G3's hypothesis refuses the projections of one pair root: their read sets always
overlap at the root (J4, root granularity). -/
theorem c5_refused (KA KB : Roots) (hA : Reads S5 KA pa) (hB : Reads S5 KB pb) :
    ¬ ∀ p, p ∈ KA → p ∉ KB :=
  fun hd => hd _ (proj_reads_root KA 0 (by decide) hA) (proj_reads_root KB 1 (by decide) hB)

theorem bool_shape : ∀ {g : GTerm}, matchesTypeCode .bool g = true → ∃ b, g = bitG b
  | .app 0 [], _ => ⟨false, rfl⟩
  | .app 1 [], _ => ⟨true, rfl⟩
  | .app 0 (_ :: _), h => by simp [matchesTypeCode] at h
  | .app 1 (_ :: _), h => by simp [matchesTypeCode] at h
  | .app (_ + 2) _, h => by simp [matchesTypeCode] at h

theorem pair_shape : ∀ {g : GTerm}, matchesTypeCode (.prod .bool .bool) g = true →
    ∃ b₁ b₂, g = gpair b₁ b₂
  | .app 0 [g₁, g₂], h => by
    simp only [matchesTypeCode, Bool.and_eq_true] at h
    obtain ⟨b₁, rfl⟩ := bool_shape h.1
    obtain ⟨b₂, rfl⟩ := bool_shape h.2
    exact ⟨b₁, b₂, rfl⟩
  | .app 0 [], h => by simp [matchesTypeCode] at h
  | .app 0 [_], h => by simp [matchesTypeCode] at h
  | .app 0 (_ :: _ :: _ :: _), h => by simp [matchesTypeCode] at h
  | .app (_ + 1) _, h => by simp [matchesTypeCode] at h

/-- Under a valuation of `S5`, the pair root and its projections have values, and agree. -/
theorem c5_shape {σ : Valuation} (h : OK S5 σ) : ∃ b₁ b₂, Instance σ zh (b₁, b₂) ∧
    Instance σ pa b₁ ∧ Instance σ pb b₂ := by
  have hm := h.2 (.prog [0]) (.prod .bool .bool) rfl
  obtain ⟨b₁, b₂, e⟩ := pair_shape hm
  have c₀ : σ (.arg 0 (.prog [0])) = bitG b₁ := by
    have := h.1 (.prog [0]) 0 (by rw [e]; exact Nat.zero_lt_two)
    simp only [e] at this; exact this.symm
  have c₁ : σ (.arg 1 (.prog [0])) = bitG b₂ := by
    have := h.1 (.prog [0]) 1 (by rw [e]; exact Nat.one_lt_two)
    simp only [e] at this; exact this.symm
  refine ⟨b₁, b₂, ?_, sem_hole_bitG c₀, sem_hole_bitG c₁⟩
  show Sem.ofOption (Cleap.Std.ProdJoint.decodePair KicsLean.Bool.L KicsLean.Bool.L (σ (.prog [0]))) = _
  rw [e]; cases b₁ <;> cases b₂ <;> rfl

theorem inst_fun {α β : Type} [Semantics α β] {σ : Valuation} {t : α} {u v : β}
    (h₁ : Instance σ t u) (h₂ : Instance σ t v) : u = v := by
  have := h₁.symm.trans h₂; cases this; rfl

/-- `let z := free; (fst z, snd z)`, `z` a pair of bits. -/
def c5Tm : Tm [] (.pair .bit .bit) :=
  lets (.snoc .nil (.free : Tm [] (.pair .bit .bit))) (.pair (.fst (.var .here)) (.snd (.var .here)))

/-- C5's program: the two projections of root `[0]`. -/
def c5P : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) := fun _ _ => .mk pa pb

theorem c5_root (n : Nat) : c5P n Supply.root = .mk pa pb := rfl

/-- The bits above an approximate pair of bits. -/
def pbits : Val (.pair .bit .bit) → Bool × Bool
  | .pair w₁ w₂ => (bitOf w₁, bitOf w₂)
  | _ => (false, false)

theorem le_pbits : ∀ w : Val (.pair .bit .bit), w ⊑ Faithful.enc (pbits w)
  | .bot => .bot
  | .pair w₁ w₂ => .pair (le_bitOf w₁) (le_bitOf w₂)

/-- **C5.** The environment rule pairs the projections: one shared binding `z`, realised by the
pair root; both fields keep the realisation. -/
theorem c5_source : SourceLevel S5 c5Tm Faithful.enc c5P := by
  refine SourceLevel.env_rule c5_root (.snoc .nil (.free : Tm [] (.pair .bit .bit)))
    (.fst (.var .here)) (.snd (.var .here)) (fun _ σ => .cons (valOf σ zh) .nil) extSame
    (fun _ _ _ => ⟨trivial, .free⟩) ?_ ?_ ?_ ?_ ?_ merge_same
  · rintro (_ | ⟨w, ⟨⟩⟩) - - - - -
    obtain ⟨b₁, b₂⟩ := pbits w
    refine ⟨0, _, ok_S5 (pbits w).1 (pbits w).2 fun _ => gpair false false,
      Cleap.Source.Env.Le.cons ?_ fun _ x => nomatch x⟩
    obtain ⟨c₁, c₂, iz, -, -⟩ := c5_shape (ok_S5 (pbits w).1 (pbits w).2 fun _ => gpair false false)
    have e : (c₁, c₂) = pbits w := by
      have iz' : Instance (Valuation.ofRoots fun p => if p = [0] then gpair (pbits w).1 (pbits w).2
          else gpair false false) zh ((pbits w).1, (pbits w).2) := by
        show Sem.ofOption (Cleap.Std.ProdJoint.decodePair KicsLean.Bool.L KicsLean.Bool.L _) = _
        show Sem.ofOption (Cleap.Std.ProdJoint.decodePair KicsLean.Bool.L KicsLean.Bool.L
          (if [0] = [0] then gpair (pbits w).1 (pbits w).2 else gpair false false)) = _
        rw [ite_eq_left rfl]; cases (pbits w).1 <;> cases (pbits w).2 <;> rfl
      exact inst_fun iz iz'
    rw [valOf_of_instance iz, e]; exact le_pbits w
  · intro n σ u h i
    obtain ⟨b₁, b₂, iz, ia, -⟩ := c5_shape h
    rw [inst_fun i ia]
    refine Derives.fst_iff.mpr (.inr (.var ?_))
    show _ ⊑ valOf σ zh
    rw [valOf_of_instance iz]
    exact .pair (Cleap.Source.Le.refl _) .bot
  · intro n σ v h i
    obtain ⟨b₁, b₂, iz, -, ib⟩ := c5_shape h
    rw [inst_fun i ib]
    refine Derives.snd_iff.mpr (.inr (.var ?_))
    show _ ⊑ valOf σ zh
    rw [valOf_of_instance iz]
    exact .pair .bot (Cleap.Source.Le.refl _)
  · intro n₀ σ₀ u h₀ d
    obtain ⟨b₁, b₂, iz, ia, -⟩ := c5_shape h₀
    rcases Derives.fst_iff.mp d with hb | d'
    · have := Faithful.total (a := .bit) u; rw [hb] at this; cases this
    have hle : Val.pair (Faithful.enc u) .bot ⊑ valOf σ₀ zh := Derives.var_iff.mp d'
    rw [valOf_of_instance iz] at hle
    cases hle with
    | pair h₁ _ =>
      have e := Faithful.injective ((Faithful.total u).le_eq h₁)
      exact ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, e ▸ ia⟩
  · intro n₀ σ₀ v h₀ d
    obtain ⟨b₁, b₂, iz, -, ib⟩ := c5_shape h₀
    rcases Derives.snd_iff.mp d with hb | d'
    · have := Faithful.total (a := .bit) v; rw [hb] at this; cases this
    have hle : Val.pair .bot (Faithful.enc v) ⊑ valOf σ₀ zh := Derives.var_iff.mp d'
    rw [valOf_of_instance iz] at hle
    cases hle with
    | pair _ h₂ =>
      have e := Faithful.injective ((Faithful.total v).le_eq h₂)
      exact ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, e ▸ ib⟩

/-! ## J1: raising fuel needs the original valuation -/

open KicsLean (num)

/-- One number root `[0]`, `x`. -/
def SN : TypingCtx := fun p => if p = [0] then some (.data .nat) else none

/-- `x` set to `k`. -/
def σn (k : Nat) : Valuation := Valuation.ofRoots fun _ => num k

theorem ok_σn (k : Nat) : OK SN (σn k) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun p s h => ?_⟩
  unfold SN at h; split at h
  · cases h; exact AtomPaired.matchesTypeCode_num k
  · cases h

theorem decode_zero : ∀ {g : GTerm}, N.L.decode g = some 0 → g = .app 0 []
  | .app 0 [], _ => rfl
  | .app 1 [h], hd => by
    have e : N.L.decode (.app 1 [h]) = (N.L.decode h).map (· + 1) := rfl
    rw [e] at hd
    cases hx : N.L.decode h with
    | none => rw [hx] at hd; cases hd
    | some x => rw [hx] at hd; cases hd
  | .app 0 (_ :: _), hd => by cases hd
  | .app 1 [], hd => by cases hd
  | .app 1 (_ :: _ :: _), hd => by cases hd
  | .app (_ + 2) _, hd => by cases hd

/-- The first field: `0` when `x` is zero at fuel 0, and `0` when `x` is a successor from fuel 1. -/
def jA : Nat → KicsLean.N.L
  | 0 => .guard (.prog [9]) (.bind [(.prog [0], .ctor 0 0)]) .zero
  | _ + 1 => .guard (.prog [9]) (.bind [(.prog [0], .ctor 1 1)]) .zero

/-- The second field: cut at fuel 0, `x` from fuel 1. -/
def jB : Nat → KicsLean.N.L
  | 0 => .cut
  | _ + 1 => .hole (.prog [0])

/-- **J1, the discriminator.** Under the one valuation `x = 0`, the first field answers `0` at
fuel 0 and the second answers `0` at fuel 1; the first answers `0` at every fuel, under some
valuation. Yet `(0, 0)` is no joint answer: raising the first field to fuel 1 by choosing a new
valuation (`x = 1`) loses the link with the second, and a merge would claim a false answer. The
first field is not monotone at its original valuation, so `MergeOn.of_reads` does not apply. -/
theorem j1_counterexample :
    Instance (σn 0) (jA 0) 0 ∧ Instance (σn 0) (jB 1) 0 ∧
      (∀ m, ∃ σ, OK SN σ ∧ Instance σ (jA m) 0) ∧ ¬ Mono (β := Nat) SN jA ∧
      ¬ ∃ n σ, OK SN σ ∧ Instance σ (jA n) 0 ∧ Instance σ (jB n) 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro m
    cases m with
    | zero => exact ⟨σn 0, ok_σn 0, rfl⟩
    | succ m => exact ⟨σn 1, ok_σn 1, rfl⟩
  · intro h
    have e : N.L.sem (σn 0) (jA 1) = .value 0 := h 0 1 (σn 0) 0 (by decide) (ok_σn 0) rfl
    have f : N.L.sem (σn 0) (jA 1) = .fail := rfl
    rw [f] at e; cases e
  · rintro ⟨n, σ, -, ha, hb⟩
    cases n with
    | zero => cases hb
    | succ n =>
      have ha' : N.L.sem σ (jA (n + 1)) = .value 0 := ha
      have hb' : Sem.ofOption (N.L.decode (σ (.prog [0]))) = .value 0 := hb
      have hd : N.L.decode (σ (.prog [0])) = some 0 := by
        revert hb'; cases N.L.decode (σ (.prog [0])) <;> intro h <;> cases h; rfl
      have hz := decode_zero hd
      simp only [jA, N.L.sem, Constraint.gate_bind] at ha'
      split at ha'
      · rename_i hh
        have e : (Constraint.bind [(.prog [0], .ctor 1 1)]).holds σ =
            ((σ (.prog [0])).ctorIs 1 1 && true) := rfl
        rw [e, hz] at hh
        cases hh
      · cases ha'

end Cleap.Bridge.PairFrameTests

/-! ## Axioms (pinned; C6) -/

/-- info: 'Cleap.Bridge.PairFrameTests.glue_bit' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrameTests.glue_bit
/-- info: 'Cleap.Bridge.PairFrameTests.c5_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrameTests.c5_source
/-- info: 'Cleap.Bridge.PairFrameTests.j1_counterexample' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairFrameTests.j1_counterexample
