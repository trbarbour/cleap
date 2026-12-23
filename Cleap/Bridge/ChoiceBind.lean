import KicsLean.NegProjection
import Cleap.Bridge.DetTrack
import Cleap.Bridge.ChoicePick
import Cleap.Bridge.PairCase
library_module bridge

/-!
# Cleap.Bridge.ChoiceBind: a non-deterministic dependent binding (step G9.3)

doc/TASK-G9.md D4, C3, T1; Fable's ruling on G9 (2). A binding `let z := e` whose right side makes a
choice (`let y := free; let z := (y ? succ y); (z, z)`) is realised by **one runtime term** `t`, the
term the lifted program shares for `z`, and a **footprint** `F`: the roots of `t`'s choice IDs. The
sequential rule reads the body in the environment extended by `valOf σ t`, under **one** valuation `σ`,
so every read of `z` has one identity: the one value `valOf σ t`. Nothing is substituted into the
occurrences of `z`.

* `ChoiceT S F E e t`: the binding's realisation. Soundness: under every valuation, `e` derives
  `t`'s value. Completeness: every value `e` derives at `σ₀` is below `t`'s value at a valuation that
  agrees with `σ₀` off the footprint (so the earlier observations, the public agreement and the typing
  are kept). `ChoiceT.ofDet`: a deterministic binding (step G9.2, `DetT`) is the instance with the empty
  footprint.
* `derives_let_choice`: **the sequential rule** (D4).
* `c3_choiceT`, `c3_sound`, `c3_complete`: the hand instance for C3's query `c3q`.
* T1 at source level: `c3_no_mixed` (no derived total result is a mixed pair) and the scratch rule
  `DerivesSubst` that substitutes the bound term into both occurrences, which admits `(0, 1)`
  (`subst_mixed`).
-/

namespace Cleap.Bridge.ChoiceBind

open KicsLean (Valuation TypingCtx ID Instance Semantics)
open Cleap.Source (Val Ty Tm Derives Env Ctx Var Total)
open Cleap.Bridge.PairEnv (valOf valOf_of_instance instance_of_le_valOf)
open Cleap.Bridge.PairEnvKit (FS FC HoleScalar)
open Cleap.Bridge.PairFrame (OK)
open Cleap.Bridge.DetBind (DetT)

/-- Two valuations agree **off** the roots `F`. -/
def AgreeOff (F : List (List Nat)) (σ σ' : Valuation) : Prop :=
  ∀ i, KicsLean.NegProjection.rootOf i ∉ F → σ i = σ' i

theorem AgreeOff.refl (F : List (List Nat)) (σ : Valuation) : AgreeOff F σ σ := fun _ _ => rfl

section Rule

variable {S : TypingCtx} {Γ : Ctx} {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]

/-- **A binding realised by one runtime term with a footprint** (D4). -/
structure ChoiceT (S : TypingCtx) (F : List (List Nat)) (E : Valuation → Env Γ) (e : Tm Γ a)
    (t : α) : Prop where
  /-- Under every valuation the bound term derives the runtime term's value. -/
  sound : ∀ σ, OK S σ → Derives (E σ) e (valOf (a := a) σ t)
  /-- Every derived value is below the runtime term's value at a valuation agreeing off `F`. -/
  complete : ∀ σ₀ w, OK S σ₀ → Derives (E σ₀) e w →
    ∃ σ, OK S σ ∧ AgreeOff F σ σ₀ ∧ w ⊑ valOf (a := a) σ t

/-- A deterministic binding is the instance with the empty footprint. -/
theorem ChoiceT.ofDet {E : Valuation → Env Γ} {e : Tm Γ a} {f : Env Γ → Val a} {t : α}
    (hf : DetT e f) (ht : ∀ σ, OK S σ → f (E σ) = valOf (a := a) σ t) : ChoiceT S [] E e t where
  sound σ h := (hf.derives _ _).mpr (ht σ h ▸ Cleap.Source.Le.refl _)
  complete σ₀ _ h d := ⟨σ₀, h, AgreeOff.refl _ _, ht σ₀ h ▸ (hf.derives _ _).mp d⟩

/-- **The sequential rule** (D4): the body is read in the environment extended by the one value
`valOf σ t`, under one valuation, for soundness; for completeness, at a valuation that agrees with
`σ₀` off the footprint, on which the earlier environment does not depend. -/
theorem derives_let_choice {F : List (List Nat)} {E : Valuation → Env Γ} {e : Tm Γ a} {t : α}
    (h : ChoiceT S F E e t) (hE : ∀ σ σ', AgreeOff F σ σ' → E σ = E σ') {c : Ty}
    (b : Tm (a :: Γ) c) :
    (∀ σ v, OK S σ → Derives (.cons (valOf (a := a) σ t) (E σ)) b v →
        Derives (E σ) (.let_ e b) v) ∧
    (∀ σ₀ v, OK S σ₀ → Derives (E σ₀) (.let_ e b) v →
        ∃ σ, OK S σ ∧ AgreeOff F σ σ₀ ∧ Derives (.cons (valOf (a := a) σ t) (E σ)) b v) := by
  refine ⟨fun σ v hσ d => Derives.let_iff.mpr ⟨_, h.sound σ hσ, d⟩, fun σ₀ v h₀ d => ?_⟩
  obtain ⟨w, hw, hb⟩ := Derives.let_iff.mp d
  obtain ⟨σ, hσ, hag, hle⟩ := h.complete σ₀ w h₀ hw
  refine ⟨σ, hσ, hag, ?_⟩
  rw [hE σ σ₀ hag]
  exact hb.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Cleap.Source.Le.refl _))

end Rule

/-! ## The hand instance for C3: `let z := (y ? succ y)` over a number `y` -/

section C3

open Cleap.Std (N)

/-- The valuation `σ` with the decision `k` (no arguments) at the root ID `.prog p`. -/
def setDec (p : List Nat) (k : Nat) (σ : Valuation) : Valuation :=
  fun j => if j = .prog p then .app k [] else σ j

theorem setDec_at (p : List Nat) (k : Nat) (σ : Valuation) : setDec p k σ (.prog p) = .app k [] :=
  ite_eq_left rfl

theorem agreeOff_setDec (p : List Nat) (k : Nat) (σ : Valuation) :
    AgreeOff [p] (setDec p k σ) σ := by
  intro j hj
  unfold setDec
  rw [ite_eq_right]
  rintro rfl
  exact hj (List.mem_singleton.mpr rfl)

/-- Setting a decision at an untyped root keeps a valuation coherent and well typed. -/
theorem ok_setDec {S : TypingCtx} {p : List Nat} (hS : S p = none) (k : Nat) {σ : Valuation}
    (h : OK S σ) : OK S (setDec p k σ) := by
  refine ⟨fun j t ht => ?_, fun j c hc => ?_⟩
  · by_cases hj : j = .prog p
    · subst hj
      simp only [setDec_at, KicsLean.GTerm.arity, KicsLean.GTerm.args, List.length_nil] at ht
      exact absurd ht (Nat.not_lt_zero _)
    · have e₁ : setDec p k σ j = σ j := ite_eq_right hj
      have e₂ : setDec p k σ (.arg t j) = σ (.arg t j) := ite_eq_right (fun e => by cases e)
      have ht' : t < (σ j).arity := e₁ ▸ ht
      rw [e₂, ← h.1 j t ht']
      congr 1
      rw [e₁]
  · by_cases hj : j = .prog p
    · subst hj
      simp [KicsLean.typeCodeOf, hS] at hc
    · have e₁ : setDec p k σ j = σ j := ite_eq_right hj
      rw [e₁]
      exact h.2 j c hc

/-- The meaning of a lifted number is the meaning of its reference term. -/
theorem sem_N (σ : Valuation) (t : N.L) :
    Semantics.sem σ t = KicsLean.Sem.map N.L.ofVal (KicsLean.N.L.sem σ t.toRef) := rfl

/-- A binary choice whose root holds the decision `k < 2` means its `k`-th branch. -/
theorem valOf_choice2_side {σ : Valuation} {p : List Nat} {k : Nat} (hk : k < 2)
    (h : σ (.prog p) = .app k []) (a b : Unit → N.L) :
    valOf (a := .nat) σ (Cleap.choice2 (.prog p) a b) =
      valOf (a := .nat) σ (if k = 0 then a () else b ()) := by
  have hch : KicsLean.choose σ (.prog p) [0, 0] = some k := by
    unfold KicsLean.choose; rw [h]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  unfold valOf
  rw [sem_N, sem_N, Cleap.Bridge.AtomPairedGen.toRef_choice2]
  unfold Cleap.choice2
  match k, hk with
  | 0, _ => simp only [KicsLean.NonDet.choice, KicsLean.N.L.sem, hch]; rfl
  | 1, _ => simp only [KicsLean.NonDet.choice, KicsLean.N.L.sem, hch]; rfl

/-- A binary choice means one of its branches, or nothing. -/
theorem valOf_choice2_cases (σ : Valuation) (i : ID) (a b : Unit → N.L) :
    valOf (a := .nat) σ (Cleap.choice2 i a b) = valOf (a := .nat) σ (a ()) ∨
      valOf (a := .nat) σ (Cleap.choice2 i a b) = valOf (a := .nat) σ (b ()) ∨
      valOf (a := .nat) σ (Cleap.choice2 i a b) = .bot := by
  unfold valOf
  rw [sem_N, sem_N, sem_N, Cleap.Bridge.AtomPairedGen.toRef_choice2]
  unfold Cleap.choice2
  simp only [KicsLean.NonDet.choice, KicsLean.N.L.sem]
  rcases KicsLean.choose σ i [0, 0] with _ | _ | _ | k
  · exact .inr (.inr rfl)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- **The rule for `y ? succ y`** over a number variable read by `y` (D4, C3): the binding is
realised by the shared runtime choice `choice2 (.prog p) (fun _ => y) (fun _ => y.succ)` with the
footprint `[p]`, its decision root. `p` is untyped (a decision, not a variable), and `y` does not read
it. -/
theorem choiceT_succ {S : TypingCtx} {Γ : Ctx} {E : Valuation → Env Γ} {x : Var Γ .nat}
    {p : List Nat} (hS : S p = none) (y : N.L)
    (hx : ∀ σ, (E σ).get x = valOf (a := .nat) σ y)
    (hy : ∀ σ, OK S σ → ∃ u : N, Instance σ y u)
    (hyR : ∀ σ σ', AgreeOff [p] σ σ' → valOf (a := .nat) σ y = valOf (a := .nat) σ' y) :
    ChoiceT (β := N) S [p] E (.choice (.var x) (.succ (.var x)))
      (Cleap.choice2 (.prog p) (fun _ => y) (fun _ => y.succ)) where
  sound σ hσ := by
    rcases valOf_choice2_cases σ (.prog p) (fun _ => y) (fun _ => y.succ) with h | h | h <;> rw [h]
    · exact .choiceL (Derives.var_iff.mpr (hx σ ▸ Cleap.Source.Le.refl _))
    · obtain ⟨u, hu⟩ := hy σ hσ
      rw [valOf_of_instance (DetTrack.instance_succ hu)]
      refine .choiceR (Derives.succ_iff.mpr (.inr ⟨Faithful.enc u, rfl, ?_⟩))
      exact Derives.var_iff.mpr (by rw [hx σ, valOf_of_instance hu]; exact Cleap.Source.Le.refl _)
    · exact .bot
  complete σ₀ w h₀ d := by
    rcases Derives.choice_iff.mp d with hv | hv
    · refine ⟨setDec p 0 σ₀, ok_setDec hS 0 h₀, agreeOff_setDec p 0 σ₀, ?_⟩
      rw [valOf_choice2_side (by decide) (setDec_at p 0 σ₀), ite_eq_left rfl,
        hyR _ _ (agreeOff_setDec p 0 σ₀), ← hx σ₀]
      exact Derives.var_iff.mp hv
    · rcases Derives.succ_iff.mp hv with rfl | ⟨w', rfl, hw'⟩
      · exact ⟨σ₀, h₀, AgreeOff.refl _ _, .bot⟩
      · have hσ := ok_setDec hS 1 h₀
        refine ⟨setDec p 1 σ₀, hσ, agreeOff_setDec p 1 σ₀, ?_⟩
        rw [valOf_choice2_side (by decide) (setDec_at p 1 σ₀), ite_eq_right (by decide)]
        obtain ⟨u, hu⟩ := hy _ hσ
        rw [valOf_of_instance (DetTrack.instance_succ hu)]
        have e : valOf (a := .nat) σ₀ y = Faithful.enc u := by
          rw [← hyR _ _ (agreeOff_setDec p 1 σ₀), valOf_of_instance hu]
        have hw := Derives.var_iff.mp hw'
        rw [hx σ₀, e] at hw
        exact .succ hw

end C3

/-! ## C3's query: the hand instance and T1 at source level -/

section Query

open Cleap.Std (N)

/-- The bound term of C3's second binding: `y ? succ y`, over `y` (the variable `here`). -/
def c3bind : Tm [.nat] .nat := .choice (.var .here) (.succ (.var .here))

/-- C3's body: `(z, z)`. -/
def c3body : Tm [.nat, .nat] (.pair .nat .nat) := .pair (.var .here) (.var .here)

/-- C3's source term: `let y := free; let z := (y ? succ y); (z, z)`. -/
def c3src : Tm [] (.pair .nat .nat) := .let_ .free (.let_ c3bind c3body)

/-- The body `(z, z)` derives the pair of the one value of `z`, twice. -/
theorem c3body_derives (u : Val .nat) (ρ : Env [.nat]) :
    Derives (.cons u ρ) c3body (.pair u u) :=
  Derives.pair_iff.mpr (.inr ⟨u, u, rfl, Derives.var_iff.mpr (Cleap.Source.Le.refl _),
    Derives.var_iff.mpr (Cleap.Source.Le.refl _)⟩)

/-- **The hand instance for C3** (D4, C3), at the binding of `z` over the realisation of `y` by a
runtime number `y` (step G5's hole): soundness, the pair of the one value `valOf σ t` (both reads, one
identity); completeness, every derived result is below that pair at a valuation agreeing off the
decision root. -/
theorem c3_instance {S : TypingCtx} {p : List Nat} (hS : S p = none) (y : N.L)
    (hy : ∀ σ, OK S σ → ∃ u : N, Instance σ y u)
    (hyR : ∀ σ σ', AgreeOff [p] σ σ' → valOf (a := .nat) σ y = valOf (a := .nat) σ' y) :
    let t := Cleap.choice2 (.prog p) (fun _ => y) (fun _ => y.succ)
    (∀ σ, OK S σ → Derives (.cons (valOf (a := .nat) σ y) .nil) (.let_ c3bind c3body)
        (.pair (valOf (a := .nat) σ t) (valOf (a := .nat) σ t))) ∧
    (∀ σ₀ v, OK S σ₀ → Derives (.cons (valOf (a := .nat) σ₀ y) .nil) (.let_ c3bind c3body) v →
        ∃ σ, OK S σ ∧ AgreeOff [p] σ σ₀ ∧
          v ⊑ .pair (valOf (a := .nat) σ t) (valOf (a := .nat) σ t)) := by
  intro t
  have hc := choiceT_succ (Γ := [.nat]) (E := fun σ => .cons (valOf (a := .nat) σ y) .nil)
    (x := .here) hS y (fun _ => rfl) hy hyR
  have hE : ∀ σ σ', AgreeOff [p] σ σ' →
      (Env.cons (valOf (a := .nat) σ y) .nil : Env [.nat]) = .cons (valOf (a := .nat) σ' y) .nil :=
    fun σ σ' h => by rw [hyR σ σ' h]
  obtain ⟨hs, hcpl⟩ := derives_let_choice hc hE c3body
  refine ⟨fun σ hσ => hs σ _ hσ (c3body_derives _ _), fun σ₀ v h₀ d => ?_⟩
  obtain ⟨σ, hσ, hag, hb⟩ := hcpl σ₀ v h₀ d
  refine ⟨σ, hσ, hag, ?_⟩
  rcases Derives.pair_iff.mp hb with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
  · exact .bot
  · exact .pair (Derives.var_iff.mp h₁) (Derives.var_iff.mp h₂)

/-- **T1 at source level**: no total result of C3's source term is a mixed pair; both fields are the
one value of `z`. -/
theorem c3_no_mixed {a b : Val .nat} (d : Derives .nil c3src (.pair a b)) (ha : Total a)
    (hb : Total b) : a = b := by
  obtain ⟨_, -, d₁⟩ := Derives.let_iff.mp d
  obtain ⟨w, -, d₂⟩ := Derives.let_iff.mp d₁
  rcases Derives.pair_iff.mp d₂ with h | ⟨v₁, v₂, e, h₁, h₂⟩
  · cases h
  · cases e
    rw [ha.le_eq (Derives.var_iff.mp h₁),
      hb.le_eq (Derives.var_iff.mp h₂)]

/-- **The scratch rule** (T1's foil): reading `let z := e; (z, z)` by substituting `e` into both
occurrences, as `(e, e)`. It is not the source semantics; it exists only to show what D4 excludes. -/
def DerivesSubst {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (v : Val (.pair .nat .nat)) : Prop :=
  Derives ρ (.pair e e) v

/-- The scratch rule admits the mixed pair `(0, 1)` for C3's binding at `y = 0`. -/
theorem subst_mixed :
    DerivesSubst (.cons .nzero .nil) c3bind (.pair .nzero (.succ .nzero)) :=
  Derives.pair_iff.mpr (.inr ⟨_, _, rfl,
    .choiceL (Derives.var_iff.mpr (Cleap.Source.Le.refl _)),
    .choiceR (Derives.succ_iff.mpr (.inr ⟨_, rfl, Derives.var_iff.mpr (Cleap.Source.Le.refl _)⟩))⟩)

/-- The source semantics does not: under the sequential rule the same binding at `y = 0` derives no
mixed pair. -/
theorem seq_not_mixed : ¬ Derives (.cons .nzero .nil) (.let_ c3bind c3body)
    (.pair .nzero (.succ .nzero)) := by
  intro d
  obtain ⟨w, -, d₂⟩ := Derives.let_iff.mp d
  rcases Derives.pair_iff.mp d₂ with h | ⟨v₁, v₂, e, h₁, h₂⟩
  · cases h
  · cases e
    have e₁ := Cleap.Source.Total.le_eq .nzero (Derives.var_iff.mp h₁)
    have e₂ := Cleap.Source.Total.le_eq (.succ .nzero) (Derives.var_iff.mp h₂)
    rw [← e₂] at e₁
    cases e₁

end Query

/-! ## G10.1: the field rule for a shared choice, realised by one decision (Y1, Y2, Y5) -/

section G10

open Cleap.Std (N)
open Cleap.Bridge.ChoicePick (pick)
open Cleap.Bridge.DetTrack (Tracks)

/-- **The meaning of a binary choice is the value its decision picks** (unconditionally): one
decision on the root for every read of the term. -/
theorem valOf_choice2 (σ : Valuation) (p : List Nat) (a b : Unit → N.L) :
    valOf (a := .nat) σ (Cleap.choice2 (.prog p) a b) =
      pick σ p (valOf (a := .nat) σ (a ())) (valOf (a := .nat) σ (b ())) := by
  unfold valOf pick
  rw [sem_N, sem_N, sem_N, Cleap.Bridge.AtomPairedGen.toRef_choice2]
  unfold Cleap.choice2
  simp only [KicsLean.NonDet.choice, KicsLean.N.L.sem]
  rcases KicsLean.choose σ (.prog p) [0, 0] with _ | _ | _ | k <;> rfl

/-- **Zero** tracks the constant `0`. -/
theorem Tracks.zero {Γ : Ctx} {S : TypingCtx} {E : Valuation → Env Γ} :
    Tracks (β := N) S E (fun _ => .nzero) N.L.zero := fun _ _ => ⟨N.zero, rfl, rfl⟩

/-- An instance is a total value below the meaning. -/
theorem instance_iff_le_valOf {σ : Valuation} {t : N.L} {u : N} :
    Instance σ t u ↔ Faithful.enc u ⊑ valOf (a := .nat) σ t :=
  ⟨fun i => valOf_of_instance (a := .nat) i ▸ Cleap.Source.Le.refl _, instance_of_le_valOf⟩

/-- **The runtime term `t` reads the value `f`** (G10.1; Fable's ruling on G10 (2)): at every OK
valuation its instances are exactly the total values below `f σ`. Unlike `Tracks`, a term may have
no instance (a choice whose root is undecided, read as `⊥`), so a shared choice and the
deterministic terms over it are covered. -/
def Reads (S : TypingCtx) (f : Valuation → Val .nat) (t : N.L) : Prop :=
  ∀ σ, OK S σ → ∀ u : N, Instance σ t u ↔ Faithful.enc u ⊑ f σ

/-- Every term reads its own meaning (a hole on its root, in particular). -/
theorem Reads.self {S : TypingCtx} (t : N.L) : Reads S (fun σ => valOf (a := .nat) σ t) t :=
  fun _ _ _ => instance_iff_le_valOf

/-- **Zero** reads `0`. -/
theorem Reads.zero {S : TypingCtx} : Reads S (fun _ => .nzero) N.L.zero := Reads.self _

/-- **A failure** reads `⊥`: an alternative with no answers (step G11.4). -/
theorem Reads.failed {S : TypingCtx} : Reads S (fun _ => .bot) (KicsLean.NonDet.fail : N.L) :=
  fun σ _ u => by
    constructor
    · intro i
      exact nomatch (show KicsLean.Sem.map N.L.ofVal .fail = .value u from i)
    · intro h
      exact absurd ((Faithful.total u).le_eq h) (Faithful.total u).ne_bot

/-- A tracked term reads its value. -/
theorem Reads.ofTracks {Γ : Ctx} {S : TypingCtx} {E : Valuation → Env Γ} {g : Env Γ → Val .nat}
    {t : N.L} (h : Tracks (β := N) S E g t) {f : Valuation → Val .nat} (hf : ∀ σ, f σ = g (E σ)) :
    Reads S f t := fun σ hσ u => by
  obtain ⟨u', i', e⟩ := h σ hσ
  rw [instance_iff_le_valOf, valOf_of_instance (a := .nat) i', hf σ, e]

/-- The instances of a successor. -/
theorem instance_succ_iff {σ : Valuation} {t : N.L} {u : N} :
    Instance σ (N.L.succ t) u ↔ ∃ u', u = N.succ u' ∧ Instance σ t u' := by
  constructor
  · intro h
    unfold Instance at h ⊢
    have h' : KicsLean.Sem.map N.L.ofVal ((KicsLean.N.L.sem σ t.toRef).map (· + 1)) = .value u := h
    revert h'
    cases e : KicsLean.N.L.sem σ t.toRef with
    | value k =>
      intro h'; cases h'
      exact ⟨N.L.ofVal k, rfl, show KicsLean.Sem.map N.L.ofVal (KicsLean.N.L.sem σ t.toRef) = _ by
        rw [e]; rfl⟩
    | fail => intro h'; cases h'
    | cut => intro h'; cases h'
  · rintro ⟨u', rfl, i⟩
    exact DetTrack.instance_succ i

/-- **The successor** reads the successor of the value (`succ ⊥` included: no instance). -/
theorem Reads.succ {S : TypingCtx} {g f : Valuation → Val .nat} {t : N.L} (h : Reads S g t)
    (hf : ∀ σ, f σ = .succ (g σ)) : Reads S f (N.L.succ t) := fun σ hσ u => by
  rw [instance_succ_iff, hf σ]
  constructor
  · rintro ⟨u', rfl, i⟩
    exact .succ ((h σ hσ u').mp i)
  · intro hl
    cases u with
    | zero => cases hl
    | succ u' =>
      cases hl with
      | succ hl => exact ⟨u', rfl, (h σ hσ u').mpr hl⟩

/-- **A shared binary choice** reads the value its decision on `p` picks among the values its
alternatives read: one decision for every read of the term (Y1, Y5). -/
theorem Reads.choice2 {S : TypingCtx} {fa fb f : Valuation → Val .nat} {p : List Nat} {tA tB : N.L}
    (ha : Reads S fa tA) (hb : Reads S fb tB) (hf : ∀ σ, f σ = pick σ p (fa σ) (fb σ)) :
    Reads S f (Cleap.choice2 (.prog p) (fun _ => tA) (fun _ => tB)) := fun σ hσ u => by
  rw [instance_iff_le_valOf, valOf_choice2, hf σ]
  unfold pick
  split
  · exact (instance_iff_le_valOf.symm.trans (ha σ hσ u))
  · exact (instance_iff_le_valOf.symm.trans (hb σ hσ u))
  · exact Iff.rfl

/-- **Rule `var` for a term that reads the variable's realisation**, soundness. -/
theorem FS.reads {Γ : Ctx} {S : TypingCtx} {E : Valuation → Env Γ} {x : Var Γ .nat} {t : N.L}
    (h : Reads S (fun σ => (E σ).get x) t) : FS (β := N) S E (.var x) t :=
  fun σ u hσ i => Derives.var_iff.mpr ((h σ hσ u).mp i)

/-- **Rule `var` for a term that reads the variable's realisation**, completeness keeping the
valuation. -/
theorem FC.reads {Γ : Ctx} {S : TypingCtx} {E : Valuation → Env Γ} {x : Var Γ .nat} {t : N.L}
    (h : Reads S (fun σ => (E σ).get x) t) : FC (β := N) S E (.var x) t :=
  fun σ u hσ d => (h σ hσ u).mpr (Derives.var_iff.mp d)

/-- A choice of two alternatives without an atom guard adds none. -/
theorem noAtom_choice2 {i : ID} {tA tB : N.L} (ha : KicsLean.BranchTerm.NoAtom (β := N) tA)
    (hb : KicsLean.BranchTerm.NoAtom (β := N) tB) :
    KicsLean.BranchTerm.NoAtom (β := N) (Cleap.choice2 i (fun _ => tA) (fun _ => tB)) := by
  show KicsLean.N.L.NoAtom (Cleap.choice2 i (fun _ => tA) (fun _ => tB)).toRef
  rw [Cleap.Bridge.AtomPairedGen.toRef_choice2]
  refine KicsLean.N.L.NoAtom.choice fun k => ?_
  match k with
  | 0 => exact ha
  | 1 => exact hb
  | _ + 2 => exact KicsLean.N.L.NoAtom.fail

end G10

end Cleap.Bridge.ChoiceBind
