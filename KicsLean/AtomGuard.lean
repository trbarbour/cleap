import KicsLean.Branch
import KicsLean.Goodness
import KicsLean.Proofs
import KicsLean.GoodGeneric
import KicsLean.BranchTransport
import KicsLean.Answers
theorem CleapLibraryModule.KicsLean.AtomGuard.runtime : True := trivial

/-!
# The runtime of `atom!` (step C3d, part 1)

Fable's design review before C3d (recorded in `doc/reports/REPORT-C3d.md`). The surface form
`atom!(lhs rel rhs)` is normalised by its macro to a list of operands with integer
coefficients, a constant and a relation `≤ 0` or `= 0`. At run time each operand, a Peano term
of `N.L`, is **read by its spine**: `zero` ends it, `succ` adds the coefficient to the constant,
a hole contributes a term `(i, c)`. Choices are pull-tabbed and guards hoisted, as `=:=` does
(`N.L.bindK`); holes are never narrowed, so the atom needs no fuel. At the end one guard is
emitted, always: `guard g (atom ⟨terms, const, rel⟩) true`, where `g` is the call site's ID.

* `linAtom_semA`: under the joint meaning the atom gives `true` exactly when every operand has a
  value and the relation holds of `Σ c · n + k`; it never gives `false`.
* `linAtom_good`, `linAtom_typed`, `linAtom_mono`: the evidence the generator needs, as
  `unify_good` and `unify_mono` give it for `=:=`.
-/

namespace KicsLean

/-- The continuation of an atom: it receives the terms and the constant collected so far. -/
abbrev LinK := List (ID × Int) → Int → Bool.L

namespace N.L

/-- Read an operand with coefficient `c` by its spine, in continuation-passing style. -/
def linK (c : Int) : N.L → List (ID × Int) → Int → LinK → Bool.L
  | .zero, ts, k0, k => k ts k0
  | .succ x, ts, k0, k => linK c x ts (k0 + c) k
  | .hole i, ts, k0, k => k (ts ++ [(i, c)]) k0
  | .choice j ars alts, ts, k0, k => .choice j ars fun q => linK c (alts q) ts k0 k
  | .fail, _, _, _ => .fail
  | .guard g cn x, ts, k0, k => .guard g cn (linK c x ts k0 k)
  | .cut, _, _, _ => .cut

end N.L

/-- Read the operands in order. -/
def linOps : List (Int × N.L) → List (ID × Int) → Int → LinK → Bool.L
  | [], ts, k0, k => k ts k0
  | (c, a) :: ops, ts, k0, k => N.L.linK c a ts k0 fun ts' k0' => linOps ops ts' k0' k

/-- Emit the atom as one guard on `true`. -/
def linAtom.done (g : ID) (rel : LinRel) : LinK := fun ts k0 => .guard g (.atom ⟨ts, k0, rel⟩) .true

/-- **`atom!` at run time**: `Σ cᵢ · opᵢ + k rel 0`, with the guard ID from the supply `s`. -/
def linAtom (s : Supply) (rel : LinRel) (ops : List (Int × N.L)) (k : Int) : Bool.L :=
  linOps ops [] k (linAtom.done s.id rel)

/-! ## The joint meaning -/

/-- The value of the terms under `σ`, if every ID decodes. -/
def termsVal (σ : Valuation) (ts : List (ID × Int)) : Option Int :=
  LinAtom.sumRead (fun x => N.L.decode (σ x)) ts

/-- The value of the operands under the joint meaning, if every operand has one. -/
def opsVal (σ : Valuation) : List (Int × N.L) → Option Int
  | [] => some 0
  | (c, a) :: ops => match N.L.semA σ a, opsVal σ ops with
    | .value n, some v => some (c * n + v)
    | _, _ => none

theorem sumRead_append (read : ID → Option Nat) :
    ∀ (ts : List (ID × Int)) (i : ID) (c : Int),
      LinAtom.sumRead read (ts ++ [(i, c)]) =
        match LinAtom.sumRead read ts, read i with
        | some s, some n => some (s + c * n)
        | _, _ => none
  | [], i, c => by
    simp only [List.nil_append, LinAtom.sumRead]
    cases read i <;> simp
  | (x, d) :: ts, i, c => by
    simp only [List.cons_append, LinAtom.sumRead]
    rw [sumRead_append read ts i c]
    cases read x <;> cases LinAtom.sumRead read ts <;> cases read i <;> simp <;> omega

/-- What an operand read with continuation `k` means, by the meaning `r` of the operand. -/
def LinOutcome (σ : Valuation) (c : Int) (ts : List (ID × Int)) (k0 : Int) (k : LinK) :
    Sem Nat → Sem Bool → Prop
  | .value n, out => ∃ ts' k0', out = Bool.L.semA σ (k ts' k0') ∧
      (termsVal σ ts').map (· + k0') = (termsVal σ ts).map (· + (k0 + c * n))
  | .fail, out => out = .fail ∨ ∃ ts' k0', out = Bool.L.semA σ (k ts' k0') ∧ termsVal σ ts' = none
  | .cut, out => out = .cut

theorem linK_outcome (σ : Valuation) (c : Int) :
    ∀ (a : N.L) (ts : List (ID × Int)) (k0 : Int) (k : LinK),
      LinOutcome σ c ts k0 k (N.L.semA σ a) (Bool.L.semA σ (N.L.linK c a ts k0 k)) := by
  intro a
  induction a with
  | zero =>
    intro ts k0 k
    exact ⟨ts, k0, rfl, by simp⟩
  | succ x ih =>
    intro ts k0 k
    have h := ih ts (k0 + c) k
    simp only [N.L.linK, N.L.semA]
    cases hx : N.L.semA σ x with
    | value m =>
      rw [hx] at h
      obtain ⟨ts', k0', h1, h2⟩ := h
      refine ⟨ts', k0', h1, ?_⟩
      rw [h2]; cases termsVal σ ts <;> simp [Int.mul_add] <;> omega
    | fail => rw [hx] at h; exact h
    | cut => rw [hx] at h; exact h
  | hole i =>
    intro ts k0 k
    simp only [N.L.linK, N.L.semA]
    cases hd : N.L.decode (σ i) with
    | some n =>
      refine ⟨ts ++ [(i, c)], k0, rfl, ?_⟩
      simp only [termsVal, sumRead_append, hd]
      cases LinAtom.sumRead (fun x => N.L.decode (σ x)) ts <;> simp <;> omega
    | none =>
      refine .inr ⟨ts ++ [(i, c)], k0, rfl, ?_⟩
      simp only [termsVal, sumRead_append, hd]
      cases LinAtom.sumRead (fun x => N.L.decode (σ x)) ts <;> rfl
  | choice j ars alts ih =>
    intro ts k0 k
    simp only [N.L.linK, N.L.semA, Bool.L.semA]
    cases choose σ j ars with
    | some q => exact ih q ts k0 k
    | none => exact .inl rfl
  | fail => intro _ _ _; exact .inl rfl
  | guard g cn x ih =>
    intro ts k0 k
    have h := ih ts k0 k
    cases cn with
    | bind bs =>
      simp only [N.L.linK, N.L.semA, Bool.L.semA]
      split
      · exact h
      · exact .inl rfl
    | atom a =>
      simp only [N.L.linK, N.L.semA, Bool.L.semA]
      split
      · exact h
      · exact .inl rfl
  | cut => intro _ _ _; rfl

/-- The operands with a value: the terms collected. -/
def OpsSome (σ : Valuation) (ts : List (ID × Int)) (k0 v : Int) (k : LinK) (out : Sem Bool) : Prop :=
  ∃ ts' k0', out = Bool.L.semA σ (k ts' k0') ∧
    (termsVal σ ts').map (· + k0') = (termsVal σ ts).map (· + (k0 + v))

/-- The operands without a value: no value, or an unreadable term. -/
def OpsNone (σ : Valuation) (k : LinK) (out : Sem Bool) : Prop :=
  out = .fail ∨ out = .cut ∨ ∃ ts' k0', out = Bool.L.semA σ (k ts' k0') ∧ termsVal σ ts' = none

theorem OpsSome.none {σ : Valuation} {ts : List (ID × Int)} {k0 v : Int} {k : LinK} {out : Sem Bool}
    (h : OpsSome σ ts k0 v k out) (hn : termsVal σ ts = none) : OpsNone σ k out := by
  obtain ⟨ts', k0', h1, h2⟩ := h
  rw [hn] at h2
  refine .inr (.inr ⟨ts', k0', h1, ?_⟩)
  cases ht : termsVal σ ts' with
  | none => rfl
  | some _ => rw [ht] at h2; cases h2

/-- The operands, read in order. -/
theorem linOps_outcome (σ : Valuation) :
    ∀ (ops : List (Int × N.L)) (ts : List (ID × Int)) (k0 : Int) (k : LinK),
      (∀ v, opsVal σ ops = some v → OpsSome σ ts k0 v k (Bool.L.semA σ (linOps ops ts k0 k))) ∧
      (opsVal σ ops = none ∨ termsVal σ ts = none → OpsNone σ k (Bool.L.semA σ (linOps ops ts k0 k)))
  | [], ts, k0, k => by
    refine ⟨fun v hv => ?_, fun h => ?_⟩
    · cases hv; exact ⟨ts, k0, rfl, by cases termsVal σ ts <;> simp⟩
    · rcases h with h | h
      · cases h
      · exact .inr (.inr ⟨ts, k0, rfl, h⟩)
  | (c, a) :: ops, ts, k0, k => by
    have h := linK_outcome σ c a ts k0 fun ts' k0' => linOps ops ts' k0' k
    simp only [linOps]
    cases ha : N.L.semA σ a with
    | value n =>
      rw [ha] at h
      obtain ⟨ts', k0', h1, h2⟩ := h
      rw [h1]
      have ih := linOps_outcome σ ops ts' k0' k
      have hov : opsVal σ ((c, a) :: ops) = match opsVal σ ops with
          | some v => some (c * n + v)
          | none => none := by
        simp only [opsVal, ha]; cases opsVal σ ops <;> rfl
      rw [hov]
      refine ⟨fun v' hv' => ?_, fun hn => ?_⟩
      · cases hv : opsVal σ ops with
        | none => rw [hv] at hv'; cases hv'
        | some v =>
          rw [hv] at hv'
          cases hv'
          obtain ⟨ts'', k0'', h3, h4⟩ := ih.1 v hv
          refine ⟨ts'', k0'', h3, ?_⟩
          rw [h4]
          cases ht : termsVal σ ts' with
          | none =>
            rw [ht] at h2
            cases ht0 : termsVal σ ts with
            | none => rfl
            | some _ => rw [ht0] at h2; cases h2
          | some s' =>
            rw [ht] at h2
            cases ht0 : termsVal σ ts with
            | none => rw [ht0] at h2; cases h2
            | some s0 =>
              rw [ht0] at h2
              simp only [Option.map_some, Option.some.injEq] at h2 ⊢
              have := Int.mul_comm c (n : Int)
              omega
      · cases hv : opsVal σ ops with
        | none => exact ih.2 (.inl hv)
        | some v =>
          rcases hn with hn | hn
          · rw [hv] at hn; cases hn
          · refine (ih.1 v hv).none ?_
            cases ht : termsVal σ ts' with
            | none => rfl
            | some _ => rw [ht, hn] at h2; cases h2
    | fail =>
      rw [ha] at h
      have hov : opsVal σ ((c, a) :: ops) = none := by simp only [opsVal, ha]
      rw [hov]
      refine ⟨fun v hv => (nomatch hv), fun _ => ?_⟩
      rcases h with h | ⟨ts', k0', h1, h2⟩
      · exact .inl h
      · rw [h1]
        have ih := linOps_outcome σ ops ts' k0' k
        cases hv : opsVal σ ops with
        | none => exact ih.2 (.inl hv)
        | some v => exact (ih.1 v hv).none h2
    | cut =>
      rw [ha] at h
      have hov : opsVal σ ((c, a) :: ops) = none := by simp only [opsVal, ha]
      rw [hov]
      exact ⟨fun v hv => (nomatch hv), fun _ => .inr (.inl h)⟩

/-- **The meaning of `atom!`.** Under the joint meaning the atom gives a value exactly when
every operand has one and the relation holds of `Σ cᵢ · nᵢ + k`, and then the value is
`true`. -/
theorem linAtom_semA (σ : Valuation) (s : Supply) (rel : LinRel) (ops : List (Int × N.L))
    (k : Int) (b : Bool) :
    Bool.L.semA σ (linAtom s rel ops k) = .value b ↔
      b = true ∧ ∃ v, opsVal σ ops = some v ∧ LinAtom.relHolds rel (v + k) = true := by
  have hdone : ∀ ts k0, Bool.L.semA σ (linAtom.done s.id rel ts k0) =
      match termsVal σ ts with
      | some x => if LinAtom.relHolds rel (x + k0) then .value true else .fail
      | none => .fail := by
    intro ts k0
    have h : ∀ o : Option Int,
        (if (match o with | some s => LinAtom.relHolds rel (s + k0) | none => false) = true
          then Sem.value true else Sem.fail) =
        match o with
        | some x => if LinAtom.relHolds rel (x + k0) then .value true else .fail
        | none => .fail := by
      intro o; cases o <;> rfl
    exact h _
  have hout := linOps_outcome σ ops [] k (linAtom.done s.id rel)
  have h0 : termsVal σ [] = some 0 := rfl
  unfold linAtom
  cases hv : opsVal σ ops with
  | some v =>
    obtain ⟨ts', k0', h1, h2⟩ := hout.1 v hv
    rw [h1, hdone]
    rw [h0] at h2
    cases ht : termsVal σ ts' with
    | none => rw [ht] at h2; cases h2
    | some x =>
      rw [ht] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      have hx : x + k0' = v + k := by omega
      simp only [hx]
      constructor
      · intro h
        split at h
        · cases h; exact ⟨rfl, v, rfl, by assumption⟩
        · cases h
      · rintro ⟨rfl, v', hv', hr⟩
        cases hv'
        rw [ite_eq_left hr]
  | none =>
    constructor
    · intro h
      exfalso
      rcases hout.2 (.inl hv) with h1 | h1 | ⟨ts', k0', h1, h2⟩
      · rw [h1] at h; cases h
      · rw [h1] at h; cases h
      · rw [h1, hdone, h2] at h; cases h
    · rintro ⟨_, v, hv', _⟩; cases hv'

/-- `atom!` never gives `false`. -/
theorem linAtom_ne_false (σ : Valuation) (s : Supply) (rel : LinRel) (ops : List (Int × N.L))
    (k : Int) : Bool.L.semA σ (linAtom s rel ops k) ≠ .value false := fun h =>
  nomatch ((linAtom_semA σ s rel ops k false).mp h).1

/-! ## Evidence for the generator -/

/-- Good continuations: good in every larger scope. -/
def LKOK (Γ : Scope) (k : LinK) : Prop := ∀ Γ', Scope.Incl Γ Γ' → ∀ ts k0, Bool.L.Good Γ' (k ts k0)

theorem LKOK.mono {Γ Γ' : Scope} {k : LinK} (hk : LKOK Γ k) (h : Scope.Incl Γ Γ') : LKOK Γ' k :=
  fun Γ'' h' => hk Γ'' (h.trans h')

theorem linK_good (c : Int) {Γ : Scope} {a : N.L} (ha : N.L.Good Γ a) :
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, LKOK Γ k → Bool.L.Good Γ (N.L.linK c a ts k0 k) := by
  induction ha with
  | zero => intro _ _ _ hk; exact hk _ (.refl _) _ _
  | succ _ ih => intro _ _ _ hk; exact ih hk
  | choice hi _ ih =>
    intro _ _ _ hk
    exact .choice hi fun q a hq => ih q a hq (hk.mono (fun _ h => List.mem_cons_of_mem _ h))
  | fail => intro _ _ _ _; exact .fail
  | hole _ => intro _ _ _ hk; exact hk _ (.refl _) _ _
  | guard hc _ ih => intro _ _ _ hk; exact .guard hc (ih hk)
  | cut => intro _ _ _ _; exact .cut

theorem linOps_good : ∀ (ops : List (Int × N.L)) {Γ : Scope}, (∀ p ∈ ops, N.L.Good Γ p.2) →
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, LKOK Γ k → Bool.L.Good Γ (linOps ops ts k0 k)
  | [], _, _, _, _, _, hk => hk _ (.refl _) _ _
  | (c, a) :: ops, Γ, hops, _, _, _, hk => by
    simp only [linOps]
    refine linK_good c (hops _ (List.mem_cons_self ..)) ?_
    intro Γ' h ts' k0'
    exact linOps_good ops (fun p hp => (hops p (List.mem_cons_of_mem _ hp)).mono h) (hk.mono h)

/-- **`atom!` is good** when its operands are. -/
theorem linAtom_good (s : Supply) (rel : LinRel) {Γ : Scope} {ops : List (Int × N.L)}
    (hops : ∀ p ∈ ops, N.L.Good Γ p.2) (k : Int) : Bool.L.Good Γ (linAtom s rel ops k) :=
  linOps_good ops hops fun _ _ _ _ => .guard ⟨trivial, fun _ h => nomatch h⟩ .true

theorem linK_typed (c : Int) {S : TypingCtx} {a : N.L} (ha : N.L.Typed S a) :
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, (∀ ts k0, Bool.L.Typed S (k ts k0)) →
      Bool.L.Typed S (N.L.linK c a ts k0 k) := by
  induction ha with
  | zero => intro _ _ _ hk; exact hk _ _
  | succ _ ih => intro _ _ _ hk; exact ih hk
  | choice hc _ ih => intro _ _ _ hk; exact .choice hc fun q => ih q hk
  | fail => intro _ _ _ _; exact .fail
  | hole _ => intro _ _ _ hk; exact hk _ _
  | guard hc _ ih => intro _ _ _ hk; exact .guard hc (ih hk)
  | cut => intro _ _ _ _; exact .cut

/-- **`atom!` is typed** when its operands are. -/
theorem linAtom_typed (s : Supply) (rel : LinRel) {S : TypingCtx} {ops : List (Int × N.L)}
    (hops : ∀ p ∈ ops, N.L.Typed S p.2) (k : Int) : Bool.L.Typed S (linAtom s rel ops k) := by
  have : ∀ (ops : List (Int × N.L)), (∀ p ∈ ops, N.L.Typed S p.2) →
      ∀ {ts k0} {kk : LinK}, (∀ ts k0, Bool.L.Typed S (kk ts k0)) →
        Bool.L.Typed S (linOps ops ts k0 kk) := by
    intro ops
    induction ops with
    | nil => intro _ _ _ _ hk; exact hk _ _
    | cons p ops ih =>
      intro hops _ _ _ hk
      obtain ⟨c, a⟩ := p
      exact linK_typed c (hops _ (List.mem_cons_self ..))
        fun _ _ => ih (fun q hq => hops q (List.mem_cons_of_mem _ hq)) hk
  exact this ops hops fun _ _ => .guard trivial .true

/-- Two continuations of an atom, pointwise ordered. -/
def LKMono (k k' : LinK) : Prop := ∀ ts k0, k ts k0 ⊑ᵇ k' ts k0

theorem linK_mono (c : Int) {a a' : N.L} (ha : a ⊑ a') :
    ∀ (ts : List (ID × Int)) (k0 : Int) {k k' : LinK}, LKMono k k' →
      N.L.linK c a ts k0 k ⊑ᵇ N.L.linK c a' ts k0 k' := by
  induction ha with
  | cut => intro _ _ _ _ _; exact .cut _
  | zero => intro _ _ _ _ hk; exact hk _ _
  | succ _ ih => intro _ _ _ _ hk; exact ih _ _ hk
  | choice _ ih => intro _ _ _ _ hk; exact .choice fun q => ih q _ _ hk
  | fail => intro _ _ _ _ _; exact .fail
  | hole _ => intro _ _ _ _ hk; exact hk _ _
  | guard _ ih => intro _ _ _ _ hk; exact .guard (ih _ _ hk)

/-- Two operand lists, pointwise ordered, with equal coefficients. -/
inductive OpsLe : List (Int × N.L) → List (Int × N.L) → Prop
  | nil : OpsLe [] []
  | cons {c : Int} {a a' : N.L} {ops ops' : List (Int × N.L)} :
      a ⊑ a' → OpsLe ops ops' → OpsLe ((c, a) :: ops) ((c, a') :: ops')

/-- **`atom!` is monotone** in its operands. -/
theorem linAtom_mono (s : Supply) (rel : LinRel) {ops ops' : List (Int × N.L)} (h : OpsLe ops ops')
    (k : Int) : linAtom s rel ops k ⊑ᵇ linAtom s rel ops' k := by
  have : ∀ {ops ops' : List (Int × N.L)}, OpsLe ops ops' →
      ∀ ts k0 {kk kk' : LinK}, LKMono kk kk' → linOps ops ts k0 kk ⊑ᵇ linOps ops' ts k0 kk' := by
    intro ops ops' h
    induction h with
    | nil => intro _ _ _ _ hk; exact hk _ _
    | cons ha _ ih => intro _ _ _ _ hk; exact linK_mono _ ha _ _ fun _ _ => ih _ _ hk
  exact this h [] k fun _ _ => .refl _

/-! ## The generator's forms (Codex on PR 72)

The evidence walkers (`Cleap.Meta.MonoTac`) are syntax-directed: they follow the head of a term
and need a congruence lemma per head. The lifted `atom!` is `linAtom s rel [(c₁, a₁), …] k` with
a literal list, so the operand premises are stated as inductive predicates over that list
(`OpsLe`, `OpsGoodS`), which the walker takes apart constructor by constructor. -/

/-- Each operand of the list is good (the walker's form of `∀ p ∈ ops, N.L.Good Γ p.2`), or is a
hole in no scope at all (step P11.0, Fable's ruling 1): the projection of an unopened pair
(`Prod.L.fstP`), whose field hole is not in any scope. An atom over it is still good, because a
guard's goodness doesn't read the atom's references (`linAtom.done`), as legality reads a
projection as an operand only (`OpsLegal.proj`). -/
inductive OpsGoodS (Γ : Scope) : List (Int × N.L) → Prop
  | nil : OpsGoodS Γ []
  | cons {c : Int} {a : N.L} {ops : List (Int × N.L)} :
      GoodS Γ a → OpsGoodS Γ ops → OpsGoodS Γ ((c, a) :: ops)
  | hole {c : Int} {x : ID} {ops : List (Int × N.L)} :
      OpsGoodS Γ ops → OpsGoodS Γ ((c, .hole x) :: ops)

theorem OpsGoodS.mono {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') :
    ∀ {ops : List (Int × N.L)}, OpsGoodS Γ ops → OpsGoodS Γ' ops
  | _, .nil => .nil
  | _, .cons ha hs => .cons (N.L.good_iff.1 ((N.L.good_iff.2 ha).mono h)) (hs.mono h)
  | _, .hole hs => .hole (hs.mono h)

theorem linOps_goodS {Γ : Scope} : ∀ {ops : List (Int × N.L)}, OpsGoodS Γ ops →
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, LKOK Γ k → Bool.L.Good Γ (linOps ops ts k0 k)
  | _, .nil, _, _, _, hk => hk _ (.refl _) _ _
  | (c, _) :: _, .cons ha hs, _, _, _, hk => by
    simp only [linOps]
    refine linK_good c (N.L.good_iff.2 ha) ?_
    intro Γ' h ts' k0'
    exact linOps_goodS (hs.mono h) (hk.mono h)
  | _, .hole hs, _, _, _, hk => by
    simp only [linOps, N.L.linK]
    exact linOps_goodS hs hk

/-- **`atom!` is good**, in the walker's form. -/
theorem linAtom_sw (s : Supply) (rel : LinRel) {Γ : Scope} {ops : List (Int × N.L)}
    (hops : OpsGoodS Γ ops) (k : Int) : GoodS Γ (linAtom s rel ops k) :=
  Bool.L.good_iff.1 (linOps_goodS hops fun _ _ _ _ => .guard ⟨trivial, fun _ h => nomatch h⟩ .true)

/-- **`atom!` is monotone**, in the walker's form. -/
theorem linAtom_le (s : Supply) (rel : LinRel) {ops ops' : List (Int × N.L)} (h : OpsLe ops ops')
    (k : Int) : ApproxOrder.le (linAtom s rel ops k) (linAtom s rel ops' k) :=
  linAtom_mono s rel h k

/-! ## The joint denotation (step C3d, part 2) -/

/-- The joint meaning of a number term, without the search classes (R6 of doc/TASK-B1.md). -/
instance : JointSem N.L Nat := ⟨N.L.semA⟩

/-- The joint meaning of a Boolean term. -/
instance : JointSem Bool.L Bool := ⟨Bool.L.semA⟩

@[simp] theorem N.L.jointSem_eq (σ : Valuation) (t : N.L) : JointSem.semA σ t = N.L.semA σ t := rfl
@[simp] theorem Bool.L.jointSem_eq (σ : Valuation) (t : Bool.L) :
    JointSem.semA σ t = Bool.L.semA σ t := rfl

/-- **The joint meaning by transport**: read the image. -/
@[instance_reducible] def Transport.jointSem {α ρ β β' : Type} [JointSem ρ β'] (toRef : α → ρ) (fwd : β' → β) :
    JointSem α β :=
  ⟨fun σ t => (JointSem.semA σ (toRef t)).map fwd⟩

/-- **The search agrees with the joint meaning** (R6): the executable `BranchTerm.semA` is the
joint meaning. -/
class LawfulJoint (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] [JointSem α β] : Prop where
  semA_eq : ∀ (σ : Valuation) (t : α), BranchTerm.semA σ t = JointSem.semA σ t

instance : LawfulJoint N.L Nat := ⟨fun _ _ => rfl⟩
instance : LawfulJoint Bool.L Bool := ⟨fun _ _ => rfl⟩

/-- Agreement by transport. -/
theorem Transport.lawfulJoint {α ρ β β' : Type} [NonDet α] [NonDet ρ] [Normalize ρ]
    [Semantics ρ β'] [Simulates ρ β'] [TermTyping ρ β'] [BranchTerm ρ β']
    [JointSem ρ β'] [LawfulJoint ρ β']
    (I : RefIso α ρ) (V : ValIso β β') (H : RefHom α ρ I.toRefMaps) :
    @LawfulJoint α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
      (Transport.simulates I V H) (Transport.termTyping I V H)
      (Transport.branchTerm I V H) (Transport.jointSem I.toRef V.fwd) :=
  @LawfulJoint.mk α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
    (Transport.simulates I V H) (Transport.termTyping I V H)
    (Transport.branchTerm I V H) (Transport.jointSem I.toRef V.fwd)
    (fun σ t => congrArg (Sem.map V.fwd) (LawfulJoint.semA_eq σ (I.toRef t)))

/-- **The joint denotation by transport** (step N1): `v` is a joint answer of a program over a
generated type exactly when it is the image of a joint answer of the reference program
`toRef ∘ P`. -/
theorem Transport.answersA_iff {α ρ β β' : Type} [JointSem ρ β']
    (I : RefIso α ρ) (V : ValIso β β') (S : TypingCtx) (P : Program α) (v : β) :
    @answersA α β (Transport.jointSem I.toRef V.fwd) S P v ↔
      ∃ v', answersA S (fun n s => I.toRef (P n s)) v' ∧ V.fwd v' = v := by
  constructor
  · rintro ⟨n, σ, hc, hs, hv⟩
    obtain ⟨v', hv', rfl⟩ := Transport.Sem.map_eq_value hv
    exact ⟨v', ⟨n, σ, hc, hs, hv'⟩, rfl⟩
  · rintro ⟨v', ⟨n, σ, hc, hs, hv'⟩, rfl⟩
    refine ⟨n, σ, hc, hs, ?_⟩
    show (JointSem.semA σ (I.toRef (P n Supply.root))).map V.fwd = _
    rw [hv']; rfl

/-- `Bool.L` terms without holes: what an atom gives. -/
inductive Bool.L.HoleFree : Bool.L → Prop
  | false : Bool.L.HoleFree .false
  | true : Bool.L.HoleFree .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : (∀ k, Bool.L.HoleFree (alts k)) →
      Bool.L.HoleFree (.choice i ars alts)
  | fail : Bool.L.HoleFree .fail
  | guard {g : ID} {c : Constraint} {x : Bool.L} : Bool.L.HoleFree x → Bool.L.HoleFree (.guard g c x)
  | cut : Bool.L.HoleFree .cut

theorem linK_holeFree (c : Int) (a : N.L) :
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, (∀ ts k0, Bool.L.HoleFree (k ts k0)) →
      Bool.L.HoleFree (N.L.linK c a ts k0 k) := by
  induction a with
  | zero => intro _ _ _ hk; exact hk _ _
  | succ _ ih => intro _ _ _ hk; exact ih hk
  | hole _ => intro _ _ _ hk; exact hk _ _
  | choice _ _ _ ih => intro _ _ _ hk; exact .choice fun q => ih q hk
  | fail => intro _ _ _ _; exact .fail
  | guard _ _ _ ih => intro _ _ _ hk; exact .guard (ih hk)
  | cut => intro _ _ _ _; exact .cut

/-- An atom has no holes. -/
theorem linAtom_holeFree (s : Supply) (rel : LinRel) (ops : List (Int × N.L)) (k : Int) :
    Bool.L.HoleFree (linAtom s rel ops k) := by
  have : ∀ (ops : List (Int × N.L)) {ts k0} {kk : LinK}, (∀ ts k0, Bool.L.HoleFree (kk ts k0)) →
      Bool.L.HoleFree (linOps ops ts k0 kk) := by
    intro ops
    induction ops with
    | nil => intro _ _ _ hk; exact hk _ _
    | cons p ops ih =>
      intro _ _ _ hk
      obtain ⟨c, a⟩ := p
      exact linK_holeFree c a fun _ _ => ih hk
  exact this ops fun _ _ => .guard .true

/-- `b &> x` under the joint meaning, for a condition without holes: `x`'s meaning when `b`
gives `true`. -/
theorem ensureG_semA (σ : Valuation) (x : N.L) (k : Bool.L → N.L) {b : Bool.L}
    (hb : Bool.L.HoleFree b) : N.L.semA σ (ensure.G x k b) =
      match Bool.L.semA σ b with
      | .value true => N.L.semA σ x
      | .value false => .fail
      | .fail => .fail
      | .cut => .cut := by
  induction hb with
  | false => rfl
  | true => rfl
  | @choice i ars alts _ ih =>
    simp only [ensure.G, NonDet.choice, N.L.semA, Bool.L.semA]
    cases choose σ i ars with
    | some q => exact ih q
    | none => rfl
  | fail => rfl
  | @guard g c x' _ ih =>
    cases c with
    | bind bs =>
      simp only [ensure.G, NonDet.guard, N.L.semA, Bool.L.semA]
      split
      · exact ih
      · rfl
    | atom a =>
      simp only [ensure.G, NonDet.guard, N.L.semA, Bool.L.semA]
      split
      · exact ih
      · rfl
  | cut => rfl

theorem ensureL_semA (σ : Valuation) (n : Nat) (x : N.L) {b : Bool.L} (hb : Bool.L.HoleFree b) :
    N.L.semA σ (ensure.L n b x) =
      match Bool.L.semA σ b with
      | .value true => N.L.semA σ x
      | .value false => .fail
      | .fail => .fail
      | .cut => .cut := by
  cases n with
  | zero => exact ensureG_semA σ x _ hb
  | succ n => exact ensureG_semA σ x _ hb

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.linAtom_semA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linAtom_semA
/-- info: 'KicsLean.linAtom_ne_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linAtom_ne_false
/-- info: 'KicsLean.linAtom_good' depends on axioms: [propext] -/
#guard_msgs in #print axioms linAtom_good
/-- info: 'KicsLean.linAtom_typed' does not depend on any axioms -/
#guard_msgs in #print axioms linAtom_typed
/-- info: 'KicsLean.linAtom_mono' does not depend on any axioms -/
#guard_msgs in #print axioms linAtom_mono
/-- info: 'KicsLean.linAtom_holeFree' does not depend on any axioms -/
#guard_msgs in #print axioms linAtom_holeFree
/-- info: 'KicsLean.Transport.lawfulJoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms Transport.lawfulJoint
/-- info: 'KicsLean.Transport.answersA_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Transport.answersA_iff
/-- info: 'KicsLean.ensureG_semA' does not depend on any axioms -/
#guard_msgs in #print axioms ensureG_semA
/-- info: 'KicsLean.ensureL_semA' does not depend on any axioms -/
#guard_msgs in #print axioms ensureL_semA
/-- info: 'KicsLean.linAtom_sw' depends on axioms: [propext] -/
#guard_msgs in #print axioms linAtom_sw
/-- info: 'KicsLean.linAtom_le' does not depend on any axioms -/
#guard_msgs in #print axioms linAtom_le

end KicsLean
