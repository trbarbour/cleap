import KicsLean.LocalDiscovery
import KicsLean.AtomGuard

/-!
# A bound on alternatives (step S4, A3: E5)

doc/TASK-S4.md, decision T5. The run theorems of step U1 (`run_witnessed`, `run_stream`) take a
branching bound `BBranching S t A` common to every fuel: every branch has at most `A` children.
Typing does not give it (a branch site's `CtorOK` allows any arity-0 constructor there, REPORT-U1),
so it is a syntactic invariant of the term, proved here once and generated per program by the walk
that proves goodness (`Cleap.Meta.Alts`).

* `AltShape`: lifted types whose terms can carry the bound. `AW A t` says that every choice of `t`
  that a probe can reach has at most `A` alternatives, and the bound holds again in every
  alternative it can select. It counts alternatives, not fields: a choice `[0, 1]` has two.
  Holes, guards, `fail` and `cut` carry it, whatever their payload.
* `N.L.AW`, `Bool.L.AW`: the reference forms, with the per-construct lemmas the generator composes
  (`ensure`, narrowing, `=:=`, `atom!`).
* `LawfulAlts`: the branch probe of a term with the bound asks for at most `A` alternatives.
* **E5** (`bbranching_of_aw`): with `1 ≤ A`, the bound gives `BBranching S t A`, for every branch
  (T6: the form the consumers quantify over, not only reachable maps). A `need` has one child per
  alternative; an `assume` and a `post` have at most one.
-/

namespace KicsLean

/-- Lifted types whose terms can carry a bound on alternatives. -/
class AltShape (L : Type) [NonDet L] where
  /-- `AW A t`: every choice of `t` has at most `A` alternatives, and so do its alternatives. -/
  AW : Nat → L → Prop
  mono : ∀ {A A' : Nat} {t : L}, A ≤ A' → AW A t → AW A' t
  choice : ∀ {A : Nat} {i : ID} {ars : List Nat} {alts : Nat → L}, ars.length ≤ A →
    (∀ k, k < ars.length → AW A (alts k)) → AW A (NonDet.choice i ars alts)
  fail : ∀ {A : Nat}, AW A (NonDet.fail : L)
  cut : ∀ {A : Nat}, AW A (NonDet.cut : L)
  hole : ∀ {A : Nat} {i : ID}, AW A (NonDet.hole i : L)
  guard : ∀ {A : Nat} {g : ID} {c : Constraint} {x : L}, AW A x → AW A (NonDet.guard g c x)

/-! ## Selection stays below the arity -/

theorem lt_length_of_getElem? : ∀ (l : List Nat) (k a : Nat), l[k]? = some a → k < l.length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: l, k + 1, a, h => Nat.succ_lt_succ (lt_length_of_getElem? l k a h)

/-- A decision picks a branch of the choice. -/
theorem Decision.pick_lt {ars : List Nat} : ∀ {d : Decision} {k : Nat}, d.pick ars = some k →
    k < ars.length
  | .ctor j a, k, h => by
    simp only [Decision.pick] at h
    split at h
    · cases h; exact lt_length_of_getElem? ars j a (by assumption)
    · cases h
  | .alias _, _, h => by simp [Decision.pick] at h

/-! ## `N.L` -/

/-- The bound on `N.L`. -/
inductive N.L.AW (A : Nat) : N.L → Prop
  | zero : N.L.AW A .zero
  | succ {x : N.L} : N.L.AW A x → N.L.AW A (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → N.L} : ars.length ≤ A →
      (∀ k, k < ars.length → N.L.AW A (alts k)) → N.L.AW A (.choice i ars alts)
  | fail : N.L.AW A .fail
  | hole {i : ID} : N.L.AW A (.hole i)
  | guard {g : ID} {c : Constraint} {x : N.L} : N.L.AW A x → N.L.AW A (.guard g c x)
  | cut : N.L.AW A .cut

theorem N.L.AW.mono {A A' : Nat} (hA : A ≤ A') {t : N.L} (h : N.L.AW A t) : N.L.AW A' t := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | choice hl _ ih => exact .choice (Nat.le_trans hl hA) fun k hk => ih k hk
  | fail => exact .fail
  | hole => exact .hole
  | guard _ ih => exact .guard ih
  | cut => exact .cut

instance : AltShape N.L := ⟨N.L.AW, fun h t => N.L.AW.mono h t, fun hl h => .choice hl h, .fail,
  .cut, .hole, fun h => .guard h⟩

/-! ## `Bool.L` -/

/-- The bound on `Bool.L`. -/
inductive Bool.L.AW (A : Nat) : Bool.L → Prop
  | false : Bool.L.AW A .false
  | true : Bool.L.AW A .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : ars.length ≤ A →
      (∀ k, k < ars.length → Bool.L.AW A (alts k)) → Bool.L.AW A (.choice i ars alts)
  | fail : Bool.L.AW A .fail
  | hole {i : ID} : Bool.L.AW A (.hole i)
  | guard {g : ID} {c : Constraint} {x : Bool.L} : Bool.L.AW A x → Bool.L.AW A (.guard g c x)
  | cut : Bool.L.AW A .cut

theorem Bool.L.AW.mono {A A' : Nat} (hA : A ≤ A') {t : Bool.L} (h : Bool.L.AW A t) :
    Bool.L.AW A' t := by
  induction h with
  | false => exact .false
  | true => exact .true
  | choice hl _ ih => exact .choice (Nat.le_trans hl hA) fun k hk => ih k hk
  | fail => exact .fail
  | hole => exact .hole
  | guard _ ih => exact .guard ih
  | cut => exact .cut

instance : AltShape Bool.L := ⟨Bool.L.AW, fun h t => Bool.L.AW.mono h t,
  fun hl h => .choice hl h, .fail, .cut, .hole, fun h => .guard h⟩

/-! ## The probe asks for at most `A` alternatives -/

theorem N.L.resolve_ne_need {D : DecisionMap} {j : ID} {ars : List Nat} :
    ∀ (f : Nat) (i : ID), N.L.resolve D f i ≠ .need j ars
  | 0, _ => by simp [N.L.resolve]
  | f + 1, i => by
    simp only [N.L.resolve]
    split
    · simp
    · simp
    · intro h
      cases hr : N.L.resolve D f (i.child 0) <;> rw [hr] at h <;> simp [Probe.map] at h
      exact N.L.resolve_ne_need f _ hr
    · simp

theorem Bool.L.resolve_ne_need {D : DecisionMap} {j : ID} {ars : List Nat} (i : ID) :
    Bool.L.resolve D i ≠ .need j ars := by
  simp only [Bool.L.resolve]
  split <;> (try split) <;> simp

theorem BProbe.map_eq_need {γ δ : Type} {f : γ → δ} {q : BProbe γ} {j : ID} {ars : List Nat}
    (h : q.map f = .need j ars) : q = .need j ars := by
  cases q <;> simp_all [BProbe.map]

theorem BProbe.lift_eq_need {γ : Type} {p : Probe γ} {j : ID} {ars : List Nat}
    (h : BProbe.lift p = .need j ars) : p = .need j ars := by
  cases p <;> simp_all [BProbe.lift]

theorem N.L.bprobe_need_le {A : Nat} (b : Branch) {t : N.L} (h : N.L.AW A t) {j : ID}
    {ars : List Nat} (hp : N.L.bprobe b t = .need j ars) : ars.length ≤ A := by
  induction h with
  | zero => simp [N.L.bprobe] at hp
  | succ _ ih => exact ih (BProbe.map_eq_need hp)
  | @choice i ars' alts hl _ ih =>
    simp only [N.L.bprobe] at hp
    split at hp
    · cases hp; exact hl
    · split at hp
      · exact ih _ (Decision.pick_lt (by assumption)) hp
      · cases hp
  | fail => simp [N.L.bprobe] at hp
  | hole => exact absurd (BProbe.lift_eq_need hp) (N.L.resolve_ne_need _ _)
  | @guard g c x _ ih =>
    cases c with
    | bind bs =>
      simp only [N.L.bprobe] at hp
      split at hp <;> first | exact ih hp | cases hp
    | atom a =>
      simp only [N.L.bprobe] at hp
      split at hp
      · cases hp
      · split at hp
        · exact ih hp
        · cases hp
  | cut => simp [N.L.bprobe] at hp

theorem Bool.L.bprobe_need_le {A : Nat} (b : Branch) {t : Bool.L} (h : Bool.L.AW A t) {j : ID}
    {ars : List Nat} (hp : Bool.L.bprobe b t = .need j ars) : ars.length ≤ A := by
  induction h with
  | false => simp [Bool.L.bprobe] at hp
  | true => simp [Bool.L.bprobe] at hp
  | @choice i ars' alts hl _ ih =>
    simp only [Bool.L.bprobe] at hp
    split at hp
    · cases hp; exact hl
    · split at hp
      · exact ih _ (Decision.pick_lt (by assumption)) hp
      · cases hp
  | fail => simp [Bool.L.bprobe] at hp
  | hole => exact absurd (BProbe.lift_eq_need hp) (Bool.L.resolve_ne_need _)
  | @guard g c x _ ih =>
    cases c with
    | bind bs =>
      simp only [Bool.L.bprobe] at hp
      split at hp <;> first | exact ih hp | cases hp
    | atom a =>
      simp only [Bool.L.bprobe] at hp
      split at hp
      · cases hp
      · split at hp
        · exact ih hp
        · cases hp
  | cut => simp [Bool.L.bprobe] at hp

/-- **A lawful bound**: the branch probe of a term with the bound asks for at most `A`
alternatives. -/
class LawfulAlts (α : Type) [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Agrees α β]
    [Completes α β] [TermTyping α β] [BranchTerm α β] [AltShape α] : Prop where
  need_le : ∀ {A : Nat} (b : Branch) {t : α} {j : ID} {ars : List Nat}, AltShape.AW A t →
    BranchTerm.bprobe b t = .need j ars → ars.length ≤ A

instance : LawfulAlts N.L := ⟨@fun _ b _ _ _ h hp => N.L.bprobe_need_le b h hp⟩
instance : LawfulAlts Bool.L := ⟨@fun _ b _ _ _ h hp => Bool.L.bprobe_need_le b h hp⟩

/-- **Transport** of the law: a lifted type whose probe is the reference's, mapped, and whose
bound gives the reference's bound of the image (the generated `T.L.toRef_aw`). -/
theorem LawfulAlts.need_le_map {ρ γ : Type} [NonDet ρ] [Normalize ρ] {β : Type} [Semantics ρ β]
    [Agrees ρ β] [Completes ρ β] [TermTyping ρ β] [BranchTerm ρ β] [AltShape ρ] [LawfulAlts ρ]
    {A : Nat} (b : Branch) {r : ρ} (hr : AltShape.AW A r) (f : ρ → γ) {j : ID} {ars : List Nat}
    (hp : (BranchTerm.bprobe b r).map f = .need j ars) : ars.length ≤ A :=
  LawfulAlts.need_le (β := β) b hr (BProbe.map_eq_need hp)

/-! ## E5: the bound gives bounded branching -/

theorem branchMaps_length (i : ID) (D : DecisionMap) :
    ∀ (k : Nat) (ars : List Nat), (branchMaps i D k ars).length = ars.length
  | _, [] => rfl
  | k, _ :: ars => by simp [branchMaps, branchMaps_length i D (k + 1) ars]

section Branching

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
  [TermTyping α β] [BranchTerm α β] [AltShape α] [LawfulAlts α]

/-- **E5.** A bound `A ≥ 1` on alternatives bounds the children of every branch. -/
theorem bbranching_of_aw (S : TypingCtx) {A : Nat} (hA : 1 ≤ A) {t : α} (h : AltShape.AW A t) :
    BBranching S t A := by
  intro b
  cases hp : BranchTerm.bprobe b t with
  | need j ars =>
    simp only [bchildren, List.length_map, branchMaps_length]
    exact LawfulAlts.need_le (β := β) b h hp
  | assume j D' => exact hA
  | post g a =>
    simp only [bchildren]
    split
    · exact hA
    · exact Nat.zero_le _
  | value v => exact Nat.zero_le _
  | fail => exact Nat.zero_le _
  | cut => exact Nat.zero_le _
  | clash g a => exact Nat.zero_le _

/-- **E5 at every fuel**: a program whose every run has the bound has the common bound that the
run theorems ask for. -/
theorem bbranching_all (S : TypingCtx) {A : Nat} (hA : 1 ≤ A) {P : Nat → α}
    (h : ∀ m, AltShape.AW A (P m)) : ∀ m, BBranching S (P m) A :=
  fun m => bbranching_of_aw S hA (h m)

end Branching

/-! ## The per-construct lemmas (the generator's) -/

variable {R : Type} [NonDet R] [AltShape R]


theorem AW.choice2 {A : Nat} (hA : 2 ≤ A) {i : ID} {alts : Nat → R} (h0 : AltShape.AW A (alts 0))
    (h1 : AltShape.AW A (alts 1)) : AltShape.AW A (NonDet.choice i [0, 0] alts) :=
  AltShape.choice hA fun k hk => match k, hk with
    | 0, _ => h0
    | 1, _ => h1

theorem Bool.L.narrow_aw {A : Nat} (hA : 2 ≤ A) {i : ID} {k : Bool.L → R}
    (hk : ∀ t, Bool.L.AW A t → AltShape.AW A (k t)) : AltShape.AW A (Bool.L.narrow i k) :=
  AltShape.choice hA fun q hq => match q, hq with
    | 0, _ => hk _ .false
    | 1, _ => hk _ .true

theorem N.L.narrow_aw {A : Nat} (hA : 2 ≤ A) {i : ID} {k : N.L → R}
    (hk : ∀ t, N.L.AW A t → AltShape.AW A (k t)) : AltShape.AW A (N.L.narrow i k) :=
  AltShape.choice hA fun q hq => match q, hq with
    | 0, _ => hk _ .zero
    | 1, _ => hk _ (.succ .hole)

/-- The body of `ensure`. -/
theorem ensure.G_aw {A : Nat} (hA : 2 ≤ A) {x : R} {k : Bool.L → R} {b : Bool.L}
    (hb : Bool.L.AW A b) (hx : AltShape.AW A x) (hk : ∀ t, Bool.L.AW A t → AltShape.AW A (k t)) :
    AltShape.AW A (ensure.G x k b) := by
  induction hb with
  | false => exact AltShape.fail
  | true => exact hx
  | choice hl _ ih => exact AltShape.choice hl fun q hq => ih q hq
  | fail => exact AltShape.fail
  | hole => exact Bool.L.narrow_aw hA hk
  | guard _ ih => exact AltShape.guard ih
  | cut => exact AltShape.cut

/-- **`ensure`** (`&>`) keeps the bound, at every fuel. -/
theorem ensure.L_aw {A : Nat} (hA : 2 ≤ A) : ∀ (n : Nat) {b : Bool.L} {x : R},
    Bool.L.AW A b → AltShape.AW A x → AltShape.AW A (ensure.L n b x)
  | 0, _, _, hb, hx => ensure.G_aw hA hb hx fun _ _ => AltShape.cut
  | n + 1, _, _, hb, hx => ensure.G_aw hA hb hx fun _ ht => ensure.L_aw hA n ht hx

/-- The walker's form of `ensure.L_aw` (both arguments generic). -/
theorem ensure.L_aw' {A : Nat} (hA : 2 ≤ A) (n : Nat) {b : Bool.L} {x : R}
    (hb : AltShape.AW A b) (hx : AltShape.AW A x) : AltShape.AW A (ensure.L n b x) :=
  ensure.L_aw hA n hb hx

/-! ### `=:=` -/

/-- A continuation of a unification with the bound, for every list of bindings. -/
def KAW (A : Nat) (k : UnifyK) : Prop := ∀ bs, Bool.L.AW A (k bs)

theorem unify.done_aw (A : Nat) (g : ID) : KAW A (unify.done g) := fun bs => by
  cases bs with
  | nil => exact .true
  | cons _ _ => exact .guard .true

namespace N.L

theorem bindK_aw {A : Nat} {b : N.L} (hb : N.L.AW A b) :
    ∀ {i : ID} {bs : Binds} {k : UnifyK}, KAW A k → Bool.L.AW A (N.L.bindK i b bs k) := by
  induction hb with
  | zero => intro _ _ _ hk; exact hk _
  | succ _ ih => intro _ _ _ hk; exact ih hk
  | choice hl _ ih => intro _ _ _ hk; exact .choice hl fun q hq => ih q hq hk
  | fail => intro _ _ _ _; exact .fail
  | @hole j => intro i _ _ hk; simp only [N.L.bindK]; split <;> exact hk _
  | guard _ ih => intro _ _ _ hk; exact .guard (ih hk)
  | cut => intro _ _ _ _; exact .cut

theorem unifyZero_aw {A : Nat} {b : N.L} (hb : N.L.AW A b) :
    ∀ {bs : Binds} {k : UnifyK}, KAW A k → Bool.L.AW A (N.L.unifyZero b bs k) := by
  induction hb with
  | zero => intro _ _ hk; exact hk _
  | succ _ => intro _ _ _; exact .fail
  | choice hl _ ih => intro _ _ hk; exact .choice hl fun q hq => ih q hq hk
  | fail => intro _ _ _; exact .fail
  | hole => intro _ _ hk; exact hk _
  | guard _ ih => intro _ _ hk; exact .guard (ih hk)
  | cut => intro _ _ _; exact .cut

theorem unifySucc_aw {A : Nat} {rec : N.L → Binds → UnifyK → Bool.L} {a b : N.L}
    (hb : N.L.AW A b) (hrec : ∀ b bs k, N.L.AW A b → KAW A k → Bool.L.AW A (rec b bs k))
    (ha : N.L.AW A a) :
    ∀ {bs : Binds} {k : UnifyK}, KAW A k → Bool.L.AW A (N.L.unifySucc rec a b bs k) := by
  induction hb with
  | zero => intro _ _ _; exact .fail
  | succ hx _ => intro _ _ hk; exact hrec _ _ _ hx hk
  | choice hl _ ih => intro _ _ hk; exact .choice hl fun q hq => ih q hq hk
  | fail => intro _ _ _; exact .fail
  | hole => intro _ _ hk; exact bindK_aw (.succ ha) hk
  | guard _ ih => intro _ _ hk; exact .guard (ih hk)
  | cut => intro _ _ _; exact .cut

theorem unifyK_aw {A : Nat} {a : N.L} (ha : N.L.AW A a) :
    ∀ {b : N.L} {bs : Binds} {k : UnifyK}, N.L.AW A b → KAW A k →
      Bool.L.AW A (N.L.unifyK a b bs k) := by
  induction ha with
  | zero => intro _ _ _ hb hk; exact unifyZero_aw hb hk
  | succ hx ih => intro _ _ _ hb hk; exact unifySucc_aw hb (fun _ _ _ hb' hk' => ih hb' hk') hx hk
  | choice hl _ ih => intro _ _ _ hb hk; exact .choice hl fun q hq => ih q hq hb hk
  | fail => intro _ _ _ _ _; exact .fail
  | hole => intro _ _ _ hb hk; exact bindK_aw hb hk
  | guard _ ih => intro _ _ _ hb hk; exact .guard (ih hb hk)
  | cut => intro _ _ _ _ _; exact .cut

/-- **`=:=` on `N.L`** keeps the bound: it copies the choices of its arguments. -/
theorem unify_aw (s : Supply) {A : Nat} {a b : N.L} (ha : N.L.AW A a) (hb : N.L.AW A b) :
    Bool.L.AW A (unify s a b) :=
  unifyK_aw ha hb (unify.done_aw A _)

end N.L

namespace Bool.L

theorem bindK_aw {A : Nat} {b : Bool.L} (hb : Bool.L.AW A b) :
    ∀ {i : ID} {bs : Binds} {k : UnifyK}, KAW A k → Bool.L.AW A (Bool.L.bindK i b bs k) := by
  induction hb with
  | false => intro _ _ _ hk; exact hk _
  | true => intro _ _ _ hk; exact hk _
  | choice hl _ ih => intro _ _ _ hk; exact .choice hl fun q hq => ih q hq hk
  | fail => intro _ _ _ _; exact .fail
  | @hole j => intro i _ _ hk; simp only [Bool.L.bindK]; split <;> exact hk _
  | guard _ ih => intro _ _ _ hk; exact .guard (ih hk)
  | cut => intro _ _ _ _; exact .cut

theorem unifyConst_aw {A : Nat} (c : Nat) {b : Bool.L} (hb : Bool.L.AW A b) :
    ∀ {bs : Binds} {k : UnifyK}, KAW A k → Bool.L.AW A (Bool.L.unifyConst c b bs k) := by
  induction hb with
  | false => intro _ _ hk; simp only [Bool.L.unifyConst]; split; exact hk _; exact .fail
  | true => intro _ _ hk; simp only [Bool.L.unifyConst]; split; exact hk _; exact .fail
  | choice hl _ ih => intro _ _ hk; exact .choice hl fun q hq => ih q hq hk
  | fail => intro _ _ _; exact .fail
  | hole => intro _ _ hk; exact hk _
  | guard _ ih => intro _ _ hk; exact .guard (ih hk)
  | cut => intro _ _ _; exact .cut

theorem unifyK_aw {A : Nat} {a : Bool.L} (ha : Bool.L.AW A a) :
    ∀ {b : Bool.L} {bs : Binds} {k : UnifyK}, Bool.L.AW A b → KAW A k →
      Bool.L.AW A (Bool.L.unifyK a b bs k) := by
  induction ha with
  | false => intro _ _ _ hb hk; exact unifyConst_aw 0 hb hk
  | true => intro _ _ _ hb hk; exact unifyConst_aw 1 hb hk
  | choice hl _ ih => intro _ _ _ hb hk; exact .choice hl fun q hq => ih q hq hb hk
  | fail => intro _ _ _ _ _; exact .fail
  | hole => intro _ _ _ hb hk; exact bindK_aw hb hk
  | guard _ ih => intro _ _ _ hb hk; exact .guard (ih hb hk)
  | cut => intro _ _ _ _ _; exact .cut

/-- **`=:=` on `Bool.L`** keeps the bound. -/
theorem unify_aw (s : Supply) {A : Nat} {a b : Bool.L} (ha : Bool.L.AW A a) (hb : Bool.L.AW A b) :
    Bool.L.AW A (unify s a b) :=
  unifyK_aw ha hb (unify.done_aw A _)

end Bool.L

/-! ### `atom!` -/

/-- An atom continuation with the bound. -/
def LAW (A : Nat) (k : LinK) : Prop := ∀ ts k0, Bool.L.AW A (k ts k0)

theorem N.L.linK_aw {A : Nat} (c : Int) {a : N.L} (ha : N.L.AW A a) :
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, LAW A k → Bool.L.AW A (N.L.linK c a ts k0 k) := by
  induction ha with
  | zero => intro _ _ _ hk; exact hk _ _
  | succ _ ih => intro _ _ _ hk; exact ih hk
  | choice hl _ ih => intro _ _ _ hk; exact .choice hl fun q hq => ih q hq hk
  | fail => intro _ _ _ _; exact .fail
  | hole => intro _ _ _ hk; exact hk _ _
  | guard _ ih => intro _ _ _ hk; exact .guard (ih hk)
  | cut => intro _ _ _ _; exact .cut

/-- Each operand of the list has the bound (the walker's form, as `OpsGoodS`). -/
inductive OpsAW (A : Nat) : List (Int × N.L) → Prop
  | nil : OpsAW A []
  | cons {c : Int} {a : N.L} {ops : List (Int × N.L)} :
      AltShape.AW A a → OpsAW A ops → OpsAW A ((c, a) :: ops)

theorem linOps_aw {A : Nat} : ∀ {ops : List (Int × N.L)}, OpsAW A ops →
    ∀ {ts : List (ID × Int)} {k0 : Int} {k : LinK}, LAW A k → Bool.L.AW A (linOps ops ts k0 k)
  | [], _, _, _, _, hk => hk _ _
  | _ :: _, .cons ha hs, _, _, _, hk => N.L.linK_aw _ ha fun _ _ => linOps_aw hs hk

/-- **`atom!`** keeps the bound: its one guard is on `true`, and it copies the operands'
choices. -/
theorem linAtom_aw (s : Supply) (rel : LinRel) {A : Nat} {ops : List (Int × N.L)}
    (hops : OpsAW A ops) (k : Int) : AltShape.AW A (linAtom s rel ops k) :=
  linOps_aw hops fun _ _ => .guard .true

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.bbranching_of_aw' depends on axioms: [propext] -/
#guard_msgs in #print axioms bbranching_of_aw
/-- info: 'KicsLean.ensure.L_aw' depends on axioms: [propext] -/
#guard_msgs in #print axioms ensure.L_aw
/-- info: 'KicsLean.N.L.unify_aw' does not depend on any axioms -/
#guard_msgs in #print axioms N.L.unify_aw
/-- info: 'KicsLean.linAtom_aw' does not depend on any axioms -/
#guard_msgs in #print axioms linAtom_aw

end KicsLean
