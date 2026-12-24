import Cleap.Bridge.REP2Alike
import Cleap.Bridge.REP3Demand
library_module bridge

/-!
# Cleap.Bridge.REP15Cond: a generated `match` on a bit as a consumer (step REP15)

doc/TASK-LEAN-PARALLEL-478.md, REP15; doc/DESIGN.md D24, D33, Q22. A conditional asks for its condition, and then for
the branch that the condition selects. Everything here is about **one decision map at a time**, so nothing is asked of the
branch that the map doesn't select.

* `Arms e₀ e₁ m`: `m` is a conditional with these two branches. Six equations: the two constructors, a choice, a guard,
  failure and a cut. The seventh form, an unknown, is left out (below).
* `askBit D c`: what a conditional asks of its condition. `Arms.obs_eq`: what the conditional asks is that, and then
  what the selected branch asks.
* **The rule for one conditional**, `Arms.step`: two conditionals are in step at `D` if their conditions are, and the
  branches *that `D` selects* are. `Arms.step_iff`: once the condition is decided, this premise is exact.
* **The rule for a whole term.** `At D a t t'`: a generated value and one of the reference are the same as far as the map
  `D` shows, constructor by constructor. The translation keeps it (`trCond_at`), with the functions `B` that the generator
  wrote in the place of `if`. So a program that is this translation by computation follows its term at every level
  (`follows_of_cond`).

**Why shapes aren't enough.** `Alike` (step REP2) compares all alternatives of a value. In a generated
`match x with | false => … | true => …` a use of the name `x` in a branch is the **literal** of that branch, while the
reference reads the shared value again. These have different shapes. They ask the same at each map that selects the
branch, since `x` is decided there. `refineRow` puts the literal into the row, and `refineRow_at` is this argument.

**Unknowns.** `askBit` answers `none` for an unknown condition, and `At` never holds of it. A generated `match` cuts or
narrows it, by the level. No closed term of the source language gives one.
-/

namespace Cleap.Trace.Cond

open KicsLean
open Cleap.Trace.Demand

/-! ## What stands on top of a value, at a map -/

/-- What a conditional asks of its condition. `none` is an unknown. -/
def askBit (D : DecisionMap) : _root_.Bool.L → Probe (Option Bool)
  | .false => .value (some false)
  | .true => .value (some true)
  | .choice i ars alts => askChoice D i ars fun k => askBit D (alts k)
  | .guard _ c x => askGuard D c (askBit D x)
  | .fail => .fail
  | .cut => .cut
  | .hole _ => .value none

/-- The same for the reference's bits. -/
def askBitRef (D : DecisionMap) : KicsLean.Bool.L → Probe (Option Bool)
  | .false => .value (some false)
  | .true => .value (some true)
  | .choice i ars alts => askChoice D i ars fun k => askBitRef D (alts k)
  | .guard _ c x => askGuard D c (askBitRef D x)
  | .fail => .fail
  | .cut => .cut
  | .hole _ => .value none

section Pairs

variable {α β : Type}

/-- The constructor of a pair with its two fields; `none` is an unknown pair. `expose` of step REP3 opens an unknown
instead. -/
def askPair (D : DecisionMap) : Prod.L α β → Probe (Option (α × β))
  | .mk x y => .value (some (x, y))
  | .choice i ars alts => askChoice D i ars fun k => askPair D (alts k)
  | .guard _ c x => askGuard D c (askPair D x)
  | .fail => .fail
  | .cut => .cut
  | .hole _ => .value none

def askPairRef (D : DecisionMap) : Pair.L α β → Probe (Option (α × β))
  | .mk x y => .value (some (x, y))
  | .choice i ars alts => askChoice D i ars fun k => askPairRef D (alts k)
  | .guard _ c x => askGuard D c (askPairRef D x)
  | .fail => .fail
  | .cut => .cut
  | .hole _ => .value none

end Pairs

theorem follow_askBit : Follow askBit := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem follow_askBitRef : Follow askBitRef := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem follow_askPair {α β : Type} [NonDet α] [NonDet β] : Follow (askPair (α := α) (β := β)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem follow_askPairRef {α β : Type} [NonDet α] [NonDet β] : Follow (askPairRef (α := α) (β := β)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Go on with what is known; there is nothing to say of an unknown. -/
def goOn {α δ : Type} (k : α → Probe δ) : Option α → Probe δ
  | some x => k x
  | none => .cut

section Steps

variable {β δ : Type} {D : DecisionMap} {k : β → Probe δ}

/-- One step of the four inductions below, at a choice: only the alternative that the map picks counts. -/
theorem choice_goOn {i : ID} {ars : List Nat} {f : Nat → Probe (Option β)} {g : Nat → Probe δ}
    (h : ∀ j, f j ≠ .value none → g j = andThen (f j) (goOn k)) (hn : askChoice D i ars f ≠ .value none) :
    askChoice D i ars g = andThen (askChoice D i ars f) (goOn k) := by
  revert hn
  unfold askChoice
  cases D.lookup (D.canon i) with
  | none => exact fun _ => rfl
  | some d =>
    dsimp only
    cases d.pick ars with
    | none => exact fun _ => rfl
    | some j => exact h j

/-- And at a guard. -/
theorem guard_goOn {c : Constraint} {p : Probe (Option β)} {q : Probe δ}
    (h : p ≠ .value none → q = andThen p (goOn k)) (hn : askGuard D c p ≠ .value none) :
    askGuard D c q = andThen (askGuard D c p) (goOn k) := by
  revert hn
  unfold askGuard
  cases checkConstraint D c with
  | ok => exact h
  | _ => exact fun _ => rfl

end Steps

/-! ## Conditionals -/

/-- The branch for a bit. The branch for `false` comes first, as the constructor does. -/
def arm {γ : Type} (e₀ e₁ : γ) : Bool → γ
  | false => e₀
  | true => e₁

/-- **A conditional on a generated bit, with the branches `e₀` and `e₁`.** One equation for each form that a known
condition has. -/
structure Arms {γ : Type} [NonDet γ] (e₀ e₁ : γ) (m : _root_.Bool.L → γ) : Prop where
  no : m .false = e₀
  yes : m .true = e₁
  choice : ∀ i ars alts, m (.choice i ars alts) = NonDet.choice i ars fun j => m (alts j)
  guard : ∀ g c x, m (.guard g c x) = NonDet.guard g c (m x)
  fail : m .fail = NonDet.fail
  cut : m .cut = NonDet.cut

/-- The same for the reference's bits. -/
structure ArmsRef {γ : Type} [NonDet γ] (e₀ e₁ : γ) (m : KicsLean.Bool.L → γ) : Prop where
  no : m .false = e₀
  yes : m .true = e₁
  choice : ∀ i ars alts, m (.choice i ars alts) = NonDet.choice i ars fun j => m (alts j)
  guard : ∀ g c x, m (.guard g c x) = NonDet.guard g c (m x)
  fail : m .fail = NonDet.fail
  cut : m .cut = NonDet.cut

section Rule

variable {γ γ' δ δ' : Type} [NonDet γ] [NonDet γ'] {obs : DecisionMap → γ → Probe δ} {obs' : DecisionMap → γ' → Probe δ'}
  {e₀ e₁ : γ} {e₀' e₁' : γ'}

/-- **What a conditional asks**: what `askBit` asks, and then what the selected branch asks, at the same map. -/
theorem Arms.obs_eq {m : _root_.Bool.L → γ} (h : Arms e₀ e₁ m) (hf : Follow obs) (D : DecisionMap) :
    ∀ c, askBit D c ≠ .value none → obs D (m c) = andThen (askBit D c) (goOn fun b => obs D (arm e₀ e₁ b))
  | .false, _ => by rw [h.no]; rfl
  | .true, _ => by rw [h.yes]; rfl
  | .choice i ars alts, hn => by
    rw [h.choice, hf.choice]
    exact choice_goOn (fun j hj => h.obs_eq hf D (alts j) hj) hn
  | .guard g c x, hn => by
    rw [h.guard, hf.guard]
    exact guard_goOn (fun hx => h.obs_eq hf D x hx) hn
  | .fail, _ => by rw [h.fail, hf.fail]; rfl
  | .cut, _ => by rw [h.cut, hf.cut]; rfl
  | .hole _, hn => absurd rfl hn

theorem ArmsRef.obs_eq {m : KicsLean.Bool.L → γ} (h : ArmsRef e₀ e₁ m) (hf : Follow obs) (D : DecisionMap) :
    ∀ c, askBitRef D c ≠ .value none → obs D (m c) = andThen (askBitRef D c) (goOn fun b => obs D (arm e₀ e₁ b))
  | .false, _ => by rw [h.no]; rfl
  | .true, _ => by rw [h.yes]; rfl
  | .choice i ars alts, hn => by
    rw [h.choice, hf.choice]
    exact choice_goOn (fun j hj => h.obs_eq hf D (alts j) hj) hn
  | .guard g c x, hn => by
    rw [h.guard, hf.guard]
    exact guard_goOn (fun hx => h.obs_eq hf D x hx) hn
  | .fail, _ => by rw [h.fail, hf.fail]; rfl
  | .cut, _ => by rw [h.cut, hf.cut]; rfl
  | .hole _, hn => absurd rfl hn

/-- Two things that are known, and related. -/
inductive Both {α β : Type} (Q : α → β → Prop) : Option α → Option β → Prop
  | mk {x : α} {y : β} (h : Q x y) : Both Q (some x) (some y)

/-- What is in step up to known values is no unknown, on either side. -/
theorem known_of_inStep {α β : Type} {Q : α → β → Prop} {p : Probe (Option α)} {q : Probe (Option β)}
    (h : InStep (Both Q) p q) : p ≠ .value none ∧ q ≠ .value none := by
  cases h with
  | value h => cases h; exact ⟨(nomatch ·), (nomatch ·)⟩
  | _ => exact ⟨(nomatch ·), (nomatch ·)⟩

/-- Two conditions in step at `D`: the same demand, or the same bit. -/
abbrev SameBit (D : DecisionMap) (c : _root_.Bool.L) (c' : KicsLean.Bool.L) : Prop :=
  InStep (Both Eq) (askBit D c) (askBitRef D c')

/-- **The rule.** Two conditionals are in step at `D` if their conditions are, and so are the branches that `D` selects.
The premise about the branches has the condition's bit in it: a branch that isn't selected may be anything, and the
proof for the one that is may use what the condition is at this map. -/
theorem Arms.step {m : _root_.Bool.L → γ} {m' : KicsLean.Bool.L → γ'} (hm : Arms e₀ e₁ m) (hm' : ArmsRef e₀' e₁' m')
    (hf : Follow obs) (hf' : Follow obs') {R : δ → δ' → Prop} {D : DecisionMap} {c : _root_.Bool.L}
    {c' : KicsLean.Bool.L} (hc : SameBit D c c')
    (hb : ∀ b, askBit D c = .value (some b) → askBitRef D c' = .value (some b) →
      InStep R (obs D (arm e₀ e₁ b)) (obs' D (arm e₀' e₁' b))) :
    InStep R (obs D (m c)) (obs' D (m' c')) := by
  rw [hm.obs_eq hf D c (known_of_inStep hc).1, hm'.obs_eq hf' D c' (known_of_inStep hc).2]
  change InStep (Both Eq) (askBit D c) (askBitRef D c') at hc
  revert hc hb
  generalize askBit D c = p
  generalize askBitRef D c' = q
  intro hb hc
  cases hc with
  | value h => cases h with | mk h => cases h; exact hb _ rfl rfl
  | fail => exact .fail
  | cut => exact .cut
  | need => exact .need _ _
  | assume => exact .assume _ _

/-- **Once the condition is decided, the conditionals are in step exactly if the selected branches are.** -/
theorem Arms.step_iff {m : _root_.Bool.L → γ} {m' : KicsLean.Bool.L → γ'} (hm : Arms e₀ e₁ m)
    (hm' : ArmsRef e₀' e₁' m') (hf : Follow obs) (hf' : Follow obs') {R : δ → δ' → Prop} {D : DecisionMap}
    {c : _root_.Bool.L} {c' : KicsLean.Bool.L} {b : Bool} (hc : askBit D c = .value (some b))
    (hc' : askBitRef D c' = .value (some b)) :
    InStep R (obs D (m c)) (obs' D (m' c')) ↔ InStep R (obs D (arm e₀ e₁ b)) (obs' D (arm e₀' e₁' b)) := by
  rw [hm.obs_eq hf D c (hc ▸ fun e => nomatch e), hm'.obs_eq hf' D c' (hc' ▸ fun e => nomatch e), hc, hc']
  rfl

end Rule

/-- The `if` of the translation into the owners' types. -/
theorem arms_own {γ : Type} [NonDet γ] (x y : Unit → γ) : Arms (x ()) (y ()) (Own.ite x y) :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- The reference's `if`, at every level. -/
theorem arms_ref {a : Ty} (x y : Unit → L a) : ∀ n, ArmsRef (x ()) (y ()) (kics.ite (a := a) n x y)
  | 0 | _ + 1 => ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-! ## Consumers of a pair, one map at a time -/

section PairRule

variable {α β γ δ : Type} [NonDet α] [NonDet β] [NonDet γ] {obs : DecisionMap → γ → Probe δ} {k : α → β → γ}

/-- As `Reads.obs_eq` of step REP3, but only what the map reaches has to be known. -/
theorem reads_obs_eq {m : Prod.L α β → γ} (h : Reads k m) (hf : Follow obs) (D : DecisionMap) :
    ∀ p, askPair D p ≠ .value none → obs D (m p) = andThen (askPair D p) (goOn fun x => obs D (k x.1 x.2))
  | .mk x y, _ => by rw [h.pair]; rfl
  | .choice i ars alts, hn => by
    rw [h.choice, hf.choice]
    exact choice_goOn (fun j hj => reads_obs_eq h hf D (alts j) hj) hn
  | .guard g c x, hn => by
    rw [h.guard, hf.guard]
    exact guard_goOn (fun hx => reads_obs_eq h hf D x hx) hn
  | .fail, _ => by rw [h.fail, hf.fail]; rfl
  | .cut, _ => by rw [h.cut, hf.cut]; rfl
  | .hole _, hn => absurd rfl hn

theorem readsRef_obs_eq {m : Pair.L α β → γ} (h : ReadsRef k m) (hf : Follow obs) (D : DecisionMap) :
    ∀ p, askPairRef D p ≠ .value none → obs D (m p) = andThen (askPairRef D p) (goOn fun x => obs D (k x.1 x.2))
  | .mk x y, _ => by rw [h.pair]; rfl
  | .choice i ars alts, hn => by
    rw [h.choice, hf.choice]
    exact choice_goOn (fun j hj => readsRef_obs_eq h hf D (alts j) hj) hn
  | .guard g c x, hn => by
    rw [h.guard, hf.guard]
    exact guard_goOn (fun hx => readsRef_obs_eq h hf D x hx) hn
  | .fail, _ => by rw [h.fail, hf.fail]; rfl
  | .cut, _ => by rw [h.cut, hf.cut]; rfl
  | .hole _, hn => absurd rfl hn

theorem pair_step {α' β' γ' δ' : Type} [NonDet α'] [NonDet β'] [NonDet γ'] {obs' : DecisionMap → γ' → Probe δ'}
    {k' : α' → β' → γ'} {m : Prod.L α β → γ} {m' : Pair.L α' β' → γ'} (hm : Reads k m) (hm' : ReadsRef k' m')
    (hf : Follow obs) (hf' : Follow obs') {R : δ → δ' → Prop} {Q : α × β → α' × β' → Prop} {D : DecisionMap}
    {p : Prod.L α β} {p' : Pair.L α' β'} (h : InStep (Both Q) (askPair D p) (askPairRef D p'))
    (hk : ∀ x x', Q x x' → InStep R (obs D (k x.1 x.2)) (obs' D (k' x'.1 x'.2))) :
    InStep R (obs D (m p)) (obs' D (m' p')) := by
  rw [reads_obs_eq hm hf D p (known_of_inStep h).1, readsRef_obs_eq hm' hf' D p' (known_of_inStep h).2]
  exact inStep_andThen h fun _ _ h => match h with | .mk h => hk _ _ h

end PairRule

/-! ## Two values that are the same as far as a map shows -/

/-- **A generated value and one of the reference, compared at one map.** The bit or the constructor of the pair is asked
for in step; under a pair the fields are compared, each at the same map and each by itself. An alternative that `D`
doesn't pick is in no premise. -/
def At (D : DecisionMap) : (a : Ty) → Own.L a → L a → Prop
  | .bit, t, t' => SameBit D t t'
  | .pair a b, p, p' => InStep (Both fun x x' => At D a x.1 x'.1 ∧ At D b x.2 x'.2) (askPair D p) (askPairRef D p')

namespace At

variable {D : DecisionMap}

theorem lit : (b : Bool) → At D .bit (owners.lit b) (kics.lit b)
  | false | true => .value (.mk rfl)

/-- **A decided condition is its bit**: the literal in the place of a shared value whose bit the map shows. -/
theorem decided {b : Bool} {t' : KicsLean.Bool.L} (h : askBitRef D t' = .value (some b)) :
    At D .bit (owners.lit b) t' := by
  show InStep (Both Eq) (askBit D (owners.lit b)) (askBitRef D t')
  rw [h]
  cases b <;> exact .value (.mk rfl)

/-- A choice between two alternatives, of which a map picks at most one. -/
theorem choice2 (i : ID) : (a : Ty) → {x y : Unit → Own.L a} → {x' y' : Unit → L a} → At D a (x ()) (x' ()) →
    At D a (y ()) (y' ()) → At D a (Cleap.choice2 i x y) (kics.choice2 i x' y')
  | .bit, _, _, _, _, hx, hy => inStep_askChoice i [0, 0] fun
    | _, 0, _, _ => hx
    | _, 1, _, _ => hy
    | _, _ + 2, _, _ => .fail
  | .pair _ _, _, _, _, _, hx, hy => inStep_askChoice i [0, 0] fun
    | _, 0, _, _ => hx
    | _, 1, _, _ => hy
    | _, _ + 2, _, _ => .fail

theorem mk {a b : Ty} {x : Own.L a} {y : Own.L b} {x' : L a} {y' : L b} (hx : At D a x x') (hy : At D b y y') :
    At D (.pair a b) (.mk x y) (.mk x' y') := .value (.mk ⟨hx, hy⟩)


theorem fstO (n : Nat) {a b : Ty} {p : Own.L (.pair a b)} {p' : L (.pair a b)} (h : At D (.pair a b) p p') :
    At D a (Prod.L.fstO (β := Own.L b) p) (kics.fst n p') := match a with
  | .bit => pair_step reads_fstO (reads_fst n) follow_askBit follow_askBitRef h fun _ _ h => h.1
  | .pair _ _ => pair_step reads_fstO (reads_fst n) follow_askPair follow_askPairRef h fun _ _ h => h.1

theorem sndO (n : Nat) {a b : Ty} {p : Own.L (.pair a b)} {p' : L (.pair a b)} (h : At D (.pair a b) p p') :
    At D b (Prod.L.sndO (α := Own.L a) p) (kics.snd n p') := match b with
  | .bit => pair_step reads_sndO (reads_snd n) follow_askBit follow_askBitRef h fun _ _ h => h.2
  | .pair _ _ => pair_step reads_sndO (reads_snd n) follow_askPair follow_askPairRef h fun _ _ h => h.2

/-- **A conditional keeps it.** The branches are compared where the condition has their bit, and only there. -/
theorem ite (n : Nat) {a : Ty} {e₀ e₁ : Own.L a} {x y : Unit → L a} {m : _root_.Bool.L → Own.L a}
    (hm : Arms e₀ e₁ m) {c : _root_.Bool.L} {c' : KicsLean.Bool.L} (hc : At D .bit c c')
    (hb : ∀ b, askBitRef D c' = .value (some b) → At D a (arm e₀ e₁ b) (arm (x ()) (y ()) b)) :
    At D a (m c) (kics.ite n x y c') := match a with
  | .bit => hm.step (arms_ref x y n) follow_askBit follow_askBitRef hc fun b _ h => hb b h
  | .pair _ _ => hm.step (arms_ref x y n) follow_askPair follow_askPairRef hc fun b _ h => hb b h

/-- **Then probes of them ask the same**, for the owners' normalizers. A probe is a consumer whose constructors stay. -/
theorem inStep : (a : Ty) → {t : Own.L a} → {t' : L a} → At D a t t' →
    InStep (SameValue (Own.outputs a)) (Normalize.probe D t) (Normalize.probe D t')
  | .bit, _, _, h =>
    Arms.step (m := fun t => t) (m' := fun t => t) (e₀ := .false) (e₁ := .true) (e₀' := .false) (e₁' := .true)
      ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      follow_bit follow_refBit h fun
        | false, _, _ => .value ⟨false, rfl, rfl⟩
        | true, _, _ => .value ⟨true, rfl, rfl⟩
  | .pair a b, _, _, h =>
    pair_step (m := fun t => t) (m' := fun t => t) (k := Prod.L.mk) (k' := Pair.L.mk)
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ follow_prod follow_refPair h
      fun _ _ hx => InStep.pair (inStep a hx.1) (inStep b hx.2)

end At

/-! ## Rows of names -/

/-- Another entry for one name. -/
def Row.set {F : Bind → Type} : {Γ : Ctx} → {b : Bind} → Row F Γ → Var Γ b → F b → Row F Γ
  | _, _, .cons _ r, .here, v => .cons v r
  | _, _, .cons w r, .there x, v => .cons w (Row.set r x v)

/-- One row of names against another at a map: values, and code at every supply. -/
inductive RowAt (D : DecisionMap) : {Γ : Ctx} → Row owners.Name Γ → Row kics.Name Γ → Prop
  | nil : RowAt D .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} {x : Own.L a} {x' : L a}
      (hx : At D a x x') (h : RowAt D τ τ') : RowAt D (.cons (b := .shared a) x τ) (.cons (b := .shared a) x' τ')
  | code {Γ : Ctx} {a : Ty} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} {f : Supply → Own.L a}
      {f' : Supply → L a} (hf : ∀ s, At D a (f s) (f' s)) (h : RowAt D τ τ') :
      RowAt D (.cons (b := .code a) f τ) (.cons (b := .code a) f' τ')

namespace RowAt

variable {D : DecisionMap}

theorem get_shared {Γ : Ctx} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} (h : RowAt D τ τ') {a : Ty}
    (x : Var Γ (.shared a)) : At D a (τ.get x) (τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem get_code {Γ : Ctx} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} (h : RowAt D τ τ') {a : Ty}
    (x : Var Γ (.code a)) (s : Supply) : At D a (τ.get x s) (τ'.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

theorem set_shared {Γ : Ctx} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} (h : RowAt D τ τ') {a : Ty}
    (x : Var Γ (.shared a)) {v : Own.L a} (hv : At D a v (τ'.get x)) : RowAt D (Row.set τ x v) τ' := by
  induction h with
  | nil => cases x
  | shared hx h ih => cases x with
    | here => exact .shared hv h
    | there x => exact .shared hx (ih x hv)
  | code hf h ih => cases x with
    | there x => exact .code hf (ih x hv)

end RowAt

/-! ## The translation with generated conditionals in it -/

/-- **The functions that stand for `if`**, at each result type and level, with the proof of their equations. -/
structure Branchers where
  ite : (a : Ty) → Nat → (Unit → Own.L a) → (Unit → Own.L a) → _root_.Bool.L → Own.L a
  arms : ∀ a n x y, Arms (x ()) (y ()) (ite a n x y)

/-- The owners' own `if` everywhere. -/
def Branchers.own : Branchers := ⟨fun _ _ => Own.ite, fun _ _ => arms_own⟩

/-- One generated conditional with results of type `a`; elsewhere the owners' own. -/
def Branchers.of (a : Ty) (m : Nat → (Unit → Own.L a) → (Unit → Own.L a) → _root_.Bool.L → Own.L a)
    (h : ∀ n x y, Arms (x ()) (y ()) (m n x y)) : Branchers where
  ite b := match decEq a b with
    | .isTrue e => e ▸ m
    | .isFalse _ => fun _ => Own.ite
  arms b n x y := by
    cases decEq a b with
    | isTrue e => cases e; exact h n x y
    | isFalse _ => exact arms_own x y

/-- **The row for a branch**: if the condition is a name, the name is the branch's bit there. So a generated `match`
has it: in `match x with | false => (x, y) | …` the lift's first branch has `false` for `x`. -/
def refineRow {Γ : Ctx} (c : Tm Γ .bit) (b : Bool) (τ : Row owners.Name Γ) : Row owners.Name Γ :=
  match c with
  | .var x => Row.set τ x (owners.lit b)
  | _ => τ

/-- **The translation as the generator writes it when there is an `if`**: with its functions `B`, and in each branch the
literal for the name that was asked. All else, the supply included, is as in `tr`. -/
def trCond (B : Branchers) (lvl : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row owners.Name Γ → Supply → Nat → Own.L a
  | _, _, .lit b, _, _, _ => owners.lit b
  | _, _, .choice _ e₀ e₁, τ, s, n =>
    Cleap.choice2 (.prog ((n + e₀.sites + e₁.sites) :: s)) (fun _ => trCond B lvl e₀ τ s n)
      (fun _ => trCond B lvl e₁ τ s (n + e₀.sites))
  | _, a, .ite c e₀ e₁, τ, s, n =>
    B.ite a lvl (fun _ => trCond B lvl e₀ (refineRow c false τ) s (n + c.sites))
      (fun _ => trCond B lvl e₁ (refineRow c true τ) s (n + c.sites + e₀.sites)) (trCond B lvl c τ s n)
  | _, _, .pair e₁ e₂, τ, s, n => .mk (trCond B lvl e₁ τ s n) (trCond B lvl e₂ τ s (n + e₁.sites))
  | _, _, .fst e, τ, s, n => Prod.L.fstO (trCond B lvl e τ s n)
  | _, _, .snd e, τ, s, n => Prod.L.sndO (trCond B lvl e τ s n)
  | _, _, .var x, τ, _, _ => τ.get x
  | _, _, .call x, τ, s, n => τ.get x (n :: s)
  | _, _, .letS e e', τ, s, n => trCond B lvl e' (.cons (trCond B lvl e τ s n) τ) s (n + e.sites)
  | _, _, .letN e e', τ, s, n => trCond B lvl e' (.cons (fun s' => trCond B lvl e τ s' 0) τ) s n

/-- **The literal is right where the branch is selected.** -/
theorem refineRow_at {D : DecisionMap} {Γ : Ctx} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} (h : RowAt D τ τ')
    (c : Tm Γ .bit) {b : Bool} {n : Nat} {s : Supply} {i : Nat}
    (hc : askBitRef D (tr kics n c τ' s i) = .value (some b)) : RowAt D (refineRow c b τ) τ' :=
  match c with
  | .var x => h.set_shared x (.decided hc)
  | .lit _ | .choice _ _ _ | .ite _ _ _ | .fst _ | .snd _ | .call _ | .letS _ _ | .letN _ _ => h

/-- **At every map the translation is the reference as far as the map shows**, for every term and in any environment.
The two levels needn't be the same: a level only counts for an unknown. -/
theorem trCond_at (B : Branchers) (D : DecisionMap) (n n' : Nat) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a)
    {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ}, RowAt D τ τ' → ∀ (s : Supply) (i : Nat),
      At D a (trCond B n e τ s i) (tr kics n' e τ' s i)
  | _, _, .lit b, _, _, _, _, _ => .lit b
  | _, a, .choice _ e₀ e₁, τ, τ', h, s, i =>
    At.choice2 (.prog ((i + e₀.sites + e₁.sites) :: s)) a (x := fun _ => trCond B n e₀ τ s i)
      (y := fun _ => trCond B n e₁ τ s (i + e₀.sites)) (x' := fun _ => tr kics n' e₀ τ' s i)
      (y' := fun _ => tr kics n' e₁ τ' s (i + e₀.sites)) (trCond_at B D n n' e₀ h s _) (trCond_at B D n n' e₁ h s _)
  | _, a, .ite c e₀ e₁, _, _, h, s, i => .ite n' (B.arms a n _ _) (trCond_at B D n n' c h s i) fun
    | false, hc => trCond_at B D n n' e₀ (refineRow_at h c hc) s _
    | true, hc => trCond_at B D n n' e₁ (refineRow_at h c hc) s _
  | _, _, .pair e₁ e₂, _, _, h, s, i => .mk (trCond_at B D n n' e₁ h s i) (trCond_at B D n n' e₂ h s _)
  | _, _, .fst e, _, _, h, s, i => .fstO n' (trCond_at B D n n' e h s i)
  | _, _, .snd e, _, _, h, s, i => .sndO n' (trCond_at B D n n' e h s i)
  | _, _, .var x, _, _, h, _, _ => h.get_shared x
  | _, _, .call x, _, _, h, s, i => h.get_code x (i :: s)
  | _, _, .letS e e', _, _, h, s, i => trCond_at B D n n' e' (.shared (trCond_at B D n n' e h s i) h) s _
  | _, _, .letN e e', _, _, h, s, i => trCond_at B D n n' e' (.code (fun s' => trCond_at B D n n' e h s' 0) h) s i

/-- **A closed bit is known at every map**: the premise of `ArmsRef.obs_eq` for the translation of a term. -/
theorem known_target (e : Tm [] .bit) (n : Nat) (D : DecisionMap) : askBitRef D (target e n) ≠ .value none :=
  (known_of_inStep (trCond_at .own D n n e .nil Supply.root 0)).2

/-- A closed program with generated conditionals. -/
def programCond (B : Branchers) {a : Ty} (e : Tm [] a) (n : Nat) (s : Supply) : Own.L a := trCond B n e .nil s 0

/-- **A program that is this translation of `e` follows `e`.** The equation is one of values, meant to hold by
computation; the generated function stands on both sides, so it needs no equation of that function. -/
theorem follows_of_cond (B : Branchers) {a : Ty} (e : Tm [] a) (n : Nat) {t : Own.L a}
    (h : t = programCond B e n Supply.root) : Follows (Own.outputs a) t e n := fun _ D _ =>
  h ▸ At.inStep a (trCond_at B D n n e .nil Supply.root 0)

/-! ## The claim that a command would prove -/

/-- The type of the function that the generator writes for a `match` on a bit: the level, the two arms, the bit. -/
abbrev Matcher (a : Ty) : Type := Nat → (Unit → Own.L a) → (Unit → Own.L a) → _root_.Bool.L → Own.L a

/-- **The lift `P` is the conditional `m` where `e` has its `if`, and otherwise the translation of `e`.** The claim names
the generated function, which `Follows` doesn't: for a check that this function stands in the lift, and not another one
that computes the same (`Cleap/Bridge/REP15Name.lean`). -/
structure Conditional {a : Ty} (P : Program (Own.L a)) (m : Matcher a) (e : Tm [] a) : Prop where
  /-- The six equations of the generated function, at each level and for any arms. -/
  arms : ∀ n x y, Arms (x ()) (y ()) (m n x y)
  /-- The lift, at the root supply and at each level. -/
  lift : ∀ n, P n Supply.root = programCond (.of a m arms) e n Supply.root

namespace Conditional

variable {a : Ty} {P : Program (Own.L a)} {m : Matcher a} {e : Tm [] a}

/-- **One comparison for every level**, against the reference at any level. -/
theorem steps (h : Conditional P m e) (n n' : Nat) (D : DecisionMap) :
    InStep (SameValue (Own.outputs a)) (Normalize.probe D (P n Supply.root)) (Normalize.probe D (target e n')) :=
  h.lift n ▸ At.inStep a (trCond_at _ D n n' e .nil Supply.root 0)

theorem follows (h : Conditional P m e) (n : Nat) : Follows (Own.outputs a) (P n Supply.root) e n :=
  fun _ D _ => h.steps n n D

/-- **The level isn't seen**: the round at any level is the round at level zero, at every node budget. -/
theorem round_level (h : Conditional P m e) (n budget : Nat) : searchAt P n budget = searchAt P 0 budget :=
  search_level (fun D => by
    have h₁ := h.steps n 0 D
    have h₂ := h.steps 0 0 D
    revert h₁ h₂
    generalize Normalize.probe D (P n Supply.root) = p
    generalize Normalize.probe D (P 0 Supply.root) = q
    generalize Normalize.probe D (target e 0) = r
    intro h₁ h₂
    cases h₁ with
    | value h =>
      obtain ⟨v, rfl, rfl⟩ := h
      obtain ⟨x, rfl, w, rfl, hw⟩ := h₂.to_value rfl
      have : some v = some w := (read_emb a v).symm.trans ((congrArg GroundRead.read hw).trans (read_emb a w))
      cases this
      rfl
    | _ => cases h₂; rfl) budget

end Conditional

/-- **The supply of a conditional**: the condition is numbered first, then the branch for `false`, then the one for
`true`. A branch that isn't selected keeps its numbers, so the selected one has the same identities whatever the
condition is. -/
theorem target_ite {a : Ty} (c : Tm [] .bit) (e₀ e₁ : Tm [] a) (n : Nat) : target (.ite c e₀ e₁) n =
    kics.ite n (fun _ => tr kics n e₀ .nil Supply.root c.sites)
      (fun _ => tr kics n e₁ .nil Supply.root (c.sites + e₀.sites)) (target c n) := by
  show kics.ite n (fun _ => tr kics n e₀ .nil Supply.root (0 + c.sites))
    (fun _ => tr kics n e₁ .nil Supply.root (0 + c.sites + e₀.sites)) _ = _
  rw [Nat.zero_add]
  rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Cond.Arms.step' does not depend on any axioms -/
#guard_msgs in #print axioms Arms.step
/-- info: 'Cleap.Trace.Cond.follows_of_cond' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms follows_of_cond
/-- info: 'Cleap.Trace.Cond.Conditional.round_level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Conditional.round_level

end Cleap.Trace.Cond
