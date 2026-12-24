import Cleap.Category
import Cleap.Source.Trace
import KicsLean.CapsuleCount
import KicsLean.Products
library_module bridge

/-!
# Cleap.Bridge.TraceTranslation: the traced language in lifted types (step C6.3, K6)

doc/TASK-C6.md K6; doc/DESIGN.md D7, D8, Q22. The translation of the language of
`Cleap/Source/Trace.lean` as the generator translates Lean's: a program becomes a lifted value,
a shared name a lifted value too, and a name of code a function of its supply.

**Supplies as the generator splits them.** The identities of one body are numbered from left to
right, a choice after its alternatives, an `if`'s condition before its branches, the branches in the
order of the constructors. A use of code takes a number too, and what runs there is numbered from
zero below it. `Tm.sites` is how many numbers a program takes.

`tr` is written over a `Runtime`, the lifted types and the five functions on them that a translation
uses. The theorems are about `kics`, the runtime's own types. `Cleap/Tests/TraceCount.lean` puts the
generator's types in the same place and compares the result with generated programs, by `rfl`: the
same `tr`, so what is compared is what the theorems speak of.

`placeOf` reads an identity of the target back as the place of its choice in the source.
-/

namespace Cleap.Trace

open KicsLean

/-! ## The runtime that a translation goes to -/

/-- Lifted types, with the functions that a translation uses. The number is the level that lifted
functions take. -/
structure Runtime where
  L : Ty → Type
  lit : Bool → L .bit
  choice2 : {a : Ty} → ID → (Unit → L a) → (Unit → L a) → L a
  /-- `if`: the alternative for `false` comes first. -/
  ite : {a : Ty} → Nat → (Unit → L a) → (Unit → L a) → L .bit → L a
  pair : {a b : Ty} → L a → L b → L (.pair a b)
  fst : {a b : Ty} → Nat → L (.pair a b) → L a
  snd : {a b : Ty} → Nat → L (.pair a b) → L b

/-- What a name becomes. -/
def Runtime.Name (C : Runtime) : Bind → Type
  | .shared a => C.L a
  | .code a => Supply → C.L a

/-! ## The translation -/

/-- How many numbers a program takes from its supply. Code that is only named takes none. -/
def Tm.sites : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .lit _ => 0
  | _, _, .choice _ e₀ e₁ => e₀.sites + e₁.sites + 1
  | _, _, .ite c e₀ e₁ => c.sites + e₀.sites + e₁.sites
  | _, _, .pair e₁ e₂ => e₁.sites + e₂.sites
  | _, _, .fst e => e.sites
  | _, _, .snd e => e.sites
  | _, _, .var _ => 0
  | _, _, .call _ => 1
  | _, _, .letS e e' => e.sites + e'.sites
  | _, _, .letN _ e' => e'.sites

/-- **The translation** (K6), at the supply `s`, with the numbers from `n` on. -/
def tr (C : Runtime) (lvl : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row C.Name Γ → Supply → Nat → C.L a
  | _, _, .lit b, _, _, _ => C.lit b
  | _, _, .choice _ e₀ e₁, τ, s, n =>
    C.choice2 (.prog ((n + e₀.sites + e₁.sites) :: s)) (fun _ => tr C lvl e₀ τ s n)
      (fun _ => tr C lvl e₁ τ s (n + e₀.sites))
  | _, _, .ite c e₀ e₁, τ, s, n =>
    C.ite lvl (fun _ => tr C lvl e₀ τ s (n + c.sites))
      (fun _ => tr C lvl e₁ τ s (n + c.sites + e₀.sites)) (tr C lvl c τ s n)
  | _, _, .pair e₁ e₂, τ, s, n => C.pair (tr C lvl e₁ τ s n) (tr C lvl e₂ τ s (n + e₁.sites))
  | _, _, .fst e, τ, s, n => C.fst lvl (tr C lvl e τ s n)
  | _, _, .snd e, τ, s, n => C.snd lvl (tr C lvl e τ s n)
  | _, _, .var x, τ, _, _ => τ.get x
  | _, _, .call x, τ, s, n => τ.get x (n :: s)
  | _, _, .letS e e', τ, s, n => tr C lvl e' (.cons (tr C lvl e τ s n) τ) s (n + e.sites)
  | _, _, .letN e e', τ, s, n => tr C lvl e' (.cons (fun s' => tr C lvl e τ s' 0) τ) s n

/-- A closed program as a target program. -/
def program {a : Ty} (C : Runtime) (e : Tm [] a) : Program (C.L a) := fun lvl s => tr C lvl e .nil s 0

/-! ## Back from identities to places -/

/-- What a name says about places: nothing, or for code the places of its body, by the number of a
choice and the path below. -/
def PlaceName : Bind → Type
  | .shared _ => Unit
  | .code _ => Nat → List Nat → Option Nat

/-- The place of the choice with the number `k` in a program that is numbered from `n`; `rest` is
the path below a use of code. -/
def Tm.place : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row PlaceName Γ → Nat → Nat → List Nat → Option Nat
  | _, _, .lit _, _, _, _, _ => none
  | _, _, .choice i e₀ e₁, π, n, k, rest =>
    if k < n + e₀.sites then e₀.place π n k rest
    else if k < n + e₀.sites + e₁.sites then e₁.place π (n + e₀.sites) k rest
    else if k = n + e₀.sites + e₁.sites then match rest with
      | [] => some i
      | _ :: _ => none
    else none
  | _, _, .ite c e₀ e₁, π, n, k, rest =>
    if k < n + c.sites then c.place π n k rest
    else if k < n + c.sites + e₀.sites then e₀.place π (n + c.sites) k rest
    else e₁.place π (n + c.sites + e₀.sites) k rest
  | _, _, .pair e₁ e₂, π, n, k, rest =>
    if k < n + e₁.sites then e₁.place π n k rest else e₂.place π (n + e₁.sites) k rest
  | _, _, .fst e, π, n, k, rest => e.place π n k rest
  | _, _, .snd e, π, n, k, rest => e.place π n k rest
  | _, _, .var _, _, _, _, _ => none
  | _, _, .call x, π, n, k, rest =>
    if k = n then match rest with
      | [] => none
      | k :: rest => π.get x k rest
    else none
  | _, _, .letS e e', π, n, k, rest =>
    if k < n + e.sites then e.place π n k rest
    else e'.place (.cons () π) (n + e.sites) k rest
  | _, _, .letN e e', π, n, k, rest => e'.place (.cons (fun k rest => e.place π 0 k rest) π) n k rest

/-- **Only its own numbers have places**: a number that the program doesn't give has none, whatever is
below it. -/
theorem Tm.place_outside : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) {n k : Nat}
    (rest : List Nat), k < n ∨ n + t.sites ≤ k → t.place π n k rest = none
  | _, _, .lit _, _, _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, π, n, k, rest, h => by
    simp only [Tm.sites] at h
    simp only [Tm.place]
    split
    · exact e₀.place_outside π rest (by omega)
    split
    · exact e₁.place_outside π rest (by omega)
    exact ite_eq_right (by omega)
  | _, _, .ite c e₀ e₁, π, n, k, rest, h => by
    simp only [Tm.sites] at h
    simp only [Tm.place]
    split
    · exact c.place_outside π rest (by omega)
    split
    · exact e₀.place_outside π rest (by omega)
    exact e₁.place_outside π rest (by omega)
  | _, _, .pair e₁ e₂, π, n, k, rest, h => by
    simp only [Tm.sites] at h
    simp only [Tm.place]
    split
    · exact e₁.place_outside π rest (by omega)
    exact e₂.place_outside π rest (by omega)
  | _, _, .fst e, π, _, _, rest, h => e.place_outside π rest h
  | _, _, .snd e, π, _, _, rest, h => e.place_outside π rest h
  | _, _, .var _, _, _, _, _, _ => rfl
  | _, _, .call _, _, _, _, _, h => ite_eq_right (by simp only [Tm.sites] at h; omega)
  | _, _, .letS e e', π, n, k, rest, h => by
    simp only [Tm.sites] at h
    simp only [Tm.place]
    split
    · exact e.place_outside π rest (by omega)
    exact e'.place_outside _ rest (by omega)
  | _, _, .letN _ e', _, _, _, rest, h => e'.place_outside _ rest h

/-- **The place in the source of an identity of the target.** -/
def placeOf {a : Ty} (e : Tm [] a) : ID → Option Nat
  | .prog p => match p.reverse with
    | [] => none
    | k :: rest => e.place .nil 0 k rest
  | .arg _ _ => none

/-! ## The runtime's own types -/

/-- The lifted types of `KicsLean`. -/
def L : Ty → Type
  | .bit => Bool.L
  | .pair a b => Pair.L (L a) (L b)

instance instNonDet : (a : Ty) → NonDet (L a)
  | .bit => inferInstanceAs (NonDet Bool.L)
  | .pair a b => inferInstanceAs (NonDet (Pair.L (L a) (L b)))

instance instNormalize : (a : Ty) → Normalize (L a)
  | .bit => inferInstanceAs (Normalize Bool.L)
  | .pair a b =>
    have := instNormalize a
    have := instNormalize b
    inferInstanceAs (Normalize (Pair.L (L a) (L b)))

instance instApproxOrder : (a : Ty) → ApproxOrder (L a)
  | .bit => inferInstanceAs (ApproxOrder Bool.L)
  | .pair a b =>
    have := instApproxOrder a
    have := instApproxOrder b
    inferInstanceAs (ApproxOrder (Pair.L (L a) (L b)))

instance instApproxRefl : (a : Ty) → ApproxRefl (L a)
  | .bit => inferInstanceAs (ApproxRefl Bool.L)
  | .pair a b =>
    have := instApproxRefl a
    have := instApproxRefl b
    inferInstanceAs (ApproxRefl (Pair.L (L a) (L b)))

instance instLawfulProbe : (a : Ty) → LawfulProbe (L a)
  | .bit => inferInstanceAs (LawfulProbe Bool.L)
  | .pair a b =>
    have := instLawfulProbe a
    have := instLawfulProbe b
    inferInstanceAs (LawfulProbe (Pair.L (L a) (L b)))

/-- The law for counts: the row of step C6.1. -/
instance instOpenSteps : (a : Ty) → OpenSteps (L a)
  | .bit => inferInstanceAs (OpenSteps Bool.L)
  | .pair a b =>
    have := instOpenSteps a
    have := instOpenSteps b
    inferInstanceAs (OpenSteps (Pair.L (L a) (L b)))

instance instSemantics : (a : Ty) → Semantics (L a) (Val a)
  | .bit => inferInstanceAs (Semantics Bool.L Bool)
  | .pair a b =>
    have := instSemantics a
    have := instSemantics b
    inferInstanceAs (Semantics (Pair.L (L a) (L b)) (Val a × Val b))

/-- Read a bit that is evaluated. -/
def readBit : Bool.L → Option Bool
  | .false => some false
  | .true => some true
  | _ => none

instance instGroundReadBit : GroundRead Bool.L Bool where
  read := readBit
  sound {t v} h σ := by cases t <;> cases h <;> rfl

instance instGroundRead : (a : Ty) → GroundRead (L a) (Val a)
  | .bit => instGroundReadBit
  | .pair a b =>
    have := instGroundRead a
    have := instGroundRead b
    inferInstanceAs (GroundRead (Pair.L (L a) (L b)) (Val a × Val b))

/-- The lifted value of a value. -/
def emb : (a : Ty) → Val a → L a
  | .bit, false => .false
  | .bit, true => .true
  | .pair a b, (x, y) => .mk (emb a x) (emb b y)

theorem read_emb : ∀ (a : Ty) (v : Val a), GroundRead.read (emb a v) = some v
  | .bit, false => rfl
  | .bit, true => rfl
  | .pair a b, (x, y) => by
    show Pair.L.read (.mk (emb a x) (emb b y)) = some (x, y)
    simp only [Pair.L.read, read_emb a x, read_emb b y]

/-! ## The functions on them, as the generator writes them

The body `G` is structural on the lifted value; a hole is narrowed at the next lower level. -/

/-- Lifted body of `if`. -/
def iteG {α : Type} [NonDet α] (k : Bool.L → α) (e₀ e₁ : Unit → α) : Bool.L → α
  | .false => e₀ ()
  | .true => e₁ ()
  | .choice i ars alts => NonDet.choice i ars fun q => iteG k e₀ e₁ (alts q)
  | .fail => NonDet.fail
  | .hole i => Bool.L.narrow i k
  | .guard g c x => NonDet.guard g c (iteG k e₀ e₁ x)
  | .cut => NonDet.cut

/-- Lifted `if`. -/
def iteL {α : Type} [NonDet α] : Nat → (Unit → α) → (Unit → α) → Bool.L → α
  | 0, e₀, e₁, c => iteG cutK e₀ e₁ c
  | n + 1, e₀, e₁, c => iteG (iteL n e₀ e₁) e₀ e₁ c

/-- Lifted body of the second projection; the first is `KicsLean.fst.G`. -/
def sndG {α β : Type} [NonDet α] [NonDet β] (k : Pair.L α β → β) : Pair.L α β → β
  | .mk _ b => b
  | .choice i ars alts => NonDet.choice i ars fun q => sndG k (alts q)
  | .fail => NonDet.fail
  | .hole i => Pair.L.narrow i k
  | .guard g c x => NonDet.guard g c (sndG k x)
  | .cut => NonDet.cut

/-- Lifted second projection. -/
def sndL {α β : Type} [NonDet α] [NonDet β] : Nat → Pair.L α β → β
  | 0 => sndG cutK
  | n + 1 => sndG (sndL n)

/-- A choice between two alternatives. -/
def choice2 {α : Type} [NonDet α] (i : ID) (x y : Unit → α) : α :=
  NonDet.choice i [0, 0] fun
    | 0 => x ()
    | 1 => y ()
    | _ => NonDet.fail

/-- The lifted bit. -/
def litL : Bool → Bool.L
  | false => .false
  | true => .true

/-- **The runtime's own types**, in the translation's place for them. -/
def kics : Runtime where
  L := L
  lit := litL
  choice2 := choice2
  ite := iteL
  pair := Pair.L.mk
  fst := fst.L
  snd := sndL

/-! ## More level, more defined -/

theorem monoTarget : (a : Ty) → MonoTarget (L a)
  | .bit => inferInstanceAs (MonoTarget Bool.L)
  | .pair a b => (⟨.cut, .fail, .choice, .guard⟩ : MonoTarget (Pair.L (L a) (L b)))

section Mono

variable {a b : Ty}

/-- Below, in the order of definedness. -/
local infix:50 " ≤ₗ " => ApproxOrder.le

theorem narrow_le {k k' : Bool.L → L a} (h : ∀ x, k x ≤ₗ k' x) (i : ID) :
    Bool.L.narrow i k ≤ₗ Bool.L.narrow i k' := by
  have := monoTarget a
  refine MonoTarget.choice_le fun q => ?_
  rcases q with _ | _ | q
  · exact h _
  · exact h _
  · exact MonoTarget.fail_le

theorem iteG_le {k k' : Bool.L → L a} (hk : ∀ x, k x ≤ₗ k' x) {e₀ e₀' e₁ e₁' : Unit → L a}
    (h₀ : e₀ () ≤ₗ e₀' ()) (h₁ : e₁ () ≤ₗ e₁' ()) {c c' : Bool.L} (hc : Bool.L.Approx c c') :
    iteG k e₀ e₁ c ≤ₗ iteG k' e₀' e₁' c' := by
  have := monoTarget a
  induction hc with
  | cut t => exact MonoTarget.cut_le _
  | false => exact h₀
  | true => exact h₁
  | choice _ ih => exact MonoTarget.choice_le ih
  | fail => exact MonoTarget.fail_le
  | hole i => exact narrow_le hk i
  | guard _ ih => exact MonoTarget.guard_le ih

theorem iteL_le : ∀ {n m : Nat}, n ≤ m → ∀ {e₀ e₀' e₁ e₁' : Unit → L a}, e₀ () ≤ₗ e₀' () →
    e₁ () ≤ₗ e₁' () → ∀ {c c' : Bool.L}, Bool.L.Approx c c' → iteL n e₀ e₁ c ≤ₗ iteL m e₀' e₁' c'
  | 0, 0, _, _, _, _, _, h₀, h₁, _, _, hc =>
    iteG_le (fun _ => (monoTarget a).cut_le _) h₀ h₁ hc
  | 0, _ + 1, _, _, _, _, _, h₀, h₁, _, _, hc =>
    iteG_le (fun _ => (monoTarget a).cut_le _) h₀ h₁ hc
  | _ + 1, _ + 1, h, _, _, _, _, h₀, h₁, _, _, hc =>
    iteG_le (fun x => iteL_le (Nat.le_of_succ_le_succ h) h₀ h₁ (Bool.L.Approx.refl x)) h₀ h₁ hc

theorem narrowPair_le {α : Type} [NonDet α] [ApproxOrder α] [MonoTarget α]
    {k k' : Pair.L (L a) (L b) → α} (h : ∀ x, k x ≤ₗ k' x) (i : ID) :
    Pair.L.narrow i k ≤ₗ Pair.L.narrow i k' := by
  refine MonoTarget.choice_le fun q => ?_
  rcases q with _ | q
  · exact h _
  · exact MonoTarget.fail_le

theorem fstG_le {k k' : Pair.L (L a) (L b) → L a} (hk : ∀ x, k x ≤ₗ k' x)
    {p p' : Pair.L (L a) (L b)} (hp : Pair.L.Approx p p') : fst.G k p ≤ₗ fst.G k' p' := by
  have := monoTarget a
  induction hp with
  | cut t => exact MonoTarget.cut_le _
  | mk h _ => exact h
  | choice _ ih => exact MonoTarget.choice_le ih
  | fail => exact MonoTarget.fail_le
  | hole i => exact narrowPair_le hk i
  | guard _ ih => exact MonoTarget.guard_le ih

theorem sndG_le {k k' : Pair.L (L a) (L b) → L b} (hk : ∀ x, k x ≤ₗ k' x)
    {p p' : Pair.L (L a) (L b)} (hp : Pair.L.Approx p p') : sndG k p ≤ₗ sndG k' p' := by
  have := monoTarget b
  induction hp with
  | cut t => exact MonoTarget.cut_le _
  | mk _ h => exact h
  | choice _ ih => exact MonoTarget.choice_le ih
  | fail => exact MonoTarget.fail_le
  | hole i => exact narrowPair_le hk i
  | guard _ ih => exact MonoTarget.guard_le ih

theorem fstL_le : ∀ {n m : Nat}, n ≤ m → ∀ {p p' : Pair.L (L a) (L b)}, Pair.L.Approx p p' →
    fst.L n p ≤ₗ fst.L m p'
  | 0, 0, _, _, _, hp => fstG_le (fun _ => (monoTarget a).cut_le _) hp
  | 0, _ + 1, _, _, _, hp => fstG_le (fun _ => (monoTarget a).cut_le _) hp
  | _ + 1, _ + 1, h, _, _, hp =>
    fstG_le (fun x => fstL_le (Nat.le_of_succ_le_succ h) (Pair.L.Approx.refl x)) hp

theorem sndL_le : ∀ {n m : Nat}, n ≤ m → ∀ {p p' : Pair.L (L a) (L b)}, Pair.L.Approx p p' →
    sndL n p ≤ₗ sndL m p'
  | 0, 0, _, _, _, hp => sndG_le (fun _ => (monoTarget b).cut_le _) hp
  | 0, _ + 1, _, _, _, hp => sndG_le (fun _ => (monoTarget b).cut_le _) hp
  | _ + 1, _ + 1, h, _, _, hp =>
    sndG_le (fun x => sndL_le (Nat.le_of_succ_le_succ h) (Pair.L.Approx.refl x)) hp

/-- One row of names below another. -/
inductive RowLe : {Γ : Ctx} → Row kics.Name Γ → Row kics.Name Γ → Prop
  | nil : RowLe .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {x x' : L a} (hx : x ≤ₗ x')
      (h : RowLe τ τ') : RowLe (.cons (b := .shared a) x τ) (.cons (b := .shared a) x' τ')
  | code {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {f f' : Supply → L a}
      (hf : ∀ s, f s ≤ₗ f' s) (h : RowLe τ τ') :
      RowLe (.cons (b := .code a) f τ) (.cons (b := .code a) f' τ')

theorem RowLe.get_shared {Γ : Ctx} {τ τ' : Row kics.Name Γ} (h : RowLe τ τ')
    (x : Var Γ (.shared a)) : (show L a from τ.get x) ≤ₗ (show L a from τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem RowLe.get_code {Γ : Ctx} {τ τ' : Row kics.Name Γ} (h : RowLe τ τ') (x : Var Γ (.code a))
    (s : Supply) : (show L a from τ.get x s) ≤ₗ (show L a from τ'.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

theorem tr_le {n m : Nat} (hnm : n ≤ m) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a)
    {τ τ' : Row kics.Name Γ}, RowLe τ τ' → ∀ (s : Supply) (i : Nat),
    (show L a from tr kics n e τ s i) ≤ₗ (show L a from tr kics m e τ' s i)
  | _, _, .lit b, _, _, _, _, _ => (instApproxRefl .bit).refl (litL b)
  | _, a, .choice j e₀ e₁, _, _, h, s, i => by
    have := monoTarget a
    refine MonoTarget.choice_le fun q => ?_
    rcases q with _ | _ | q
    · exact tr_le hnm e₀ h s _
    · exact tr_le hnm e₁ h s _
    · exact MonoTarget.fail_le
  | _, _, .ite c e₀ e₁, _, _, h, s, i =>
    iteL_le hnm (tr_le hnm e₀ h s _) (tr_le hnm e₁ h s _) (tr_le hnm c h s i)
  | _, _, .pair e₁ e₂, _, _, h, s, i => Pair.L.Approx.mk (tr_le hnm e₁ h s i) (tr_le hnm e₂ h s _)
  | _, _, .fst e, _, _, h, s, i => fstL_le hnm (tr_le hnm e h s i)
  | _, _, .snd e, _, _, h, s, i => sndL_le hnm (tr_le hnm e h s i)
  | _, _, .var x, _, _, h, _, _ => h.get_shared x
  | _, _, .call x, _, _, h, s, i => h.get_code x (i :: s)
  | _, _, .letS e e', _, _, h, s, i => tr_le hnm e' (.shared (tr_le hnm e h s i) h) s _
  | _, _, .letN e e', _, _, h, s, i => tr_le hnm e' (.code (fun s' => tr_le hnm e h s' 0) h) s i

end Mono

/-- **A closed program, as the search takes one.** -/
def refining {a : Ty} (e : Tm [] a) : Refining (L a) where
  run := program kics e
  refines s h := tr_le h e .nil s 0

end Cleap.Trace
