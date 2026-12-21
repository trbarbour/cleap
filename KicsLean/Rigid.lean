import KicsLean.Lifted
theorem CleapLibraryModule.KicsLean.Rigid.runtime : True := trivial

/-!
# KicsLean.Rigid: the tier 2 rigid lift (D20, step T2)

doc/TASK-T2.md. Tier 2 calls an existing Lean function unchanged, on arguments that are
made known first (L8, D20). Everything here is hand-written: step 3i generates it.

* `Known L P` (R1) makes a lifted value of type `L` known as a plain value of type `P`,
  in continuation-passing style: `known n x κ` hands every plain value `x` can take to `κ`.
  It follows the fuel pattern of `Lifted.lean`: the outer recursion is on the fuel, the
  inner one (`knownG`) is structural on the term, with the next fuel level as its
  continuation `k` for holes. `choice`, `fail`, `guard` and `cut` are kept as they are, so
  the result shares the argument's choice IDs (pull-tabbing, L5). A hole is narrowed one
  constructor level and made known at the next level; at fuel 0 every branch is `cut`.
  A constructor is made known field by field, left to right, at the current level.
* `Embed P L` (R2) is the way back: a plain value as a lifted one.
* `rigid1`, `rigid2`, `rigid3` (R3) and `rigidDec`, `rigidDec2` (R4) are the lifts;
  `rigidCond2a`, `rigidCond2b` are the condition-first checked conditionals (D35, TASK-E2). A
  false proof obligation is `fail`.

Fuel (R5): the fuel passed to a rigid lift is the caller's current level. Tier 2 is
strict in every argument (R6): a `fail` or a hole in any argument is propagated or
enumerated, even when the function ignores that argument (tests K5–K7).

Every definition here is structural and uses no axiom (audit R6 and R8).
-/

namespace KicsLean

open NonDet (cut fail)

/-! ## The classes (R1, R2) -/

/-- Make a lifted value of type `L` known as a plain value of type `P` (R1). -/
class Known (L : Type) (P : outParam Type) where
  /-- `known n x κ`: pass every plain value `x` takes, at fuel `n`, to `κ`. -/
  known {R : Type} [NonDet R] : Nat → L → (P → R) → R

/-- Embed a plain value of type `P` in its lifted type `L` (R2). -/
class Embed (P : Type) (L : outParam Type) where
  embed : P → L

export Known (known)
export Embed (embed)

/-- The continuation of a hole at fuel 0: every branch of the narrowing is `cut` (B9). -/
def knownCut {L P R : Type} [NonDet R] : L → (P → R) → R := fun _ _ => cut

/-! ## `Bool.L` -/

namespace Bool.L

/-- Inner level of `known` for `Bool.L`: structural on the term; `k` is the next level. -/
def knownG {R : Type} [NonDet R] (k : Bool.L → (Bool → R) → R) :
    Bool.L → (Bool → R) → R
  | .false, κ => κ Bool.false
  | .true, κ => κ Bool.true
  | .choice i ars alts, κ => NonDet.choice i ars (fun j => knownG k (alts j) κ)
  | .fail, _ => NonDet.fail
  | .hole i, κ => Bool.L.narrow i (fun t => k t κ)
  | .guard g c x, κ => NonDet.guard g c (knownG k x κ)
  | .cut, _ => NonDet.cut

/-- `known` for `Bool.L`: structural on the fuel. -/
def known {R : Type} [NonDet R] : Nat → Bool.L → (Bool → R) → R
  | 0 => knownG knownCut
  | n + 1 => knownG (known n)

end Bool.L

instance : Known Bool.L Bool := ⟨Bool.L.known⟩
instance : Embed Bool Bool.L := ⟨Bool.L.ofBool⟩

/-! ## `N.L` (plain `Nat`, as `N.L.decode`) -/

namespace N.L

/-- Inner level of `known` for `N.L`. A `succ` is made known by making its argument
known and adding one. -/
def knownG {R : Type} [NonDet R] (k : N.L → (Nat → R) → R) : N.L → (Nat → R) → R
  | .zero, κ => κ 0
  | .succ x, κ => knownG k x (fun a => κ (a + 1))
  | .choice i ars alts, κ => NonDet.choice i ars (fun j => knownG k (alts j) κ)
  | .fail, _ => NonDet.fail
  | .hole i, κ => N.L.narrow i (fun t => k t κ)
  | .guard g c x, κ => NonDet.guard g c (knownG k x κ)
  | .cut, _ => NonDet.cut

/-- `known` for `N.L`. A hole valued `a` needs fuel `a + 1`. -/
def known {R : Type} [NonDet R] : Nat → N.L → (Nat → R) → R
  | 0 => knownG knownCut
  | n + 1 => knownG (known n)

end N.L

instance : Known N.L Nat := ⟨N.L.known⟩
instance : Embed Nat N.L := ⟨N.L.ofNat⟩

/-! ## `Color.L` -/

namespace Color.L

/-- Inner level of `known` for `Color.L`. -/
def knownG {R : Type} [NonDet R] (k : Color.L → (Color → R) → R) :
    Color.L → (Color → R) → R
  | .red, κ => κ .red
  | .green, κ => κ .green
  | .blue, κ => κ .blue
  | .choice i ars alts, κ => NonDet.choice i ars (fun j => knownG k (alts j) κ)
  | .fail, _ => NonDet.fail
  | .hole i, κ => Color.L.narrow i (fun t => k t κ)
  | .guard g c x, κ => NonDet.guard g c (knownG k x κ)
  | .cut, _ => NonDet.cut

/-- `known` for `Color.L`. -/
def known {R : Type} [NonDet R] : Nat → Color.L → (Color → R) → R
  | 0 => knownG knownCut
  | n + 1 => knownG (known n)

/-- A colour as a lifted colour. -/
def ofColor : Color → Color.L
  | .red => .red
  | .green => .green
  | .blue => .blue

end Color.L

instance : Known Color.L Color := ⟨Color.L.known⟩
instance : Embed Color Color.L := ⟨Color.L.ofColor⟩

/-! ## `List.L α`, given `Known α β` -/

namespace List.L

variable {α β : Type} [NonDet α] [Known α β]

/-- Inner level of `known` for lists: the head is made known at the current level `n`,
then the tail. -/
def knownG {R : Type} [NonDet R] (n : Nat) (k : List.L α → (List β → R) → R) :
    List.L α → (List β → R) → R
  | .nil, κ => κ []
  | .cons h t, κ => Known.known n h (fun a => knownG n k t (fun as => κ (a :: as)))
  | .choice i ars alts, κ => NonDet.choice i ars (fun j => knownG n k (alts j) κ)
  | .fail, _ => NonDet.fail
  | .hole i, κ => List.L.narrow i (fun t => k t κ)
  | .guard g c x, κ => NonDet.guard g c (knownG n k x κ)
  | .cut, _ => NonDet.cut

/-- `known` for lists. -/
def known {R : Type} [NonDet R] : Nat → List.L α → (List β → R) → R
  | 0 => knownG 0 knownCut
  | n + 1 => knownG (n + 1) (known n)

end List.L

instance {α β : Type} [NonDet α] [Known α β] : Known (List.L α) (List β) := ⟨List.L.known⟩

/-- A plain list as a lifted list. -/
def List.L.embedList {α β : Type} [Embed β α] : List β → List.L α
  | [] => .nil
  | b :: bs => .cons (embed b) (embedList bs)

instance {α β : Type} [Embed β α] : Embed (List β) (List.L α) := ⟨List.L.embedList⟩

/-! ## `Pair.L α β` -/

namespace Pair.L

variable {α β α' β' : Type} [NonDet α] [NonDet β] [Known α α'] [Known β β']

/-- Inner level of `known` for pairs: first component, then second. -/
def knownG {R : Type} [NonDet R] (n : Nat) (k : Pair.L α β → (α' × β' → R) → R) :
    Pair.L α β → (α' × β' → R) → R
  | .mk a b, κ => Known.known n a (fun a' => Known.known n b (fun b' => κ (a', b')))
  | .choice i ars alts, κ => NonDet.choice i ars (fun j => knownG n k (alts j) κ)
  | .fail, _ => NonDet.fail
  | .hole i, κ => Pair.L.narrow i (fun t => k t κ)
  | .guard g c x, κ => NonDet.guard g c (knownG n k x κ)
  | .cut, _ => NonDet.cut

/-- `known` for pairs. -/
def known {R : Type} [NonDet R] : Nat → Pair.L α β → (α' × β' → R) → R
  | 0 => knownG 0 knownCut
  | n + 1 => knownG (n + 1) (known n)

end Pair.L

instance {α β α' β' : Type} [NonDet α] [NonDet β] [Known α α'] [Known β β'] :
    Known (Pair.L α β) (α' × β') := ⟨Pair.L.known⟩

instance {α β α' β' : Type} [Embed α' α] [Embed β' β] : Embed (α' × β') (Pair.L α β) :=
  ⟨fun p => .mk (embed p.1) (embed p.2)⟩

/-! ## The rigid lifts (R3, R4) -/

section Rigid

variable {A B C D AL BL CL DL : Type} [Known AL A] [Known BL B] [Known CL C]

/-- Tier 2 lift of a one-argument function (R3): make the argument known, then call `f`
unchanged. -/
def rigid1 [Embed B BL] [NonDet BL] (f : A → B) (n : Nat) (x : AL) : BL :=
  known n x (fun a => embed (f a))

/-- Tier 2 lift of a two-argument function; arguments are made known left to right. -/
def rigid2 [Embed C CL] [NonDet CL] (f : A → B → C) (n : Nat) (x : AL) (y : BL) : CL :=
  known n x (fun a => known n y (fun b => embed (f a b)))

/-- Tier 2 lift of a three-argument function. -/
def rigid3 [Embed D DL] [NonDet DL] (f : A → B → C → D) (n : Nat) (x : AL) (y : BL)
    (z : CL) : DL :=
  known n x (fun a => known n y (fun b => known n z (fun c => embed (f a b c))))

/-- Tier 2 lift of a function with a decidable precondition on its argument (R4). A false
obligation is `fail`, never an error. -/
def rigidDec [Embed B BL] [NonDet BL] {p : A → Prop} [DecidablePred p]
    (f : (a : A) → p a → B) (n : Nat) (x : AL) : BL :=
  known n x (fun a => if h : p a then embed (f a h) else fail)

/-- Tier 2 lift of a two-argument function with a decidable precondition on both
arguments (R4), such as `Nat.div` with `0 < b` or `Nat.sub` with `b ≤ a`. -/
def rigidDec2 [Embed C CL] [NonDet CL] {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) (n : Nat) (x : AL) (y : BL) : CL :=
  known n x (fun a => known n y (fun b => if h : p a b then embed (f a b h) else fail))

/-- The checked conditional `if h : p a then f a b h else failed` with the condition on the
first of two arguments (D35, TASK-E2 K1): make the first argument known, decide `p`, and only
on success make the second known. -/
def rigidCond2a [Embed C CL] [NonDet CL] {p : A → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p a → C) (n : Nat) (x : AL) (y : BL) : CL :=
  known n x (fun a => if h : p a then known n y (fun b => embed (f a b h)) else fail)

/-- The checked conditional with the condition on the second of two arguments, such as a
division by a positive divisor: make the second argument known, decide `p`, and only on
success make the first known. A false condition never inspects the first argument. -/
def rigidCond2b [Embed C CL] [NonDet CL] {p : B → Prop} [DecidablePred p]
    (f : (a : A) → (b : B) → p b → C) (n : Nat) (x : AL) (y : BL) : CL :=
  known n y (fun b => if h : p b then known n x (fun a => embed (f a b h)) else fail)

end Rigid

end KicsLean
