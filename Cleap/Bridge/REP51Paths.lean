import Cleap.Bridge.REP37Source
import Cleap.Bridge.REP41Draws

/-!
# Cleap.Bridge.REP51Paths: the pattern of a runtime path, for nested finite types (step REP51)

doc/TASK-LEAN-AFTER-726.md, "REP51"; doc/DESIGN.md D24, Q22. A path of the runtime's search is a list of entries: an ID has a
constructor, or it is equal to another ID. Step REP41 counts the values that agree with a pattern, which has a name at each
unread place. This module reads a pattern off a path.

* `World`: the unknowns with their types, nested to any finite depth. `assign v` reads values of these types as an assignment of
  step REP37, so its valuation `val` is used as it is.
* `typeAt W D i`: the type of an ID, found by following the constructors that the path has. An ID below another constructor, or
  below an ID that isn't decided, has none. **`Linked W D`**: every entry fits these types.
* `leaves W D`: the unread places, with their types. `size W D` is the product of their numbers of values.
* `read`: the pattern at an ID. An unread place is its own name. An equality is followed to its target.
-/

namespace Cleap.REP51

open KicsLean
open Cleap.REP41 (Ty Val Var Env Pat)
open Cleap.REP37 (Assign set val bitT)

deriving instance DecidableEq for Cleap.REP41.Kind
deriving instance DecidableEq for Cleap.REP41.Ty

/-! ## Types -/

/-- The fields of a constructor, by its number. (The recursion goes over all kinds of description, so it is structural. A type and
a list of fields have no constructors.) -/
def altAt : {k : REP41.Kind} → Ty k → Nat → Option (Ty .fields)
  | _, .alt fs _, 0 => some fs
  | _, .alt _ cs, n + 1 => altAt cs n
  | _, .data _, _ => none
  | _, .none, _ => none
  | _, .nil, _ => none
  | _, .field _ _, _ => none

/-- The type of a field, by its number. -/
def fieldAt : {k : REP41.Kind} → Ty k → Nat → Option (Ty .type)
  | _, .field t _, 0 => some t
  | _, .field _ fs, q + 1 => fieldAt fs q
  | _, .nil, _ => none
  | _, .data _, _ => none
  | _, .none, _ => none
  | _, .alt _ _, _ => none

/-- The number of fields. -/
def len : {k : REP41.Kind} → Ty k → Nat
  | _, .field _ fs => len fs + 1
  | _, .nil => 0
  | _, .data _ => 0
  | _, .none => 0
  | _, .alt _ _ => 0

/-- The constructors of a type. -/
def alts : Ty .type → Ty .alts
  | .data cs => cs

/-! ## Values as ground terms -/

/-- What a value is written as: a term, a constructor's number with its arguments, or a list of arguments. -/
abbrev Code : REP41.Kind → Type
  | .type => GTerm
  | .alts => Nat × List GTerm
  | .fields => List GTerm

/-- **A value as the library writes it.** -/
def code : {k : REP41.Kind} → {t : Ty k} → Val t → Code k
  | _, _, .con v => GTerm.app (code v).1 (code v).2
  | _, _, .here v => (0, code v)
  | _, _, .there v => ((code v).1 + 1, (code v).2)
  | _, _, .unit => ([] : List GTerm)
  | _, _, .pair v w => ((code v : GTerm) :: (code w : List GTerm) : List GTerm)

theorem code_inj : ∀ {k : REP41.Kind} {t : Ty k} (v w : Val t), code v = code w → v = w
  | _, _, .con v, .con w, h => congrArg _ (code_inj v w (Prod.ext (GTerm.app.inj h).1 (GTerm.app.inj h).2))
  | _, _, .here v, .here w, h => congrArg _ (code_inj v w (Prod.mk.inj h).2)
  | _, _, .here _, .there _, h => nomatch (Prod.mk.inj h).1
  | _, _, .there _, .here _, h => nomatch (Prod.mk.inj h).1
  | _, _, .there v, .there w, h =>
    congrArg _ (code_inj v w (Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2))
  | _, _, .unit, .unit, _ => rfl
  | _, _, .pair v v', .pair w w', h => by
    rw [code_inj v w (List.cons.inj h).1, code_inj v' w' (List.cons.inj h).2]

/-! ## Worlds -/

/-- **The unknowns**, by their places in the program, with their types. -/
abbrev World := List (Supply × Ty .type)

/-- One field for each unknown. -/
def record : World → Ty .fields
  | [] => .nil
  | (_, t) :: W => .field t (record W)

/-- **The values of a world as an assignment** of step REP37. -/
def assign : {W : World} → Val (record W) → Assign
  | [], _ => fun _ => bitT 0
  | (p, _) :: _, .pair v w => set p (code v) (assign w)

/-- The type of an unknown. -/
def root : World → Supply → Option (Ty .type)
  | [], _ => none
  | (q, t) :: W, p => if p = q then some t else root W p

/-! ## Paths -/

/-- **The type of an ID on a path.** Below another ID it depends on the constructor that the path has there. -/
def typeAt (W : World) (D : DecisionMap) : ID → Option (Ty .type)
  | .prog p => root W p
  | .arg q i => match typeAt W D i, D.lookup i with
    | some t, some (.ctor k _) => (altAt (alts t) k).bind (fieldAt · q)
    | _, _ => none

/-- An entry fits the types. -/
def fitsB (W : World) (D : DecisionMap) (e : ID × Decision) : Bool := match typeAt W D e.1 with
  | none => false
  | some t => match e.2 with
    | .ctor k a => decide ((altAt (alts t) k).map (len (k := .fields)) = some a)
    | .alias j => decide (typeAt W D j = some t)

/-- **Each entry has a type and fits it.** A constructor has its own number of fields, and equal IDs have equal types. -/
def Linked (W : World) (D : DecisionMap) : Prop := ∀ e ∈ D, fitsB W D e = true

instance (W : World) (D : DecisionMap) : Decidable (Linked W D) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- Where a type, the constructors from some number on, or the fields from some number on are found. -/
def Loc : REP41.Kind → Type
  | .type => ID
  | .alts => ID × Nat
  | .fields => ID × Nat

/-- The unread places at a location, with their types. An equality isn't one: its target is elsewhere. -/
def leavesAt (D : DecisionMap) : {k : REP41.Kind} → Ty k → Loc k → List (ID × Ty .type)
  | _, .data cs, i => match D.lookup i with
    | none => [(i, .data cs)]
    | some (.alias _) => []
    | some (.ctor k _) => leavesAt D cs (i, k)
  | _, .none, _ => []
  | _, .alt fs _, (i, 0) => leavesAt D fs (i, 0)
  | _, .alt _ cs, (i, k + 1) => leavesAt D cs (i, k)
  | _, .nil, _ => []
  | _, .field t fs, (i, q) => leavesAt D t (.arg q i) ++ leavesAt D fs (i, q + 1)

/-- **The unread places of a path.** -/
def leaves (D : DecisionMap) : World → List (ID × Ty .type)
  | [] => []
  | (p, t) :: W => leavesAt D t (.prog p) ++ leaves D W

/-- The types of the names. -/
def types (L : List (ID × Ty .type)) : List (Ty .type) := L.map Prod.snd

/-- **The product over the unread places** of their numbers of values. -/
def sizes : List (Ty .type) → Nat
  | [] => 1
  | t :: Γ => t.size * sizes Γ

/-- **The number of values that a path stands for.** -/
def size (W : World) (D : DecisionMap) : Nat := sizes (types (leaves D W))

/-! ## Reading a pattern off a path -/

/-- The name of an unread place. -/
def find : (L : List (ID × Ty .type)) → ID → (t : Ty .type) → Option (Var (types L) t)
  | [], _, _ => none
  | (j, t') :: L, i, t => if h : j = i ∧ t' = t then some (h.2 ▸ .z) else (find L i t).map .s

/-- The pattern of the fields of the constructor that was read, if `r` gives the pattern at an ID. -/
def readIn {Γ : List (Ty .type)} (r : ID → (t : Ty .type) → Option (Pat Γ t)) :
    {k : REP41.Kind} → (t : Ty k) → Loc k → Option (Pat Γ t)
  | _, .data cs, i => r i (.data cs)
  | _, .none, _ => none
  | _, .alt fs _, (i, 0) => (readIn r fs (i, 0)).map .here
  | _, .alt _ cs, (i, k + 1) => (readIn r cs (i, k)).map .there
  | _, .nil, _ => some .unit
  | _, .field t fs, (i, q) => (r (.arg q i) t).bind fun p => (readIn r fs (i, q + 1)).map (.pair p)

/-- **The pattern at an ID.** The fuel bounds the equalities and constructors that are followed. -/
def read (D : DecisionMap) (L : List (ID × Ty .type)) : Nat → ID → (t : Ty .type) → Option (Pat (types L) t)
  | 0, _, _ => none
  | f + 1, i, .data cs => match D.lookup i with
    | none => (find L i (.data cs)).map .var
    | some (.alias j) => read D L f j (.data cs)
    | some (.ctor k a) => if (altAt cs k).map (len (k := .fields)) = some a then (readIn (read D L f) cs (i,
        k)).map .con else none

/-- One pattern for all the unknowns. -/
def readAll (D : DecisionMap) (L : List (ID × Ty .type)) (f : Nat) : (W : World) → Option (Pat (types L) (record W))
  | [] => some .unit
  | (p, t) :: W => (read D L f (.prog p) t).bind fun x => (readAll D L f W).map (.pair x)

/-- **The pattern of a path.** -/
def pattern (W : World) (D : DecisionMap) (f : Nat) : Option (Pat (types (leaves D W)) (record W)) := readAll D (leaves D W) f W

/-! ## What a value is written as -/

theorem code_length : ∀ {fs : Ty .fields} (v : Val fs), (code v : List GTerm).length = len fs
  | .nil, .unit => rfl
  | .field _ fs, .pair _ w => by
    show (code w : List GTerm).length + 1 = len fs + 1
    rw [code_length w]

theorem nth_field : ∀ {fs : Ty .fields} (v : Val fs) {q : Nat} {t : Ty .type}, fieldAt fs q = some t →
    ∃ w : Val t, nth (code v : List GTerm) q = some (code w)
  | .field _ _, .pair v _, 0, _, h => by cases h; exact ⟨v, rfl⟩
  | .field _ _, .pair _ w, _ + 1, _, h => nth_field w h
  | .nil, _, _, _, h => nomatch h

theorem nth_alt : ∀ {cs : Ty .alts} (v : Val cs) {fs : Ty .fields} {q : Nat} {t : Ty .type}, altAt cs (code v).1 = some fs →
    fieldAt fs q = some t → ∃ w : Val t, nth (code v).2 q = some (code w)
  | .alt _ _, .here v, _, _, _, h, h' => by cases h; exact nth_field v h'
  | .alt _ _, .there v, _, _, _, h, h' => nth_alt v h h'

theorem field_lt : ∀ {fs : Ty .fields} {q : Nat} {t : Ty .type}, fieldAt fs q = some t → q < len fs
  | .field _ _, 0, _, _ => Nat.succ_pos _
  | .field _ _, _ + 1, _, h => Nat.succ_lt_succ (field_lt h)
  | .nil, _, _, h => nomatch h

theorem field_none : ∀ {fs : Ty .fields} {q : Nat}, fieldAt fs q = none → len fs ≤ q
  | .nil, _, _ => Nat.zero_le _
  | .field _ _, 0, h => nomatch h
  | .field _ fs, _ + 1, h => Nat.succ_le_succ (field_none (fs := fs) h)

end Cleap.REP51
