module

public import KicsLean.Core
public import KicsLean.Nth
public theorem CleapLibraryModule.KicsLean.Meaning.runtime : True := trivial

/-!
# KicsLean.Meaning: valuations, `sem` and the denotation (step 2c, G3–G7, G10)

doc/DESIGN.md, Meaning: a valuation `σ` assigns a finite ground term to every ID. It is
*coherent* when the argument holes of a variable hold exactly the arguments of the
variable's term. `sem σ t` evaluates a lifted value under `σ`: it is total, structural on
the term and takes no fuel. The denotation of a program is the set of values `sem`
produces at some fuel under some coherent valuation (`answersRaw`, G6).

Decision maps are the search's incomplete descriptions of valuations: `σ ⊨ D` (G5) says that
`σ` satisfies every entry of `D`.

**Scoped terms (G10, Q14).** `eval D t` and `sem σ t` agree only on terms that refer to an
argument hole `arg t i` under a decision of `i` with arity above `t` (`Scoped`): such a
decision is a `choice i` branch whose constructor has that arity, or a `ctor` binding
earlier in the same guard. Lifted code satisfies this by construction: argument holes are
made only by narrowing, inside the branch that builds their parent's constructor, and by
`=:=`, after the parent's binding.

**What this module promises** (step I22.3, `doc/TASK-I22.md` N3, N4). It is a specification, and a
client may unfold what *says* the meaning:

* of a ground term, `GTerm.index`, `args`, `arity`, and `decode` at each lifted type;
* of a program, `sem` at each lifted type, by the term's constructors, `answersRaw` and `Instance`;
* the predicates `Coherent`, `Defined`, `Sat`, `InScope`, `ScopeSat`, `BindsScoped` and `Constraint.Scoped`,
  with `Scope.extend`.

The functions that *compute* on the way are hidden, and each has laws that say all of it: `GTerm.ctorIs_iff`,
`Decision.holds_ctor_iff` and `holds_alias_iff`, `satB_iff`, `Constraint.holds_bind_iff` and `holds_atom`,
`Constraint.gate_bind` and `gate_atom`, `choose_eq_some_iff`, and the equations of `Sem.map`, `Sem.seq2` and
`Sem.ofOption`, with `Sem.map_eq_value_iff` and `Sem.ofOption_eq_value_iff`. So `sem` reduces by the term's constructor,
and then a law goes on. The equality of ground terms is decided by a hidden function: its type says what it decides, but
`decide` doesn't run in a client that is a module.
-/

public section

namespace KicsLean

/-! ## Ground terms and valuations (G3) -/

/-- Ground finite terms, untyped (G3). Constructor `k` of a lifted type is `app k args`; a
choice ID takes the value `app k []` for branch `k`. -/
inductive GTerm where
  | app (k : Nat) (args : List GTerm)
  deriving Inhabited

mutual
/-- Decidable equality of ground terms (the deriving handler does not cover nested
inductives in Lean 4.25). -/
def GTerm.decEq : (a b : GTerm) → Decidable (a = b)
  | .app k as, .app k' bs =>
    if hk : k = k' then
      match GTerm.decEqList as bs with
      | isTrue h => isTrue (by subst hk; subst h; rfl)
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
    else isFalse (by intro e; cases e; exact hk rfl)

/-- Decidable equality of lists of ground terms. -/
def GTerm.decEqList : (as bs : List GTerm) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: as, b :: bs =>
    match GTerm.decEq a b, GTerm.decEqList as bs with
    | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
    | isFalse h₁, _ => isFalse (by intro e; cases e; exact h₁ rfl)
    | _, isFalse h₂ => isFalse (by intro e; cases e; exact h₂ rfl)
end

instance : DecidableEq GTerm := GTerm.decEq

namespace GTerm

/-- The constructor index. -/
@[expose] def index : GTerm → Nat
  | .app k _ => k

/-- The arguments. -/
@[expose] def args : GTerm → List GTerm
  | .app _ as => as

/-- The number of arguments. -/
@[expose] def arity (g : GTerm) : Nat := g.args.length

/-- `g` has constructor `k` with `a` arguments. -/
def ctorIs (g : GTerm) (k a : Nat) : Bool := g.index == k && g.arity == a

/-- `n == n` at `Nat`, proved without axioms. It takes priority over core's `beq_self_eq_true`,
whose `LawfulBEq Nat` instance goes through the lawful-order instances of `Nat`, which use
`Classical.choice` in Lean 4.25; `simp` on `ctorIs` would otherwise make the proofs that use it
classical (TASK-A1, A1.3). -/
@[simp high] theorem nat_beq_self (n : Nat) : (n == n) = true := decide_eq_true rfl

@[simp] theorem index_app (k : Nat) (as : List GTerm) : (app k as).index = k := rfl
@[simp] theorem args_app (k : Nat) (as : List GTerm) : (app k as).args = as := rfl
@[simp] theorem arity_app (k : Nat) (as : List GTerm) : (app k as).arity = as.length := rfl

theorem ctorIs_iff {g : GTerm} {k a : Nat} :
    g.ctorIs k a = true ↔ ∃ as, g = .app k as ∧ as.length = a := by
  cases g with
  | app k' as =>
    show (k' == k && as.length == a) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq, app.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨as, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

end GTerm

/-- A valuation: a ground term for every ID (G3). -/
abbrev Valuation := ID → GTerm

/-- Coherence (G3): if `σ i = app k args`, then `args[t] = σ (arg t i)` for every
`t < args.length`. -/
@[expose] def Coherent (σ : Valuation) : Prop :=
  ∀ (i : ID) (t : Nat) (h : t < (σ i).arity), (σ i).args[t] = σ (.arg t i)

/-- `σ` gives `i` a term of the given arity along every argument step of `i`: `arg t i` is
a node of `σ`'s tree. Root IDs are always defined. -/
@[expose] def Defined (σ : Valuation) : ID → Prop
  | .prog _ => True
  | .arg t i => Defined σ i ∧ t < (σ i).arity

/-! ## Satisfaction (G5) -/

/-- `σ` satisfies the decision `d` for `i` (G5): `ctor k a` when `σ i` has constructor `k`
with `a` arguments; `alias j` when `σ i = σ j`. -/
def Decision.holds (σ : Valuation) (i : ID) : Decision → Bool
  | .ctor k a => (σ i).ctorIs k a
  | .alias j => decide (σ i = σ j)

theorem Decision.holds_ctor_iff {σ : Valuation} {i : ID} {k a : Nat} :
    (Decision.ctor k a).holds σ i = true ↔ ∃ as, σ i = .app k as ∧ as.length = a := GTerm.ctorIs_iff

theorem Decision.holds_alias_iff {σ : Valuation} {i j : ID} : (Decision.alias j).holds σ i = true ↔ σ i = σ j :=
  decide_eq_true_iff

/-- `σ` satisfies every entry of a map or binding list (G5). -/
@[expose] def Sat (σ : Valuation) (D : List (ID × Decision)) : Prop :=
  ∀ e ∈ D, e.2.holds σ e.1 = true

@[inherit_doc] notation:50 σ " ⊨ " D => Sat σ D

/-- `Sat`, as a function. -/
def satB (σ : Valuation) (D : List (ID × Decision)) : Bool :=
  D.all fun e => e.2.holds σ e.1

theorem satB_iff (σ : Valuation) (D : List (ID × Decision)) : satB σ D = true ↔ (σ ⊨ D) := by
  show (D.all fun e => e.2.holds σ e.1) = true ↔ _
  simp [Sat]

/-- A constraint holds under `σ`: its bindings are satisfied. The binding-only meaning gives an
`atom` no truth (`false`); a guard on one means a cut (`Constraint.gate`). The joint meaning of
`KicsLean.Branch` reads atoms by `LinAtom.truth`. -/
def Constraint.holds (σ : Valuation) : Constraint → Bool
  | .bind bs => satB σ bs
  | .atom _ => false

theorem Constraint.holds_bind_iff {σ : Valuation} {bs : Binds} :
    (Constraint.bind bs).holds σ = true ↔ (σ ⊨ bs) :=
  satB_iff σ bs

theorem Constraint.holds_atom (σ : Valuation) (a : LinAtom) : (Constraint.atom a).holds σ = false := by rfl

/-! ## `sem` (G4) -/

/-- The result of `sem`: a ground value, a failure, or a cut (fuel ran out) (G4). -/
inductive Sem (β : Type) where
  | value (v : β)
  | fail
  | cut
  deriving DecidableEq, Repr

namespace Sem

/-- Map over a value. -/
def map {β γ : Type} (f : β → γ) : Sem β → Sem γ
  | value v => value (f v)
  | fail => fail
  | cut => cut

theorem map_value {β γ : Type} (f : β → γ) (v : β) : (value v).map f = value (f v) := by rfl
theorem map_fail {β γ : Type} (f : β → γ) : (fail : Sem β).map f = fail := by rfl
theorem map_cut {β γ : Type} (f : β → γ) : (cut : Sem β).map f = cut := by rfl

theorem map_eq_value_iff {β γ : Type} {f : β → γ} {s : Sem β} {w : γ} :
    s.map f = value w ↔ ∃ v, s = value v ∧ f v = w := by
  cases s with
  | value v => rw [map_value]; exact ⟨fun h => ⟨v, rfl, Sem.value.inj h⟩, fun ⟨_, h, e⟩ => by cases h; rw [e]⟩
  | fail => rw [map_fail]; exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | cut => rw [map_cut]; exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩

/-- Combine two results left to right, as `Probe.seq2` does. -/
def seq2 {β γ δ : Type} (f : β → γ → δ) : Sem β → Sem γ → Sem δ
  | value a, sb => sb.map (f a)
  | fail, _ => fail
  | cut, _ => cut

section
variable {β γ δ : Type} (f : β → γ → δ)
theorem seq2_of_value (a : β) (sb : Sem γ) : seq2 f (value a) sb = sb.map (f a) := by rfl
theorem seq2_of_fail (sb : Sem γ) : seq2 f fail sb = fail := by rfl
theorem seq2_of_cut (sb : Sem γ) : seq2 f cut sb = cut := by rfl
end

/-- A decoded ground term as a result: an ill-typed term fails (G4). -/
def ofOption {β : Type} : Option β → Sem β
  | some v => value v
  | none => fail

theorem ofOption_some {β : Type} (v : β) : ofOption (some v) = value v := by rfl
theorem ofOption_none {β : Type} : ofOption (none : Option β) = fail := by rfl

theorem ofOption_eq_value_iff {β : Type} {o : Option β} {v : β} : ofOption o = value v ↔ o = some v := by
  cases o with
  | some w => rw [ofOption_some]; exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | none => rw [ofOption_none]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

end Sem

/-- **A guard's meaning** (K12 of doc/TASK-C3a.md): bindings pass `s` if they hold and fail
otherwise; an atom is undecided in the binding-only meaning, so it cuts. -/
def Constraint.gate {β : Type} (σ : Valuation) (c : Constraint) (s : Sem β) : Sem β :=
  match c with
  | .bind _ => if c.holds σ then s else .fail
  | .atom _ => .cut

@[simp] theorem Constraint.gate_bind {β : Type} (σ : Valuation) (bs : Binds) (s : Sem β) :
    (Constraint.bind bs).gate σ s = if (Constraint.bind bs).holds σ then s else .fail := by rfl

@[simp] theorem Constraint.gate_atom {β : Type} (σ : Valuation) (a : LinAtom) (s : Sem β) :
    (Constraint.atom a).gate σ s = .cut := by rfl

theorem Constraint.gate_eq_of_holds {β : Type} {σ : Valuation} {c : Constraint} {s : Sem β}
    (h : c.holds σ = true) : c.gate σ s = s := by
  cases c with
  | bind bs => rw [gate_bind, ite_eq_left h]
  | atom a => cases h

theorem Constraint.gate_value_if {β : Type} {σ : Valuation} {c : Constraint} {s : Sem β} {v : β}
    (h : c.gate σ s = .value v) : (if c.holds σ then s else .fail) = .value v := by
  cases c with
  | bind bs => exact h
  | atom a => cases h

theorem Constraint.gate_value {β : Type} {σ : Valuation} {c : Constraint} {s : Sem β} {v : β}
    (h : c.gate σ s = .value v) : c.holds σ = true ∧ s = .value v := by
  cases c with
  | bind bs =>
    cases hh : (Constraint.bind bs).holds σ with
    | true => rw [gate_bind, hh, ite_eq_left rfl] at h; exact ⟨rfl, h⟩
    | false => rw [gate_bind, hh, ite_eq_right Bool.false_ne_true] at h; cases h
  | atom a => cases h

/-- Lifted types with a meaning under valuations (G4): the plain type `β` of their ground
values, how a ground term decodes into it, and `sem`. -/
class Semantics (α : Type) (β : outParam Type) where
  /-- Decode a ground term; `none` if it is ill-typed. -/
  decode : GTerm → Option β
  /-- Evaluate under a valuation. -/
  sem : Valuation → α → Sem β

/-- The branch `sem` follows at `choice i ars alts` under `σ` (G4): `k` when
`σ i = app k args`, `k < ars.length` and `args.length = ars[k]`. -/
def choose (σ : Valuation) (i : ID) (ars : List Nat) : Option Nat :=
  if nth ars (σ i).index = some (σ i).arity then some (σ i).index else none

theorem choose_eq_some_iff {σ : Valuation} {i : ID} {ars : List Nat} {k : Nat} :
    choose σ i ars = some k ↔ (σ i).index = k ∧ nth ars k = some (σ i).arity := by
  unfold choose
  split
  · next h => exact ⟨fun e => by cases e; exact ⟨rfl, h⟩, fun e => by rw [e.1]⟩
  · next h => exact ⟨fun e => (nomatch e), fun e => absurd (e.1 ▸ e.2) h⟩

namespace N.L

/-- Decode a ground term as a natural number. -/
@[expose] def decode : GTerm → Option Nat
  | .app 0 [] => some 0
  | .app 1 [g] => (decode g).map (· + 1)
  | _ => none

/-- `sem` for `N.L`, structural on the term (G4). -/
@[expose] def sem (σ : Valuation) : N.L → Sem Nat
  | .zero => .value 0
  | .succ x => (sem σ x).map (· + 1)
  | .choice i ars alts => match choose σ i ars with
    | some k => sem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decode (σ i))
  | .guard _ c x => c.gate σ (sem σ x)
  | .cut => .cut

end N.L

instance : Semantics N.L Nat := ⟨N.L.decode, N.L.sem⟩

namespace Bool.L

/-- Decode a ground term as a Boolean (`false` is constructor 0). -/
@[expose] def decode : GTerm → Option Bool
  | .app 0 [] => some Bool.false
  | .app 1 [] => some Bool.true
  | _ => none

/-- `sem` for `Bool.L`. -/
@[expose] def sem (σ : Valuation) : Bool.L → Sem Bool
  | .false => .value Bool.false
  | .true => .value Bool.true
  | .choice i ars alts => match choose σ i ars with
    | some k => sem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decode (σ i))
  | .guard _ c x => c.gate σ (sem σ x)
  | .cut => .cut

end Bool.L

instance : Semantics Bool.L Bool := ⟨Bool.L.decode, Bool.L.sem⟩

namespace Color.L

/-- Decode a ground term as a colour. -/
@[expose] def decode : GTerm → Option Color
  | .app 0 [] => some .red
  | .app 1 [] => some .green
  | .app 2 [] => some .blue
  | _ => none

/-- `sem` for `Color.L`. -/
@[expose] def sem (σ : Valuation) : Color.L → Sem Color
  | .red => .value .red
  | .green => .value .green
  | .blue => .value .blue
  | .choice i ars alts => match choose σ i ars with
    | some k => sem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decode (σ i))
  | .guard _ c x => c.gate σ (sem σ x)
  | .cut => .cut

end Color.L

instance : Semantics Color.L Color := ⟨Color.L.decode, Color.L.sem⟩

namespace List.L

variable {α β : Type} [Semantics α β]

/-- Decode a ground term as a list, elements by their own instance. -/
@[expose] def decode : GTerm → Option (List β)
  | .app 0 [] => some []
  | .app 1 [h, t] => do pure ((← Semantics.decode α h) :: (← decode t))
  | _ => none

/-- `sem` for `List.L`. -/
@[expose] def sem (σ : Valuation) : List.L α → Sem (List β)
  | .nil => .value []
  | .cons h t => Sem.seq2 List.cons (Semantics.sem σ h) (sem σ t)
  | .choice i ars alts => match choose σ i ars with
    | some k => sem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decode (α := α) (σ i))
  | .guard _ c x => c.gate σ (sem σ x)
  | .cut => .cut

end List.L

instance {α β : Type} [Semantics α β] : Semantics (List.L α) (List β) :=
  ⟨List.L.decode (α := α), List.L.sem⟩

namespace Pair.L

variable {α α' β β' : Type} [Semantics α α'] [Semantics β β']

/-- Decode a ground term as a pair. -/
@[expose] def decode : GTerm → Option (α' × β')
  | .app 0 [a, b] => do pure (← Semantics.decode α a, ← Semantics.decode β b)
  | _ => none

/-- `sem` for `Pair.L`. -/
@[expose] def sem (σ : Valuation) : Pair.L α β → Sem (α' × β')
  | .mk a b => Sem.seq2 Prod.mk (Semantics.sem σ a) (Semantics.sem σ b)
  | .choice i ars alts => match choose σ i ars with
    | some k => sem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decode (α := α) (β := β) (σ i))
  | .guard _ c x => c.gate σ (sem σ x)
  | .cut => .cut

end Pair.L

instance {α α' β β' : Type} [Semantics α α'] [Semantics β β'] :
    Semantics (Pair.L α β) (α' × β') := ⟨Pair.L.decode (α := α) (β := β), Pair.L.sem⟩

/-! ## The denotation (G6, G7) -/

/-- The raw denotation of a program (G6, L4): `v` is an answer when some fuel `n` and some
coherent valuation `σ` give `sem σ (P n s₀) = value v`. The valuations are not required to be
well-typed; the well-typed relation, the public one, is `answers` (`KicsLean/Answers.lean`, step N2), equal to
this one for typed programs over number and Boolean contexts. -/
@[expose] def answersRaw {α β : Type} [Semantics α β] (P : Program α) (v : β) : Prop :=
  ∃ (n : Nat) (σ : Valuation), Coherent σ ∧ Semantics.sem σ (P n Supply.root) = .value v

/-- `v` is the instance `a[σ]` of a normalised answer `a` under `σ` (G7): `sem σ a`
gives `v`. An ill-typed `σ` gives no instance. -/
@[expose] def Instance {α β : Type} [Semantics α β] (σ : Valuation) (a : α) (v : β) : Prop :=
  Semantics.sem σ a = .value v

/-! ## Scoped terms (G10, Q14) -/

/-- Decisions in scope: IDs together with the arity their decision gives them. -/
abbrev Scope := List (ID × Nat)

/-- `i` refers to argument holes only under decisions in `Γ` with enough arity. -/
@[expose] def InScope (Γ : Scope) : ID → Prop
  | .prog _ => True
  | .arg t i => InScope Γ i ∧ ∃ a, (i, a) ∈ Γ ∧ t < a

/-- `σ` gives every ID in `Γ` its arity. -/
@[expose] def ScopeSat (σ : Valuation) (Γ : Scope) : Prop := ∀ i a, (i, a) ∈ Γ → (σ i).arity = a

/-- The scope after one binding: a `ctor` binding decides its ID. -/
@[expose] def Scope.extend (Γ : Scope) : ID × Decision → Scope
  | (i, .ctor _ a) => (i, a) :: Γ
  | (_, .alias _) => Γ

/-- A binding list is scoped (G9): each binding's ID, and each alias target, is in scope,
where every earlier `ctor` binding of the list extends the scope. -/
@[expose] def BindsScoped : Scope → Binds → Prop
  | _, [] => True
  | Γ, (i, d) :: bs => InScope Γ i ∧ (∀ j, d = .alias j → InScope Γ j) ∧
      BindsScoped (Γ.extend (i, d)) bs

/-- A constraint is scoped: its bindings are. Atoms are not produced before step 5. -/
@[expose] def Constraint.Scoped (Γ : Scope) : Constraint → Prop
  | .bind bs => BindsScoped Γ bs
  | .atom _ => True

/-- G10 for `N.L`: every hole and choice ID is in scope, where a `choice i` branch with
arity `a` extends the scope by `(i, a)`. -/
inductive N.L.Scoped : Scope → N.L → Prop
  | zero {Γ : Scope} : N.L.Scoped Γ .zero
  | succ {Γ : Scope} {x : N.L} : N.L.Scoped Γ x → N.L.Scoped Γ (.succ x)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → N.L} : InScope Γ i →
      (∀ k a, nth ars k = some a → N.L.Scoped ((i, a) :: Γ) (alts k)) →
      N.L.Scoped Γ (.choice i ars alts)
  | fail {Γ : Scope} : N.L.Scoped Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → N.L.Scoped Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : N.L} : c.Scoped Γ → N.L.Scoped Γ x →
      N.L.Scoped Γ (.guard g c x)
  | cut {Γ : Scope} : N.L.Scoped Γ .cut

/-- G10 for `Bool.L`. -/
inductive Bool.L.Scoped : Scope → Bool.L → Prop
  | false {Γ : Scope} : Bool.L.Scoped Γ .false
  | true {Γ : Scope} : Bool.L.Scoped Γ .true
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : InScope Γ i →
      (∀ k a, nth ars k = some a → Bool.L.Scoped ((i, a) :: Γ) (alts k)) →
      Bool.L.Scoped Γ (.choice i ars alts)
  | fail {Γ : Scope} : Bool.L.Scoped Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → Bool.L.Scoped Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Bool.L} : c.Scoped Γ →
      Bool.L.Scoped Γ x → Bool.L.Scoped Γ (.guard g c x)
  | cut {Γ : Scope} : Bool.L.Scoped Γ .cut

end KicsLean
