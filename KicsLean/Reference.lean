import KicsLean.Search

/-!
# KicsLean.Reference: a plain reference unifier, and the statement of theorem U

Step 2b (doc/TASK-2.md, theorem U and test U11). The real unifier collects bindings in
`unifyK` and merges them into a union–find decision map (`DecisionMap.addBinds`). The
reference here is the textbook one: first-order terms, an idempotent substitution, and
Robinson's algorithm with an occurs check, written for clarity rather than speed.

`Tests.lean` compares the two exhaustively on small terms (U11). Theorem U itself is
stated as `UnifySpec` below and not proved in this step (see REPORT-2.md).
-/

namespace KicsLean.Reference

/-! ## Terms and substitutions -/

/-- A first-order term over variables named by IDs. Constructor `k` of a lifted type is
`app k args`. -/
inductive Term where
  | var (v : ID)
  | app (k : Nat) (args : List Term)
  deriving Inhabited

mutual
/-- Boolean equality of terms. -/
def Term.beq : Term → Term → Bool
  | .var v, .var w => v == w
  | .app k as, .app k' bs => k == k' && Term.beqList as bs
  | _, _ => false

/-- Boolean equality of term lists. -/
def Term.beqList : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => Term.beq a b && Term.beqList as bs
  | _, _ => false
end

instance : BEq Term := ⟨Term.beq⟩

/-- A substitution: an association list, idempotent by construction (`solve`). -/
abbrev Subst := List (ID × Term)

mutual
/-- Apply a substitution once, simultaneously to every variable. -/
def Term.subst (σ : Subst) : Term → Term
  | .var v => match σ.lookup v with
    | some t => t
    | none => .var v
  | .app k as => .app k (Term.substList σ as)

/-- Apply a substitution to each term of a list. -/
def Term.substList (σ : Subst) : List Term → List Term
  | [] => []
  | t :: ts => t.subst σ :: Term.substList σ ts
end

mutual
/-- Whether `v` occurs in a term. -/
def Term.occurs (v : ID) : Term → Bool
  | .var w => v == w
  | .app _ as => Term.occursList v as

/-- Whether `v` occurs in a list of terms. -/
def Term.occursList (v : ID) : List Term → Bool
  | [] => false
  | t :: ts => t.occurs v || Term.occursList v ts
end

mutual
/-- The variables of a term, left to right, with repetitions. -/
def Term.vars : Term → List ID
  | .var v => [v]
  | .app _ as => Term.varsList as

/-- The variables of a list of terms. -/
def Term.varsList : List Term → List ID
  | [] => []
  | t :: ts => t.vars ++ Term.varsList ts
end

/-! ## Robinson's algorithm -/

/-- Solve the equations `eqs` on top of the idempotent substitution `σ`, which has already
been applied to `eqs`. `some (some σ')`: the most general unifier; `some none`: no
unifier; `none`: out of fuel (the tests demand that this never happens). Each
elimination of a variable applies it to the remaining equations and to `σ`, so `σ`
stays idempotent. -/
def solve : Nat → List (Term × Term) → Subst → Option (Option Subst)
  | 0, _, _ => none
  | _ + 1, [], σ => some (some σ)
  | f + 1, (a, b) :: eqs, σ =>
    let elim (v : ID) (t : Term) : Option (Option Subst) :=
      if t.occurs v then some none
      else
        let s : Subst := [(v, t)]
        solve f (eqs.map (fun e => (e.1.subst s, e.2.subst s)))
          ((σ.map (fun e => (e.1, e.2.subst s))) ++ s)
    match a, b with
    | .var v, .var w => if v = w then solve f eqs σ else elim v (.var w)
    | .var v, t => elim v t
    | t, .var v => elim v t
    | .app k as, .app k' bs =>
      if k = k' ∧ as.length = bs.length then solve f (as.zip bs ++ eqs) σ else some none

/-- Unify `a` with `b` under the idempotent substitution `σ`. -/
def unifyRef (σ : Subst) (a b : Term) : Option (Option Subst) :=
  solve 1000 [(a.subst σ, b.subst σ)] σ

/-! ## From lifted values to terms -/

/-- A plain `N.L` term (no `choice`, `fail`, `guard` or `cut`) as a term. -/
def N.toTerm : N.L → Option Term
  | .zero => some (.app 0 [])
  | .succ n => (N.toTerm n).map fun t => .app 1 [t]
  | .hole i => some (.var i)
  | _ => none

/-- A plain list of plain `N.L` terms as a term. -/
def L.toTerm : List.L N.L → Option Term
  | .nil => some (.app 0 [])
  | .cons h t => do pure (.app 1 [← N.toTerm h, ← L.toTerm t])
  | .hole i => some (.var i)
  | _ => none

/-- Rename the variables of a tuple of terms to `_0`, `_1`, … in order of first
occurrence, so that two tuples are equal up to renaming iff their renamings are equal. -/
def canonicalNames (ts : List Term) : List Term :=
  let vs := (Term.varsList ts).eraseDups
  let σ : Subst := vs.zipIdx.map fun (v, n) => (v, .var (.prog [n]))
  Term.substList σ ts

/-! ## Theorem U, stated

A *ground* term has no variables. An assignment `σ : ID → GTerm` solves a decision map
when every `ctor` entry holds (the ID's term has that constructor, with the entry's arity,
and its arguments are the terms of the argument holes `t :: i`) and every `alias` entry
holds (both IDs have the same term). -/

/-- Ground finite terms. -/
inductive GTerm where
  | app (k : Nat) (args : List GTerm)

/-- `σ` satisfies one decision. -/
def Holds (σ : ID → GTerm) : ID × Decision → Prop
  | (i, .ctor k a) => ∃ args : List GTerm, σ i = .app k args ∧ args.length = a ∧
      ∀ (t : Nat) (h : t < args.length), args[t] = σ (i.child t)
  | (i, .alias j) => σ i = σ j

/-- `σ` solves the map `D`. Only the first entry for each ID counts, as in `lookup`. -/
def Solves (σ : ID → GTerm) (D : DecisionMap) : Prop :=
  ∀ i d, D.lookup i = some d → Holds σ (i, d)

/-- The ground term a plain `N.L` term denotes under `σ`. -/
def N.denote (σ : ID → GTerm) : N.L → Option GTerm
  | .zero => some (.app 0 [])
  | .succ n => (N.denote σ n).map fun t => .app 1 [t]
  | .hole i => some (σ i)
  | _ => none

/-- The bindings `a =:= b` collects, for plain terms: `none` if it fails at once. -/
def bindsOf (a b : N.L) : Option Binds :=
  match unify [] a b with
  | .true => some []
  | .guard _ (.bind bs) .true => some bs
  | _ => none

/-- A map the search can build: from the empty map by `addBind`. -/
inductive Built : DecisionMap → Prop
  | empty : Built []
  | step {D D' : DecisionMap} {b : ID × Decision} : Built D → D.addBind b = some D' → Built D'

/-- **Theorem U (statement, on `N.L`).** On a map the search can build, the solutions
after `a =:= b` are exactly the earlier solutions under which `a` and `b` denote the same
finite term; if `=:=` or `addBinds` fails, there are none. Not proved in this step; U11
tests it exhaustively on small terms. -/
def UnifySpec : Prop :=
  ∀ (D : DecisionMap) (a b : N.L) (σ : ID → GTerm), Built D →
    (N.denote σ a).isSome → (N.denote σ b).isSome →
    ((∃ bs D', bindsOf a b = some bs ∧ D.addBinds bs = some D' ∧ Solves σ D') ↔
      (Solves σ D ∧ N.denote σ a = N.denote σ b))

end KicsLean.Reference
