import KicsLean.Agreement
theorem CleapLibraryModule.KicsLean.Reference.runtime : True := trivial

/-!
# KicsLean.Reference: a plain reference unifier, and the statement of theorem U

Step 2b (doc/TASK-2.md, theorem U and test U11). The real unifier collects bindings in
`unifyK` and merges them into a union–find decision map (`DecisionMap.addBinds`). The
reference here is the textbook one: first-order terms, an idempotent substitution, and
Robinson's algorithm with an occurs check, written for clarity rather than speed.

`Tests.lean` compares the two exhaustively on small terms (U11, U12). Step 2b stated
theorem U here as `UnifySpec`, over maps built by `addBind` from the empty map
(`Built`). Both were wrong and are removed in step 2c (doc/TASK-2c.md): such maps can be
ill-scoped, and the statement did not require coherent valuations. What remains of them
is `built_admits_ill_scoped` below, which records why.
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

/-! ## Why `Built` and `UnifySpec` were removed (step 2c)

Step 2b quantified theorem U over maps built by `addBind` from the empty map. That admits
maps no lifted program builds, because `addBind` accepts bindings in any order: below,
`addBinds` accepts a sequence that decides `arg 0 x` before `x`, aliases `x` to `y` and
then decides `y` as 2. The result says that `x`'s argument is zero while `x = y = 2`, so no
coherent valuation satisfies it, and `wellScoped` rejects it. Theorem U is now stated over
well-scoped maps and bindings (`Unification.lean`). -/

/-- The variables of the example. -/
def exX : ID := .prog [7]
/-- The variables of the example. -/
def exY : ID := .prog [8]

/-- An ill-scoped binding sequence that `addBinds` accepts. -/
def illScopedBinds : Binds :=
  [(.arg 0 exX, .ctor 0 0), (exX, .alias exY), (exY, .ctor 1 1), (.arg 0 exY, .ctor 1 1),
    (.arg 0 (.arg 0 exY), .ctor 0 0)]

/-- `Built` admitted an unsatisfiable map: `addBinds` from the empty map accepts the
sequence, and `wellScoped` rejects the result. -/
theorem built_admits_ill_scoped :
    ∃ D : DecisionMap, DecisionMap.addBinds [] illScopedBinds = some D ∧
      DecisionMap.wellScoped D = false :=
  ⟨_, rfl, by decide⟩

/-- The bindings `a =:= b` collects, for plain terms: `none` if it fails at once. -/
def bindsOf (a b : N.L) : Option Binds :=
  match unify [] a b with
  | .true => some []
  | .guard _ (.bind bs) .true => some bs
  | _ => none

end KicsLean.Reference
