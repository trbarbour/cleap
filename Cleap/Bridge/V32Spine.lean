import Lean.Expr

/-!
# Cleap.Bridge.V32Spine: which names a statement is made of, read without elaboration or reduction (step V32.2)

doc/TASK-LEAN-PARALLEL-478.md, V32. A client that holds a theorem wants to know which unit it is about. Here a
statement is read as data and compared, part by part and in order, with one that the client wrote down. Nothing is
elaborated, unfolded or searched for, so no instance, macro or notation in scope can matter.

**The fragment.** A statement is `∀ (x₁ : t₁) … (xₙ : tₙ), t`, and each `t` is made of `Type`, constants without
universe levels, bound variables and application (`Tm`). Anything else in it, such as a function, a projection, a
`let` or metadata, is kept as it stands (`Tm.other`), and no answer but `unknown` is given for it.

**The reading loses nothing**, and that is proved: `writeStmt_readStmt` says that what was read, written back, is the
statement up to the names of its bound variables and whether they are implicit (`plain`). So the reader isn't
trusted. What stays trusted is Lean's compiler, and that the environment gives the declaration's own type.
`exact_statement` puts the two halves together.

**Three answers for a part** (`Tm.compare`), against a list `own` of the names that are known to be different things:

* `same`: it is the expected term (`Tm.eq_of_compare`, `Tm.compare_self`);
* `different`: it is a term that no unfolding of *other* names can make the expected one (`Tm.compare_different`);
* `unknown`: it has a name that isn't on the list where that matters, or something outside the fragment. It could be
  an alias, and saying more would take a definition's body (`alias_either_way`).

These are answers about names. Two units on the list are different even where Lean can convert one into the other.
-/

namespace Cleap.Bridge.V32Spine

open Lean (Expr Name)

/-! ## Terms, and the reading -/

/-- A term of the fragment. A variable is numbered from the innermost binder. -/
inductive Tm where
  | type
  | const (n : Name)
  | var (i : Nat)
  | app (f x : Tm)
  /-- Whatever is outside the fragment, as it stands. -/
  | other (e : Expr)
  deriving Repr

/-- The term that an expression is. -/
def read : Expr → Tm
  | .sort (.succ .zero) => .type
  | .const n [] => .const n
  | .bvar i => .var i
  | .app f x => .app (read f) (read x)
  | e => .other e

/-- The expression of a term. -/
def write : Tm → Expr
  | .type => .sort (.succ .zero)
  | .const n => .const n []
  | .var i => .bvar i
  | .app f x => .app (write f) (write x)
  | .other e => e

/-- **The reading of a term loses nothing.** -/
theorem write_read (e : Expr) : write (read e) = e := by
  fun_induction read e with
  | case4 f x hf hx => simp only [write, hf, hx]
  | _ => rfl

/-- A statement: the types of its variables, outermost first, and what it says of them. -/
structure Stmt where
  binders : List Tm
  body : Tm
  deriving Repr

def readStmt : Expr → Stmt
  | .forallE _ t b _ => { readStmt b with binders := read t :: (readStmt b).binders }
  | e => ⟨[], read e⟩

def writeStmt (s : Stmt) : Expr :=
  s.binders.foldr (fun t b => .forallE .anonymous (write t) b .default) (write s.body)

/-- A statement without the names of its variables, and without the marks that say which are implicit. -/
def plain : Expr → Expr
  | .forallE _ t b _ => .forallE .anonymous t (plain b) .default
  | e => e

/-- **The reading of a statement loses the names of its variables and their marks, and nothing else.** -/
theorem writeStmt_readStmt (e : Expr) : writeStmt (readStmt e) = plain e := by
  fun_induction readStmt e with
  | case1 _ t b _ _ ih =>
    rw [plain, ← ih]
    exact congrArg (Expr.forallE .anonymous · _ .default) (write_read t)
  | case2 e hne =>
    rw [plain]
    · exact write_read e
    · exact hne

/-! ## One part against the expected one -/

inductive Answer where
  | same | different | unknown
  deriving DecidableEq, Repr

/-- Two parts of one application: a difference in either stands, whatever isn't known of the other. -/
def Answer.and : Answer → Answer → Answer
  | .same, a | a, .same => a
  | .different, _ | _, .different => .different
  | .unknown, .unknown => .unknown

variable (own : Name → Bool)

/-- A term whose head is a variable, `Type` or a name on the list. Unfolding other names leaves the head. -/
def Tm.rigid : Tm → Bool
  | .type | .var _ => true
  | .const n => own n
  | .app f _ => f.rigid
  | .other _ => false

def Tm.atomic : Tm → Bool
  | .app .. => false
  | _ => true

/-- Whether two terms are one term of the fragment. -/
def Tm.same : Tm → Tm → Bool
  | .type, .type => true
  | .const n, .const m => n = m
  | .var i, .var j => i = j
  | .app f x, .app g y => f.same g && x.same y
  | _, _ => false

/-- A term of the fragment, with nothing kept as it stands. -/
def Tm.clean : Tm → Bool
  | .other _ => false
  | .app f x => f.clean && x.clean
  | _ => true

/-- **The expected term against the one that is there.** -/
def Tm.compare : (expected found : Tm) → Answer
  | .app f x, .app g y =>
    if f.rigid own && g.rigid own then (f.compare g).and (x.compare y)
    else if f.same g && x.same y then .same else .unknown
  | t, u => if t.same u then .same else if t.rigid own && u.rigid own then .different else .unknown

variable {own}

theorem Answer.and_same {a b : Answer} : a.and b = .same ↔ a = .same ∧ b = .same := by
  cases a <;> cases b <;> decide

theorem Answer.and_different {a b : Answer} (h : a.and b = .different) : a = .different ∨ b = .different := by
  cases a <;> cases b <;> revert h <;> decide

theorem Tm.eq_of_same {t u : Tm} (h : t.same u = true) : t = u := by
  fun_induction Tm.same t u with
  | case1 => rfl
  | case2 | case3 => rw [of_decide_eq_true h]
  | case4 f x g y hf hx => rw [Bool.and_eq_true] at h; rw [hf h.1, hx h.2]
  | case5 => cases h

theorem Tm.same_self {t : Tm} (h : t.clean = true) : t.same t = true := by
  induction t with
  | app f x hf hx => rw [Tm.clean, Bool.and_eq_true] at h; simp [Tm.same, hf h.1, hx h.2]
  | other => cases h
  | _ => simp [Tm.same]

/-- **`same` means the expected term.** -/
theorem Tm.eq_of_compare {t u : Tm} (h : t.compare own u = .same) : t = u := by
  fun_induction Tm.compare own t u with
  | case1 f x g y _ hf hx => rw [Answer.and_same] at h; rw [hf h.1, hx h.2]
  | case2 f x g y _ hs => rw [Bool.and_eq_true] at hs; rw [eq_of_same hs.1, eq_of_same hs.2]
  | case4 _ _ _ hs => exact eq_of_same hs
  | _ => cases h

/-- **And it is given for every term of the fragment.** -/
theorem Tm.compare_self {t : Tm} (h : t.clean = true) : t.compare own t = .same := by
  induction t with
  | app f x hf hx =>
    have hc := h
    rw [Tm.clean, Bool.and_eq_true] at hc
    rw [Tm.compare, hf hc.1, hx hc.2]
    split
    · rfl
    · simp [same_self hc.1, same_self hc.2]
  | other => cases h
  | _ => simp [Tm.compare, Tm.same]

/-- **A way of converting terms that leaves the names of the list alone**: a name of the list, a variable and `Type`
stand for themselves, and an application of one is converted part by part. -/
structure Conv (own : Name → Bool) (R : Tm → Tm → Prop) : Prop where
  atom : ∀ {t u}, t.atomic = true → u.atomic = true → t.rigid own = true → u.rigid own = true → R t u → t = u
  app : ∀ {f x g y}, f.rigid own = true → g.rigid own = true → R (.app f x) (.app g y) → R f g ∧ R x y
  mixed : ∀ {t u}, t.atomic ≠ u.atomic → t.rigid own = true → u.rigid own = true → ¬ R t u

/-- **`different` stands under every such conversion**: no meaning of a name that isn't on the list makes the two
one. -/
theorem Tm.compare_different {R : Tm → Tm → Prop} (c : Conv own R) {t u : Tm}
    (h : t.compare own u = .different) : ¬ R t u := by
  fun_induction Tm.compare own t u with
  | case1 f x g y hr hf hx =>
    rw [Bool.and_eq_true] at hr
    intro hR
    obtain ⟨h₁, h₂⟩ := c.app hr.1 hr.2 hR
    exact (Answer.and_different h).elim (hf · h₁) (hx · h₂)
  | case2 | case3 | case4 | case6 => cases h
  | case5 t u hne h' hr =>
    rw [Bool.and_eq_true] at hr
    intro hR
    by_cases ha : t.atomic = u.atomic
    · cases t with
      | app f x => cases u with
        | app g y => exact hne _ _ _ _ rfl rfl
        | _ => cases ha
      | other => cases hr.1
      | _ => cases c.atom rfl ha.symm hr.1 hr.2 hR; exact h' (Tm.same_self rfl)
    · exact c.mixed ha hr.1 hr.2 hR

/-- Other names replaced by what they stand for. -/
def Tm.unfold (own : Name → Bool) (δ : Name → Tm) : Tm → Tm
  | .const n => if own n then .const n else δ n
  | .app f x => .app (f.unfold own δ) (x.unfold own δ)
  | t => t

theorem Tm.unfold_atom {δ : Name → Tm} {t : Tm} (ha : t.atomic = true) (hr : t.rigid own = true) :
    t.unfold own δ = t := by
  cases t with
  | const n => exact ite_eq_left hr
  | app f x => cases ha
  | _ => rfl

theorem Tm.unfold_atomic {δ : Name → Tm} {t : Tm} (hr : t.rigid own = true) :
    (t.unfold own δ).atomic = t.atomic := by
  cases t with
  | const n => rw [Tm.unfold_atom rfl hr]
  | _ => rfl

/-- Unfolding definitions is such a conversion. So `Conv` isn't empty, and an alias is a case of it. -/
theorem conv_unfold (δ : Name → Tm) : Conv own fun t u => t.unfold own δ = u.unfold own δ where
  atom ha hb hr hs h := by rwa [Tm.unfold_atom ha hr, Tm.unfold_atom hb hs] at h
  app _ _ h := by injection h with h₁ h₂; exact ⟨h₁, h₂⟩
  mixed hne hr hs h := hne (by rw [← Tm.unfold_atomic (δ := δ) hr, h, Tm.unfold_atomic hs])

/-- **An unknown name can go either way**: with one meaning the alias is the expected name, with another it isn't. So
`unknown` can't be improved without a definition's body. -/
theorem alias_either_way {a b : Name} (ha : own a = true) (hb : own b = false) :
    (Tm.const a).compare own (.const b) = .unknown ∧
    (∃ δ, (Tm.const a).unfold own δ = (Tm.const b).unfold own δ) ∧
    ∃ δ, (Tm.const a).unfold own δ ≠ (Tm.const b).unfold own δ := by
  have hne : a ≠ b := fun h => by rw [h, hb] at ha; cases ha
  refine ⟨?_, ⟨fun _ => .const a, ?_⟩, fun _ => .type, ?_⟩
  · simp [Tm.compare, Tm.same, Tm.rigid, ha, hb, hne]
  · simp [Tm.unfold, ha, hb]
  · simp [Tm.unfold, ha, hb]

/-! ## A statement against the expected one -/

def Tm.head : Tm → Tm
  | .app f _ => f.head
  | t => t

def Tm.args : Tm → List Tm
  | .app f x => f.args ++ [x]
  | _ => []

theorem Tm.eq_of_spine {t u : Tm} (hh : t.head = u.head) (ha : t.args = u.args) : t = u := by
  induction t generalizing u with
  | app f x ih _ => cases u with
    | app g y =>
      obtain ⟨h, hx⟩ := List.append_inj' ha rfl
      cases hx
      rw [ih (u := g) hh h]
    | _ => simp [Tm.args] at ha
  | _ => cases u with
    | app g y => simp [Tm.args] at ha
    | _ => exact hh

/-- **The parts of a statement in order**: the types of its variables, the head of what it says, and the head's
arguments. -/
def Stmt.parts (s : Stmt) : List Tm := s.binders ++ s.body.head :: s.body.args

/-- What a comparison of statements comes to. The numbers are places in `Stmt.parts`. -/
inductive Verdict where
  | exact
  /-- Parts that no meaning of an unknown name makes the expected ones. -/
  | different (places : List Nat)
  /-- Parts with a name that isn't known. -/
  | unknown (places : List Nat)
  /-- It says the expected kind of thing of another number of parts. -/
  | malformed
  deriving DecidableEq, Repr

/-- The places of an answer. -/
def places (a : Answer) (l : List Answer) : List Nat := l.zipIdx.filterMap fun (b, i) => if a = b then some i else none

variable (own) in
def answers (e s : Stmt) : List Answer := e.parts.zipWith (·.compare own ·) s.parts

variable (own) in
/-- **The comparison.** `e` is what is expected. Where the head isn't known, the parts mean nothing, and the head's
place in `e` is the answer. -/
def verdict (e s : Stmt) : Verdict :=
  if e.body.head.compare own s.body.head = .unknown then .unknown [e.binders.length]
  else if e.binders.length ≠ s.binders.length ∨ e.body.args.length ≠ s.body.args.length then .malformed
  else if places .different (answers own e s) ≠ [] then .different (places .different (answers own e s))
  else if places .unknown (answers own e s) ≠ [] then .unknown (places .unknown (answers own e s))
  else .exact

/-- As the library's, without `Classical.choice`. -/
theorem nil_of_no_mem {β : Type} : ∀ {l : List β}, (∀ x, x ∉ l) → l = []
  | [], _ => rfl
  | x :: _, h => absurd List.mem_cons_self (h x)

theorem mem_places {a : Answer} {l : List Answer} {i : Nat} : i ∈ places a l ↔ l[i]? = some a := by
  simp only [places, List.mem_filterMap, List.mem_zipIdx_iff_getElem?, Prod.exists, Option.ite_none_right_eq_some]
  constructor
  · rintro ⟨b, j, h, rfl, hj⟩; cases hj; exact h
  · exact fun h => ⟨a, i, h, rfl, rfl⟩

theorem zipWith_same : ∀ {l l' : List Tm}, l.length = l'.length →
    (∀ a ∈ l.zipWith (·.compare own ·) l', a = .same) → l = l'
  | [], [], _, _ => rfl
  | t :: l, u :: l', hl, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [Tm.eq_of_compare h.1, zipWith_same (Nat.succ.inj hl) h.2]

theorem parts_length (s : Stmt) : s.parts.length = s.binders.length + (s.body.args.length + 1) := by
  simp [Stmt.parts]

/-- **`exact` means the expected statement.** -/
theorem eq_of_verdict {e s : Stmt} (h : verdict own e s = .exact) : e = s := by
  unfold verdict at h
  split at h; · cases h
  split at h; · cases h
  next hl =>
  split at h; · cases h
  next hd =>
  split at h; · cases h
  next hu =>
  have hb : e.binders.length = s.binders.length := Decidable.byContradiction fun h => hl (.inl h)
  have ha : e.body.args.length = s.body.args.length := Decidable.byContradiction fun h => hl (.inr h)
  have : e.parts = s.parts := by
    refine zipWith_same (own := own) (by rw [parts_length, parts_length, hb, ha]) fun a hm => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    cases a with
    | same => rfl
    | different => exact absurd (mem_places.mpr hi) (Decidable.byContradiction hd ▸ List.not_mem_nil)
    | unknown => exact absurd (mem_places.mpr hi) (Decidable.byContradiction hu ▸ List.not_mem_nil)
  obtain ⟨h₁, h₂⟩ := List.append_inj this hb
  injection h₂ with h₂ h₃
  cases e; cases s
  cases h₁
  cases Tm.eq_of_spine h₂ h₃
  rfl

/-- The parts of a statement of the fragment are of the fragment. -/
def Stmt.clean (s : Stmt) : Bool := s.parts.all Tm.clean

/-- **And it is given for every statement of the fragment.** -/
theorem verdict_self {e : Stmt} (hc : e.clean = true) : verdict own e e = .exact := by
  have hc := List.all_eq_true.mp hc
  have all (a : Answer) (ha : a ≠ .same) : places a (answers own e e) = [] := by
    refine nil_of_no_mem fun i hi => ha ?_
    have hi := mem_places.mp hi
    rw [answers, List.getElem?_zipWith] at hi
    cases h : e.parts[i]? with
    | none => rw [h] at hi; cases hi
    | some t =>
      rw [h] at hi
      exact (Option.some.inj hi).symm.trans (Tm.compare_self (hc t (List.mem_of_getElem? h)))
  have hh : (e.body.head).compare own e.body.head ≠ .unknown := by
    rw [Tm.compare_self (hc _ (by simp [Stmt.parts]))]; decide
  rw [verdict, ite_eq_right hh, ite_eq_right (by rintro (h | h) <;> exact h rfl),
    ite_eq_right (not_not_intro (all .different (by decide))), ite_eq_right (not_not_intro (all .unknown (by decide)))]

/-- **What `exact` says of a declaration's type**: it is the expected statement, up to the names of variables and
which of them are implicit. -/
theorem exact_statement {e : Stmt} {type : Expr} (h : verdict own e (readStmt type) = .exact) :
    plain type = writeStmt e := by rw [eq_of_verdict h, writeStmt_readStmt]

/-- **`different` names a part, and that part is another one under every conversion that leaves the known names
alone.** -/
theorem verdict_different {R : Tm → Tm → Prop} (c : Conv own R) {e s : Stmt} {ps : List Nat}
    (h : verdict own e s = .different ps) :
    ps ≠ [] ∧ ∀ i ∈ ps, ∃ t u, e.parts[i]? = some t ∧ s.parts[i]? = some u ∧ ¬ R t u := by
  unfold verdict at h
  split at h; · cases h
  split at h; · cases h
  split at h
  next hd =>
    cases h
    refine ⟨hd, fun i hi => ?_⟩
    have hi := mem_places.mp hi
    rw [answers, List.getElem?_zipWith] at hi
    split at hi
    · next t u ht hu => exact ⟨t, u, ht, hu, Tm.compare_different c (Option.some.inj hi)⟩
    · cases hi
  split at h <;> cases h

end Cleap.Bridge.V32Spine
