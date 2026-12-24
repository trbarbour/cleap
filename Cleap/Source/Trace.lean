/-!
# Cleap.Source.Trace: the choices that a source program runs, as data (step C6.2)

doc/TASK-C6.md K2–K5; doc/DESIGN.md D24, D33, Q22. A small language, typed by construction, and an
evaluator that shares what a `let` binds, runs nothing that isn't demanded, and takes the
alternative of each choice from a list. The list that a run uses up exactly is a **trace**: one way
in which the program can choose.

* **K2, the language.** Bits, a choice between two alternatives, `if`, pairs, projections, `letS`,
  which binds a value that is computed at most once, and `letN`, which names a piece of code that
  runs at each use. No recursion, no unknowns, no constraints, no failure.
* **K3, an event** is the place of a choice in the program and the alternative taken. Which run of
  the place it is, is its position in the log. So a trace holds no names, and there is nothing to
  rename.
* **K4.** The evaluator is a function, so a list of alternatives fixes the value and the events.
  No proof is counted.
* **K5, the order** is that of a demand of the whole value from left to right.

A computation in the heap is `todo` until something demands it and `done` from then on. The evaluator
is structural in its fuel, and `Tm.cost` says how much fuel is enough, so `run` has no fuel to give.

`traces` lists the traces of a program, and says so (`traces_mem`, `traces_nodup`): what it returns
is each trace once.

This module has no imports, and knows nothing of lifted types or of a search.
-/

theorem CleapLibraryModule.Cleap.Source.Trace.source : True := trivial

namespace Cleap.Trace

/-! ## The language (K2) -/

/-- The types: bits and pairs. -/
inductive Ty : Type where
  | bit
  | pair (a b : Ty)
  deriving DecidableEq, Repr

/-- What a name stands for: a shared value, or a piece of code that runs at each use. -/
inductive Bind : Type where
  | shared (a : Ty)
  | code (a : Ty)
  deriving DecidableEq, Repr

/-- Typed contexts: the innermost binding is the head. -/
abbrev Ctx : Type := List Bind

/-- A name of the context that is bound as `b`. -/
inductive Var : Ctx → Bind → Type where
  | here {Γ : Ctx} {b : Bind} : Var (b :: Γ) b
  | there {Γ : Ctx} {b c : Bind} : Var Γ b → Var (c :: Γ) b
  deriving Repr

/-- Programs. A choice carries its place, a label that the log repeats. -/
inductive Tm : Ctx → Ty → Type where
  | lit {Γ : Ctx} (b : Bool) : Tm Γ .bit
  | choice {Γ : Ctx} {a : Ty} (site : Nat) (e₀ e₁ : Tm Γ a) : Tm Γ a
  /-- `if c then e₁ else e₀`. The alternative for `false` comes first, as the constructor does. -/
  | ite {Γ : Ctx} {a : Ty} (c : Tm Γ .bit) (e₀ e₁ : Tm Γ a) : Tm Γ a
  | pair {Γ : Ctx} {a b : Ty} (e₁ : Tm Γ a) (e₂ : Tm Γ b) : Tm Γ (.pair a b)
  | fst {Γ : Ctx} {a b : Ty} (e : Tm Γ (.pair a b)) : Tm Γ a
  | snd {Γ : Ctx} {a b : Ty} (e : Tm Γ (.pair a b)) : Tm Γ b
  /-- A use of a shared value. -/
  | var {Γ : Ctx} {a : Ty} (x : Var Γ (.shared a)) : Tm Γ a
  /-- A use of a named piece of code: it runs again. -/
  | call {Γ : Ctx} {a : Ty} (x : Var Γ (.code a)) : Tm Γ a
  /-- `let x := e; e'`: `e` is computed at the first demand of `x`, once. -/
  | letS {Γ : Ctx} {a b : Ty} (e : Tm Γ a) (e' : Tm (.shared a :: Γ) b) : Tm Γ b
  /-- `x` names the code `e` in `e'`. -/
  | letN {Γ : Ctx} {a b : Ty} (e : Tm Γ a) (e' : Tm (.code a :: Γ) b) : Tm Γ b
  deriving Repr

/-! ## Rows: something for each name of a context -/

/-- A row holds an `F b` for each binding `b` of the context. -/
inductive Row (F : Bind → Type) : Ctx → Type where
  | nil : Row F []
  | cons {Γ : Ctx} {b : Bind} : F b → Row F Γ → Row F (b :: Γ)

/-- What the row holds for a name. -/
def Row.get {F : Bind → Type} : {Γ : Ctx} → {b : Bind} → Row F Γ → Var Γ b → F b
  | _, _, .cons v _, .here => v
  | _, _, .cons _ r, .there x => r.get x

/-! ## The evaluator (K4, K5) -/

/-- The environment: a shared name is a cell of the heap; a name of code is the code, whose own
environment is the rest of this one. -/
inductive Env : Ctx → Type where
  | nil : Env []
  | cell {Γ : Ctx} {a : Ty} (p : Nat) (ρ : Env Γ) : Env (.shared a :: Γ)
  | code {Γ : Ctx} {a : Ty} (e : Tm Γ a) (ρ : Env Γ) : Env (.code a :: Γ)

/-- A program with its environment. -/
structure Susp : Type where
  {Γ : Ctx}
  {a : Ty}
  tm : Tm Γ a
  env : Env Γ

/-- The cell of a shared name. -/
def Env.cellOf : {Γ : Ctx} → {a : Ty} → Env Γ → Var Γ (.shared a) → Nat
  | _, _, .cell p _, .here => p
  | _, _, .cell _ ρ, .there x => ρ.cellOf x
  | _, _, .code _ ρ, .there x => ρ.cellOf x

/-- The code of a name of code, with its environment. -/
def Env.codeOf : {Γ : Ctx} → {a : Ty} → Env Γ → Var Γ (.code a) → Susp
  | _, _, .code e ρ, .here => ⟨e, ρ⟩
  | _, _, .cell _ ρ, .there x => ρ.codeOf x
  | _, _, .code _ ρ, .there x => ρ.codeOf x

/-- An outermost constructor; the parts of a pair are cells. -/
inductive Whnf : Type where
  | lit (b : Bool)
  | pair (p q : Nat)
  deriving DecidableEq, Repr

/-- A cell: a computation that nothing has demanded yet, or its result. -/
inductive Cell : Type where
  | todo (c : Susp)
  | done (w : Whnf)

/-- The cell with a number. Written out, since the list access of core rests on `propext`, and the
evaluator is to rest on nothing. -/
def cellAt : List Cell → Nat → Option Cell
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: h, p + 1 => cellAt h p

/-- **An event** (K3): the place of a choice, and the alternative that the run took there. -/
structure Event : Type where
  site : Nat
  alt : Bool
  deriving DecidableEq, Repr

/-- The state of a run: the heap, the alternatives still to be used, the events so far, newest
first. -/
structure State : Type where
  heap : List Cell
  input : List Bool
  log : List Event

/-- The outcome of a run: a result; a choice at `site` with no alternative left; or an error, which
no run of a program meets (`run_not_stuck`, `Cleap/Bridge/TraceCount.lean`). -/
inductive Res (α : Type) : Type where
  | ok (x : α) (s : State)
  | need (site : Nat)
  | stuck

namespace Res

/-- Go on with the result. -/
def bind {α β : Type} (r : Res α) (f : α → State → Res β) : Res β :=
  match r with
  | ok x s => f x s
  | need i => need i
  | stuck => stuck

end Res

/-- Take the next alternative for the choice at `site`, and write it down. -/
def State.take (site : Nat) (s : State) : Res Bool :=
  match s.input with
  | [] => .need site
  | k :: ks => .ok k { s with input := ks, log := ⟨site, k⟩ :: s.log }

/-- The heap with one more cell, whose number is the heap's length before. -/
def State.push (s : State) (c : Susp) : State := { s with heap := s.heap ++ [.todo c] }

/-- The state with the result `w` in cell `p`. -/
def State.put (s : State) (p : Nat) (w : Whnf) : State := { s with heap := s.heap.set p (.done w) }

/-- The result of a cell: found, or computed by `ev` and kept. -/
def forceWith (ev : Susp → State → Res Whnf) (p : Nat) (s : State) : Res Whnf :=
  match cellAt s.heap p with
  | some (.done w) => .ok w s
  | some (.todo c) => (ev c s).bind fun w s' => .ok w (s'.put p w)
  | none => .stuck

/-- **The evaluator**, to the outermost constructor, structural in the fuel. -/
def eval : Nat → {Γ : Ctx} → {a : Ty} → Tm Γ a → Env Γ → State → Res Whnf
  | 0, _, _, _, _, _ => .stuck
  | f + 1, _, _, e, ρ, s => match e with
    | .lit b => .ok (.lit b) s
    | .choice i e₀ e₁ => (s.take i).bind fun k s => match k with
      | false => eval f e₀ ρ s
      | true => eval f e₁ ρ s
    | .ite c e₀ e₁ => (eval f c ρ s).bind fun w s => match w with
      | .lit false => eval f e₀ ρ s
      | .lit true => eval f e₁ ρ s
      | .pair _ _ => .stuck
    | .pair e₁ e₂ =>
      .ok (.pair s.heap.length (s.heap.length + 1)) ((s.push ⟨e₁, ρ⟩).push ⟨e₂, ρ⟩)
    | .fst e => (eval f e ρ s).bind fun w s => match w with
      | .pair p _ => forceWith (fun c => eval f c.tm c.env) p s
      | .lit _ => .stuck
    | .snd e => (eval f e ρ s).bind fun w s => match w with
      | .pair _ q => forceWith (fun c => eval f c.tm c.env) q s
      | .lit _ => .stuck
    | .var x => forceWith (fun c => eval f c.tm c.env) (ρ.cellOf x) s
    | .call x => eval f (ρ.codeOf x).tm (ρ.codeOf x).env s
    | .letS e e' => eval f e' (.cell s.heap.length ρ) (s.push ⟨e, ρ⟩)
    | .letN e e' => eval f e' (.code e ρ) s

/-- The result of a cell. -/
def force (f : Nat) : Nat → State → Res Whnf := forceWith fun c => eval f c.tm c.env

/-! ## Values and the demand of a whole value -/

/-- The values of a type. -/
def Val : Ty → Type
  | .bit => Bool
  | .pair a b => Val a × Val b

/-- Equality of values is decidable. -/
def Val.decEq : (a : Ty) → DecidableEq (Val a)
  | .bit => inferInstanceAs (DecidableEq Bool)
  | .pair a b => @instDecidableEqProd _ _ (Val.decEq a) (Val.decEq b)

instance (a : Ty) : DecidableEq (Val a) := Val.decEq a

/-- **The whole value**, from left to right (K5). -/
def observe (f : Nat) : (a : Ty) → Whnf → State → Res (Val a)
  | .bit, .lit b, s => .ok b s
  | .pair a b, .pair p q, s =>
    (force f p s).bind fun w s => (observe f a w s).bind fun x s =>
      (force f q s).bind fun w s => (observe f b w s).bind fun y s => .ok (x, y) s
  | .bit, .pair _ _, _ => .stuck
  | .pair _ _, .lit _, _ => .stuck

/-! ## Enough fuel -/

/-- Fuel for a program, given fuel for what its names stand for. -/
def Tm.cost : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row (fun _ => Nat) Γ → Nat
  | _, _, .lit _, _ => 1
  | _, _, .choice _ e₀ e₁, γ => 1 + max (e₀.cost γ) (e₁.cost γ)
  | _, _, .ite c e₀ e₁, γ => 1 + max (c.cost γ) (max (e₀.cost γ) (e₁.cost γ))
  | _, _, .pair e₁ e₂, γ => 1 + max (e₁.cost γ) (e₂.cost γ)
  | _, _, .fst e, γ => 1 + e.cost γ
  | _, _, .snd e, γ => 1 + e.cost γ
  | _, _, .var x, γ => 1 + γ.get x
  | _, _, .call x, γ => 1 + γ.get x
  | _, _, .letS e e', γ => 1 + max (e.cost γ) (e'.cost (.cons (e.cost γ) γ))
  | _, _, .letN e e', γ => 1 + max (e.cost γ) (e'.cost (.cons (e.cost γ) γ))

/-! ## Runs and traces -/

variable {a : Ty}

/-- The state of a run that hasn't begun. -/
def State.start (ks : List Bool) : State := ⟨[], ks, []⟩

/-- **The run of a closed program** on a list of alternatives. -/
def run (e : Tm [] a) (ks : List Bool) : Res (Val a) :=
  (eval (e.cost .nil) e .nil (State.start ks)).bind (observe (e.cost .nil) a)

/-- **A trace of `v`** (K4): a list of alternatives that the run uses up exactly, with the value
`v`. -/
def Valid (e : Tm [] a) (v : Val a) (ks : List Bool) : Prop :=
  ∃ s, run e ks = .ok v s ∧ s.input = []

/-- The events of a run, oldest first; empty when the run has no result. -/
def events (e : Tm [] a) (ks : List Bool) : List Event :=
  match run e ks with
  | .ok _ s => s.log.reverse
  | _ => []

/-- **A list of alternatives is a trace of one value.** -/
theorem Valid.value_eq {e : Tm [] a} {v w : Val a} {ks : List Bool} (h : Valid e v ks)
    (h' : Valid e w ks) : v = w := by
  obtain ⟨s, h, _⟩ := h
  obtain ⟨s', h', _⟩ := h'
  rw [h] at h'
  cases h'
  rfl

/-! ## A run doesn't look at what it leaves -/

/-- The state with `more` after its alternatives. -/
def State.app (s : State) (more : List Bool) : State := { s with input := s.input ++ more }

/-- A step of the evaluator with a result has the same result when more alternatives follow, and
leaves those. -/
def Local {α : Type} (m : State → Res α) : Prop :=
  ∀ (s : State) (x : α) (s' : State), m s = .ok x s' → ∀ more, m (s.app more) = .ok x (s'.app more)

theorem Local.bind {α β : Type} {m : State → Res α} {f : α → State → Res β} (hm : Local m)
    (hf : ∀ x, Local (f x)) : Local fun s => (m s).bind f := by
  intro s y s' h more
  cases hs : m s with
  | ok x s₁ =>
    simp only [hs, Res.bind] at h
    simp only [hm _ _ _ hs more, Res.bind]
    exact hf x _ _ _ h more
  | need i => simp only [hs, Res.bind] at h; cases h
  | stuck => simp only [hs, Res.bind] at h; cases h

theorem Local.stuck {α : Type} : Local fun _ => (.stuck : Res α) := fun _ _ _ h => by cases h

theorem Local.ok {α : Type} (x : α) : Local fun s => .ok x s := by
  intro s y s' h more
  cases h
  rfl

theorem Local.take (i : Nat) : Local (State.take i) := by
  intro s k s' h more
  obtain ⟨hp, ks, lg⟩ := s
  cases ks with
  | nil => cases h
  | cons k ks => cases h; rfl

theorem Local.forceWith {ev : Susp → State → Res Whnf} (hev : ∀ c, Local (ev c)) (p : Nat) :
    Local (forceWith ev p) := by
  intro s w s' h more
  simp only [Trace.forceWith] at h ⊢
  show (match cellAt s.heap p with | some (.done w) => _ | some (.todo c) => _ | none => _) = _
  split at h
  · cases h; rfl
  · rename_i c _
    exact Local.bind (hev c) (f := fun w s' => .ok w (s'.put p w))
      (fun w => by intro s y s' h more; cases h; rfl) _ _ _ h more
  · cases h

theorem eval_local : ∀ (f : Nat) {Γ : Ctx} {a : Ty} (e : Tm Γ a) (ρ : Env Γ), Local (eval f e ρ)
  | 0, _, _, _, _ => Local.stuck
  | f + 1, _, _, e, ρ => by
    have hev : ∀ c : Susp, Local (eval f c.tm c.env) := fun c => eval_local f c.tm c.env
    cases e with
    | lit b => exact Local.ok _
    | choice i e₀ e₁ =>
      refine Local.bind (Local.take i) fun k => ?_
      cases k
      · exact eval_local f e₀ ρ
      · exact eval_local f e₁ ρ
    | ite c e₀ e₁ =>
      refine Local.bind (eval_local f c ρ) fun w => ?_
      rcases w with (_ | _) | _
      · exact eval_local f e₀ ρ
      · exact eval_local f e₁ ρ
      · exact Local.stuck
    | pair e₁ e₂ => intro s w s' h more; cases h; rfl
    | fst e =>
      refine Local.bind (eval_local f e ρ) fun w => ?_
      cases w
      · exact Local.stuck
      · exact Local.forceWith hev _
    | snd e =>
      refine Local.bind (eval_local f e ρ) fun w => ?_
      cases w
      · exact Local.stuck
      · exact Local.forceWith hev _
    | var x => exact Local.forceWith hev _
    | call x => exact eval_local f _ _
    | letS e e' =>
      intro s w s' h more
      exact eval_local f e' (.cell s.heap.length ρ) _ _ _ h more
    | letN e e' => exact eval_local f e' (.code e ρ)

theorem force_local (f p : Nat) : Local (force f p) :=
  Local.forceWith (fun c => eval_local f c.tm c.env) p

theorem observe_local (f : Nat) : ∀ (a : Ty) (w : Whnf), Local (observe f a w)
  | .bit, .lit _ => Local.ok _
  | .bit, .pair _ _ => Local.stuck
  | .pair _ _, .lit _ => Local.stuck
  | .pair a b, .pair p q =>
    Local.bind (force_local f p) fun w => Local.bind (observe_local f a w) fun _ =>
      Local.bind (force_local f q) fun w => Local.bind (observe_local f b w) fun _ => Local.ok _

theorem run_local (e : Tm [] a) (ks more : List Bool) {v : Val a} {s : State}
    (h : run e ks = .ok v s) : run e (ks ++ more) = .ok v (s.app more) :=
  Local.bind (eval_local _ e .nil) (observe_local _ a) (State.start ks) _ _ h more

/-- **No trace continues another.** -/
theorem Valid.eq_of_append {e : Tm [] a} {v w : Val a} {ks more : List Bool} (h : Valid e v ks)
    (h' : Valid e w (ks ++ more)) : more = [] := by
  obtain ⟨s, h, hs⟩ := h
  obtain ⟨s', h', hs'⟩ := h'
  rw [run_local e ks more h] at h'
  cases h'
  simpa only [State.app, hs, List.nil_append] using hs'

/-! ## The list of all traces -/

/-- A trace with its value. -/
abbrev Traced (a : Ty) : Type := List Bool × Val a

/-- The traces that continue `ks`, if `more` has those of the runs that need more than `ks`.
`more` is evaluated only for such a run, so the enumeration visits no list beyond a trace. -/
def tracesAt (e : Tm [] a) (ks : List Bool) (more : Unit → Option (List (Traced a))) :
    Option (List (Traced a)) :=
  match run e ks with
  | .ok v s => match s.input with
    | [] => some [(ks, v)]
    | _ :: _ => some []
  | .need _ => more ()
  | .stuck => none

/-- Both lists, when both are there. -/
def both {α : Type} (o o' : Option (List α)) : Option (List α) :=
  match o with
  | none => none
  | some l => match o' with
    | none => none
    | some l' => some (l ++ l')

/-- The traces that continue `ks` by at most `d` more alternatives; `none` when one needs more. -/
def tracesFrom (e : Tm [] a) : Nat → List Bool → Option (List (Traced a))
  | 0, ks => tracesAt e ks fun _ => none
  | d + 1, ks =>
    tracesAt e ks fun _ => both (tracesFrom e d (ks ++ [false])) (tracesFrom e d (ks ++ [true]))

/-- **The traces of a program**, with their values; `none` when one is longer than `d`. -/
def traces (e : Tm [] a) (d : Nat) : Option (List (Traced a)) := tracesFrom e d []

theorem both_some {α : Type} {o o' : Option (List α)} {l : List α} (h : both o o' = some l) :
    ∃ l₀ l₁, o = some l₀ ∧ o' = some l₁ ∧ l = l₀ ++ l₁ := by
  cases o <;> cases o' <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- What `tracesAt` returns: the traces that continue `ks`, or what it is given, at a run that needs
more. -/
theorem tracesAt_cases {e : Tm [] a} {ks : List Bool} {more : Unit → Option (List (Traced a))}
    {l : List (Traced a)} (h : tracesAt e ks more = some l) :
    ((∀ x : Traced a, x ∈ l ↔ (∃ js, x.1 = ks ++ js) ∧ Valid e x.2 x.1) ∧ (l.map Prod.fst).Nodup) ∨
      (more () = some l ∧ ∃ i, run e ks = .need i) := by
  unfold tracesAt at h
  split at h
  · rename_i v s hr
    split at h <;> rename_i hi <;> cases h
    · have hv : Valid e v ks := ⟨s, hr, hi⟩
      refine .inl ⟨fun x => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨⟨[], (List.append_nil _).symm⟩, hv⟩
      · obtain ⟨js, w⟩ := x
        rintro ⟨⟨m, hm⟩, hw⟩
        cases (show js = ks ++ m from hm)
        have hm' : m = [] := hv.eq_of_append hw
        subst hm'
        simp only [List.append_nil] at hw ⊢
        rw [hv.value_eq hw]
    · refine .inl ⟨fun x => ⟨fun h => (List.not_mem_nil h).elim, ?_⟩, List.nodup_nil⟩
      obtain ⟨js', w⟩ := x
      rintro ⟨⟨m, hm⟩, s', hw, hs⟩
      cases (show js' = ks ++ m from hm)
      rw [run_local e ks m hr] at hw
      cases hw
      rw [show (s.app m).input = s.input ++ m from rfl, hi] at hs
      cases hs
  · rename_i i hr
    exact .inr ⟨h, i, hr⟩
  · cases h

theorem tracesFrom_spec (e : Tm [] a) : ∀ (d : Nat) (ks : List Bool) {l : List (Traced a)},
    tracesFrom e d ks = some l →
    (∀ x : Traced a, x ∈ l ↔ (∃ js, x.1 = ks ++ js) ∧ Valid e x.2 x.1) ∧ (l.map Prod.fst).Nodup
  | 0, ks, l, h => by
    rcases tracesAt_cases h with h | ⟨h, _⟩
    · exact h
    · cases h
  | d + 1, ks, l, h => by
    rcases tracesAt_cases h with h | ⟨h, i, hr⟩
    · exact h
    obtain ⟨l₀, l₁, h₀, h₁, rfl⟩ := both_some h
    obtain ⟨m₀, n₀⟩ := tracesFrom_spec e d _ h₀
    obtain ⟨m₁, n₁⟩ := tracesFrom_spec e d _ h₁
    constructor
    · intro x
      rw [List.mem_append, m₀, m₁]
      constructor
      · rintro (⟨⟨m, hm⟩, hv⟩ | ⟨⟨m, hm⟩, hv⟩) <;>
          exact ⟨⟨_, hm.trans (List.append_assoc ..)⟩, hv⟩
      · rintro ⟨⟨m, hm⟩, hv⟩
        cases m with
        | nil =>
          obtain ⟨s, hs, _⟩ := hv
          rw [hm, List.append_nil, hr] at hs
          cases hs
        | cons k m =>
          cases k
          · exact .inl ⟨⟨m, by rw [hm, List.append_assoc]; rfl⟩, hv⟩
          · exact .inr ⟨⟨m, by rw [hm, List.append_assoc]; rfl⟩, hv⟩
    · rw [List.map_append]
      refine List.nodup_append.mpr ⟨n₀, n₁, ?_⟩
      rintro x hx y hy rfl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hy
      obtain ⟨⟨m, hm⟩, _⟩ := (m₀ p).mp hp
      obtain ⟨⟨m', hm'⟩, _⟩ := (m₁ q).mp hq
      rw [hm, hm', List.append_assoc, List.append_assoc] at hpq
      cases List.append_cancel_left hpq

/-- **What `traces` returns is the traces, all of them.** -/
theorem traces_mem {e : Tm [] a} {d : Nat} {l : List (Traced a)} (h : traces e d = some l)
    (x : Traced a) : x ∈ l ↔ Valid e x.2 x.1 :=
  ((tracesFrom_spec e d [] h).1 x).trans ⟨fun h => h.2, fun h => ⟨⟨x.1, rfl⟩, h⟩⟩

/-- **Each trace is there once.** -/
theorem traces_nodup {e : Tm [] a} {d : Nat} {l : List (Traced a)} (h : traces e d = some l) :
    (l.map Prod.fst).Nodup := (tracesFrom_spec e d [] h).2

/-- The traces of the value `v` in a list of traces. -/
def tracesOf (v : Val a) (l : List (Traced a)) : List (List Bool) :=
  (l.filter fun x => decide (x.2 = v)).map Prod.fst

theorem tracesOf_mem {e : Tm [] a} {d : Nat} {l : List (Traced a)} (h : traces e d = some l)
    (v : Val a) (ks : List Bool) : ks ∈ tracesOf v l ↔ Valid e v ks := by
  simp only [tracesOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact (traces_mem h x).mp hx
  · exact fun hv => ⟨(ks, v), ⟨(traces_mem h (ks, v)).mpr hv, rfl⟩, rfl⟩

theorem tracesOf_nodup {e : Tm [] a} {d : Nat} {l : List (Traced a)} (h : traces e d = some l)
    (v : Val a) : (tracesOf v l).Nodup :=
  (traces_nodup h).sublist (List.filter_sublist.map _)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.run' does not depend on any axioms -/
#guard_msgs in #print axioms run
/-- info: 'Cleap.Trace.traces' does not depend on any axioms -/
#guard_msgs in #print axioms traces
/-- info: 'Cleap.Trace.traces_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms traces_mem
/-- info: 'Cleap.Trace.tracesOf_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tracesOf_nodup

end Cleap.Trace
