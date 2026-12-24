import Cleap.Category
import Cleap.Source.Trace
library_module bridge

/-!
# Cleap.Bridge.REP9Source: the traced language with a demand of a constructor (step REP9.1)

doc/TASK-LEAN-AFTER-476.md, REP9; doc/DESIGN.md D24, D33, Q22. The language of step C6 (`Cleap/Source/Trace.lean`)
has no program that evaluates a pair to its constructor and uses neither field (step REP5, `seen_not_definable`).
This module adds one form and keeps the rest:

* `STm.seen e` is `match e with | (_, _) => false`: it demands the constructor of `e`, and no field.
* `STm.andThen e t` is `match e with | (_, _) => t`: it demands the constructor of `e` and **goes on** with `t` in the
  state that this leaves.

The evaluator `seval` has the clauses of C6's `eval` and one more. It is written out again, since the old one is a
function on the old syntax. `eval_up` proves that the two do the same on every old program, step by step, with the same
heap. The events, the alternatives and the order of demands are C6's.
-/

namespace Cleap.Trace.Seen

/-! ## The language -/

/-- **Programs with a constructor test.** All forms but `seen` are those of `Tm`. -/
inductive STm : Ctx → Ty → Type where
  | lit {Γ : Ctx} (b : Bool) : STm Γ .bit
  | choice {Γ : Ctx} {a : Ty} (site : Nat) (e₀ e₁ : STm Γ a) : STm Γ a
  | ite {Γ : Ctx} {a : Ty} (c : STm Γ .bit) (e₀ e₁ : STm Γ a) : STm Γ a
  | pair {Γ : Ctx} {a b : Ty} (e₁ : STm Γ a) (e₂ : STm Γ b) : STm Γ (.pair a b)
  | fst {Γ : Ctx} {a b : Ty} (e : STm Γ (.pair a b)) : STm Γ a
  | snd {Γ : Ctx} {a b : Ty} (e : STm Γ (.pair a b)) : STm Γ b
  /-- `match e with | (_, _) => false`. -/
  | seen {Γ : Ctx} {a b : Ty} (e : STm Γ (.pair a b)) : STm Γ .bit
  | var {Γ : Ctx} {a : Ty} (x : Var Γ (.shared a)) : STm Γ a
  | call {Γ : Ctx} {a : Ty} (x : Var Γ (.code a)) : STm Γ a
  | letS {Γ : Ctx} {a b : Ty} (e : STm Γ a) (e' : STm (.shared a :: Γ) b) : STm Γ b
  | letN {Γ : Ctx} {a b : Ty} (e : STm Γ a) (e' : STm (.code a :: Γ) b) : STm Γ b
  deriving Repr

/-- **Demand the constructor, then go on**: `match e with | (_, _) => t`. The bit of `seen` is `false`, so the second
branch never runs. -/
def STm.andThen {Γ : Ctx} {a b c : Ty} (e : STm Γ (.pair a b)) (t : STm Γ c) : STm Γ c := .ite (.seen e) t t

/-! ## The evaluator -/

/-- The environment, as in C6. -/
inductive SEnv : Ctx → Type where
  | nil : SEnv []
  | cell {Γ : Ctx} {a : Ty} (p : Nat) (ρ : SEnv Γ) : SEnv (.shared a :: Γ)
  | code {Γ : Ctx} {a : Ty} (e : STm Γ a) (ρ : SEnv Γ) : SEnv (.code a :: Γ)

/-- A program with its environment. -/
structure SSusp : Type where
  {Γ : Ctx}
  {a : Ty}
  tm : STm Γ a
  env : SEnv Γ

/-- The cell of a shared name. -/
def SEnv.cellOf : {Γ : Ctx} → {a : Ty} → SEnv Γ → Var Γ (.shared a) → Nat
  | _, _, .cell p _, .here => p
  | _, _, .cell _ ρ, .there x => ρ.cellOf x
  | _, _, .code _ ρ, .there x => ρ.cellOf x

/-- The code of a name of code, with its environment. -/
def SEnv.codeOf : {Γ : Ctx} → {a : Ty} → SEnv Γ → Var Γ (.code a) → SSusp
  | _, _, .code e ρ, .here => ⟨e, ρ⟩
  | _, _, .cell _ ρ, .there x => ρ.codeOf x
  | _, _, .code _ ρ, .there x => ρ.codeOf x

/-- A cell: a computation that nothing has demanded yet, or its result. -/
inductive SCell : Type where
  | todo (c : SSusp)
  | done (w : Whnf)

/-- The cell with a number. -/
def scellAt : List SCell → Nat → Option SCell
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: h, p + 1 => scellAt h p

/-- The state: heap, alternatives left, events, newest first. -/
structure SState : Type where
  heap : List SCell
  input : List Bool
  log : List Event

/-- The outcome of a run: a result, a wait at a place, or an error, which no run meets (`srun_not_stuck`). -/
inductive SRes (α : Type) : Type where
  | ok (x : α) (s : SState)
  | need (site : Nat)
  | stuck

/-- Go on with the result. -/
def SRes.bind {α β : Type} (r : SRes α) (f : α → SState → SRes β) : SRes β :=
  match r with
  | ok x s => f x s
  | need i => need i
  | stuck => stuck

/-- Take the next alternative for the choice at `site`, and write it down. -/
def SState.take (site : Nat) (s : SState) : SRes Bool :=
  match s.input with
  | [] => .need site
  | k :: ks => .ok k { s with input := ks, log := ⟨site, k⟩ :: s.log }

/-- The heap with one more cell. -/
def SState.push (s : SState) (c : SSusp) : SState := { s with heap := s.heap ++ [.todo c] }

/-- The state with the result `w` in cell `p`. -/
def SState.put (s : SState) (p : Nat) (w : Whnf) : SState := { s with heap := s.heap.set p (.done w) }

/-- The result of a cell: found, or computed by `ev` and kept. -/
def sforceWith (ev : SSusp → SState → SRes Whnf) (p : Nat) (s : SState) : SRes Whnf :=
  match scellAt s.heap p with
  | some (.done w) => .ok w s
  | some (.todo c) => (ev c s).bind fun w s' => .ok w (s'.put p w)
  | none => .stuck

/-- **The evaluator**, to the outermost constructor, structural in the fuel. The clause for `seen` evaluates the pair
and touches neither field. -/
def seval : Nat → {Γ : Ctx} → {a : Ty} → STm Γ a → SEnv Γ → SState → SRes Whnf
  | 0, _, _, _, _, _ => .stuck
  | f + 1, _, _, e, ρ, s => match e with
    | .lit b => .ok (.lit b) s
    | .choice i e₀ e₁ => (s.take i).bind fun k s => match k with
      | false => seval f e₀ ρ s
      | true => seval f e₁ ρ s
    | .ite c e₀ e₁ => (seval f c ρ s).bind fun w s => match w with
      | .lit false => seval f e₀ ρ s
      | .lit true => seval f e₁ ρ s
      | .pair _ _ => .stuck
    | .pair e₁ e₂ =>
      .ok (.pair s.heap.length (s.heap.length + 1)) ((s.push ⟨e₁, ρ⟩).push ⟨e₂, ρ⟩)
    | .fst e => (seval f e ρ s).bind fun w s => match w with
      | .pair p _ => sforceWith (fun c => seval f c.tm c.env) p s
      | .lit _ => .stuck
    | .snd e => (seval f e ρ s).bind fun w s => match w with
      | .pair _ q => sforceWith (fun c => seval f c.tm c.env) q s
      | .lit _ => .stuck
    | .seen e => (seval f e ρ s).bind fun w s => match w with
      | .pair _ _ => .ok (.lit false) s
      | .lit _ => .stuck
    | .var x => sforceWith (fun c => seval f c.tm c.env) (ρ.cellOf x) s
    | .call x => seval f (ρ.codeOf x).tm (ρ.codeOf x).env s
    | .letS e e' => seval f e' (.cell s.heap.length ρ) (s.push ⟨e, ρ⟩)
    | .letN e e' => seval f e' (.code e ρ) s

/-- The result of a cell. -/
def sforce (f : Nat) : Nat → SState → SRes Whnf := sforceWith fun c => seval f c.tm c.env

/-- **The whole value**, from left to right. -/
def sobserve (f : Nat) : (a : Ty) → Whnf → SState → SRes (Val a)
  | .bit, .lit b, s => .ok b s
  | .pair a b, .pair p q, s =>
    (sforce f p s).bind fun w s => (sobserve f a w s).bind fun x s =>
      (sforce f q s).bind fun w s => (sobserve f b w s).bind fun y s => .ok (x, y) s
  | .bit, .pair _ _, _ => .stuck
  | .pair _ _, .lit _, _ => .stuck

/-- Enough fuel for a program, given fuel for what its names stand for. Any more does the same (`srun_eq`). -/
def STm.cost : {Γ : Ctx} → {a : Ty} → STm Γ a → Row (fun _ => Nat) Γ → Nat
  | _, _, .lit _, _ => 1
  | _, _, .choice _ e₀ e₁, γ => 1 + max (e₀.cost γ) (e₁.cost γ)
  | _, _, .ite c e₀ e₁, γ => 1 + max (c.cost γ) (max (e₀.cost γ) (e₁.cost γ))
  | _, _, .pair e₁ e₂, γ => 2 + max (e₁.cost γ) (e₂.cost γ)
  | _, _, .fst e, γ => 2 + e.cost γ
  | _, _, .snd e, γ => 2 + e.cost γ
  | _, _, .seen e, γ => 2 + e.cost γ
  | _, _, .var x, γ => 1 + γ.get x
  | _, _, .call x, γ => 1 + γ.get x
  | _, _, .letS e e', γ => 1 + max (e.cost γ) (e'.cost (.cons (e.cost γ) γ))
  | _, _, .letN e e', γ => 1 + max (e.cost γ) (e'.cost (.cons (e.cost γ) γ))

/-- The state of a run that hasn't begun. -/
def SState.start (ks : List Bool) : SState := ⟨[], ks, []⟩

/-- A run with the given fuel. -/
def srunAt {a : Ty} (f : Nat) (e : STm [] a) (ks : List Bool) : SRes (Val a) :=
  (seval f e .nil (.start ks)).bind (sobserve f a)

/-- **The run of a closed program** on a list of alternatives. -/
def srun {a : Ty} (e : STm [] a) (ks : List Bool) : SRes (Val a) := srunAt (e.cost .nil) e ks

/-! ## What the new form does -/

section Equations

variable {Γ : Ctx} {a b c : Ty} (f : Nat) (e : STm Γ (.pair a b)) (t : STm Γ c) (ρ : SEnv Γ) (s : SState)

/-- **`andThen` demands the constructor and goes on**: `t` runs in the state in which `e` has its constructor. The two
fields are cells of that state, and nothing touches them. -/
theorem seval_andThen : seval (f + 2) (e.andThen t) ρ s = (seval f e ρ s).bind fun w s => match w with
    | .pair _ _ => seval (f + 1) t ρ s
    | .lit _ => .stuck := by
  show ((seval f e ρ s).bind _).bind _ = _
  cases seval f e ρ s with
  | ok w s => cases w <;> rfl
  | need i => rfl
  | stuck => rfl

/-- **Waiting**: it waits where the pair waits, and `t` doesn't run. -/
theorem andThen_need {i : Nat} (h : seval f e ρ s = .need i) : seval (f + 2) (e.andThen t) ρ s = .need i := by
  rw [seval_andThen, h]; rfl

/-- **Success**: the events so far, the alternatives left and the heap are those that the pair leaves, and `t` adds its
own to them. -/
theorem andThen_ok {p q : Nat} {s' : SState} (h : seval f e ρ s = .ok (.pair p q) s') :
    seval (f + 2) (e.andThen t) ρ s = seval (f + 1) t ρ s' := by
  rw [seval_andThen, h]; rfl

/-- **A constructor that is known costs nothing**: once a shared pair has been evaluated, the test of it returns in the
same state, with the same events and alternatives. -/
theorem seen_known (x : Var Γ (.shared (.pair a b))) {p q : Nat}
    (h : scellAt s.heap (ρ.cellOf x) = some (.done (.pair p q))) :
    seval (f + 2) (.seen (.var x)) ρ s = .ok (.lit false) s := by
  show (sforceWith _ _ s).bind _ = _
  unfold sforceWith
  rw [h]
  rfl

/-- So after the first demand a second one adds nothing: `t` runs at once. -/
theorem andThen_known (x : Var Γ (.shared (.pair a b))) {p q : Nat}
    (h : scellAt s.heap (ρ.cellOf x) = some (.done (.pair p q))) :
    seval (f + 3) ((STm.var x).andThen t) ρ s = seval (f + 2) t ρ s := by
  refine andThen_ok (f + 1) (.var x) t ρ s (p := p) (q := q) ?_
  show sforceWith _ _ s = _
  unfold sforceWith
  rw [h]

/-- **The first demand of a shared pair is kept**: it leaves the constructor in the pair's cell. -/
theorem force_kept {ev : SSusp → SState → SRes Whnf} {p : Nat} {s s' : SState} {w : Whnf} {u : SSusp}
    (h : scellAt s.heap p = some (.todo u)) (h' : ev u s = .ok w s') :
    sforceWith ev p s = .ok w (s'.put p w) := by
  unfold sforceWith
  rw [h]
  show (ev u s).bind _ = _
  rw [h']
  rfl

/-- **Not the same as a constant**: a constant demands nothing. -/
theorem seval_const (v : Bool) : seval (f + 1) (.lit v) ρ s = .ok (.lit v) s := rfl

end Equations

/-! ## The old language in the new one -/

/-- An old program. -/
def up : {Γ : Ctx} → {a : Ty} → Tm Γ a → STm Γ a
  | _, _, .lit b => .lit b
  | _, _, .choice i e₀ e₁ => .choice i (up e₀) (up e₁)
  | _, _, .ite c e₀ e₁ => .ite (up c) (up e₀) (up e₁)
  | _, _, .pair e₁ e₂ => .pair (up e₁) (up e₂)
  | _, _, .fst e => .fst (up e)
  | _, _, .snd e => .snd (up e)
  | _, _, .var x => .var x
  | _, _, .call x => .call x
  | _, _, .letS e e' => .letS (up e) (up e')
  | _, _, .letN e e' => .letN (up e) (up e')

def upEnv : {Γ : Ctx} → Env Γ → SEnv Γ
  | _, .nil => .nil
  | _, .cell p ρ => .cell p (upEnv ρ)
  | _, .code e ρ => .code (up e) (upEnv ρ)

def upSusp (c : Susp) : SSusp := ⟨up c.tm, upEnv c.env⟩

def upCell : Cell → SCell
  | .todo c => .todo (upSusp c)
  | .done w => .done w

def upState (s : State) : SState := ⟨s.heap.map upCell, s.input, s.log⟩

def upRes {α : Type} : Res α → SRes α
  | .ok x s => .ok x (upState s)
  | .need i => .need i
  | .stuck => .stuck

theorem cellOf_up : ∀ {Γ : Ctx} {a : Ty} (ρ : Env Γ) (x : Var Γ (.shared a)), (upEnv ρ).cellOf x = ρ.cellOf x
  | _, _, .cell _ _, .here => rfl
  | _, _, .cell _ ρ, .there x => cellOf_up ρ x
  | _, _, .code _ ρ, .there x => cellOf_up ρ x

theorem codeOf_up : ∀ {Γ : Ctx} {a : Ty} (ρ : Env Γ) (x : Var Γ (.code a)), (upEnv ρ).codeOf x = upSusp (ρ.codeOf x)
  | _, _, .code _ _, .here => rfl
  | _, _, .cell _ ρ, .there x => codeOf_up ρ x
  | _, _, .code _ ρ, .there x => codeOf_up ρ x

theorem scellAt_map : ∀ (h : List Cell) (p : Nat), scellAt (h.map upCell) p = (cellAt h p).map upCell
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: h, p + 1 => scellAt_map h p

theorem upState_push (s : State) (c : Susp) : upState (s.push c) = (upState s).push (upSusp c) := by
  unfold upState State.push SState.push
  simp only [List.map_append, List.map_cons, List.map_nil, upCell]

theorem upState_put (s : State) (p : Nat) (w : Whnf) : upState (s.put p w) = (upState s).put p w := by
  unfold upState State.put SState.put
  simp only [List.map_set, upCell]

theorem upState_length (s : State) : (upState s).heap.length = s.heap.length := List.length_map ..

/-- `r'` does what `r` does, unless `r` is out of fuel. -/
def Keeps {α : Type} (r : Res α) (r' : SRes α) : Prop := r ≠ .stuck → r' = upRes r

theorem Keeps.bind {α β : Type} {r : Res α} {r' : SRes α} {f : α → State → Res β} {f' : α → SState → SRes β}
    (h : Keeps r r') (hf : ∀ x s, Keeps (f x s) (f' x (upState s))) : Keeps (r.bind f) (r'.bind f') := by
  intro hn
  cases r with
  | ok x s => rw [h nofun]; exact hf x s hn
  | need i => rw [h nofun]; rfl
  | stuck => exact (hn rfl).elim

theorem Keeps.force {ev : Susp → State → Res Whnf} {ev' : SSusp → SState → SRes Whnf}
    (h : ∀ c s, Keeps (ev c s) (ev' (upSusp c) (upState s))) (p : Nat) (s : State) :
    Keeps (forceWith ev p s) (sforceWith ev' p (upState s)) := by
  unfold forceWith sforceWith
  rw [show scellAt (upState s).heap p = (cellAt s.heap p).map upCell from scellAt_map ..]
  cases cellAt s.heap p with
  | none => exact fun h => (h rfl).elim
  | some c =>
    cases c with
    | done w => exact fun _ => rfl
    | todo c => exact (h c s).bind fun w s _ => by rw [← upState_put]; rfl

/-- **The old programs do what they did**, with any amount of fuel from the old one on. -/
theorem eval_up : ∀ {f g : Nat}, f ≤ g → ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) (ρ : Env Γ) (s : State),
    Keeps (eval f e ρ s) (seval g (up e) (upEnv ρ) (upState s))
  | 0, _, _, _, _, _, _, _ => fun h => (h rfl).elim
  | f + 1, 0, h, _, _, _, _, _ => (Nat.not_succ_le_zero _ h).elim
  | f + 1, g + 1, h, _, _, e, ρ, s => by
    have hfg := Nat.le_of_succ_le_succ h
    have hc : ∀ (c : Susp) s, Keeps (eval f c.tm c.env s) (seval g (upSusp c).tm (upSusp c).env (upState s)) :=
      fun c s => eval_up hfg c.tm c.env s
    cases e with
    | lit b => exact fun _ => rfl
    | choice i e₀ e₁ =>
      refine Keeps.bind (r := s.take i) (r' := (upState s).take i) (fun _ => ?_) fun k s => ?_
      · obtain ⟨hp, ks, l⟩ := s
        cases ks <;> rfl
      · cases k
        · exact eval_up hfg e₀ ρ s
        · exact eval_up hfg e₁ ρ s
    | ite c e₀ e₁ =>
      refine (eval_up hfg c ρ s).bind fun w s => ?_
      rcases w with (_ | _) | _
      · exact eval_up hfg e₀ ρ s
      · exact eval_up hfg e₁ ρ s
      · exact fun h => (h rfl).elim
    | pair e₁ e₂ =>
      intro _
      show SRes.ok _ (((upState s).push (upSusp ⟨e₁, ρ⟩)).push (upSusp ⟨e₂, ρ⟩)) = .ok _ (upState _)
      rw [upState_push, upState_push, upState_length]
    | fst e =>
      refine (eval_up hfg e ρ s).bind fun w s => ?_
      cases w
      · exact fun h => (h rfl).elim
      · exact .force hc _ s
    | snd e =>
      refine (eval_up hfg e ρ s).bind fun w s => ?_
      cases w
      · exact fun h => (h rfl).elim
      · exact .force hc _ s
    | var x =>
      show Keeps _ (sforceWith _ ((upEnv ρ).cellOf x) _)
      rw [cellOf_up]
      exact .force hc _ s
    | call x =>
      show Keeps _ (seval g ((upEnv ρ).codeOf x).tm ((upEnv ρ).codeOf x).env _)
      rw [codeOf_up]
      exact hc _ s
    | letS e e' =>
      have := eval_up hfg e' (.cell s.heap.length ρ) (s.push ⟨e, ρ⟩)
      rw [upState_push] at this
      show Keeps _ (seval g (up e') (.cell (upState s).heap.length (upEnv ρ)) _)
      rw [upState_length]
      exact this
    | letN e e' => exact eval_up hfg e' (.code e ρ) s

theorem observe_up {f g : Nat} (h : f ≤ g) : ∀ (a : Ty) (w : Whnf) (s : State),
    Keeps (observe f a w s) (sobserve g a w (upState s))
  | .bit, .lit _, _ => fun _ => rfl
  | .bit, .pair _ _, _ => fun h => (h rfl).elim
  | .pair _ _, .lit _, _ => fun h => (h rfl).elim
  | .pair a b, .pair p q, s =>
    (Keeps.force (fun c => eval_up h c.tm c.env) p s).bind fun w s => (observe_up h a w s).bind fun _ s =>
      (Keeps.force (fun c => eval_up h c.tm c.env) q s).bind fun w s => (observe_up h b w s).bind fun _ _ _ => rfl

theorem cost_up : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) {γ γ' : Row (fun _ => Nat) Γ},
    (∀ {b : Bind} (x : Var Γ b), γ.get x ≤ γ'.get x) → e.cost γ ≤ (up e).cost γ'
  | _, _, .lit _, _, _, _ => Nat.le_refl _
  | _, _, .choice _ e₀ e₁, _, _, h => by
    have := cost_up e₀ h; have := cost_up e₁ h
    simp only [Tm.cost, up, STm.cost]; omega
  | _, _, .ite c e₀ e₁, _, _, h => by
    have := cost_up c h; have := cost_up e₀ h; have := cost_up e₁ h
    simp only [Tm.cost, up, STm.cost]; omega
  | _, _, .pair e₀ e₁, _, _, h => by
    have := cost_up e₀ h; have := cost_up e₁ h
    simp only [Tm.cost, up, STm.cost]; omega
  | _, _, .fst e, _, _, h => by
    have := cost_up e h
    simp only [Tm.cost, up, STm.cost]; omega
  | _, _, .snd e, _, _, h => by
    have := cost_up e h
    simp only [Tm.cost, up, STm.cost]; omega
  | _, _, .var x, _, _, h => Nat.add_le_add_left (h x) 1
  | _, _, .call x, _, _, h => Nat.add_le_add_left (h x) 1
  | _, _, .letS e e', γ, γ', h => by
    have h₁ := cost_up e h
    have := cost_up e' (γ := .cons (e.cost γ) γ) (γ' := .cons ((up e).cost γ') γ') fun
      | .here => h₁
      | .there x => h x
    simp only [Tm.cost, up, STm.cost]; omega
  | _, _, .letN e e', γ, γ', h => by
    have h₁ := cost_up e h
    have := cost_up e' (γ := .cons (e.cost γ) γ) (γ' := .cons ((up e).cost γ') γ') fun
      | .here => h₁
      | .there x => h x
    simp only [Tm.cost, up, STm.cost]; omega

/-- The run of an old program, in either language. -/
theorem run_up {a : Ty} (e : Tm [] a) (ks : List Bool) : Keeps (run e ks) (srun (up e) ks) :=
  have h : e.cost .nil ≤ (up e).cost .nil := cost_up e fun x => nomatch x
  (eval_up h e .nil (.start ks)).bind (observe_up h a)

end Cleap.Trace.Seen
