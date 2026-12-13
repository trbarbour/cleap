import KicsLean.Lifted

/-!
# KicsLean.Search: denotation and breadth-first search

Prototype step 2 (doc/TASK.md).

* `eval D t` follows choices and holes through the decision map `D`, checks every
  guard against `D`, and normalises the value (no `choice`, `guard` or `cut` remains).
  Its result is an `Outcome` (B11).
* `answers P v` is the denotation: some fuel and some map make `eval` produce `v` (L4).
* `searchAt n P` explores `P n s₀` breadth-first over decision maps (B14) and
  `search k P` runs rounds at fuel 1, 2, 4, … up to `k` (B13).

**How the search walks the tree.** A search node is a decision map. Visiting it runs
`probe D t`, which is `eval` with one more outcome: `assume i bs`, meaning that a guard's
bindings are consistent with `D` but not yet in it. On `need i` the node gets two
children, `(i, ctor 0) :: D` and `(i, ctor 1) :: D`; on `assume i bs` it gets one child,
`D` extended with `bs`. Each visit therefore re-walks the tree from its root
(restart at the search level). This makes search soundness nearly immediate: an answer
is reported only when `eval` itself returned it. The cost is a factor of the tree depth;
performance is not a goal of this milestone (B10).

**Aliases (B5, D10).** `alias j` decisions are resolved by `canon`, which follows
aliases at every prefix of a path, so the argument holes of an aliased variable are
aliased too. Bindings are always stored at canonical IDs, and an alias is only ever
added between two distinct canonical IDs, at least one of them undecided. This is
union–find without ranks or path compression.
-/

namespace KicsLean

/-! ## Decision maps (B10) -/

/-- An association list from IDs to decisions; the first entry for an ID wins. -/
abbrev DecisionMap := List (ID × Decision)

namespace DecisionMap

/-- Raw lookup. -/
def lookup (D : DecisionMap) (i : ID) : Option Decision := List.lookup i D

/-- Follow an alias at path `r` using `rec` for the target, if `r` is aliased. -/
def canonLook (D : DecisionMap) (rec : Path → Path) (r : Path) : Path :=
  match D.lookup (.prog r) with
  | some (.alias j) => rec j.path
  | _ => r

/-- One level of canonicalisation: canonicalise the parent first, then this node. -/
def canonStep (D : DecisionMap) (rec : Path → Path) : Path → Path
  | [] => canonLook D rec []
  | k :: q => canonLook D rec (k :: canonStep D rec q)

/-- Canonicalisation with a bound on the number of alias steps. -/
def canonF (D : DecisionMap) : Nat → Path → Path
  | 0, p => p
  | f + 1, p => canonStep D (canonF D f) p

/-- Whether the map holds any alias. -/
def hasAlias (D : DecisionMap) : Bool :=
  D.any fun e => match e.2 with
    | .alias _ => true
    | .ctor _ => false

/-- The canonical representative of an ID. Alias chains are acyclic by construction
(`addBind`), so `D.length + 1` alias steps suffice. Without aliases every ID is its own
representative, which skips the walk (a large share of the search time otherwise). -/
def canon (D : DecisionMap) (i : ID) : ID :=
  if D.hasAlias then .prog (canonF D (D.length + 1) i.path) else i

/-- The decision for the canonical representative of `i`. -/
def decision (D : DecisionMap) (i : ID) : Option Decision := D.lookup (D.canon i)

/-- Add one binding at canonical IDs; `none` if it disagrees with `D` (B6). -/
def addBind (D : DecisionMap) : ID × Decision → Option DecisionMap
  | (i, .ctor k) =>
    let c := D.canon i
    match D.lookup c with
    | none => some ((c, .ctor k) :: D)
    | some (.ctor k') => if k = k' then some D else none
    | some (.alias _) => none
  | (i, .alias j) =>
    let ci := D.canon i
    let cj := D.canon j
    if ci = cj then some D
    else match D.lookup ci, D.lookup cj with
      | none, _ => some ((ci, .alias cj) :: D)
      | _, none => some ((cj, .alias ci) :: D)
      | _, _ => none

/-- Add a list of bindings in order. -/
def addBinds (D : DecisionMap) : Binds → Option DecisionMap
  | [] => some D
  | b :: bs => match D.addBind b with
    | some D' => addBinds D' bs
    | none => none

/-- Same set of entries: decision paths are compared as sets (B13). -/
def sameAs (D D' : DecisionMap) : Bool :=
  D.length == D'.length && D.all (fun e => D'.contains e) && D'.all (fun e => D.contains e)

end DecisionMap

/-! ## Checking constraints (B6) -/

/-- Result of checking a constraint against a map. -/
inductive Check where
  /-- Every binding holds in the map. -/
  | ok
  /-- Some binding disagrees with the map. -/
  | bad
  /-- No binding disagrees, but some are not yet in the map; `i` is the first. -/
  | missing (i : ID)
  deriving DecidableEq, Repr

/-- Check one binding. Two decided variables that are not aliased count as disagreeing;
a structural comparison of their terms is left for later (see REPORT.md). -/
def checkBind (D : DecisionMap) : ID × Decision → Check
  | (i, .ctor k) => match D.decision i with
    | some (.ctor k') => if k = k' then .ok else .bad
    | some (.alias _) => .bad
    | none => .missing (D.canon i)
  | (i, .alias j) =>
    if D.canon i = D.canon j then .ok
    else match D.decision i, D.decision j with
      | none, _ => .missing (D.canon i)
      | _, none => .missing (D.canon j)
      | _, _ => .bad

/-- Check a list of bindings: `bad` wins over `missing`, which wins over `ok`. -/
def checkBinds (D : DecisionMap) : Binds → Check
  | [] => .ok
  | b :: bs => match checkBind D b, checkBinds D bs with
    | .bad, _ => .bad
    | _, .bad => .bad
    | .missing i, _ => .missing i
    | _, .missing i => .missing i
    | .ok, .ok => .ok

/-- Check a constraint. `atom` is never produced in this milestone and fails. -/
def checkConstraint (D : DecisionMap) : Constraint → Check
  | .bind bs => checkBinds D bs
  | .atom _ => .bad

/-- The bindings of a constraint. -/
def Constraint.binds : Constraint → Binds
  | .bind bs => bs
  | .atom _ => []

/-! ## Outcomes (B11) -/

/-- The outcome of evaluating a lifted value under a decision map (B11). -/
inductive Outcome (α : Type) where
  | value (v : α)
  | fail
  | cut
  | need (i : ID)

/-- `eval` plus one outcome used only by the search: `assume i bs`, a guard whose
bindings `bs` are consistent with the map but not all in it; `i` is undecided. -/
inductive Probe (α : Type) where
  | value (v : α)
  | fail
  | cut
  | need (i : ID)
  | assume (i : ID) (bs : Binds)

namespace Probe

/-- Map over a value. -/
def map {α β : Type} (f : α → β) : Probe α → Probe β
  | value v => value (f v)
  | fail => fail
  | cut => cut
  | need i => need i
  | assume i bs => assume i bs

/-- Combine two probes left to right. -/
def seq2 {α β γ : Type} (f : α → β → γ) : Probe α → Probe β → Probe γ
  | value a, pb => pb.map (f a)
  | fail, _ => fail
  | cut, _ => cut
  | need i, _ => need i
  | assume i bs, _ => assume i bs

/-- Forget `assume`: a missing binding is an undecided ID. -/
def toOutcome {α : Type} : Probe α → Outcome α
  | value v => .value v
  | fail => .fail
  | cut => .cut
  | need i => .need i
  | assume i _ => .need i

end Probe

/-! ## Normalisation, per lifted type -/

/-- Lifted types that can be evaluated under a decision map. -/
class Normalize (α : Type) where
  probe : DecisionMap → α → Probe α

namespace N.L

/-- Resolve a hole through the map, building decided constructors with argument holes
`0 :: p` (B5). Running out of fuel means a cyclic term (no occurs check, B8): `fail`. -/
def resolve (D : DecisionMap) : Nat → ID → Probe N.L
  | 0, _ => .fail
  | f + 1, i =>
    let c := D.canon i
    match D.lookup c with
    | none => .value (.hole c)
    | some (.ctor 0) => .value .zero
    | some (.ctor 1) => (resolve D f (c.child 0)).map .succ
    | some _ => .fail

/-- Evaluate one step of the search: structural on the term. -/
def probe (D : DecisionMap) : N.L → Probe N.L
  | .zero => .value .zero
  | .succ x => (probe D x).map .succ
  | .choice i l r =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c
    | some (.ctor 0) => probe D (l ())
    | some (.ctor 1) => probe D (r ())
    | some _ => .fail
  | .fail => .fail
  | .hole i => resolve D (D.length + 1) i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .missing j => .assume j c.binds
  | .cut => .cut

end N.L

instance : Normalize N.L := ⟨N.L.probe⟩

namespace Bool.L

/-- Resolve a hole through the map. -/
def resolve (D : DecisionMap) (i : ID) : Probe Bool.L :=
  let c := D.canon i
  match D.lookup c with
  | none => .value (.hole c)
  | some (.ctor 0) => .value .false
  | some (.ctor 1) => .value .true
  | some _ => .fail

/-- Evaluate one step of the search: structural on the term. -/
def probe (D : DecisionMap) : Bool.L → Probe Bool.L
  | .false => .value .false
  | .true => .value .true
  | .choice i l r =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c
    | some (.ctor 0) => probe D (l ())
    | some (.ctor 1) => probe D (r ())
    | some _ => .fail
  | .fail => .fail
  | .hole i => resolve D i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .missing j => .assume j c.binds
  | .cut => .cut

end Bool.L

instance : Normalize Bool.L := ⟨Bool.L.probe⟩

namespace List.L

variable {α : Type} [Normalize α] [NonDet α]

/-- Resolve a list hole; the head hole is a hole of the element type. -/
def resolve (D : DecisionMap) : Nat → ID → Probe (List.L α)
  | 0, _ => .fail
  | f + 1, i =>
    let c := D.canon i
    match D.lookup c with
    | none => .value (.hole c)
    | some (.ctor 0) => .value .nil
    | some (.ctor 1) =>
      Probe.seq2 List.L.cons (Normalize.probe D (NonDet.hole (c.child 0) : α))
        (resolve D f (c.child 1))
    | some _ => .fail

/-- Evaluate one step of the search: structural on the list, elements by their own
instance. -/
def probe (D : DecisionMap) : List.L α → Probe (List.L α)
  | .nil => .value .nil
  | .cons h t => Probe.seq2 List.L.cons (Normalize.probe D h) (probe D t)
  | .choice i l r =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c
    | some (.ctor 0) => probe D (l ())
    | some (.ctor 1) => probe D (r ())
    | some _ => .fail
  | .fail => .fail
  | .hole i => resolve D (D.length + 1) i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .missing j => .assume j c.binds
  | .cut => .cut

end List.L

instance {α : Type} [Normalize α] [NonDet α] : Normalize (List.L α) := ⟨List.L.probe⟩

/-! ## Denotation (L4) -/

/-- `eval D t` (B11). -/
def eval {α : Type} [Normalize α] (D : DecisionMap) (t : α) : Outcome α :=
  (Normalize.probe D t).toOutcome

/-- A program: fuel and supply to a lifted value. -/
abbrev Program (α : Type) := Nat → Supply → α

/-- The denotation of a program: `v` is an answer when some fuel and some decision map
make `eval` produce it, at the root supply. -/
def answers {α : Type} [Normalize α] (P : Program α) (v : α) : Prop :=
  ∃ n D, eval D (P n Supply.root) = .value v

/-! ## Breadth-first search (B12–B15) -/

/-- Completeness flag (B15, D12). `undecided` cannot occur yet. -/
inductive Flag where
  | exhaustive
  | cut
  | undecided
  deriving DecidableEq, Repr

/-- An answer and the decision map that produced it (B12). -/
structure Answer (α : Type) where
  value : α
  map : DecisionMap

/-- The result of one round. -/
structure Result (α : Type) where
  /-- Answers, in the order found (newest first while the search runs). -/
  answers : List (Answer α)
  flag : Flag
  /-- Search nodes visited: one `probe` each. -/
  nodes : Nat

/-- Visit one search node: its children and the updated result. -/
def visit {α : Type} [Normalize α] (t : α) (D : DecisionMap) (r : Result α) :
    List DecisionMap × Result α :=
  let r := { r with nodes := r.nodes + 1 }
  match Normalize.probe D t with
  | .value v => ([], { r with answers := ⟨v, D⟩ :: r.answers })
  | .fail => ([], r)
  | .cut => ([], { r with flag := .cut })
  | .need i => ([(i, .ctor 0) :: D, (i, .ctor 1) :: D], r)
  | .assume _ bs => match D.addBinds bs with
    | some D' => if D'.length = D.length then ([], r) else ([D'], r)
    | none => ([], r)

/-- Breadth-first search over a queue `front ++ back.reverse`, structural on the node
budget (B14). An exhausted budget with work left sets the flag to `cut`. -/
def bfs {α : Type} [Normalize α] (t : α) :
    Nat → List DecisionMap → List DecisionMap → Result α → Result α
  | 0, [], [], r => r
  | 0, _, _, r => { r with flag := .cut }
  | b + 1, D :: front, back, r =>
    let (cs, r') := visit t D r
    bfs t b front (cs.reverse ++ back) r'
  | b + 1, [], back, r =>
    match back.reverse with
    | [] => r
    | D :: front =>
      let (cs, r') := visit t D r
      bfs t b front cs.reverse r'

/-- Default node budget per round. -/
def defaultBudget : Nat := 1000000

/-- Search the tree of `P n s₀` at one fuel level (B13). Answers in the order found. -/
def searchAt {α : Type} [Normalize α] (P : Program α) (n : Nat)
    (budget : Nat := defaultBudget) : Result α :=
  let r := bfs (P n Supply.root) budget [[]] [] ⟨[], .exhaustive, 0⟩
  { r with answers := r.answers.reverse }

/-- Fuel levels of the rounds of `search k`: 1, 2, 4, … up to `k`, then `k` itself if it
is not a power of two; `[0]` for `k = 0`. -/
def rounds (k : Nat) : List Nat :=
  if k = 0 then [0]
  else
    let ps := (List.range (Nat.log2 k + 1)).map (2 ^ ·)
    if ps.contains k then ps else ps ++ [k]

/-- The result of `search`. -/
structure SearchResult (α : Type) where
  /-- Each answer once, in the order first found (D23). -/
  answers : List (Answer α)
  /-- The flag of the last round. -/
  flag : Flag
  /-- Per round: fuel, nodes visited, new answers reported. -/
  perRound : List (Nat × Nat × Nat)

/-- Run the given rounds, reporting an answer only if no earlier one had the same
decision path (B13). -/
def searchRounds {α : Type} [Normalize α] (P : Program α) (budget : Nat) :
    List Nat → SearchResult α → SearchResult α
  | [], acc => acc
  | n :: ns, acc =>
    let r := searchAt P n budget
    let new := r.answers.filter (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))
    searchRounds P budget ns
      ⟨acc.answers ++ new, r.flag, acc.perRound ++ [(n, r.nodes, new.length)]⟩

/-- Rounds of increasing fuel up to `k` (B13). -/
def search {α : Type} [Normalize α] (P : Program α) (k : Nat)
    (budget : Nat := defaultBudget) : SearchResult α :=
  searchRounds P budget (rounds k) ⟨[], .exhaustive, []⟩

/-! ## Display

Kept out of `Core` and `Lifted`, whose definitions must be axiom-free (string functions
from Lean core use `propext`). -/

instance : ToString ID where
  toString i := "_" ++ String.intercalate "." ((i.path.reverse).map toString)

namespace N.L

/-- Display a normalised value: a numeral, or `succ`s over an open hole `_p`. -/
def render : N.L → String
  | .zero => "0"
  | .succ n => match toNat? n with
    | some k => toString (k + 1)
    | none => "S(" ++ render n ++ ")"
  | .hole i => toString i
  | .fail => "fail"
  | .cut => "cut"
  | .choice i _ _ => "choice " ++ toString i
  | .guard g _ x => "guard " ++ toString g ++ " " ++ render x

end N.L

namespace Bool.L

/-- Display a normalised value. -/
def render : Bool.L → String
  | .false => "false"
  | .true => "true"
  | .hole i => toString i
  | .fail => "fail"
  | .cut => "cut"
  | .choice i _ _ => "choice " ++ toString i
  | .guard g _ x => "guard " ++ toString g ++ " " ++ render x

end Bool.L

end KicsLean
