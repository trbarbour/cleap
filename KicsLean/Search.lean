import KicsLean.Lifted
import KicsLean.Nth
import KicsLean.Order
theorem CleapLibraryModule.KicsLean.Search.runtime : True := trivial

/-!
# KicsLean.Search: denotation and breadth-first search

Prototype step 2 (doc/TASK.md), corrected in step 2b (doc/TASK-2.md, C1–C5).

* `eval D t` follows choices and holes through the decision map `D`, checks every
  guard against `D`, and normalises the value (no `choice`, `guard` or `cut` remains).
  Its result is an `Outcome` (B11).
* The denotation `answersRaw` is defined over valuations in `Meaning.lean` (G6).
* `searchAt n P` explores `P n s₀` breadth-first over decision maps (B14) and
  `Refining.search k P` runs rounds at fuel 1, 2, 4, … below `k`, then `k`, for a program
  that refines with fuel, and stops at the first exhaustive one (B13, C5, H4).

**How the search walks the tree.** A search node is a decision map. Visiting it runs
`probe D t`, which is `eval` with one more outcome: `assume i D'`, meaning that a guard's
bindings are consistent with `D` but not yet in it, and `D'` is `D` with them added. On
`need i ars` the node gets one child per branch, `(i, ctor k ars[k]) :: D` for
`k < ars.length` (G1); on `assume i D'` it gets the one child `D'`. Each visit
re-walks the tree from its root (restart at the search level), so an answer is reported
only when `eval` itself returned it.

**The decision map (C1–C3, D10).** Bindings are stored at canonical IDs. `canon` follows
`alias` decisions at every level of an ID (`arg t i` canonicalises `i` first), so the
argument holes of an aliased variable are aliased too. `addBind` adds one binding:

* `ctor`: on an undecided canonical ID it is recorded; on a decided one the constructor
  index and arity must agree.
* `alias` (C2): both sides are canonicalised. Equal: nothing to do. One undecided: it
  becomes an alias of the other, after the occurs check (C3). Both decided: indices and
  arities must agree, and the argument holes are aliased pairwise by the same procedure.
  The two decided IDs stay separate entries; their arguments now share canonical IDs.

A cycle can only be closed by aliasing an undecided ID into a term that contains it, so
the occurs check sits there. It walks the term through aliases and constructor edges.

**Guards.** A `bind` guard holds in `D` when adding its bindings changes nothing; it is
violated when adding them fails; otherwise its bindings are missing (F6). `eval` and the
search therefore judge a guard with the same function, `addBinds`.
-/

namespace KicsLean

/-! ## Decision maps (B10) -/

/-- An association list from IDs to decisions; the first entry for an ID wins. -/
abbrev DecisionMap := List (ID × Decision)

namespace DecisionMap

/-- Raw lookup. -/
def lookup (D : DecisionMap) (i : ID) : Option Decision := List.lookup i D

/-- Follow an alias at `r` using `rec` for the target, if `r` is aliased. -/
def canonLook (D : DecisionMap) (rec : ID → ID) (r : ID) : ID :=
  match D.lookup r with
  | some (.alias j) => rec j
  | _ => r

/-- One level of canonicalisation: canonicalise the parent first, then this node. -/
def canonStep (D : DecisionMap) (rec : ID → ID) : ID → ID
  | .prog p => canonLook D rec (.prog p)
  | .arg t i => canonLook D rec (.arg t (canonStep D rec i))

/-- Canonicalisation with a bound on the number of alias steps. -/
def canonF (D : DecisionMap) : Nat → ID → ID
  | 0, i => i
  | f + 1, i => canonStep D (canonF D f) i

/-- Whether the map holds any alias. -/
def hasAlias (D : DecisionMap) : Bool :=
  D.any fun e => match e.2 with
    | .alias _ => true
    | .ctor _ _ => false

/-- The canonical representative of an ID. Alias chains are acyclic by construction
(`addBind`), so `D.length + 1` alias steps suffice. Without aliases every ID is its own
representative, which skips the walk. -/
def canon (D : DecisionMap) (i : ID) : ID :=
  if D.hasAlias then canonF D (D.length + 1) i else i

/-- The decision for the canonical representative of `i`. -/
def decision (D : DecisionMap) (i : ID) : Option Decision := D.lookup (D.canon i)

/-- Whether `p` holds for some `t < a`. -/
def anyBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | a + 1 => p a || anyBelow p a

/-- Whether the canonical ID `c` occurs in the term of `j`: it is `j`'s representative,
or occurs below it through the argument holes of a decided ID (C3). The fuel bounds the
depth of the walk; running out counts as "occurs", so the answer errs towards failure.
On maps built by `addBind` the walk is shorter than the number of `ctor` entries plus
one, and the fuel `D.length + 1` never runs out (tested, `Tests.lean`, U7–U9 and U11). -/
def occursF (D : DecisionMap) (c : ID) : Nat → ID → Bool
  | 0, _ => true
  | f + 1, j =>
    let cj := D.canon j
    if cj = c then true
    else match D.lookup cj with
      | some (.ctor _ a) => anyBelow (fun t => occursF D c f (cj.child t)) a
      | _ => false

/-- The occurs check, with fuel `D.length + 1`. -/
def occurs (D : DecisionMap) (c j : ID) : Bool := D.occursF c (D.length + 1) j

/-- Alias the argument holes `t :: ci` and `t :: cj` for each `t` in the list, using
`rec` for each pair. -/
def aliasArgs (rec : DecisionMap → ID → ID → Option DecisionMap) (ci cj : ID) :
    List Nat → DecisionMap → Option DecisionMap
  | [], D => some D
  | t :: ts, D => match rec D (ci.child t) (cj.child t) with
    | some D' => aliasArgs rec ci cj ts D'
    | none => none

/-- Add `alias i j` (C2), with fuel for the depth of merging. Running out fails; on maps
built by `addBind` the depth is at most the number of `ctor` entries, so the fuel
`D.length + 1` that `addBind` gives never runs out. -/
def addAliasF : Nat → DecisionMap → ID → ID → Option DecisionMap
  | 0, _, _, _ => none
  | f + 1, D, i, j =>
    let ci := D.canon i
    let cj := D.canon j
    if ci = cj then some D
    else match D.lookup ci, D.lookup cj with
      | none, _ => if D.occurs ci cj then none else some ((ci, .alias cj) :: D)
      | _, none => if D.occurs cj ci then none else some ((cj, .alias ci) :: D)
      | some (.ctor k a), some (.ctor k' a') =>
        if k = k' ∧ a = a' then aliasArgs (addAliasF f) ci cj (List.range a) D else none
      | _, _ => none

/-- Add one binding at canonical IDs; `none` if it is inconsistent with `D` (B6, C2, C3). -/
def addBind (D : DecisionMap) : ID × Decision → Option DecisionMap
  | (i, .ctor k a) =>
    let c := D.canon i
    match D.lookup c with
    | none => some ((c, .ctor k a) :: D)
    | some (.ctor k' a') => if k = k' ∧ a = a' then some D else none
    | some (.alias _) => none
  | (i, .alias j) => addAliasF (D.length + 1) D i j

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

/-! ## Checking constraints (B6, F6) -/

/-- Result of checking a constraint against a map. -/
inductive Check where
  /-- Every binding holds in the map. -/
  | ok
  /-- The bindings are inconsistent with the map. -/
  | bad
  /-- Consistent, but not all in the map: `D'` is the map with them added, and `i` the
  first ID that `D'` adds. -/
  | missing (i : ID) (D' : DecisionMap)
  /-- A theory atom: the binding-only search can't decide it, so its probes cut (K12 of
  doc/TASK-C3a.md). The branch search of `KicsLean.Branch` posts it instead. -/
  | atom

/-- Check a constraint: add its bindings and see whether that fails or changes the map.
An `atom` is undecided here: `.atom`, which every probe reads as a cut. -/
def checkConstraint (D : DecisionMap) : Constraint → Check
  | .bind bs => match D.addBinds bs with
    | none => .bad
    | some D' => if D'.length = D.length then .ok
      else match D' with
        | (i, _) :: _ => .missing i D'
        | [] => .ok
  | .atom _ => .atom

/-- Bindings never check as an atom. -/
theorem checkConstraint_bind_ne_atom (D : DecisionMap) (bs : Binds) :
    checkConstraint D (.bind bs) ≠ .atom := by
  simp only [checkConstraint]
  split
  · nofun
  · split
    · nofun
    · split <;> nofun

/-- Which branch of a decided `choice` with arities `ars` to follow: `ctor k a` selects
branch `k` when `k < ars.length` and `ars[k] = a`; `none` if the decision does not fit
the choice (fail). -/
def Decision.pick (ars : List Nat) : Decision → Option Nat
  | .ctor k a => if nth ars k = some a then some k else none
  | .alias _ => none

/-! ## Outcomes (B11) -/

/-- The outcome of evaluating a lifted value under a decision map (B11). -/
inductive Outcome (α : Type) where
  | value (v : α)
  | fail
  | cut
  | need (i : ID)

/-- `eval` plus what the search needs: the arities of an undecided choice, and
`assume i D'`, a guard whose bindings are consistent with the map but not all in it. -/
inductive Probe (α : Type) where
  | value (v : α)
  | fail
  | cut
  | need (i : ID) (ars : List Nat)
  | assume (i : ID) (D' : DecisionMap)

namespace Probe

/-- Map over a value. -/
def map {α β : Type} (f : α → β) : Probe α → Probe β
  | value v => value (f v)
  | fail => fail
  | cut => cut
  | need i ars => need i ars
  | assume i D' => assume i D'

/-- Combine two probes left to right. -/
def seq2 {α β γ : Type} (f : α → β → γ) : Probe α → Probe β → Probe γ
  | value a, pb => pb.map (f a)
  | fail, _ => fail
  | cut, _ => cut
  | need i ars, _ => need i ars
  | assume i D', _ => assume i D'

/-- Forget what only the search needs: a missing binding is an undecided ID. -/
def toOutcome {α : Type} : Probe α → Outcome α
  | value v => .value v
  | fail => .fail
  | cut => .cut
  | need i _ => .need i
  | assume i _ => .need i

end Probe

/-! ## Normalisation, per lifted type -/

/-- Lifted types that can be evaluated under a decision map. -/
class Normalize (α : Type) where
  probe : DecisionMap → α → Probe α

namespace N.L

/-- Resolve a hole through the map, building decided constructors with argument holes
`0 :: i` (B5). Not structural on the term (F7): the fuel is the map size plus one, which
never runs out on maps built by `addBind`, because they are acyclic (C3). -/
def resolve (D : DecisionMap) : Nat → ID → Probe N.L
  | 0, _ => .fail
  | f + 1, i =>
    let c := D.canon i
    match D.lookup c with
    | none => .value (.hole c)
    | some (.ctor 0 0) => .value .zero
    | some (.ctor 1 1) => (resolve D f (i.child 0)).map .succ
    | some _ => .fail

/-- Evaluate one step of the search: structural on the term. -/
def probe (D : DecisionMap) : N.L → Probe N.L
  | .zero => .value .zero
  | .succ x => (probe D x).map .succ
  | .choice i ars alts =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => probe D (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => resolve D (D.length + 1) i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
  | .cut => .cut

end N.L

instance : Normalize N.L := ⟨N.L.probe⟩

namespace Bool.L

/-- Resolve a hole through the map. -/
def resolve (D : DecisionMap) (i : ID) : Probe Bool.L :=
  let c := D.canon i
  match D.lookup c with
  | none => .value (.hole c)
  | some (.ctor 0 0) => .value .false
  | some (.ctor 1 0) => .value .true
  | some _ => .fail

/-- Evaluate one step of the search: structural on the term. -/
def probe (D : DecisionMap) : Bool.L → Probe Bool.L
  | .false => .value .false
  | .true => .value .true
  | .choice i ars alts =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => probe D (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => resolve D i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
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
    | some (.ctor 0 0) => .value .nil
    | some (.ctor 1 2) =>
      Probe.seq2 List.L.cons (Normalize.probe D (NonDet.hole (i.child 0) : α))
        (resolve D f (i.child 1))
    | some _ => .fail

/-- Evaluate one step of the search: structural on the list, elements by their own
instance. -/
def probe (D : DecisionMap) : List.L α → Probe (List.L α)
  | .nil => .value .nil
  | .cons h t => Probe.seq2 List.L.cons (Normalize.probe D h) (probe D t)
  | .choice i ars alts =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => probe D (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => resolve D (D.length + 1) i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
  | .cut => .cut

end List.L

instance {α : Type} [Normalize α] [NonDet α] : Normalize (List.L α) := ⟨List.L.probe⟩

namespace Color.L

/-- Resolve a hole through the map. -/
def resolve (D : DecisionMap) (i : ID) : Probe Color.L :=
  let c := D.canon i
  match D.lookup c with
  | none => .value (.hole c)
  | some (.ctor 0 0) => .value .red
  | some (.ctor 1 0) => .value .green
  | some (.ctor 2 0) => .value .blue
  | some _ => .fail

/-- Evaluate one step of the search: structural on the term. -/
def probe (D : DecisionMap) : Color.L → Probe Color.L
  | .red => .value .red
  | .green => .value .green
  | .blue => .value .blue
  | .choice i ars alts =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => probe D (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => resolve D i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
  | .cut => .cut

end Color.L

instance : Normalize Color.L := ⟨Color.L.probe⟩

namespace Pair.L

variable {α β : Type} [Normalize α] [NonDet α] [Normalize β] [NonDet β]

/-- Resolve a pair hole; its two argument holes are holes of the component types. -/
def resolve (D : DecisionMap) (i : ID) : Probe (Pair.L α β) :=
  let c := D.canon i
  match D.lookup c with
  | none => .value (.hole c)
  | some (.ctor 0 2) =>
    Probe.seq2 Pair.L.mk (Normalize.probe D (NonDet.hole (i.child 0) : α))
      (Normalize.probe D (NonDet.hole (i.child 1) : β))
  | some _ => .fail

/-- Evaluate one step of the search. -/
def probe (D : DecisionMap) : Pair.L α β → Probe (Pair.L α β)
  | .mk a b => Probe.seq2 Pair.L.mk (Normalize.probe D a) (Normalize.probe D b)
  | .choice i ars alts =>
    let c := D.canon i
    match D.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => probe D (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => resolve D i
  | .guard _ c x => match checkConstraint D c with
    | .ok => probe D x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
  | .cut => .cut

end Pair.L

instance {α β : Type} [Normalize α] [NonDet α] [Normalize β] [NonDet β] :
    Normalize (Pair.L α β) := ⟨Pair.L.probe⟩

/-! ## Denotation (L4) -/

/-- `eval D t` (B11). -/
def eval {α : Type} [Normalize α] (D : DecisionMap) (t : α) : Outcome α :=
  (Normalize.probe D t).toOutcome

/-- A program: fuel and supply to a lifted value. -/
abbrev Program (α : Type) := Nat → Supply → α

/-- A program that refines with fuel: `P n s ⊑ P m s` whenever `n ≤ m` (C5, theorem E).
Programs built from lifted functions satisfy it by their argument-monotone lemmas. -/
structure Refining (α : Type) [ApproxOrder α] where
  run : Program α
  refines : ∀ {n m : Nat} (s : Supply), n ≤ m → ApproxOrder.le (run n s) (run m s)

/-! ## Breadth-first search (B12–B15, C4, C5) -/

/-- Completeness flags (C4, D12). A round is exhaustive when all three are false.
`undecided` has no producer before step 5. -/
structure Flags where
  /-- Fuel ran out somewhere: the round met a `cut` node. -/
  narrowingCut : Bool
  /-- The node budget ran out with work left. -/
  budgetCut : Bool
  /-- A constraint theory left something undecided (step 5). -/
  undecided : Bool
  deriving DecidableEq, Repr

namespace Flags

/-- All three flags false. -/
def none : Flags := ⟨false, false, false⟩

/-- Only `narrowingCut` set: the old flag `cut` of steps 1–2. -/
def cut : Flags := ⟨true, false, false⟩

/-- All three flags false. -/
def exhaustive (f : Flags) : Bool := !f.narrowingCut && !f.budgetCut && !f.undecided

end Flags

/-- An answer and the decision map that produced it (B12). -/
structure Answer (α : Type) where
  value : α
  map : DecisionMap

/-- The result of one round. -/
structure Result (α : Type) where
  /-- Answers, in the order found (newest first while the search runs). -/
  answers : List (Answer α)
  flags : Flags
  /-- Search nodes visited: one `probe` each. -/
  nodes : Nat

/-- The maps of the branches `k, k + 1, …` of an undecided choice `i` with arities `ars`. -/
def branchMaps (i : ID) (D : DecisionMap) : Nat → List Nat → List DecisionMap
  | _, [] => []
  | k, a :: ars => ((i, .ctor k a) :: D) :: branchMaps i D (k + 1) ars

/-- The children of a search node with the given probe: one per branch of an undecided
choice (G1), or the map a guard's bindings extend it to. -/
def children {α : Type} (D : DecisionMap) : Probe α → List DecisionMap
  | .need i ars => branchMaps i D 0 ars
  | .assume _ D' => [D']
  | _ => []

/-- Record the probe of a node in the result. -/
def record {α : Type} (D : DecisionMap) (r : Result α) : Probe α → Result α
  | .value v => { r with answers := ⟨v, D⟩ :: r.answers, nodes := r.nodes + 1 }
  | .cut => { r with flags := { r.flags with narrowingCut := true }, nodes := r.nodes + 1 }
  | _ => { r with nodes := r.nodes + 1 }

/-- Visit one search node: its children and the updated result. -/
def visit {α : Type} [Normalize α] (t : α) (D : DecisionMap) (r : Result α) :
    List DecisionMap × Result α :=
  let p := Normalize.probe D t
  (children D p, record D r p)

/-- Breadth-first search over a queue `front ++ back.reverse`, structural on the node
budget (B14). An exhausted budget with work left sets `budgetCut`. -/
def bfs {α : Type} [Normalize α] (t : α) :
    Nat → List DecisionMap → List DecisionMap → Result α → Result α
  | 0, [], [], r => r
  | 0, _, _, r => { r with flags := { r.flags with budgetCut := true } }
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
  let r := bfs (P n Supply.root) budget [[]] [] ⟨[], Flags.none, 0⟩
  { r with answers := r.answers.reverse }

/-- Fuel levels of the rounds of `search k`: 1, 2, 4, … below `k`, then `k` itself;
`[0]` for `k = 0`. -/
def rounds (k : Nat) : List Nat :=
  if k = 0 then [0]
  else
    let ps := (List.range (Nat.log2 k + 1)).map (2 ^ ·)
    if ps.contains k then ps else ps ++ [k]

/-- The result of `search`. -/
structure SearchResult (α : Type) where
  /-- Each answer once, in the order first found (D23). -/
  answers : List (Answer α)
  /-- The flags of the last round run (C4). -/
  flags : Flags
  /-- Per round run: fuel, nodes visited, new answers reported. -/
  perRound : List (Nat × Nat × Nat)

/-- Run the given rounds, reporting an answer only if no earlier one had the same
decision path (B13). With `stop`, stop after the first exhaustive round (C5). -/
def searchRounds {α : Type} [Normalize α] (stop : Bool) (P : Program α) (budget : Nat) :
    List Nat → SearchResult α → SearchResult α
  | [], acc => acc
  | n :: ns, acc =>
    let r := searchAt P n budget
    let new := r.answers.filter (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))
    let acc' : SearchResult α :=
      ⟨acc.answers ++ new, r.flags, acc.perRound ++ [(n, r.nodes, new.length)]⟩
    if stop && r.flags.exhaustive then acc' else searchRounds stop P budget ns acc'

/-- Rounds of increasing fuel up to `k` (B13), all of them, with duplicate suppression.
Not a public interface (doc/TASK-2d.md, H4): for a program that does not refine with fuel,
suppressing an answer because an earlier round reported the same decision path can lose
a value (REVIEW-2C-3X 2.6; test R2). It is kept, under this name, as the reference that
`Refining.search_eq` compares the early stop with, and for the measurements M1 and M3.
Use `Refining.search` for iterative search and `searchAt` for one round. -/
def searchAllRounds {α : Type} [Normalize α] (P : Program α) (k : Nat)
    (budget : Nat := defaultBudget) : SearchResult α :=
  searchRounds false P budget (rounds k) ⟨[], Flags.none, []⟩

/-- **The public iterative search** (H4): rounds of increasing fuel up to `k`, stopping
after the first exhaustive round (C5, D23). It takes a `Refining` program, one with its
proof of refinement. The early stop is justified by `Refining.search_eq` in
`Proofs.lean`: for a program that refines with fuel, every later round gives the same
result; the deduplicated list is covered by `Refining.search_complete` (E2,
`Accumulated.lean`). -/
def Refining.search {α : Type} [Normalize α] [ApproxOrder α] (P : Refining α) (k : Nat)
    (budget : Nat := defaultBudget) : SearchResult α :=
  searchRounds true P.run budget (rounds k) ⟨[], Flags.none, []⟩

/-! ## Display

Kept out of `Core` and `Lifted`, whose definitions must be axiom-free (string functions
from Lean core use `propext`). -/

/-- Display an ID: `_p₁.p₂…` for a program ID, with `.t` appended per argument level. -/
def ID.render : ID → String
  | .prog p => "_" ++ String.intercalate "." ((p.reverse).map toString)
  | .arg t i => ID.render i ++ "." ++ toString t

instance : ToString ID := ⟨ID.render⟩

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
