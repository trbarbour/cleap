import KicsLean.Fair
theorem CleapLibraryModule.KicsLean.DepthFirst.runtime : True := trivial

/-!
# KicsLean.DepthFirst: a depth-first search, for contrast only (step F1, F1.5)

doc/TASK-F1.md, K10, T9; doc/DESIGN.md L7.

**Not a public interface.** The only search with proofs is breadth-first (`KicsLean.bfs`).
`dfs` visits the same tree with a stack instead of a queue, leftmost branch first, with the
same records and flags, so that the tests can contrast the two under the same stages
(`Cleap/Tests/Fairness.lean`, T9). What depth-first search guarantees, as documented in
DESIGN (L7): its answers are sound (each is a node's value, as for `bfs`); it is complete only
for a round that ends with no cut; under the coupled schedule it is **not** fair, because a
left branch whose size grows with the fuel can use every stage's budget; and it is complete
under a schedule whose budget exceeds the size of each round's tree.
-/

namespace KicsLean

variable {α : Type} [Normalize α]

/-- Depth-first search over a stack, leftmost child on top, structural on the node budget.
An exhausted budget with work left sets `budgetCut`. -/
def dfs (t : α) : Nat → List DecisionMap → Result α → Result α
  | _, [], r => r
  | 0, _ :: _, r => { r with flags := { r.flags with budgetCut := true } }
  | b + 1, D :: stack, r =>
    let (cs, r') := visit t D r
    dfs t b (cs ++ stack) r'

/-- One depth-first round. -/
def searchAtDfs (P : Program α) (n : Nat) (budget : Nat) : Result α :=
  let r := dfs (P n Supply.root) budget [[]] ⟨[], Flags.none, 0⟩
  { r with answers := r.answers.reverse }

/-- The accumulated depth-first search over stages, with `searchStages`' reporting and stop
rule. -/
def searchStagesDfs (P : Program α) : List Stage → SearchResult α → SearchResult α
  | [], acc => acc
  | st :: sts, acc =>
    let r := searchAtDfs P st.fuel st.nodes
    let new := r.answers.filter (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))
    let acc' : SearchResult α :=
      ⟨acc.answers ++ new, r.flags, acc.perRound ++ [(st.fuel, r.nodes, new.length)]⟩
    if r.flags.exhaustive then acc' else searchStagesDfs P sts acc'

end KicsLean
