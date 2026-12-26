import Cleap.Bridge.M51Retire

/-!
# Cleap.Bridge.M58Triple: sums of three unknowns in the finder (step M58, an experiment)

doc/TASK-LEAN-AFTER-692.md M58; doc/reports/REPORT-M58.md. Step M41's finder asks in each round for the most that a sum or difference of two unknowns can be, and
rounds the answer. Here it can ask for sums of three as well, such as `a + b - c`. The active facts and the archive are step M51's, and so are the programs
that change them (`M51Retire.bounds`, `sums`, `State.add`).

* `Choice`: pairs alone, all signed triples up to a number of unknowns, or a few that the active facts and sums of two guards suggest (`picked`).
* `Limits.objectives`: **pairs and triples share one budget** of sums, and the budget of simplex steps with everything else. A search that ends because sums were
  left out says so (`Found.objectives`), and never `closed`.
* `find_pairs`: with pairs alone, and enough budget for them, this is step M51's finder.
* `rounds_good`: whatever is asked, step M23's check accepts the archive. `seek_excl`, `seek_result`: what the replies say of the original term.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M58Triple

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound hiding Limits State State.add find rounds bounds seek seekValue seek_excl seekValue_excl seek_result
open Cleap.Bridge.M41Pair (Direction directions)
open Cleap.Bridge.M51Retire (Fact State bounds sums initial quiet Kept)

/-! ## What is asked -/

/-- Which sums of three unknowns are asked for, after all pairs. -/
inductive Choice where
  | pairs
  /-- All of them, if there are at most `most` unknowns. -/
  | all (most : Nat)
  /-- At most `each` in a round, those that most active facts and sums of two guards suggest. -/
  | picked (each : Nat)
  deriving DecidableEq, Repr

/-- The lists of three members in their order. -/
def threes {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs => (xs.zipIdx.flatMap fun (y, i) => (xs.drop (i + 1)).map fun z => [x, y, z]) ++ threes xs

/-- The eight sums of three unknowns. -/
def signed (js : List Nat) : List Direction :=
  js.foldr (fun j ds => [1, -1].flatMap fun (c : Int) => ds.map ((c, j) :: ·)) [[]]

/-- The unknowns of a row, each with the sign of its coefficient. -/
def support (r : Row) : Direction := r.1.zipIdx.filterMap fun (c, j) => if c = 0 then none else some (if 0 < c then 1 else -1, j)

/-- **What a row suggests**: three of its unknowns with their signs. A row `2a + 2b - 3c + k ≤ 0` says how large `a + b - c` can be, nearly. Only rows with
three or four unknowns are asked. -/
def suggested (r : Row) : List Direction :=
  let s := support r
  if s.length = 3 ∨ s.length = 4 then threes s else []

/-- The sums of two of the guards, where all but three unknowns cancel or are missing. -/
def joined : List Con → List Row
  | [] => []
  | c :: cs => ((cs.map fun d => (c.cs.zipWith (· + ·) d.cs, c.k + d.k)).filter fun r => (support r).length = 3) ++ joined cs

/-- One more vote. The list stays in the order of the first votes. -/
def vote (d : Direction) : List (Direction × Nat) → List (Direction × Nat)
  | [] => [(d, 1)]
  | (e, k) :: vs => if e = d then (e, k + 1) :: vs else (e, k) :: vote d vs

/-- After those with at least as many votes. -/
def place (v : Direction × Nat) : List (Direction × Nat) → List (Direction × Nat)
  | [] => [v]
  | w :: ws => if v.2 ≤ w.2 then w :: place v ws else v :: w :: ws

/-- The triples with the most votes, and the earlier one of two with as many. -/
def ranked (gs : List Con) (facts : List Fact) : List Direction :=
  let votes := ((facts.map Fact.row ++ joined gs).flatMap suggested).foldl (fun vs d => vote d vs) []
  (votes.foldl (fun ws v => place v ws) []).map (·.1)

def Choice.triples (c : Choice) (n : Nat) (gs : List Con) (facts : List Fact) : List Direction :=
  match c with
  | .pairs => []
  | .all most => if n ≤ most then (threes (List.range n)).flatMap signed else []
  | .picked each => (ranked gs facts).take each

/-- **Pairs first**, in step M41's order. -/
def Choice.wanted (c : Choice) (n : Nat) (gs : List Con) (facts : List Fact) : List Direction := directions {} n ++ c.triples n gs facts

/-! ## The finder -/

structure Limits extends M51Retire.Limits where
  evict := false
  choice : Choice := .picked 16
  /-- Sums that are paid for, in all rounds together. **A round pays for all that it wants before it asks the first**, so if an answer comes on the way, some
  were paid for and never asked. The bounds of single unknowns from above don't count. -/
  objectives : Nat := 300

section Finder

variable (lim : Limits) (n : Nat) (gs : List Con)

/-- **A reply**, or a limit that step M30 doesn't have. -/
inductive Found where
  | old (f : M51Retire.Found n gs)
  /-- A round found nothing new, and the budget had no room for some of its sums. -/
  | objectives

structure Done where
  found : Found n gs
  rounds : Nat
  /-- Sums that aren't paid for. -/
  sums : Nat
  pivots : Nat
  last : State

/-- Step M51's rounds, with this step's sums. `left` is what is left of the budget for them. -/
def rounds : Nat → Nat → Nat → State → Done n gs
  | 0, left, fuel, st => ⟨.old (.replied (.stopped .rounds)), 0, left, fuel, st⟩
  | k + 1, left, fuel, st =>
    match (start n (st.facts.map Fact.pair)).settle fuel with
    | (.spent, fuel) => ⟨.old (.replied (.stopped .pivots)), k + 1, left, fuel, st⟩
    | (.clash t r, fuel) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
      ⟨.old (.replied reply), k + 1, left, fuel, st⟩
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => ⟨.old (.replied r), k + 1, left, fuel, st⟩
      | none => match bounds lim.toLimits n gs (List.range n) fuel t st with
        | (some r, fuel, st') => ⟨.old (.replied r), k + 1, left, fuel, st'⟩
        | (none, fuel, st') =>
          match sums lim.toLimits n gs ((lim.choice.wanted n gs st.facts).take left) fuel t st' with
          | (some r, fuel, st') => ⟨.old (.replied r), k + 1, left - (lim.choice.wanted n gs st.facts).length, fuel, st'⟩
          | (none, fuel, st') =>
            let st' := (cuts (st.facts.map Fact.pair)).foldl (fun st (parts, d) => st.add lim.toLimits n gs parts fun _ => d) st'
            if st'.added = st.added then
              ⟨if left < (lim.choice.wanted n gs st.facts).length then .objectives else .old (quiet n gs st'), k + 1, left - (lim.choice.wanted n gs st.facts).length, fuel, st'⟩
            else rounds k (left - (lim.choice.wanted n gs st.facts).length) fuel st'

/-- The rounds after step M30's stop. -/
def after : Done n gs := rounds lim n gs lim.rounds lim.objectives (lim.pivots - (M51Retire.first lim.toLimits n gs).2.pivots) (initial gs)

/-- **The finder**: step M30's, and the rounds with sums where that stops. The end of the rounds is there if they ran. -/
def find : Found n gs × Work × Option (Done n gs) :=
  let f := M51Retire.first lim.toLimits n gs
  match f.1 with
  | .stopped _ =>
    let d := after lim n gs
    (d.found, ⟨f.2.rounds + (lim.rounds - d.rounds), lim.pivots - d.pivots, d.last.facts.length⟩, some d)
  | r => (.old (.replied r), f.2, none)

end Finder

/-! ## What holds of every state that the search reaches -/

section Invariants

variable {lim : Limits} {n : Nat} {gs : List Con}

/-- **What step M51's operations keep, this search keeps**, whatever it asks for. -/
theorem rounds_keeps {P : State → Prop} (H : Kept lim.toLimits n gs P) : ∀ (k left fuel : Nat) (st : State), P st → P (rounds lim n gs k left fuel st).last
  | 0, _, _, _, h => h
  | k + 1, left, fuel, st, h => by
    unfold rounds
    split
    · exact h
    · exact h
    · split
      · exact h
      · split
        · rename_i e; exact (congrArg (fun x => P x.2.2) e).mp (M51Retire.bounds_keeps H _ _ _ _ h)
        · rename_i e
          have h1 := (congrArg (fun x => P x.2.2) e).mp (M51Retire.bounds_keeps H _ _ _ _ h)
          split
          · rename_i e; exact (congrArg (fun x => P x.2.2) e).mp (M51Retire.sums_keeps H _ _ _ _ h1)
          · rename_i e
            have h2 := (congrArg (fun x => P x.2.2) e).mp (M51Retire.sums_keeps H _ _ _ _ h1)
            have h3 := M51Retire.cuts_keeps H (cuts (st.facts.map Fact.pair)) _ h2
            dsimp only
            split
            · exact h3
            · exact rounds_keeps H k _ _ _ h3

/-- **The evidence is whole at the end**: step M23's check accepts the archive, and each active fact is the row of its source there. -/
theorem rounds_good {k left fuel : Nat} {st : State} (h : M51Retire.Good n gs st) : M51Retire.Good n gs (rounds lim n gs k left fuel st).last :=
  rounds_keeps M51Retire.good_kept k left fuel st h

/-- **The budget of sums only goes down**, by all that a round wants or to nothing. -/
theorem rounds_sums : ∀ (k left fuel : Nat) (st : State), (rounds lim n gs k left fuel st).sums ≤ left
  | 0, _, _, _ => Nat.le_refl _
  | k + 1, left, fuel, st => by
    unfold rounds
    split
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.sub_le _ _
          · dsimp only
            split
            · exact Nat.sub_le _ _
            · exact Nat.le_trans (rounds_sums k _ _ _) (Nat.sub_le _ _)

end Invariants

/-! ## Agreement with step M51 -/

section Agreement

variable {lim : Limits} {n : Nat} {gs : List Con}

/-- The same end, but for the sums that are left. -/
def Alike (d : Done n gs) (e : M51Retire.Done n gs) : Prop := d.found = .old e.found ∧ d.rounds = e.rounds ∧ d.pivots = e.pivots ∧ d.last = e.last

theorem rounds_pairs (hc : lim.choice = .pairs) : ∀ (k left fuel : Nat) (st : State), k * (directions {} n).length ≤ left →
    Alike (rounds lim n gs k left fuel st) (M51Retire.rounds lim.toLimits n gs k fuel st)
  | 0, _, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | k + 1, left, fuel, st, h => by
    have hw : lim.choice.wanted n gs st.facts = directions {} n := by rw [hc]; exact List.append_nil _
    rw [Nat.succ_mul] at h
    have hl : (directions {} n).length ≤ left := Nat.le_trans (Nat.le_add_left _ _) h
    have ht : (directions {} n).take left = directions {} n := List.take_of_length_le hl
    unfold rounds M51Retire.rounds
    rw [hw, ht]
    generalize (start n (st.facts.map Fact.pair)).settle fuel = c
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => exact ⟨rfl, rfl, rfl, rfl⟩
    | clash t r => exact ⟨rfl, rfl, rfl, rfl⟩
    | reached t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => exact ⟨rfl, rfl, rfl, rfl⟩
      | none =>
        dsimp only
        generalize bounds lim.toLimits n gs (List.range n) fuel t st = x
        obtain ⟨o, f, s⟩ := x
        cases o with
        | some r => exact ⟨rfl, rfl, rfl, rfl⟩
        | none =>
          dsimp only
          generalize sums lim.toLimits n gs (directions {} n) f t s = x
          obtain ⟨o, f, s⟩ := x
          cases o with
          | some r => exact ⟨rfl, rfl, rfl, rfl⟩
          | none =>
            dsimp only
            generalize (cuts (st.facts.map Fact.pair)).foldl _ s = s
            by_cases e : s.added = st.added
            · rw [ite_eq_left e, ite_eq_left e, ite_eq_right (Nat.not_lt.mpr hl)]
              exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right e, ite_eq_right e]
              exact rounds_pairs hc k _ f s (by omega)

/-- **With pairs alone this is step M51's finder**, if the budget has room for all of them in each round: the same reply, evidence, work and state. -/
theorem find_pairs (hc : lim.choice = .pairs) (ho : lim.rounds * (directions {} n).length ≤ lim.objectives) :
    (find lim n gs).1 = .old (M51Retire.find lim.toLimits n gs).1 ∧ (find lim n gs).2.1 = (M51Retire.find lim.toLimits n gs).2.1 ∧
      (find lim n gs).2.2.map Done.last = (M51Retire.find lim.toLimits n gs).2.2 := by
  unfold find M51Retire.find after M51Retire.after
  dsimp only
  generalize M51Retire.first lim.toLimits n gs = f
  obtain ⟨r, w⟩ := f
  cases r with
  | excluded | point => exact ⟨rfl, rfl, rfl⟩
  | stopped =>
    dsimp only
    obtain ⟨h1, h2, h3, h4⟩ := rounds_pairs (n := n) (gs := gs) hc lim.rounds lim.objectives (lim.pivots - w.pivots) (initial gs) ho
    exact ⟨h1, by rw [h2, h3, h4], congrArg some h4⟩

/-- **Step M30's answers stay**, with their evidence and their work, whatever is asked for later. -/
theorem find_keeps (h : (M51Retire.first lim.toLimits n gs).1.excludes = true ∨ (M51Retire.first lim.toLimits n gs).1.solves = true) :
    find lim n gs = (.old (.replied (M51Retire.first lim.toLimits n gs).1), (M51Retire.first lim.toLimits n gs).2, none) := by
  unfold find
  dsimp only
  generalize M51Retire.first lim.toLimits n gs = r at h ⊢
  obtain ⟨r, w⟩ := r
  cases r with
  | excluded | point => rfl
  | stopped => cases h with | inl h => cases h | inr h => cases h

end Agreement

/-! ## What a reply says -/

section Request

variable {n : Nat} {gs : List Con}

def Found.excludes : Found n gs → Bool
  | .old f => f.excludes
  | .objectives => false

def Found.solves : Found n gs → Bool
  | .old f => f.solves
  | .objectives => false

theorem Found.unsolvable {f : Found n gs} (h : f.excludes = true) (y : List Nat) : ¬ Sol gs y := match f, h with
  | .old _, h => M51Retire.Found.unsolvable h y

theorem Found.solvable {f : Found n gs} (h : f.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := match f, h with
  | .old _, h => M51Retire.Found.solvable h

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) :
    Found (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work × Option (Done (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2) := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) :
    Found (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work × Option (Done (valueSystem ρ e v).1 (valueSystem ρ e v).2) := find lim _ _

/-- **An exclusion is one of the original term.** -/
theorem seek_excl (h : (seek lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M58Triple
