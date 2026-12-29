import Cleap.Bridge.M177Tree

/-!
# Cleap.Bridge.M177Adapt: the tables' evidence by cases, as a tree of splits (step M177, an experiment)

doc/TASK-LEAN-AFTER-1314.md M177; doc/reports/REPORT-M177.md. **The class**: `valueTree`, `guardsTree`, `valueClash`, `guardsClash` and `valueGuard`, without a cycle among the nodes, and with rows for the value where the evidence is about one (`valueCons`). Such evidence has no multipliers. It says which guard to share out, and its check
climbs in between: it raises least numbers until a guard can't hold. Here each of these moves becomes splits.

* A raise of unknown `j` to `b` is a split at `b - 1`. Below it the guard that asked for the raise contradicts itself, with the least numbers so far.
* A guard that is shared out between two unknowns is a row of splits, one for each number that the first of them can have, and in each the second one is raised.
* A guard that nothing can raise is a leaf.
* **Then splits that aren't needed go** (`Tree.prune`): where one branch never uses its own assumption, that branch alone holds for all numbers. So a whole side can be excluded where the climb raised the result only on its way.

**Nothing here is trusted.** The tree is computed, and `valueOk` or `guardsOk` checks it (`explain`, `explainAll`). `Why` says what isn't converted.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M177Tree

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValRule (ValCert libXV)
open Cleap.Bridge.M108Support (Support Other others)
open Cleap.Bridge.M140Shown (requestOrigins)
open Cleap.Bridge.M158Value hiding Explained explain explain_ok
open Cleap.Bridge.M168Split (Joint Out)
open Cleap.Bridge.M122Source (drop)

/-! ## The conversion -/

/-- Why evidence of a table isn't converted. -/
inductive Why where
  /-- An answer with a result, or without evidence. -/
  | noEvidence
  /-- An absence rule for every value, which isn't about sums of rows. -/
  | absence
  /-- A rule that goes over the numbers that give the value: that there are none, or that a guard refuses each piece of them. There is no climb to follow. -/
  | otherRule
  /-- Evidence about a value whose equation has no rows. That is so where the result isn't an unknown, or one more or less, but a sum. -/
  | value
  /-- One piece of evidence for each alternative of a choice. The rows of one query don't tell about the others. -/
  | choice
  /-- A cycle among differences. Its bounds may be divided and rounded, which no sum of rows does (`M177Tests.no_tree`). -/
  | cycle
  /-- The nodes don't fit the guards: a node too many or too few, or a climb with another end. -/
  | malformed
  deriving DecidableEq, Repr

/-- A tree once it is known what is assumed above it. -/
abbrev Build := List Assume → Tree

/-- **What the assumptions add to one row of a guard**: `c` times "at least `x`" for each unknown with a positive coefficient `c`, and as much as the guard takes of the unknowns in `ups`, which are assumed to stay too small. -/
def support (cs : List Int) (x : List Nat) : List Assume → List Assume → List Int
  | _, [] => []
  | ups, a :: as =>
    let c := cs.getD a.unknown 0
    if a.above then (if 0 < c ∧ a.k + 1 = x.getD a.unknown 0 then c else 0) :: support cs x ups as
    else if a ∈ ups then -c :: support cs x (ups.erase a) as
    else 0 :: support cs x ups as

/-- The leaf of row `i` alone, among `total` rows. -/
def leafAt (total i : Nat) (c : Con) (x : List Nat) (ups : List Assume) : Build := fun as => .leaf ⟨(List.range total).map fun j => if j = i then 1 else 0, support c.cs x ups as⟩

/-- The unknown `j` raised to `b`, because of row `i`, and then `next`. -/
def raise (total i : Nat) (c : Con) (x : List Nat) (ups : List Assume) (j b : Nat) (next : Build) : Build := fun as =>
  .split j (b - 1) (leafAt total i c x (⟨j, false, b - 1⟩ :: ups) (as ++ [⟨j, false, b - 1⟩])) (next (as ++ [⟨j, true, b - 1⟩]))

/-- **As `solve`**, among the rows that raise at most one unknown: what was reached or the row that can't hold, and the raises before. -/
def climb (total : Nat) (rows : List (Con × Nat)) : Nat → List Nat → Option ((List Nat × Option (Con × Nat)) × (Build → Build))
  | 0, _ => none
  | n + 1, x => match rows.find? fun r => !r.1.holds x with
    | none => some ((x, none), id)
    | some (c, i) => match lift (dot c.cs x + c.k) c.cs x with
      | none => some ((x, some (c, i)), id)
      | some x' =>
        let j := c.cs.findIdx (· < 0)
        (climb total rows n x').map fun (r, w) => (r, fun next => raise total i c x [] j (x'.getD j 0) (w next))

/-- **A row that is shared out**: the first unknown has `t` more than now, or at least `t + 1` more. In each case the second has what is then missing. The children come in this order. -/
def share (total i : Nat) (c : Con) (x : List Nat) (s : Int) (p q : Nat × Int) : Nat → List Build → Build
  | _, [] => fun _ => .leaf ⟨[], []⟩
  | t, next :: rest =>
    let u := x.getD p.1 0 + t
    let need := up (s - p.2 * t) q.2
    if need = 0 then next
    else
      let below : Assume := ⟨p.1, false, u⟩
      fun as => .split p.1 u (raise total i c x [below] q.1 (x.getD q.1 0 + need) next (as ++ [below])) (share total i c x s p q (t + 1) rest (as ++ [⟨p.1, true, u⟩]))

/-- **One node with all below it**, at the least numbers `x`, and the nodes that are left. -/
def node (gs : List Con) (total : Nat) : Nat → List Step → List Nat → Except Why (Build × List Step)
  | 0, _, _ | _, [], _ => .error .malformed
  | _, .cycle .. :: _, _ => .error .cycle
  | n + 1, s :: ss, x => match climb total (gs.zipIdx.filter fun r => oneNeg r.1.cs) fuel x, s with
    | some ((x, some (c, i)), w), .climb => .ok (w (leafAt total i c x []), ss)
    | some ((x, none), w), .split i second => match gs[i]?, splitAt? gs x i second with
      | some c, some points => match pairs? c.cs with
        | none => .error .malformed
        | some (p, q) => do
          let (children, ss) ← points.foldlM (init := (([] : List Build), ss)) fun (done, ss) x => do
            let (b, ss) ← node gs total n ss x
            return (b :: done, ss)
          let s := dot c.cs x + c.k
          return (w (if second then share total i c x s q p 0 children else share total i c x s p q 0 children.reverse), ss)
      | _, _ => .error .malformed
    | _, _ => .error .malformed

/-- Whether some leaf takes the assumption at place `d` of its branch. -/
def Tree.uses (d : Nat) : Tree → Bool
  | .leaf x => x.assumed.getD d 0 != 0
  | .split _ _ b a => b.uses d || a.uses d

/-- The leaves without that place. -/
def Tree.without (d : Nat) : Tree → Tree
  | .leaf x => .leaf ⟨x.rows, x.assumed.eraseIdx d⟩
  | .split j k b a => .split j k (b.without d) (a.without d)

/-- **Without the splits that aren't needed**, from the leaves up. `d` is the number of splits above. -/
def Tree.prune (d : Nat) : Tree → Tree
  | .leaf x => .leaf x
  | .split j k b a =>
    let (b, a) := (b.prune (d + 1), a.prune (d + 1))
    if !b.uses d then b.without d else if !a.uses d then a.without d else .split j k b a

/-- **All nodes of a certificate**, over `n` unknowns, for the rows that it is about. -/
def convert (n : Nat) (gs : List Con) (ss : List Step) : Except Why Tree := do
  let (b, rest) ← node gs gs.length (ss.length + 1) ss (List.replicate n 0)
  if rest.isEmpty then return (b []).prune 0 else .error .malformed

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {t : Tree}

/-- **What a table answered**: the nodes, and whether the value's two rows are among theirs. -/
def nodes : ValCert → Except Why (Bool × List Step)
  | .valueTree ss => .ok (true, ss)
  | .guardsTree ss => .ok (false, ss)
  | .valueClash _ _ | .valueGuard => .ok (true, [.climb])
  | .guardsClash _ _ => .ok (false, [.climb])
  | .guardsCycle _ _ => .error .cycle
  | .alternatives _ => .error .choice
  | .outsideImage | .fibreCover _ => .error .otherRule

/-- **The tree of a certificate**, and whether it is about the value. Without it the tree has the guards' rows only, and nothing is said of a value. -/
def adapt (n : Nat) (guards value : List Con) (c : libXV.Cert) : Except Why (Bool × Tree) := do
  match c with
  | .inl _ => .error .absence
  | .inr c =>
    let (withValue, ss) ← nodes c
    if withValue && value.isEmpty then throw .value
    return (withValue, ← convert n (if withValue then guards ++ value else guards) ss)

/-! ## The explanation -/

/-- Why a tree gets no explanation. -/
inductive Refused where
  /-- The value's equation isn't read (`valueCons`). -/
  | unread
  /-- A leaf doesn't contradict itself, or a split is at no unknown. -/
  | wrong
  /-- A leaf takes both rows of the value. -/
  | bothRows
  deriving DecidableEq, Repr

instance : DecidablePred (Tree.Apart ρ e) := fun _ => inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- One leaf for the reader: what its branch assumes, the original places of the guards that it takes, and what it excludes. -/
structure Case where
  assumed : List Assume
  guards : List Nat
  scope : Scope
  deriving DecidableEq, Repr

structure Finding where
  shown : Support
  scope : Joint
  cases : List Case
  /-- The multipliers that are left. -/
  rest : Tree
  deriving DecidableEq, Repr

def Tree.cases (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (t : Tree) : List Case :=
  (t.leaves []).map fun p => ⟨p.1, (M108Support.gather ((M149Multipliers.guards p.2.rows).filterMap ((requestOrigins ρ e (some v))[·]?))).guards, scope ρ e p.2.rows⟩

/-- **The tree is checked before anything is said.** -/
def explain (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (t : Tree) : Except Refused Finding :=
  if (valueCons ρ e v).isEmpty then .error .unread
  else if ¬ valueOk ρ e v t then .error .wrong
  else if ¬ t.Apart ρ e then .error .bothRows
  else .ok ⟨shownBy ρ e v t, t.joint ρ e, t.cases ρ e v, t.rest ρ e v⟩

/-- What an explanation establishes. -/
structure Finding.Right (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (x : Finding) : Prop where
  accepted : accepts ρ (drop x.shown.holds e) v x.shown.value x.rest = true
  exact_ : ∀ {m m'}, x.scope.Out m m' ↔ ∀ c ∈ x.cases, Out m m' c.scope
  shorter : x.scope.Means ρ (drop x.shown.holds e) v
  original : x.scope.Means ρ e v
  others : ∀ w, x.scope.Means ρ (others x.shown w e) v

/-- **An explanation is right**, whatever made the tree. -/
theorem explain_ok {x : Finding} (h : explain ρ e v t = .ok x) : x.Right ρ e v := by
  unfold explain at h
  split at h; · cases h
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  have h2 := Decidable.not_not.mp h2
  have h3 := Decidable.not_not.mp h3
  cases h
  refine ⟨rest_accepts h2, ?_, shorter_tree h2 h3, original_tree h2 h3, others_tree h2 h3⟩
  intro m m'
  refine joint_iff.trans ?_
  rw [rows_leaves t []]
  unfold Tree.cases
  rw [List.forall_mem_map, List.forall_mem_map]

/-- The value itself is no result. -/
theorem Finding.Right.excluded {x : Finding} (h : x.Right ρ e v) {m : Nat} (hm : v.num? = some m) (hv : Total v) : ¬ Derives ρ e v := h.original hv hm hm out_self

/-! ## No result at all -/

/-- What a tree of the guards alone says: these guards, by their places, leave no result. Each case has what its branch assumes and its own guards. -/
structure Nothing where
  shown : List Nat
  cases : List (List Assume × List Nat)
  deriving DecidableEq, Repr

/-- **The tree is checked first here too.** -/
def explainAll (ρ : Env Γ) (e : Tm Γ a) (t : Tree) : Option Nothing :=
  if guardsOk ρ e t then some ⟨(guardsBy e t).guards, (t.leaves []).map fun p => (p.1, (guardsBy e (.leaf p.2)).guards)⟩ else none

structure Nothing.Right (ρ : Env Γ) (e : Tm Γ a) (x : Nothing) : Prop where
  shorter : AbsRules.Excl ρ (drop (Support.holds ⟨x.shown, false⟩) e)
  original : AbsRules.Excl ρ e
  others : ∀ w, AbsRules.Excl ρ (others ⟨x.shown, false⟩ w e)

theorem explainAll_ok {x : Nothing} (h : explainAll ρ e t = some x) : x.Right ρ e := by
  unfold explainAll at h
  split at h
  · rename_i h1; cases h; exact ⟨nothing_tree h1, nothing_original h1, nothing_others h1⟩
  · cases h

end Request

end Cleap.Bridge.M177Tree
