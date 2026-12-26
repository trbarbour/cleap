import Cleap.Bridge.REP35Fresh
import Cleap.Bridge.REP36Budget

/-!
# Cleap.Bridge.REP44Source: the count of a program, stated from its source alone (step REP44, an experiment)

doc/TASK-LEAN-AFTER-692.md, "REP44"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP44.md. Step REP31 counts the ways
of a program by one round of the search, under four premises: fresh labels, a result that is read, one unit of fuel and a node
budget that sufficed. Step REP35 gives out the labels, and step REP36 computes a budget from a labelled text. Here both are
joined, for programs without labels.

* `Raw.nodes` is REP36's budget, computed from the text without labels. **`nodes_alloc`**: it is the same for every first label.
* **`Raw.count_source`**: the count. Its premises are that the source passes the check `settled` and that the budget is at least
  `r.nodes`. No premise is about the run. `Raw.count_here` takes the budget `r.nodes` itself.
* **`Raw.count_from`** is the same at every place in the supply and from every first label, in the world with those names.
  `Raw.count_same`: so the names, the fuel and the budget don't matter.
* `Raw.world_sizes`, `Raw.size_world`: the world has the numbers of alternatives of the text, in the order of the text, and as
  many assignments as the source has results.

`r.nodes` is enough and need not be the least budget. **No command, rule or table reads this module.**
-/

namespace Cleap.REP35.Raw

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP36

/-! ## The budget, without labels -/

/-- The numbers of alternatives of the draws, in the order of the text. -/
def alternatives : {Γ : Nat} → Raw Γ → List Nat
  | _, lit _ | _, var _ => []
  | _, free => [2]
  | _, pick _ bs => [bs.length + 1]
  | _, or a b => 2 :: (alternatives a ++ alternatives b)
  | _, bind a b | _, eq a b | _, post a b => alternatives a ++ alternatives b
  | _, test e t f => alternatives e ++ (alternatives t ++ alternatives f)

/-- REP36's `need`, from numbers of alternatives only. -/
def need : {Γ : Nat} → List Nat → Raw Γ → Nat
  | _, O, or a b => 1 + (need O a + need O b)
  | _, O, bind e body => need (O ++ e.alternatives) body
  | _, O, r => most (O ++ r.alternatives)

/-- **A node budget for a program without labels**, computed from its text. -/
def nodes (r : Raw 0) : Nat := r.need []

theorem draws_alloc {Γ : Nat} (r : Raw Γ) : ∀ k, (r.alloc k).1.draws.map Prod.snd = r.alternatives := by
  induction r with
  | lit | var | free | pick => exact fun _ => rfl
  | or a b iha ihb =>
    intro k; simp only [alloc, Src.draws, List.map_append, List.map_cons, List.map_nil, iha, ihb, alternatives]; rfl
  | bind a b iha ihb | eq a b iha ihb | post a b iha ihb =>
    intro k; simp only [alloc, Src.draws, List.map_append, iha, ihb, alternatives]
  | test e t f ihe iht ihf => intro k; simp only [alloc, Src.draws, List.map_append, ihe, iht, ihf, alternatives]

theorem need_alloc {Γ : Nat} (r : Raw Γ) : ∀ (k : Nat) (O : List (Nat × Nat)),
    REP36.need O (r.alloc k).1 = r.need (O.map Prod.snd) := by
  have rest : ∀ {Γ : Nat} (r : Raw Γ) (k : Nat) (O : List (Nat × Nat)),
      most ((O ++ (r.alloc k).1.draws).map Prod.snd) = most (O.map Prod.snd ++ r.alternatives) := fun r k O => by
    rw [List.map_append, draws_alloc]
  induction r with
  | lit b => exact rest (.lit b)
  | var x => exact rest (.var x)
  | free => exact rest .free
  | pick b bs => exact rest (.pick b bs)
  | or a b iha ihb => intro k O; simp only [alloc, REP36.need, need, iha, ihb]
  | bind e body _ ihb => intro k O; simp only [alloc, REP36.need, need, ihb, List.map_append, draws_alloc]
  | test e t f => exact rest (.test e t f)
  | eq a b => exact rest (.eq a b)
  | post a b => exact rest (.post a b)

/-- **The budget is REP36's, whatever the first label.** -/
theorem nodes_alloc (r : Raw 0) (k : Nat) : REP36.nodes (r.alloc k).1 = r.nodes := r.need_alloc k []

/-! ## The world, without labels -/

/-- The draws with the labels from `k` on, at the names `ι`. `r.world ι` is the case 0. -/
def worldFrom (ι : Names) (k : Nat) (r : Raw 0) : World := (r.alloc k).1.world ι

theorem world_sizes (ι : Names) (k : Nat) (r : Raw 0) : (r.worldFrom ι k).map Prod.snd = r.alternatives := by
  rw [← r.draws_alloc k]; exact List.map_map

/-- The product of a list of numbers. -/
def product : List Nat → Nat
  | [] => 1
  | n :: l => n * product l

theorem product_append : ∀ l l' : List Nat, product (l ++ l') = product l * product l'
  | [], l' => (Nat.one_mul _).symm
  | n :: l, l' => by show n * product (l ++ l') = _; rw [product_append l l', ← Nat.mul_assoc]; rfl

theorem length_flatMap {γ δ : Type} {f : γ → List δ} {n : Nat} (h : ∀ x, (f x).length = n) : ∀ l : List γ,
    (l.flatMap f).length = l.length * n
  | [] => (Nat.zero_mul n).symm
  | x :: l => by rw [List.flatMap_cons, List.length_append, h, length_flatMap h l, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- **A source has as many results as its draws have combinations**, failures included. -/
theorem outcomes_length {Γ : Nat} (r : Raw Γ) : ∀ env, (r.outcomes env).length = product r.alternatives := by
  induction r with
  | lit | var | free => exact fun _ => rfl
  | pick b bs => exact fun _ => (List.length_map _).trans (Nat.mul_one _).symm
  | or a b iha ihb =>
    intro env
    refine (length_flatMap (fun first => (length_flatMap (fun x => (List.length_map _).trans (ihb env)) _).trans
      (congrArg (· * _) (iha env))) [true, false]).trans ?_
    show 2 * _ = 2 * product (_ ++ _)
    rw [product_append]
  | bind e body ihe ihb =>
    intro env
    refine (length_flatMap (fun x => ihb _) _).trans ?_
    rw [ihe]; exact (product_append _ _).symm
  | eq a b iha ihb | post a b iha ihb =>
    intro env
    refine (length_flatMap (fun x => (List.length_map _).trans (ihb env)) _).trans ?_
    rw [iha]; exact (product_append _ _).symm
  | test e t f ihe iht ihf =>
    intro env
    refine (length_flatMap (fun x => (length_flatMap (fun y => (List.length_map _).trans (ihf env)) _).trans
      (congrArg (· * _) (iht env))) _).trans ?_
    rw [ihe]
    show _ = product (_ ++ (_ ++ _))
    rw [product_append, product_append]

theorem size_product : ∀ W : World, REP24.size W = product (W.map Prod.snd)
  | [] => rfl
  | (_, n) :: W => congrArg (n * ·) (size_product W)

/-- **The world has one assignment for each result of the source**, whatever its names. -/
theorem size_world (ι : Names) (k : Nat) (r : Raw 0) : REP24.size (r.worldFrom ι k) = (r.outcomes nobody).length := by
  rw [size_product, world_sizes, outcomes_length]

/-! ## The count -/

/-- The search of `r` at the names `ι`, with the labels from `k` on. The runtime passes the root supply, which it ignores. -/
def runFrom (ι : Names) (k : Nat) (r : Raw 0) : Program Bool.L := fun n _ => (r.trans ι n nobody k).1

/-- At the root and from label 0 these are the names of REP35. -/
theorem runFrom_top (r : Raw 0) (n budget : Nat) : searchAt (r.runFrom .top 0) n budget = searchAt r.run n budget := rfl

theorem worldFrom_top (r : Raw 0) : r.worldFrom .top 0 = r.world .top := rfl

theorem runFrom_eq (ι : Names) (k : Nat) (r : Raw 0) (n : Nat) (s : Supply) :
    r.runFrom ι k n s = (r.alloc k).1.lift ι n nobody := congrArg Prod.fst (r.trans_eq ι n nobody k)

/-- **The budget suffices for every program**, at every fuel, place and first label. The result may be unread. -/
theorem enough_from (ι : Names) (k : Nat) (r : Raw 0) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) :
    (searchAt (r.runFrom ι k) n budget).flags.budgetCut = false := by
  refine takes_enough (N := r.nodes) ?_ hb
  rw [runFrom_eq, ← r.nodes_alloc k]
  exact need_takes n (r.alloc k).1 (S := []) (O := []) (env := nobody)
    ⟨linked_nil _, (fun _ h => nomatch h), (fun x => x.elim0), (fun _ h => nomatch h)⟩ (r.alloc_fresh k)

theorem enough (r : Raw 0) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) :
    (searchAt r.run n budget).flags.budgetCut = false := enough_from .top 0 r n hb

/-- **The count from the source, at every place and from every first label.** The world is the one with those names. -/
theorem count_from (ι : Names) (k : Nat) {r : Raw 0} (hS : r.settled = true) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget)
    (v : Bool) : r.ways v =
      shares (r.worldFrom ι k) (occurrences bit v (searchAt (r.runFrom ι k) (n + 1) budget).answers) := by
  have e : erase (r.alloc k).1 = r := r.erase_alloc k
  have hF := r.alloc_fresh k
  have hS' : (r.alloc k).1.settled = true := by rw [← settled_erase, e]; exact hS
  have hP := runFrom_eq ι k r (n + 1) Supply.root
  have hR : Reads bit (searchAt (r.runFrom ι k) (n + 1) budget).answers := by
    rw [(searchAt_round _ (n + 1) budget).1, hP]
    exact fun a ha => reads_of_settled (Src.lift_settled hS' (n + 1)) budget a (List.mem_reverse.mp ha)
  have w : r.ways v = (r.alloc k).1.ways v := by rw [← ways_erase, e]
  rw [w, Src.ways_eq ι hF n v, ← hP]
  exact searchAt_guarded (Src.world_nodup hF) (Src.world_pos _) (hP ▸ Src.lift_linked_fresh hF (n + 1))
    (hP ▸ Src.lift_good (n + 1) _ (fun x => x.elim0) []) (enough_from ι k r (n + 1) hb) hR v

/-- **The count from the source alone.** If the check on the source says that the result is read, then at every positive fuel
and with a budget of at least `r.nodes`, the shares of the answers `v` add up to the number of ways in which the source gives
`v`. There is no premise about labels, about the search tree or about the run. -/
theorem count_source {r : Raw 0} (hS : r.settled = true) (n : Nat) {budget : Nat} (hb : r.nodes ≤ budget) (v : Bool) :
    r.ways v = shares (r.world .top) (occurrences bit v (searchAt r.run (n + 1) budget).answers) :=
  count_from .top 0 hS n hb v

/-- **With the computed budget**: only the check on the source is left. -/
theorem count_here {r : Raw 0} (hS : r.settled = true) (n : Nat) (v : Bool) :
    r.ways v = shares (r.world .top) (occurrences bit v (searchAt r.run (n + 1) r.nodes).answers) :=
  count_source hS n (Nat.le_refl _) v

/-- **Names, fuel and budget don't matter for the count**, as long as the fuel is positive and the budget is enough. -/
theorem count_same {r : Raw 0} (hS : r.settled = true) (ι ι' : Names) (k k' n n' : Nat) {budget budget' : Nat}
    (hb : r.nodes ≤ budget) (hb' : r.nodes ≤ budget') (v : Bool) :
    shares (r.worldFrom ι k) (occurrences bit v (searchAt (r.runFrom ι k) (n + 1) budget).answers) =
      shares (r.worldFrom ι' k') (occurrences bit v (searchAt (r.runFrom ι' k') (n' + 1) budget').answers) :=
  (count_from ι k hS n hb v).symm.trans (count_from ι' k' hS n' hb' v)

/-- The runtime never reports more nodes than the bound, whatever its budget. -/
theorem visited (r : Raw 0) (n budget : Nat) : (searchAt r.run n budget).nodes ≤ r.nodes := by
  rw [run_eq, ← r.nodes_alloc 0]; exact nodes_visited (r.alloc_fresh 0) n budget

end Cleap.REP35.Raw
