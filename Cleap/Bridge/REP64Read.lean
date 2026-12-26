import Cleap.Bridge.REP55Read
import Cleap.Bridge.REP56Nested

/-!
# Cleap.Bridge.REP64Read: the count of every program with calls, after a last demand (step REP64, an experiment)

doc/TASK-LEAN-AFTER-811.md, "REP64"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP64.md. Step REP56 counts programs
that call earlier closed definitions, if the result is read. Step REP55 makes the result readable by a last match, for programs
without calls. Here both are joined: no check on the source is left.

* `Body.read p` is `match p with | true => true | false => false`, once around the whole program. No definition is changed.
* **`Body.count_read`**: the count, at positive fuel and with the budget `p.nodes ds`, the bound of the program and the
  definitions **before** the change. It holds at every place in the supply and from every first label.
* `Body.count_halves`: the same count from the program as it is, if open answers are split afterwards.
* **`Call.count_read`**: the same for step REP40's names, which are made from the place of the call at run time. REP55's proof
  is about labels that are given out in one pass, so `Src.inner` repeats its device for any labels.

**No command, rule or table reads this module**, and the generator doesn't add the match.
-/

/-! ## The demand at the ends of a labelled program -/

namespace Cleap.REP31.Src

open KicsLean Cleap.REP36

/-- The demand below the alternatives and the `let`s at the head, as REP55's `Raw.inner`. Only a device for proofs. -/
def inner : {Γ : Nat} → Src Γ → Src Γ
  | _, or k a b => .or k (inner a) (inner b)
  | _, bind e body => .bind e (inner body)
  | _, p => p.read

theorem inner_draws {Γ : Nat} (p : Src Γ) : p.inner.draws = p.draws := by
  induction p with
  | or _ _ _ iha ihb => simp only [inner, draws, iha, ihb]
  | bind _ _ _ ihb => simp only [inner, draws, ihb]
  | _ => exact read_draws _

/-- The bound is that of `p`. -/
theorem inner_need {Γ : Nat} (p : Src Γ) : ∀ O, REP36.need O p.inner = REP36.need O p := by
  induction p with
  | or _ _ _ iha ihb => intro O; simp only [inner, need, iha, ihb]
  | bind _ _ _ ihb => intro O; simp only [inner, need, ihb]
  | _ => exact fun O => congrArg (fun l => most ((O ++ l).map Prod.snd)) (read_draws _)

/-- **The term is that of `p.read`**, for any names. -/
theorem inner_lift (ι : Names) (n : Nat) {Γ : Nat} (p : Src Γ) : ∀ env : Fin Γ → Bool.L,
    p.inner.lift ι n env = p.read.lift ι n env := by
  induction p with
  | or k a b iha ihb =>
    intro env
    simp only [inner, read, lift] at iha ihb ⊢
    rw [iha, ihb]
    have h : ∀ alts : Nat → Bool.L, REP31.test .true .false n (.choice (ι.id k) [0, 0] alts) =
        .choice (ι.id k) [0, 0] fun q => REP31.test .true .false n (alts q) := fun alts => by cases n <;> rfl
    refine Eq.trans ?_ (h _).symm
    refine congrArg _ (funext fun q => ?_)
    match q with
    | 0 | 1 => rfl
    | _ + 2 => cases n <;> rfl
  | bind e body _ ihb => exact fun env => ihb _
  | _ => exact fun _ => rfl

end Cleap.REP31.Src

/-! ## Programs with calls, labels from the next free one on -/

namespace Cleap.REP56.Body

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35 Cleap.REP36 Cleap.REP39

/-- **The last demand**, once around the whole program. -/
def read {m Γ : Nat} (p : Body m Γ) : Body m Γ := .test p (.lit true) (.lit false)

variable {m : Nat} (ds : Defs m) (p : Body m 0)

/-- Writing out the calls commutes with the demand. -/
theorem read_flat : p.read.flat ds = (p.flat ds).read := rfl

/-- **The source has the same results**, in the same order and each as often, failures included. -/
theorem read_outcomes : p.read.outcomes ds.outcomes nobody = p.outcomes ds.outcomes nobody := by
  rw [outcomes_inline _ ds.outcomes_inline, outcomes_inline _ ds.outcomes_inline]
  exact Raw.read_outcomes (p.flat ds) nobody

theorem read_ways (v : Bool) : p.read.ways ds v = p.ways ds v := by unfold ways; rw [read_outcomes]

/-- The result is read, whatever the program and its definitions return. -/
theorem read_settled : p.read.settled ds = true := rfl

/-- No draw is added, so the world is the old one. -/
theorem read_world (ι : Names) (k : Nat) : (p.read.flat ds).worldFrom ι k = (p.flat ds).worldFrom ι k :=
  Raw.read_world ι k _

/-- The bound of the changed text is never better. -/
theorem nodes_read : p.nodes ds ≤ p.read.nodes ds := by
  rw [nodes_flat, nodes_flat]; exact Raw.nodes_read _

/-- **The bound of the old texts is enough**, at every fuel, place and first label. -/
theorem enough_read (ι : Names) (k n : Nat) {budget : Nat} (hb : p.nodes ds ≤ budget) :
    (searchAt (p.read.runFrom ds ι k) n budget).flags.budgetCut = false := by
  rw [runFrom_flat]; exact Raw.enough_read ι k (p.flat ds) n (p.nodes_flat ds ▸ hb)

/-- **The count of every program with calls, from the texts alone**, at every place in the supply and from every first label: read
the result at the end, take positive fuel and the budget `p.nodes ds` or more. -/
theorem count_read (ι : Names) (k n : Nat) {budget : Nat} (hb : p.nodes ds ≤ budget) (v : Bool) :
    p.ways ds v =
      shares ((p.flat ds).worldFrom ι k) (occurrences bit v (searchAt (p.read.runFrom ds ι k) (n + 1) budget).answers) := by
  rw [ways_flat, runFrom_flat]
  exact Raw.count_read_from ι k (p.flat ds) n (p.nodes_flat ds ▸ hb) v

theorem run_flat (n budget : Nat) : searchAt (p.run ds) n budget = searchAt (p.flat ds).run n budget := by
  unfold run; rw [runFrom_flat]; exact Raw.runFrom_top _ n budget

/-- **From the program as it is**: split its open answers afterwards. -/
theorem count_halves (n : Nat) {budget : Nat} (hb : p.nodes ds ≤ budget) (v : Bool) :
    p.ways ds v = shares ((p.flat ds).world .top)
      (occurrences bit v ((searchAt (p.run ds) (n + 1) budget).answers.flatMap halves)) := by
  rw [ways_flat, run_flat]; exact Raw.count_halves (p.flat ds) n (p.nodes_flat ds ▸ hb) v

/-- **The bound leaves room for the open answers**: two more nodes for each. -/
theorem opens_nodes (n : Nat) {budget : Nat} (hb : p.nodes ds ≤ budget) :
    (searchAt (p.run ds) (n + 1) budget).nodes + 2 * opens (searchAt (p.run ds) (n + 1) budget).answers ≤ p.nodes ds := by
  rw [run_flat, nodes_flat]; exact Raw.opens_nodes (p.flat ds) n (p.nodes_flat ds ▸ hb)

end Cleap.REP56.Body

/-! ## The names of step REP40 -/

namespace Cleap.REP40.Call

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP36

/-- **The last demand** for step REP40's programs. -/
def read {Γ : Nat} (p : Call Γ) : Call Γ := .test p (.lit true) (.lit false)

variable (d : Src 0) (p : Call 0)

theorem read_outcomes : p.read.outcomes d nobody = p.outcomes d nobody := by
  rw [← outcomes_expand 0, ← outcomes_expand 0]; exact Src.read_outcomes (p.expand 0 d) nobody

theorem read_ways (v : Bool) : p.read.ways d v = p.ways d v := by unfold ways; rw [read_outcomes]

theorem read_world (s : Supply) : p.read.world d s = p.world d s := List.append_nil _

variable {d p}

/-- The demand adds no draw and no call. -/
theorem read_fresh (h : Fresh d p) : Fresh d p.read := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [show p.read.own = p.own from List.append_nil _]; exact h.2.1
  · rw [show p.read.calls = p.calls from List.append_nil _]; exact h.2.2

/-- **The bound of the old texts is enough**, at every fuel, if the labels are right. -/
theorem enough_read (h : Fresh d p) (n : Nat) {budget : Nat} (hb : p.nodes d ≤ budget) :
    (searchAt (p.read.run d) n budget).flags.budgetCut = false := by
  have e : REP36.need [] (p.expand (width d p) d).inner = p.nodes d := by
    rw [Src.inner_need]
    show REP36.nodes _ = _
    rw [REP35.Raw.nodes_erase, erase_expand]; exact (REP56.Body.nodes_flat _ _).symm
  refine takes_enough (N := p.nodes d) ?_ hb
  show Takes (REP31.test .true .false n (p.lift d .root n nobody)) [[]] _
  rw [← lift_expand def_width .root n p own_width, ← e]
  show Takes ((p.expand (width d p) d).read.lift _ n nobody) [[]] _
  rw [← Src.inner_lift]
  refine need_takes n _ (S := []) (O := []) (env := nobody)
    ⟨linked_nil _, (fun _ h => nomatch h), (fun x => x.elim0), (fun _ h => nomatch h)⟩ ?_
  have := fresh_expand h
  unfold Src.Fresh at this
  show ((p.expand (width d p) d).inner.draws.map Prod.fst).Nodup
  rwa [Src.inner_draws]

/-- **REP40's count for every program**: fresh labels, positive fuel and the budget `p.nodes d`. -/
theorem count_read (h : Fresh d p) (n : Nat) {budget : Nat} (hb : p.nodes d ≤ budget) (v : Bool) :
    p.ways d v = shares (p.world d .root) (occurrences bit v (searchAt (p.read.run d) (n + 1) budget).answers) := by
  rw [← read_ways, ← read_world]
  exact count_ways (read_fresh h) rfl (enough_read h (n + 1) hb) v

end Cleap.REP40.Call
