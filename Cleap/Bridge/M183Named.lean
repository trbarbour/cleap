import Cleap.Bridge.M171Change
import Cleap.Bridge.M172Fixed

/-!
# Cleap.Bridge.M183Named: a second change under a first one, where the query names its sums (step M183, an experiment)

doc/TASK-LEAN-AFTER-1379.md M183; doc/reports/REPORT-M183.md. In step M172 the user names one change, input `j` to `b`, and asks how input `i` has to change then. That reads plain lists of guards only. Here the rows are step M171's, so a query may name
its sums and use a name or an input several times. **The statement is step M172's** (`Given.Means`): it is about the request in which input `j` is `b`, and it says so.

* `given?`, `given_ok`: step M171's answer after the first change.
* `reentered`: the same answer holds for every request that reads as today's with `b` in it. So writing the request again gives nothing else.
* `either_first`: the rows for `b` and `m` are the same, whichever of the two inputs was opened.
* `idle`, `idle_first`: an input that cancels out in every guard. As the first change it leaves the answers as they are, and as the second it is of no use.

No order between two pairs of changes is defined here, and a larger first change needn't make the second smaller. No rule, table or command uses this.
-/

namespace Cleap.Bridge.M183Named

open Cleap.Source (Ctx Tm Env Total Derives)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M163Any (anyRows)
open Cleap.Bridge.M163Plan (eval)
open Cleap.Bridge.M167Repair (Answer Works isNumber)
open Cleap.Bridge.M171Change (openRows openRows_put fixCon answer? answer_ok)
open Cleap.Bridge.M172Fixed (Given)
open Cleap.Bridge.NegFind.Change (putN reads_put)

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side} {f : M167Repair.Found} {a : Answer} {g : Given}

inductive Withheld where
  /-- The same input twice, or the first isn't a number. -/
  | first
  | second (w : M171Change.Withheld)
  deriving DecidableEq, Repr

/-- **The answer.** -/
def given? (ns : Nums Γ) (e : Tm Γ .nat) (g : Given) (i : Nat) (side : Side) (f : M167Repair.Found) : Except Withheld Answer :=
  if i ≠ g.j ∧ isNumber Γ g.j = true then (answer? (putN ns g.j g.b) e i side f).mapError .second else .error .first

theorem given_split (ha : given? ns e g i side f = .ok a) : i ≠ g.j ∧ isNumber Γ g.j = true ∧ answer? (putN ns g.j g.b) e i side f = .ok a := by
  unfold given? at ha
  split at ha
  · rename_i hg
    cases hr : answer? (putN ns g.j g.b) e i side f with
    | error => rw [hr] at ha; cases ha
    | ok a' => rw [hr] at ha; cases ha; exact ⟨hg.1, hg.2, rfl⟩
  · cases ha

/-- **What it says holds**, about the query's own term and today's inputs with input `j` at `b`. -/
theorem given_ok (h : Reads ρ ns) (ha : given? ns e g i side f = .ok a) : g.Means ρ e i side a :=
  let ⟨h1, h2, hr⟩ := given_split ha
  ⟨h1, h2, answer_ok (reads_put h g.j g.b) hr⟩

/-- The same from the reading of the request that the plain reply has too. -/
theorem given_reading {input : NegTable.Inp Γ} (h : NegFind.Reading input (.any : M33First.Ask .nat) ns none) (ha : given? ns e g i side f = .ok a) : g.Means (NegTable.Inp.env input) e i side a :=
  given_ok h.inputs ha

/-- **Written again**: for any request whose inputs read as today's with `b` for input `j`, the same evidence gives step M171's answer, and that is the same answer. -/
theorem reentered {ρ' : Env Γ} (h : Reads ρ' (putN ns g.j g.b)) (ha : given? ns e g i side f = .ok a) : answer? (putN ns g.j g.b) e i side f = .ok a ∧ a.Means ρ' e i side :=
  let ⟨_, _, hr⟩ := given_split ha
  ⟨hr, answer_ok h hr⟩

/-! ## The two changes in either order -/

theorem putN_comm : ∀ {Γ : Ctx} (ns : Nums Γ) {i j : Nat} (m b : Nat), i ≠ j → putN (putN ns j b) i m = putN (putN ns i m) j b
  | [], .nil, _, _, _, _, _ => rfl
  | _ :: _, .cons _ _, 0, 0, _, _, h => absurd rfl h
  | a :: _, .cons _ _, 0, _ + 1, _, _, _ => by cases a <;> rfl
  | a :: _, .cons _ _, _ + 1, 0, _, _, _ => by cases a <;> rfl
  | a :: _, .cons n ns, i + 1, j + 1, m, b, h => by cases a <;> exact congrArg (Nums.cons n) (putN_comm ns m b fun e => h (congrArg (· + 1) e))

/-- **The rows for the pair don't depend on which input was opened**, however often a name or an input is used. -/
theorem either_first {j : Nat} (h : i ≠ j) (m b : Nat) :
    ((openRows (putN ns j b) e i).map fun s => (s.1 - 1, s.2.map (fixCon (s.1 - 1) m))) = (openRows (putN ns i m) e j).map fun s => (s.1 - 1, s.2.map (fixCon (s.1 - 1) b)) := by
  rw [← openRows_put, ← openRows_put, putN_comm ns m b h]

/-! ## An input that cancels out -/

/-- Input `j` isn't in the rows any more: its coefficient is 0 in each. `p` is its place, the last of the unknowns. -/
def idle (ns : Nums Γ) (e : Tm Γ .nat) (j : Nat) : Bool := match openRows ns e j with
  | some (p + 1, gs) => gs.all fun c => c.cs.getD p 0 == 0
  | _ => false

theorem fix_idle {p : Nat} (m b : Nat) {c : Con} (h : (c.cs.getD p 0 == 0) = true) : fixCon p m c = fixCon p b c := by
  have h : c.cs.getD p 0 = 0 := eq_of_beq h
  unfold fixCon
  rw [h, Int.zero_mul, Int.zero_mul]

/-- **A first change of such an input changes nothing**: every number of it gives the same rows. -/
theorem idle_first {j : Nat} (h : idle ns e j = true) (m b : Nat) : anyRows (putN ns j m) e = anyRows (putN ns j b) e := by
  rw [openRows_put, openRows_put]
  unfold idle at h
  split at h
  · rename_i p gs hr
    rw [hr]
    refine congrArg (fun x => some (p, x)) (List.map_congr_left fun c hc => fix_idle m b (List.all_eq_true.mp h c hc))
  · cases h

/-! ## The first change alone -/

/-- Whether the private numbers `us` are a plan with both changes. -/
def shows (ns : Nums Γ) (e : Tm Γ .nat) (g : Given) (i m : Nat) (us : List Nat) : Bool := (eval us (M163Any.inputs (putN (putN ns g.j g.b) i m)) e).isSome

theorem shows_ok {input : NegTable.Inp Γ} {m : Nat} {us : List Nat} (h : NegFind.Reading input (.any : M33First.Ask .nat) ns none) (hs : shows ns e g i m us = true) :
    g.At (NegTable.Inp.env input) e i m := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨v, h3, h4⟩ := M163Plan.eval_at us _ e (M163Any.gives (reads_put (reads_put h.inputs g.j g.b) i m)) hr
  exact ⟨v, M163Plan.total_of_num? h3, h4.derives⟩

end Cleap.Bridge.M183Named
