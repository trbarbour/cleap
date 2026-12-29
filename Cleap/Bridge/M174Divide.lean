import Cleap.Bridge.NegFind
import Cleap.Bridge.M20Linear

/-!
# Cleap.Bridge.M174Divide: each row divided by its common divisor before the search (step M174, a private study)

doc/TASK-LEAN-AFTER-1314.md M174; doc/reports/REPORT-M174.md. From `2000 * all + 1 ≤ 2000 * t` and `2000 * t ≤ 2000 * all + 1999` nothing follows in fractions, and in whole numbers they can't hold together. The search
finds that by a division by 2,000. It tries the divisors 2, 3, 4, … of one row after the other, and may try 1,000 in all. Here each row is divided by the common divisor of its coefficients first.

* `tight`: the divided row. `sol_tight`: **the same whole numbers satisfy it.**
* `gap_iff`: **the condition.** Two rows that bound one sum from above and from below, by any multiples `a` and `b` of it, hold together for some whole number exactly when the two rounded constants have a sum of at most 0. Nothing
  else about the rows matters: `tight_scale` (a row may be multiplied by any number) and `tight_rename` (the unknowns may come in any order).
* `lift`: a derivation from the divided rows as one from the request's own, with the divisions as its first lines. The kernel checks that one like any other, so nothing is claimed of it here.
* `Way`, `look`: the search with this preparation at once, or only where the command's own search has stopped. Both have the command's limits. `after_keeps`: the second way loses no answer.
* `answer`, `respond`: the command's fast way with that search. The request is read by the command's own program, and so is the table after a stop.

**No command, rule or table reads this module.**
-/

namespace Cleap.Bridge.M174Divide

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con Sol dot)
open Cleap.Bridge.M20Linear (gcds)
open Cleap.Bridge.M23Round (ceil Src Rule Line Derivation div_iff)
open Cleap.Bridge.M135Miss (Barrier)
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.NegFind (Found Why)
open Cleap.Bridge.M144Stops (Watch First Stage Reply within over after)

/-! ## One row -/

/-- The row divided by the common divisor of its coefficients, with the constant rounded up. A row that has none above 1 stays as it is. -/
def tight (c : Con) : Con := if gcds c.cs ≤ 1 then c else { c with cs := c.cs.map (· / (gcds c.cs : Int)), k := ceil c.k (gcds c.cs) }

theorem gcds_each : ∀ {cs : List Int}, ∀ c ∈ cs, (gcds cs : Int) ∣ c
  | c :: cs, d, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..)
    · exact Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)) (gcds_each d h)

/-- **The same whole numbers satisfy the divided row.** -/
theorem holds_tight (c : Con) (y : List Nat) : (tight c).holds y = c.holds y := by
  unfold tight
  split
  · rfl
  · rename_i hg
    unfold LeastPoint.Con.holds
    dsimp only
    rw [Diff.dot_div y (gcds_each (cs := c.cs)), decide_eq_decide]
    exact (div_iff (by omega) _ _).symm

theorem sol_tight {gs : List Con} {y : List Nat} : Sol (gs.map tight) y ↔ Sol gs y := by
  simp only [Sol, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, holds_tight]

/-! ## The condition -/

/-- **Two bounds of one number**, taken `a` and `b` times: at most, and at least. Some whole number fits exactly when the rounded constants have a sum of at most 0. -/
theorem gap_iff {a b : Nat} (ha : 0 < a) (hb : 0 < b) (k l : Int) : (∃ z : Int, a * z + k ≤ 0 ∧ -(b * z) + l ≤ 0) ↔ ceil k a + ceil l b ≤ 0 := by
  have e (z : Int) : -((b : Int) * z) = b * -z := (Int.mul_neg ..).symm
  have fits (z : Int) : (a * z + k ≤ 0 ∧ -(b * z) + l ≤ 0) ↔ (z + ceil k a ≤ 0 ∧ -z + ceil l b ≤ 0) := by rw [e, div_iff ha, div_iff hb]
  constructor
  · intro ⟨z, h⟩
    obtain ⟨h1, h2⟩ := (fits z).mp h
    omega
  · intro h
    refine ⟨-ceil k a, (fits _).mpr ⟨?_, ?_⟩⟩ <;> omega

/-- **In fractions the condition is weaker**: there `b * k + a * l ≤ 0` is enough. These are the bounds of the boxes, with one piece too many in 2,000. -/
theorem boxes_gap : ceil 1 2000 + ceil (-1999) 2000 = 1 ∧ (2000 : Int) * 1 + 2000 * -1999 ≤ 0 := by decide

theorem gcds_scale (m : Nat) : ∀ cs : List Int, gcds (cs.map ((m : Int) * ·)) = m * gcds cs
  | [] => rfl
  | c :: cs => by
    show Nat.gcd ((m : Int) * c).natAbs (gcds (cs.map _)) = m * Nat.gcd c.natAbs (gcds cs)
    rw [gcds_scale m cs, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

theorem map_one : ∀ cs : List Int, cs.map (· / ((1 : Nat) : Int)) = cs
  | [] => rfl
  | c :: cs => by rw [List.map_cons, map_one cs]; exact congrArg (· :: cs) (Int.ediv_one c)

/-- The divided row without the case for a divisor of 1. -/
theorem tight_eq {c : Con} (h : gcds c.cs ≠ 0) : tight c = { c with cs := c.cs.map (· / (gcds c.cs : Int)), k := ceil c.k (gcds c.cs) } := by
  unfold tight
  split
  · have h1 : gcds c.cs = 1 := by omega
    rw [h1, map_one]
    show c = { c with k := -((-c.k) / 1) }
    rw [Int.ediv_one, Int.neg_neg]
  · rfl

/-- A row taken `m` times. -/
def times (m : Nat) (c : Con) : Con := { c with cs := c.cs.map ((m : Int) * ·), k := m * c.k }

/-- **Scaling doesn't matter**: a row with an unknown, taken `m` times, is divided to the same row. -/
theorem tight_scale {m : Nat} (hm : 0 < m) {c : Con} (h : gcds c.cs ≠ 0) : tight (times m c) = tight c := by
  have hm' : (m : Int) ≠ 0 := by omega
  have e : gcds (times m c).cs = m * gcds c.cs := gcds_scale m c.cs
  rw [tight_eq (by rw [e]; exact Nat.mul_ne_zero (by omega) h), tight_eq h, e]
  simp only [times, List.map_map, Con.mk.injEq, true_and]
  refine ⟨List.map_congr_left fun x _ => ?_, ?_⟩
  · show (m : Int) * x / ((m * gcds c.cs : Nat) : Int) = _
    rw [Int.natCast_mul, Int.mul_ediv_mul_of_pos _ _ (by omega)]
  · show -(-((m : Int) * c.k) / ((m * gcds c.cs : Nat) : Int)) = -(-c.k / _)
    rw [Int.natCast_mul, ← Int.mul_neg, Int.mul_ediv_mul_of_pos _ _ (by omega)]

theorem gcds_perm {cs ds : List Int} (h : cs.Perm ds) : gcds cs = gcds ds := by
  induction h with
  | nil => rfl
  | cons c _ ih => exact congrArg (Nat.gcd c.natAbs) ih
  | swap c d cs => exact Nat.gcd_left_comm ..
  | trans _ _ h1 h2 => exact h1.trans h2

/-- The coefficients in another order of the unknowns: `p` says which old one stands at each place. -/
def rename (p : List Nat) (c : Con) : Con := { c with cs := p.map fun i => c.cs.getD i 0 }

theorem getD_range : ∀ cs : List Int, (List.range cs.length).map (fun i => cs.getD i 0) = cs := fun cs =>
  List.ext_getElem (by simp) fun i h1 h2 => by simp [h2]

/-- **Naming doesn't matter**: the unknowns in another order give the same row in that order. -/
theorem tight_rename {p : List Nat} {c : Con} (h : p.Perm (List.range c.cs.length)) : tight (rename p c) = rename p (tight c) := by
  have e : gcds (rename p c).cs = gcds c.cs := by
    show gcds (p.map _) = _
    rw [gcds_perm (h.map _), getD_range]
  unfold tight
  rw [e]
  split
  · rfl
  · simp only [rename, List.map_map, Con.mk.injEq, true_and, and_true]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c.cs[i]? <;> simp

/-! ## The evidence -/

/-- The rows that are divided, by their positions, and the lines that say so. -/
def divisions (gs : List Con) : List (Nat × Line) :=
  gs.zipIdx.filterMap fun (c, i) => if gcds c.cs ≤ 1 then none else some (i, ⟨.div (gcds c.cs) (.row i), ((tight c).cs, (tight c).k)⟩)

/-- A row of the divided system is a line now, if it was divided. The lines come after those. -/
def source (ds : List (Nat × Line)) : Src → Src
  | .row i => match ds.findIdx? (·.1 = i) with
    | some j => .line j
    | none => .row i
  | .line i => .line (ds.length + i)
  | .unknown j => .unknown j

def lifted (ds : List (Nat × Line)) : Rule → Rule
  | .sum ps => .sum (ps.map fun (m, s) => (m, source ds s))
  | .div d s => .div d (source ds s)

/-- **A derivation from the request's own rows.** Lines that the end doesn't need are left out. -/
def lift (gs : List Con) (D : Derivation) : Derivation :=
  let ds := divisions gs
  M30Bound.pruned ⟨ds.map (·.2) ++ D.lines.map fun l => { l with how := lifted ds l.how }, source ds D.last⟩

/-! ## The search -/

/-- When the rows are divided. -/
inductive Way where
  /-- Before the search. -/
  | first
  /-- After the command's own search has stopped at a limit, in a second one. -/
  | after
  deriving DecidableEq, Repr

/-- The search on the divided rows. -/
def divided (n : Nat) (gs : List Con) (lim : M92Joint.Limits) : Found × List Barrier :=
  match M144Stops.look n (gs.map tight) lim () with
  | (.no D, bs) => (.no (lift gs D), bs)
  | r => r

/-- **The search with that step**, never inlined, as in the command. Where no row has a common divisor it is the command's, once. -/
@[noinline] def look (way : Way) (n : Nat) (gs : List Con) (lim : M92Joint.Limits) : Unit → Found × List Barrier := fun _ =>
  if gs.all fun c => gcds c.cs ≤ 1 then M144Stops.look n gs lim () else
  match way with
  | .first => divided n gs lim
  | .after => match M144Stops.look n gs lim () with
    | (.stopped w, bs) => match divided n gs lim with
      | (.stopped _, _) => (.stopped w, bs)
      | r => r
    | r => r

/-- **No answer of the command's is lost, and no other reason is given, if its own search comes first.** -/
theorem after_keeps {n : Nat} {gs : List Con} {lim : M92Joint.Limits} (h : ∀ w, (M144Stops.look n gs lim ()).1 ≠ .stopped w) : look .after n gs lim () = M144Stops.look n gs lim () := by
  unfold look
  split
  · rfl
  · dsimp only
    split
    · rename_i w bs e
      exact absurd (congrArg Prod.fst e) (h w)
    · rfl

/-! ## The command's fast way -/

/-- `NegFind.answer`, word for word, but with `look` above. -/
def answer (way : Way) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM NegFind.Direct := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim) ← match ← stage .request (NegFind.problem a) with
    | .ok p => pure p
    | .error w => ended .request w
  let ((found, barriers), spent) ← stage .search do
    let r := look way p.names.length p.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .stopped why => ended .search (.stopped why) barriers
    | .no D =>
      check (watch .check)
      let some m ← check (NegFind.read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (NegFind.Direct.no p.names p.rows m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do NegFind.read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (NegFind.Direct.yes p.names us r)
  match ← check do NegFind.confirms? (← claim found) with
  | none => return found
  | some w => ended .check w

/-- `NegFind.respond` with `answer` above. -/
def respond (way : Way) (a : Asked) (lim : M92Joint.Limits := NegFind.commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := do
  after watch a (← NegFind.withShare part (answer way watch a lim).run)

end Cleap.Bridge.M174Divide
