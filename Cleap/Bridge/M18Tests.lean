import Cleap.Bridge.M12Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M14Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M18Reply

/-!
# Cleap.Bridge.M18Tests: what a second search may still claim (step M18)

doc/TASK-LEAN-AFTER-476.md M18; doc/reports/REPORT-M18.md. Tiny queries and supplied multipliers.
-/

open Cleap.Source (Env Tm Val Total)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (CertX Proposer pairProposer fmProposer pairTwo supplied)
open Cleap.Bridge.ValRule (ValCert libXV rsXV libXVChecker)
open Cleap.Bridge.LeastPoint (valueTreeSettled valueCons)
open Cleap.Bridge.M13Client Cleap.Bridge.M14Client Cleap.Bridge.M15Client
open Cleap.Bridge.M14Find
open Cleap.Bridge.M15Sum
open Cleap.Bridge.M18Reply

namespace Cleap.Bridge.M18Tests

/-! ## The searches -/

/-- The command's search, by root: `libXVChecker` is its table. -/
def old : RootSearch libXV := rsXV pairProposer [] pairTwo

theorem old_is : libXVChecker = { TableChecker.ofRootSearch old with name := "libXVChecker" } := rfl

/-- Step M14's sums of guards, as a search by root. It claims nothing. -/
def guardSums (Q : Fallback) : RootSearch libXV := (AbsCases.rsX (thenSum Q)).sum (nothing ValRule.libVal)

def enough : Budget := ⟨500, 500, 10 ^ 9⟩

def table (rs : List libXV.Root) (h : rs.Nodup := by decide) : Table libXV.Root := ⟨rs, h⟩

abbrev valueClash : libXV.Root := .inr .valueClash
abbrev guardsClash : libXV.Root := .inr .guardsClash
abbrev freeN : libXV.Root := .inl .freeN

/-- The two flags of a value reply. -/
def flags {L : RuleLib} (ck : TableChecker L) (tbl : Table L.Root) {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty} (ρ : Env Γ) (e : Tm Γ a)
    (v : Val a) : Bool × Bool := (ck.exactAt tbl ρ e v, ck.listExact tbl ρ e v)

/-! ## One language: step M14's retry (M18.1) -/

section OneLanguage

/-- **The empty table is an exact miss, and the retry loses the flag of its listing.** Asked for all rules or not, the status is the same.
`passes` and `join` keep the flag. -/
theorem empty_table :
    let tbl := table []
    let ρ := Inp.env pinned.input
    let e := pinned.negQuery.body
    let v : Val .nat := .ofNat 1
    let r := afterTable (elimSharp enough)
    flags libXVChecker tbl ρ e v = (true, true) ∧ flags r tbl ρ e v = (true, false) ∧
      [false, true].map (ruleStatusAt libXVChecker tbl ρ e v false) = [.noRule, .noRule] ∧
      [false, true].map (ruleStatusAt r tbl ρ e v false) = [.noRule, .noRule] ∧
      flags (passes "" [old, guardSums (elimSharp enough)]) tbl ρ e v = (true, true) ∧
      flags (join libXVChecker (sumsOnly (elimSharp enough))) tbl ρ e v = (true, true) := by decide +kernel

/-- **An inexact miss.** `round3` needs a sum of three guards. The retry finds it and calls its listing inexact, since it takes only the
first table's word for completeness. `passes` says the same here: `guardsClash` may apply as well. -/
theorem inexact_miss :
    let tbl := round3.negTable
    let ρ := Inp.env round3.input
    let e := round3.negQuery.body
    let v : Val .nat := .ofNat 5
    let c : libXV.Cert := .inl (.freeN 4 [1, 1, 1])
    ruleStatusAt libXVChecker tbl ρ e v false true = .noCertificate ⟨"libXVChecker", some [guardsClash, freeN]⟩ ∧
      ruleStatusAt (afterTable (elimSharp enough)) tbl ρ e v false true = .certified c (.inexact [c]) ∧
      ruleStatusAt (passes "" [old, guardSums (elimSharp enough)]) tbl ρ e v false true = .certified c (.inexact [c]) ∧
      ruleStatusAt (passes "" [old, guardSums (elimSharp enough)]) (table [freeN]) ρ e v false true = .certified c (.exact [c]) ∧
      ruleStatusAt (afterTable (elimSharp enough)) (table [freeN]) ρ e v false true = .certified c (.inexact [c]) := by decide +kernel

/-- **Supplied multipliers are a search like others**: they stay first, and a hint that doesn't check gives the next one its turn. -/
theorem hints :
    let tbl := round3H.negTable
    let ρ := Inp.env round3H.input
    let e := round3H.negQuery.body
    let v : Val .nat := .ofNat 5
    let go (h : List Int) := (passes "" [rsXV pairProposer [.freeN 4 h] pairTwo, guardSums (elimSharp enough)]).check tbl ρ e v
    go [2, 2, 2] = some (.inl (.freeN 4 [2, 2, 2])) ∧ go [1, 1, 0] = some (.inl (.freeN 4 [1, 1, 1])) := by decide +kernel

/-! ### A supplied checker that claims less -/

/-- `u + 1 ≤ w`, `w ≤ u`, and the result `a`: a cycle and a sum of two guards refute it, and with a value the sum of the equation's rows
passes too. -/
def loop : Tm [] .nat :=
  .let_ .free (.let_ .free (.let_ .free
    (.guard (.atom .le [(1, .there .here), (-1, .here)] 1)
      (.guard (.atom .le [(1, .here), (-1, .there .here)] 0) (.var (.there (.there .here)))))))

/-- A supplied function that knows `freeN` alone and says nothing of what it doesn't know. -/
def weak : TableChecker libXV :=
  .ofCheck (fun tbl ρ e v => (TableChecker.ofRootSearch old).check ⟨tbl.names.filter (· = freeN), tbl.nodup.filter _⟩ ρ e v)
    (fun h => ⟨(List.mem_filter.mp ((TableChecker.ofRootSearch old).sound h).1).1, ((TableChecker.ofRootSearch old).sound h).2⟩)
    (.unknown libXV)

def sum2 : libXV.Cert := .inl (.freeN 3 [1, 1])
def cycle : libXV.Cert := .inr (.guardsCycle 1 [0, 1])

/-- **Both orders with the weak checker.** The first one's certificate stays each time. The listing has both roots and is complete, on the
other's word, also where the weak one comes first. The retry keeps the weak checker's word, so its listing lacks a root and says so. -/
theorem weaker :
    let tbl := table [guardsClash, freeN]
    let v : Val .nat := .ofNat 1
    let st ck := ruleStatusAt ck tbl .nil loop v false true
    st libXVChecker = .certified cycle (.exact [cycle, sum2]) ∧ st weak = .certified sum2 (.inexact [sum2]) ∧
      st (join weak libXVChecker) = .certified sum2 (.exact [sum2, cycle]) ∧
      st (join libXVChecker weak) = .certified cycle (.exact [cycle, sum2]) ∧
      st (retry weak libXVChecker) = .certified sum2 (.inexact [sum2]) := by decide +kernel

/-- **At a miss** the weak checker's silence is a miss with nothing known. Joined with the command's checker the miss is certain. The
retry has the weak checker's word alone. -/
theorem weaker_miss :
    let ρ := Inp.env chased.input
    let e := chased.negQuery.body
    let st ck := ruleStatusAt ck chased.negTable ρ e (.ofNat 1) false true
    st weak = .noCertificate ⟨"a supplied checker", none⟩ ∧ st (join weak libXVChecker) = .noRule ∧ st (join libXVChecker weak) = .noRule ∧
      st (retry weak libXVChecker) = .noCertificate ⟨"a supplied checker, then sums", none⟩ := by
  decide +kernel

end OneLanguage

/-! ## A larger language: one checked sum for a value (M18.2) -/

section Larger

/-- The table with step M14's sums of guards and step M15's sums for a value. -/
def new (b : Budget) : TableChecker libS := withSums old [guardSums (elimSharp b)] [thenSum (elimSharp b)]

/-- The sum of `chased` at 1. -/
theorem chased_sum : valueSum.Adm [1, 1, 0, 1] (Inp.env chased.input) chased.negQuery.body (.ofNat 1 : Val .nat) := by
  show valueSumOk _ _ _ _ = true; decide +kernel

/-- **The old claim can't be carried over.** The table is exact there today, and no checker of the larger language that finds nothing may be,
however it is made. -/
theorem chased_naive :
    libXVChecker.exactAt chased.negTable (Inp.env chased.input) chased.negQuery.body (.ofNat 1 : Val .nat) = true ∧
    libXVChecker.listExact chased.negTable (Inp.env chased.input) chased.negQuery.body (.ofNat 1 : Val .nat) = true ∧
    ∀ ck : TableChecker libS, ck.check chased.negTable (Inp.env chased.input) chased.negQuery.body (.ofNat 1 : Val .nat) = none →
      ck.exactAt chased.negTable (Inp.env chased.input) chased.negQuery.body (.ofNat 1 : Val .nat) = false :=
  ⟨by decide +kernel, by decide +kernel, fun _ h => no_exact_miss (by decide) chased_sum h⟩

/-- **The same request in both languages**: "no rule applies" today; with a search the value is excluded; without one the reply can only be
"no certificate found", with `valueClash` named. -/
theorem chased_new :
    let st {L : RuleLib} [DecidableEq L.Root] (ck : TableChecker L) (tbl : Table L.Root) :=
      ruleStatusAt ck tbl (Inp.env chased.input) chased.negQuery.body (.ofNat 1) false true
    st libXVChecker chased.negTable = .noRule ∧
      st (new enough) chased.negTable = .certified (.inr [1, 1, 0, 1]) (.exact [.inr [1, 1, 0, 1]]) ∧
      st (withSums old [] []) chased.negTable = .noCertificate ⟨"the table, then sums", some [valueClash]⟩ := by decide +kernel

/-- **Where "no rule applies" stays**: the result isn't read (`pinnedSum`); the table hasn't `valueClash` (`pinnedOff`), though the sum
passes; numbers satisfy every row (`pinned` at 0). -/
theorem still_exact :
    let st (b : Budget) (q : NegQuery [] .nat) (tbl : Table libXV.Root) (n : Nat) := ruleStatusAt (new b) tbl .nil q.body (.ofNat n) false true
    [enough, ⟨0, 0, 0⟩].map (st · pinnedSum.negQuery pinnedSum.negTable 1) = [.noRule, .noRule] ∧
      [enough, ⟨0, 0, 0⟩].map (st · pinnedOff.negQuery pinnedOff.negTable 1) = [.noRule, .noRule] ∧
      [enough, ⟨0, 0, 0⟩].map (st · pinned.negQuery pinned.negTable 0) = [.noRule, .noRule] ∧
      valueSumOk (.nil : Env []) pinnedOff.negQuery.body (.ofNat 1) [1, 1, 0, 2] = true := by decide +kernel

/-- **The condition is about this value and this input.** `pinned` meets it at 0 and not at 1; `pinnedBy` at 1 for the public number 2 and
not for 1. The old condition holds of `chased` at 1, and the new one doesn't. -/
theorem precise :
    [0, 1].map (fun n => noSums (Inp.env pinned.input) pinned.negQuery.body (.ofNat n)) = [true, false] ∧
    [1, 2].map (fun k => noSums (Inp.env (pinnedBy.input k)) pinnedBy.negQuery.body (.ofNat 1)) = [false, true] ∧
    valueTreeSettled (Inp.env chased.input) chased.negQuery.body (.ofNat 1) = true ∧
    noSums (Inp.env chased.input) chased.negQuery.body (.ofNat 1) = false := by decide +kernel

/-- **A stop proves nothing.** With no budget both searches stop with the same words, at a value with a sum and at one with none. The status
tells them apart, and not by the stop. -/
theorem stop_says_nothing :
    let n (v : Nat) := notes (elimSharp ⟨0, 0, 0⟩) (Inp.env pinned.input) pinned.negQuery.body (.ofNat v)
    let st (v : Nat) := ruleStatusAt (new ⟨0, 0, 0⟩) pinned.negTable (Inp.env pinned.input) pinned.negQuery.body (.ofNat v) false true
    n 0 = n 1 ∧ n 1 = [.guards .twoRows, .value (.stopped .rows none 8 ⟨0, 0, 0⟩)] ∧
      st 0 = .noRule ∧ st 1 = .noCertificate ⟨"the table, then sums", some [valueClash]⟩ ∧
      valueSumOk (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1) [1, 1, 0, 2] = true := by decide +kernel

/-- **What a stop needs is for its next step only**: with the 8 rows allowed the search stops again, now for combinations. -/
theorem need_is_one_step :
    ((notes (elimSharp ⟨8, 0, 10 ^ 9⟩) (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1)).map fun
      | .value (.stopped l _ need _) => some (l, decide (0 < need))
      | _ => none) = [none, some (.combos, true)] := by decide +kernel

/-- **A sum for one value never answers a request for any**, and that request keeps its claim. -/
theorem any_result :
    (new enough).absent pinned.negTable (Inp.env pinned.input) pinned.negQuery.body = none ∧
    (new enough).absentExact pinned.negTable (Inp.env pinned.input) pinned.negQuery.body =
      libXVChecker.absentExact pinned.negTable (Inp.env pinned.input) pinned.negQuery.body ∧
    ((new enough).check pinned.negTable (Inp.env pinned.input) pinned.negQuery.body (.ofNat 1)).isSome = true := by decide +kernel

end Larger

/-! ## Certificates and listings (M18.3) -/

section Listings

def sum4 : List Int := [1, 1, 0, 0]

/-- **A later rule loses its turn if the sum goes into its rule**: with `valueClash` first, "this value is excluded" replaces the "no result"
of `freeN`. After the whole table the old certificate stays, in both orders, and the listing has both roots and is complete. -/
theorem turn :
    let v : Val .nat := .ofNat 1
    let t := table [valueClash, freeN]
    let t' := table [freeN, valueClash]
    let ck := withSums old [] [pairProposer]
    [t, t'].map (libXVChecker.check · .nil loop v) = [some sum2, some sum2] ∧
      [t, t'].map ((inRule old [pairProposer]).check · .nil loop v) = [some (.inr sum4), some (.inl sum2)] ∧
      libS.scope (.inr sum4) = .valueExcluded ∧ libS.scope (.inl sum2) = .noResult ∧
      ruleStatusAt ck t .nil loop v false true = .certified (.inl sum2) (.exact [.inr sum4, .inl sum2]) ∧
      ruleStatusAt ck t' .nil loop v false true = .certified (.inl sum2) (.exact [.inl sum2, .inr sum4]) ∧
      ruleStatusAt ck t .nil loop v false false = .certified (.inl sum2) .notAsked := by decide +kernel

/-- **A listing may be incomplete if it says so.** Today's listing of `freeN` alone is complete in today's language. In the larger one it is
allowed (the sum's root is missing, its flag off), and **no** checker may call it complete. -/
theorem incomplete_not_wrong :
    let v : Val .nat := .ofNat 1
    let t := table [valueClash, freeN]
    ruleStatusAt libXVChecker t .nil loop v false true = .certified sum2 (.exact [sum2]) ∧
      ruleStatusAt (withSums old [] []) t .nil loop v false true = .certified (.inl sum2) (.inexact [.inl sum2]) ∧
      ∀ ck : TableChecker libS, ck.listAll t .nil loop v = [.inl sum2] → ck.listExact t .nil loop v = false := by
  refine ⟨by decide +kernel, by decide +kernel, fun ck h => no_exact_listing (c := sum4) (by decide) ?_ ?_⟩
  · show valueSumOk _ _ _ _ = true; decide +kernel
  · rw [h]; exact show ¬ (valueClash ∈ [freeN]) by decide

/-- **A complete listing needs no exact search for a root that it has.** `round3`'s three guards are too many for `freeN` to be exact, and it
is listed. The table's own flag is off all the same. -/
theorem listed_is_enough :
    let ρ := Inp.env round3H.input
    let e := round3H.negQuery.body
    let v : Val .nat := .ofNat 5
    let s : RootSearch libXV := rsXV pairProposer [.freeN 4 [1, 1, 1]] pairTwo
    flags (TableChecker.ofRootSearch s) (table [freeN]) ρ e v = (false, false) ∧
      flags (passes "" [s]) (table [freeN]) ρ e v = (false, true) := by decide +kernel

end Listings

/-! ## Beside steps M14 and M15 -/

section Beside

/-- **The same answers as step M14 after the table**, for "no result": found in pairs, by a rule before `freeN`, by elimination, and not at
all. -/
theorem as_M14 :
    let go (q : NegQuery [] .nat) (tbl : Table libXV.Root) :=
      decide ((new enough).absent tbl .nil q.body = ((afterTable (elimSharp enough)).absent tbl .nil q.body).map .inl)
    [go M12Client.gapSum.negQuery M12Client.gapSum.negTable, go both.negQuery both.negTable, go round3.negQuery round3.negTable,
      go control.negQuery control.negTable, go pinned.negQuery pinned.negTable] = List.replicate 5 true := by decide +kernel

/-- **And as step M15 beside the reply**, for a value: the same multipliers where the table is open, and the same silence. -/
theorem as_M15 :
    let Ps := [thenSum (elimSharp enough)]
    let go (q : NegQuery [] .nat) (tbl : Table libXV.Root) (n : Nat) :=
      let v : Val .nat := .ofNat n
      let sum? : Option libS.Cert → Option (List Int)
        | some (.inr ls) => some ls
        | _ => none
      let a := (after Ps tbl .nil q.body v (ruleStatusAt libXVChecker tbl .nil q.body v false false)).multipliers?
      (a, decide (sum? ((withSums old [] Ps).check tbl .nil q.body v) = a))
    [go pinned.negQuery pinned.negTable 1, go pinned.negQuery pinned.negTable 0, go chased.negQuery chased.negTable 1,
      go pinnedCap.negQuery pinnedCap.negTable 5, go pinnedOff.negQuery pinnedOff.negTable 1, go pinnedSum.negQuery pinnedSum.negTable 1] =
    [(some [1, 1, 0, 2], true), (none, true), (some [1, 1, 0, 1], true), (none, true), (none, true), (none, true)] := by decide +kernel

end Beside

/-! ## Limits beside the status (M18.4) -/

/-- **Notes are read by nobody who reads the status**: with other notes the status is the same, by its type. -/
theorem notes_apart {S : Type} (s : S) (n n' : List Note) : (Noted.mk s n).status = (Noted.mk s n').status := rfl

/--
info: unanswered: no certificate found
search: sums of guards: refuted by the multipliers [1, 1], from the search in pairs
search: sums for the value: undecided: no pair, and the elimination stopped before the first step, since it needs 7 rows at one time
-/
#guard_msgs in
#eval IO.println ((Noted.mk "unanswered: no certificate found" [.guards (answer noFallback 3 [⟨[0, 1, -1], some 1, .le⟩, ⟨[0, -1, 1], some 0, .le⟩]),
  .value (.stopped .rows none 7 ⟨0, 0, 0⟩)]).render id)

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M18Reply.retry_status' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M18Reply.retry_status
/-- info: 'Cleap.Bridge.M18Reply.retry_any_status' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M18Reply.retry_any_status
/-- info: 'Cleap.Bridge.M18Reply.miss_hides_listing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M18Reply.miss_hides_listing
/-- info: 'Cleap.Bridge.M18Reply.no_absent_at_exact_miss' does not depend on any axioms -/
#guard_msgs in
#print axioms M18Reply.no_absent_at_exact_miss
/-- info: 'Cleap.Bridge.M18Reply.passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.passes
/-- info: 'Cleap.Bridge.M18Reply.passes_miss_flags' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.passes_miss_flags
/-- info: 'Cleap.Bridge.M18Reply.join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.join
/-- info: 'Cleap.Bridge.M18Reply.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.lift
/-- info: 'Cleap.Bridge.M18Reply.lift_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.lift_exact
/-- info: 'Cleap.Bridge.M18Reply.no_exact_miss' does not depend on any axioms -/
#guard_msgs in
#print axioms M18Reply.no_exact_miss
/-- info: 'Cleap.Bridge.M18Reply.no_exact_listing' does not depend on any axioms -/
#guard_msgs in
#print axioms M18Reply.no_exact_listing
/-- info: 'Cleap.Bridge.M18Reply.noSums_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.noSums_settled
/-- info: 'Cleap.Bridge.M18Reply.withSums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.withSums
/-- info: 'Cleap.Bridge.M18Reply.withSums_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.withSums_keep
/-- info: 'Cleap.Bridge.M18Reply.withSums_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.withSums_exact
/-- info: 'Cleap.Bridge.M18Reply.inRule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M18Reply.inRule

end Cleap.Bridge.M18Tests
