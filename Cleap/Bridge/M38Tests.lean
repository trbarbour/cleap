import Cleap.Bridge.M13Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M23Tests
import Cleap.Bridge.M30Tests
import Cleap.Bridge.M33Tests
import Cleap.Bridge.M38Client
import Cleap.Bridge.M38Rule

/-!
# Cleap.Bridge.M38Tests: rounding derivations as certificates of the command's kind (step M38)

doc/TASK-LEAN-AFTER-625.md M38; doc/reports/REPORT-M38.md. The requests come from public commands. Lean's kernel runs every check, and the finder where it is used.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.AbsCases (checkX)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M23Client Cleap.Bridge.M38Client Cleap.Bridge.M13Client
open Cleap.Bridge.M23Round (Derivation Src Rule)
open Cleap.Bridge.M38Rule

namespace Cleap.Bridge.M38Tests

/-- The command's library with the new rules. -/
abbrev lib : RuleLib := libXV.sum libRound

instance : DecidableEq lib.Cert := inferInstanceAs (DecidableEq (libXV.Cert ⊕ Cert))
instance : DecidableEq lib.Root := inferInstanceAs (DecidableEq (libXV.Root ⊕ Root))
instance : DecidableEq libRound.Cert := inferInstanceAs (DecidableEq Cert)
instance : DecidableEq libRound.Root := inferInstanceAs (DecidableEq Root)

/-- Both rules, the one for the guards first. -/
def rounding : Table libRound.Root := ⟨[Root.guards, Root.value], by decide⟩
def onlyValue : Table libRound.Root := ⟨[Root.value], by decide⟩

/-- A query's own checker with step M30's finder after it. -/
def withBound (ck : TableChecker libXV) : TableChecker lib := beside ck (.ofRootSearch (search fun _ => bound {}))

/-- The same with a finder that always stops. -/
def withNone (ck : TableChecker libXV) : TableChecker lib := beside ck (.ofRootSearch (search fun _ _ _ => .stopped .closed))

local notation "tight!" => tight.negQuery.body
local notation "loose!" => loose.negQuery.body
local notation "odd!" => oddRest.negQuery.body
local notation "rest!" => restOf.negQuery.body
local notation "tightT" => add tight.negTable rounding
local notation "looseT" => add loose.negTable rounding
local notation "oddT" => add oddRest.negTable rounding
local notation "restT" => add restOf.negTable rounding

/-! ## Step M30's example, on the command's own request -/

/-- **It is that request**: the query of the public commands has the rows of `E:669`. (Its term says `a + a` for `2a`.) -/
theorem same_rows : LeastPoint.system (SumFibre.numIx .nil) 0 tight! = LeastPoint.system (SumFibre.numIx .nil) 0 (M21Client.query 3 M30Tests.e669) := by decide +kernel

/-- What step M30 found for it. -/
def D669 : Derivation := ⟨[⟨.sum [(1, .row 2), (1, .unknown 0)], ([0, -2, 2], -3)⟩, ⟨.div 2 (.line 0), ([0, -1, 1], -1)⟩,
  ⟨.sum [(1, .unknown 0), (2, .line 1), (1, .row 3)], ([0, 0, 0], 1)⟩], .line 2⟩

/-- **Multipliers miss it**: whatever they are, the command's rule `freeN` refuses them. -/
theorem no_multipliers (ls : List Int) : checkX (.freeN 3 ls) .nil tight! = false :=
  M33First.elimAny_ended (ρ := .nil) (e := tight!) (b := M33Tests.limitsE) (q := .any) (M33Tests.miss_of_shown (by decide +kernel)) ls

theorem tight_ok : refusalAny? tightT .nil tight! (.guards D669) = none := by decide +kernel

/-- **No result, for the original request**, from the evidence alone. The premise of `excl_of_confirm` is this check, and there is no other. -/
theorem tight_none : Excl (Inp.env tight.input) tight! := excl_of_confirm tight_ok

/-- **The same as an answer of the command's type**, with the status that a user reads. -/
theorem tight_answer : (absentAnswer (withNone tight.negChecker) (req := Request.any tight.input) tight_ok runT).outcome.status = .absent (.inr (.guards D669)) :=
  absentAnswer_status _ _ ((Inp.total_iff _).mpr trivial)

/-- **The command today, and with the rule beside its own.** Its table is undecided. With step M30's finder after it, the reply has the derivation. -/
theorem tight_replies :
    (tight.replyAny (Request.any tight.input) runT).outcome.status = .noCertificate ⟨"libXVChecker", some [.inr .guardsClash, .inl .freeN]⟩ ∧
    (replyAny (withBound tight.negChecker) tight.negQuery tightT (Request.any tight.input) runT tight.witness?).outcome.status = .absent (.inr (.guards D669)) := by
  decide +kernel

/-! ## A requested value -/

/-- What the equation adds: `oddRest` has results, and 0 is none of them. The derivation is that of step M23. -/
def D0 : Derivation := M23Tests.even

theorem odd_ok : refusal? oddT .nil odd! (.ofNat 0) (.value D0) = none := by decide +kernel

/-- **0 is no result of the original request, and no sum shows it.** That 0 is total is the second premise. -/
theorem odd_zero : ¬ Derives (Inp.env oddRest.input) odd! (.ofNat 0) ∧ ∀ ls, M15Sum.valueSumOk .nil odd! (.ofNat 0) ls = false :=
  ⟨excluded_of_confirm odd_ok (Total.ofNat 0), M23Tests.odd_zero.2.1⟩

/-- An answer of the command's type, through step M19's own statement. -/
theorem odd_answer : ((Enabled.of_confirm odd_ok).answer (withNone oddRest.negChecker) (req := Request.value oddRest.input (.ofNat 0)) rfl
    (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport oddRest.ctx oddRest.L)).outcome.status = .certified (.inr (.value D0)) .notAsked :=
  M19Cert.Enabled.answer_status _ _ _ trivial

/-- **The two scopes stay apart.** Evidence with the equation is refused for "is there any result?", and a table can have one rule without the other. -/
theorem scopes : refusalAny? oddT .nil odd! (.value D0) = some .oneValue ∧
    refusal? oddT .nil odd! (.ofNat 0) (.guards D0) = some (.check (.line 0 (.noRow 3))) ∧
    refusal? (add tight.negTable onlyValue) .nil tight! (.ofNat 0) (.guards D669) = some (.notEnabled .guards) ∧
    refusal? (add tight.negTable onlyValue) .nil tight! (.ofNat 0) (.value D669) = none := by decide +kernel

/-- **The last case can be stated as the stronger rule**, since it names no row of the equation. -/
theorem stronger : (Cert.guards D669).ok .nil tight! (.ofNat 0) = true := guards_of_value (by decide +kernel) (by decide +kernel)

/-! ## One change at a time

Each line changes one thing, for the evidence about the guards and for that about a value. The answer is the place and the reason. -/

/-- `D669` and `D0` with their row reference, divisor or source of a row given. -/
def about (row : Src) (d : Nat) (other : Src) : Derivation :=
  ⟨[⟨.sum [(1, row), (1, other)], ([0, -2, 2], -3)⟩, ⟨.div d (.line 0), ([0, -1, 1], -1)⟩,
    ⟨.sum [(1, .unknown 0), (2, .line 1), (1, .row 3)], ([0, 0, 0], 1)⟩], .line 2⟩

def about0 (row : Src) (d : Nat) (other : Src) : Derivation :=
  ⟨[⟨.sum [(1, other), (1, row)], ([2, 2, 0], -7)⟩, ⟨.div d (.line 0), ([1, 1, 0], -3)⟩, ⟨.sum [(1, .row 2), (1, .row 1)], ([-2, -2, 0], 7)⟩,
    ⟨.div 2 (.line 2), ([-1, -1, 0], 4)⟩, ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0, 0], 1)⟩], .line 4⟩

theorem unchanged : about (.row 2) 2 (.unknown 0) = D669 ∧ about0 (.row 0) 2 (.row 3) = D0 := by decide

/-- **The row**: another guard, a row that isn't there, and the line itself. -/
theorem other_row :
    [Src.row 1, .row 5, .line 0].map (fun s => refusalAny? tightT .nil tight! (.guards (about s 2 (.unknown 0)))) =
      [some (.check (.line 0 (.differs ([1, -1, 0], -3)))), some (.check (.line 0 (.noRow 5))), some (.check (.line 0 (.notEarlier 0)))] ∧
    [Src.row 1, .row 4, .line 0].map (fun s => refusal? oddT .nil odd! (.ofNat 0) (.value (about0 s 2 (.row 3)))) =
      [some (.check (.line 0 (.differs ([-2, -2, -2], 7)))), some (.check (.line 0 (.noRow 4))), some (.check (.line 0 (.notEarlier 0)))] := by decide +kernel

/-- **The divisor**: 1, 0, and one that doesn't divide the coefficients. -/
theorem other_divisor :
    [1, 0, 3].map (fun d => refusalAny? tightT .nil tight! (.guards (about (.row 2) d (.unknown 0)))) =
      [some (.check (.line 1 (.differs ([0, -2, 2], -3)))), some (.check (.line 1 .byZero)), some (.check (.line 1 (.remainder 1 (-2))))] ∧
    [1, 0, 3].map (fun d => refusal? oddT .nil odd! (.ofNat 0) (.value (about0 (.row 0) d (.row 3)))) =
      [some (.check (.line 1 (.differs ([2, 2, 0], -7)))), some (.check (.line 1 .byZero)), some (.check (.line 1 (.remainder 0 2)))] := by decide +kernel

/-- **Where a row comes from**: an unknown that isn't there, another unknown, and the other row of the equation. -/
theorem other_source_of_row :
    [Src.unknown 3, .unknown 1].map (fun s => refusalAny? tightT .nil tight! (.guards (about (.row 2) 2 s))) =
      [some (.check (.line 0 (.noUnknown 3))), some (.check (.line 0 (.differs ([1, -3, 2], -3))))] ∧
    [Src.unknown 3, .row 2].map (fun s => refusal? oddT .nil odd! (.ofNat 0) (.value (about0 (.row 0) 2 s))) =
      [some (.check (.line 0 (.noUnknown 3))), some (.check (.line 0 (.differs ([2, 2, 2], -7))))] := by decide +kernel

/-- **The requested value.** 1 is a result. 2 isn't, and the derivation for 0 is refused there all the same: it is about its own value. Evidence about the guards holds for each. -/
theorem other_value :
    [0, 1, 2].map (fun n => refusal? oddT .nil odd! (.ofNat n) (.value D0)) =
      [none, some (.check (.line 0 (.differs ([2, 2, 0], -6)))), some (.check (.line 0 (.differs ([2, 2, 0], -5))))] ∧
    [0, 1, 2].map (fun n => refusal? tightT .nil tight! (.ofNat n) (.guards D669)) = [none, none, none] := by decide +kernel

/-- **The source program**: 4 for 3 in one guard. -/
theorem other_program : refusalAny? looseT .nil loose! (.guards D669) = some (.check (.line 0 (.differs ([0, -2, 2], -4)))) := by decide +kernel

/-- **The public input**: with 8 for 7 the value 0 is a result, by `u + v = 4`. -/
theorem other_input : [7, 8].map (fun k => refusal? restT (Inp.env (restOf.input k)) rest! (.ofNat 0) (.value D0)) =
    [none, some (.check (.line 0 (.differs ([2, 2, 0], -8))))] := by decide +kernel

/-- **Where the changed request has a result, no evidence at all passes**, of either rule. -/
theorem nothing_passes (c : Cert) :
    (∃ r, refusalAny? looseT (Inp.env loose.input) loose! c = some r) ∧ (∃ r, refusal? oddT (Inp.env oddRest.input) odd! (.ofNat 1) c = some r) ∧
      ∃ r, refusal? restT (Inp.env (restOf.input 8)) rest! (.ofNat 0) c = some r := by
  refine ⟨Option.isSome_iff_exists.mp ?_, Option.isSome_iff_exists.mp ?_, Option.isSome_iff_exists.mp ?_⟩
  · exact refusalAny?_of_derives (Total.ofNat 0) (M33First.reaches_yes (q := .value (.ofNat 0) (Total.ofNat 0)) (us := [4, 2, 0]) (by decide +kernel)) c
  · exact refusal?_of_derives (Total.ofNat 1) (M33First.reaches_yes (q := .value (.ofNat 1) (Total.ofNat 1)) (us := [1, 0, 3]) (by decide +kernel)) c
  · exact refusal?_of_derives (Total.ofNat 0) (M33First.reaches_yes (q := .value (.ofNat 0) (Total.ofNat 0)) (us := [0, 0, 4]) (by decide +kernel)) c

/-! ## The premises -/

/-- **A value has to be total.** The undefined value is a result of every term, and the check of the evidence doesn't see it: for `tight` both kinds pass there. -/
theorem total_needed : (Cert.guards D669).ok .nil tight! .bot = true ∧ (Cert.value D669).ok .nil tight! .bot = true ∧ Derives .nil tight! .bot :=
  ⟨by decide +kernel, by decide +kernel, .bot⟩

/-- **The input needn't be total.** For an undefined `k` the check reads 0 in the rows, and no result has a guard with an undefined number, so what passes is true there too. The
command itself answers only at total inputs. -/
theorem input_undefined : refusal? restT (.cons .bot .nil) rest! (.ofNat 1) (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], 1)⟩], .line 0⟩) = none ∧
    ¬ Derives (.cons .bot .nil) rest! (.ofNat 1) :=
  have h : refusal? restT (.cons .bot .nil) rest! (.ofNat 1) (.value ⟨[⟨.sum [(1, .row 0), (1, .row 3)], ([2, 2, 0], 1)⟩], .line 0⟩) = none := by decide +kernel
  ⟨h, excluded_of_confirm h (Total.ofNat 1)⟩

/-- `x ≤ 3`, and then the sum of `x` and a term that fails. -/
def hidden : Tm [] .nat := .let_ .free (.guard (.atom .le [(1, .here)] (-3)) (.let_ .failed (.var .here)))

/-- **The rows may say less than the term.** This one has no result, and its rows have a solution. The finder's point is then no result of the term. It does show that no derivation
passes, and that is all that an exact miss says. -/
theorem rows_say_less : Excl .nil hidden ∧ M30Tests.point? (M30Bound.seek {} .nil hidden).1 = some [0] ∧
    ruleStatusAt (.ofRootSearch (search fun _ => bound {})) rounding .nil hidden (.ofNat 0) false false = .noRule ∧ ∀ c : Cert, c.ok .nil hidden (.ofNat 0) = false := by
  have hx : [Root.guards, Root.value].all (Root.settled (fun _ => bound {}) .nil hidden (.ofNat 0)) = true ∧
      [Root.guards, Root.value].all (fun r => (Root.found (fun _ => bound {}) .nil hidden (.ofNat 0) r).isNone) = true := by decide +kernel
  refine ⟨?_, by decide +kernel, by decide +kernel, fun c => ?_⟩
  · intro v hv hd
    obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
    rcases Derives.guard_iff.mp hd with rfl | ⟨-, hd⟩
    · exact hv.ne_bot rfl
    · obtain ⟨w, hw, hd⟩ := Derives.let_iff.mp hd
      cases hw
      cases hd with
      | bot => exact hv.ne_bot rfl
      | var h => cases h; exact hv.ne_bot rfl
  · have hr : c.root ∈ [Root.guards, Root.value] := by
      cases c with
      | guards => exact .head _
      | value => exact .tail _ (.head _)
    exact Bool.eq_false_iff.mpr ((search fun _ => bound {}).find_exact (r := c.root) (List.all_eq_true.mp hx.1 _ hr)
      (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx.2 _ hr)) c rfl)

/-! ## What stays -/

/-- **A certificate of the command stays the reply**, here from multipliers that its table was given, though the new finder has a derivation too. With no new rule in the table
the claims stay as well. -/
theorem old_first :
    (replyAny (withBound round3H.negChecker) round3H.negQuery (add round3H.negTable rounding) (Request.any round3H.input) run3H round3H.witness?).outcome.status =
      .absent (.inl (.inl (.freeN 4 [1, 1, 1]))) ∧
    (round3H.replyAny (Request.any round3H.input) run3H).outcome.status = .absent (.inl (.freeN 4 [1, 1, 1])) ∧
    ((TableChecker.ofRootSearch (search fun _ => bound {})).absent rounding .nil round3H.negQuery.body).isSome = true := by decide +kernel

/-- **What the command may still say at a miss.** Where the table has "no rule applies" today: with a finder that has a point, that stays (`pinnedSum` at 1); with one that has
a derivation, the value is excluded instead (`chased` at 1); with one that stops, the reply names the new rules as open, and no others. -/
theorem misses :
    let old (q : NegQuery [] .nat) (t : Table libXV.Root) (n : Nat) := ruleStatusAt ValRule.libXVChecker t .nil q.body (.ofNat n) false false
    let new (ck : TableChecker lib) (q : NegQuery [] .nat) (t : Table libXV.Root) (n : Nat) := ruleStatusAt ck (add t rounding) .nil q.body (.ofNat n) false false
    let stop : Status lib.Cert lib.Root := .noCertificate ⟨"libXVChecker, then rounding derivations", some [.inr .guards, .inr .value]⟩
    old M15Client.pinnedSum.negQuery M15Client.pinnedSum.negTable 1 = .noRule ∧ old M15Client.chased.negQuery M15Client.chased.negTable 1 = .noRule ∧
    new (withBound ValRule.libXVChecker) M15Client.pinnedSum.negQuery M15Client.pinnedSum.negTable 1 = .noRule ∧
    new (withBound ValRule.libXVChecker) M15Client.chased.negQuery M15Client.chased.negTable 1 =
      .certified (.inr (.value ⟨[⟨.sum [(1, .row 1), (1, .row 0), (1, .row 3)], ([0, 0, 0], 1)⟩], .line 0⟩)) .notAsked ∧
    new (withNone ValRule.libXVChecker) M15Client.pinnedSum.negQuery M15Client.pinnedSum.negTable 1 = stop ∧
    new (withNone ValRule.libXVChecker) M15Client.chased.negQuery M15Client.chased.negTable 1 = stop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Without the new rules in its table a query has its old status**, for every value and every request, by `beside_off`. -/
theorem same_without (v : Val .nat) (direct asked : Bool) :
    ruleStatusAt (withBound tight.negChecker) (add tight.negTable noRules) .nil tight! v direct asked =
      widen "libXVChecker, then rounding derivations" (ruleStatusAt tight.negChecker tight.negTable .nil tight! v direct asked) := beside_off direct asked

/-- **The finder isn't trusted.** Handed a derivation with a wrong constant, or one of another request, the search finds nothing, claims nothing, and the old reply stays. -/
theorem wrong_finder :
    let wrong : Derivation := { D669 with lines := D669.lines.set 1 ⟨.div 2 (.line 0), ([0, -1, 1], 0)⟩ }
    [wrong, D0].map (fun D => ruleStatusAt (beside tight.negChecker (.ofRootSearch (search fun _ => given D))) tightT .nil tight! (.ofNat 0) false false) =
      List.replicate 2 (.noCertificate ⟨"libXVChecker, then rounding derivations", some [.inl (.inr .guardsClash), .inl (.inr .valueClash), .inl (.inl .freeN), .inr .guards, .inr .value]⟩) := by
  decide +kernel

/-! ## What the public commands read

Both commands know the command's library by name. So neither takes an answer over the larger one, though it is an answer of their own type. -/

/-- error: #logic_neg_show: the table's roots do not reduce -/
#guard_msgs in
#logic_neg_show replyAny (withBound tight.negChecker) tight.negQuery (add tight.negTable rounding) (Request.any tight.input) runT tight.witness?

/-- error: #logic_neg_confirm: the table isn't one of the command's library -/
#guard_msgs in
#logic_neg_confirm (replyAny (withBound tight.negChecker) tight.negQuery (add tight.negTable rounding) (Request.any tight.input) runT tight.witness?) as none

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M38Rule.guards_licence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.guards_licence
/-- info: 'Cleap.Bridge.M38Rule.value_licence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.value_licence
/-- info: 'Cleap.Bridge.M38Rule.guards_of_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M38Rule.guards_of_value
/-- info: 'Cleap.Bridge.M38Rule.Cert.refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.Cert.refused
/-- info: 'Cleap.Bridge.M38Rule.libRound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.libRound
/-- info: 'Cleap.Bridge.M38Rule.refusal?_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.refusal?_none
/-- info: 'Cleap.Bridge.M38Rule.Enabled.of_confirm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.Enabled.of_confirm
/-- info: 'Cleap.Bridge.M38Rule.excluded_of_confirm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.excluded_of_confirm
/-- info: 'Cleap.Bridge.M38Rule.absentOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.absentOf
/-- info: 'Cleap.Bridge.M38Rule.excl_of_confirm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.excl_of_confirm
/-- info: 'Cleap.Bridge.M38Rule.absentAnswer_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.absentAnswer_status
/-- info: 'Cleap.Bridge.M38Rule.excluded_of_status' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.excluded_of_status
/-- info: 'Cleap.Bridge.M38Rule.excl_of_status' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M38Rule.excl_of_status
/-- info: 'Cleap.Bridge.M38Rule.settles_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.settles_none
/-- info: 'Cleap.Bridge.M38Rule.search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.search
/-- info: 'Cleap.Bridge.M38Rule.beside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.beside
/-- info: 'Cleap.Bridge.M38Rule.beside_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.beside_keep
/-- info: 'Cleap.Bridge.M38Rule.beside_absent_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.beside_absent_keep
/-- info: 'Cleap.Bridge.M38Rule.beside_miss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.beside_miss
/-- info: 'Cleap.Bridge.M38Rule.beside_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.beside_off
/-- info: 'Cleap.Bridge.M38Rule.beside_absent_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M38Rule.beside_absent_off
/-- info: 'Cleap.Bridge.M38Tests.no_multipliers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_multipliers
/-- info: 'Cleap.Bridge.M38Tests.tight_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tight_none
/-- info: 'Cleap.Bridge.M38Tests.tight_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tight_answer
/-- info: 'Cleap.Bridge.M38Tests.tight_replies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tight_replies
/-- info: 'Cleap.Bridge.M38Tests.odd_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms odd_zero
/-- info: 'Cleap.Bridge.M38Tests.odd_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms odd_answer
/-- info: 'Cleap.Bridge.M38Tests.nothing_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nothing_passes
/-- info: 'Cleap.Bridge.M38Tests.total_needed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms total_needed
/-- info: 'Cleap.Bridge.M38Tests.input_undefined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms input_undefined
/-- info: 'Cleap.Bridge.M38Tests.rows_say_less' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rows_say_less
/-- info: 'Cleap.Bridge.M38Tests.old_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms old_first
/-- info: 'Cleap.Bridge.M38Tests.misses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms misses
/-- info: 'Cleap.Bridge.M38Tests.same_without' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms same_without
/-- info: 'Cleap.Bridge.M38Tests.wrong_finder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms wrong_finder
end Cleap.Bridge.M38Tests
