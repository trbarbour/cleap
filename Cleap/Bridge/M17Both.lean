import Cleap.Bridge.M14Find
import Cleap.Bridge.M15Sum

/-!
# Cleap.Bridge.M17Both: guard sums and value sums after the table (step M17)

doc/TASK-LEAN-AFTER-476.md, M17; trace: `doc/trace/M17.md`. An experiment that no rule and no table of the library uses. It puts the finder
of step M14 and the certificate of step M15 one after the other behind the command's checker, `libXVChecker`:

1. the table's own reply. An answer ends the matter, and is kept as it is (`both_old`);
2. with `freeN` in the table, a sum of the guards alone. It excludes every value;
3. with `valueClash` in the table and an equation that is read, a sum of the guards and the equation. It excludes the requested value only.

**Stage 3 is asked also where the table's checker is exact.** Its exactness is about the certificates of today, and a value sum is none of
them (`M15Tests.chased_exact`). So nothing here says that no certificate exists: a miss is a miss, and a stop names its limit.

**What a stage may claim is in its type.** A request for any result has the type `AnyVerdict`, which has no place for the exclusion of one
value. A `GuardSum` names its environment and term, a `SumCert` the value too.

**The pairs aren't searched again.** The table searched them, for the same guards, and that they failed is a theorem (`pairs_failed`). So
stage 2 gives the reply of the whole finder of step M14 (`guards_answer`) without that search. For another checker there is no such evidence.
-/

open Cleap.Source (Ctx Ty Tm Env Val Total Derives)
open Cleap.Bridge.AbsRules (leadAtoms Atom Excl)
open Cleap.Bridge.AbsCases (natCtx Row Proposer firstOk firstOk_spec pairProposer refutesN rowsOf findRefutN peel chainLen checkX)
open Cleap.Bridge.LeastPoint (valueSystem valueCons)
open Cleap.Bridge.M13Sum (sumOk rowsAt)
open Cleap.Bridge.NegTable (Table Status AnyStatus statusAt ruleStatusAt anyStatusAt SelectionLaw)
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M14Find (Budget Fallback Reply elimSharp answer rowsOk rowsOk_eq)
open Cleap.Bridge.M15Sum (SumCert valueSumOk valueSumOk_excl isOpen)

namespace Cleap.Bridge.M17Both

/-! ## The finder without the pairs -/

/-- What the finder of step M14 does after no pair has passed. -/
def rest (Q : Fallback) (n : Nat) (rows : List Row) : Reply :=
  if rows.length ≤ 2 then .twoRows else
  match Q n rows with
  | .stopped l a k w => .stopped l a k w
  | .done vs w => match firstOk (rowsOk n rows) vs with
    | some ls => .sum ls w
    | none => .noSum vs.length w

section Guards

variable {Γ : Ctx} {a : Ty} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {Q : Fallback}

/-- **Where the pairs have failed, the rest is the whole finder.** -/
theorem rest_eq (h : findRefutN pairProposer n ρ cs = none) : answer Q n (rowsOf n ρ cs) = rest Q n (rowsOf n ρ cs) := by
  unfold answer rest
  unfold findRefutN at h
  rw [rowsOk_eq, h]
  rfl

/-- Its vectors pass the check of `freeN`, whether the pairs were searched or not. -/
theorem rest_ok {ls : List Int} (h : (rest Q n (rowsOf n ρ cs)).vector = some ls) : refutesN n ρ cs ls = true := by
  unfold rest at h
  rw [rowsOk_eq] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hq; cases h; exact firstOk_spec hq
      · cases h

/-- **The evidence that the pairs failed**: the command's checker has no certificate, and `freeN` is in its table. -/
theorem pairs_failed {tbl : Table libXV.Root} {e : Tm Γ a} {v : Val a} {body : Tm (natCtx (chainLen e) Γ) a}
    (h : libXVChecker.check tbl ρ e v = none) (hr : (.inl .freeN : libXV.Root) ∈ tbl.names) (hp : peel (chainLen e) e = some body) :
    findRefutN pairProposer (chainLen e) ρ (leadAtoms body) = none := by
  have hf : (Cleap.Bridge.AbsCases.findAtXS true pairProposer [] .freeN ρ e).map Sum.inl = (none : Option libXV.Cert) :=
    List.findSome?_eq_none_iff.mp h _ hr
  have hf := Option.map_eq_none_iff.mp hf
  rw [Cleap.Bridge.AbsCases.findAtXS_eq] at hf
  cases hc : findRefutN pairProposer (chainLen e) ρ (leadAtoms body) with
  | none => rfl
  | some ls =>
    exfalso
    have hcand : M14Find.freeCand pairProposer ρ e = some (.freeN (chainLen e) ls) := by
      unfold M14Find.freeCand; rw [hp]; show Option.map _ _ = _; rw [hc]; rfl
    unfold Cleap.Bridge.AbsCases.findAtX at hf
    rw [M14Find.candsAt_freeN, hcand] at hf
    have hno := List.find?_eq_none.mp hf (.freeN (chainLen e) ls) (.head _)
    have hck : checkX (.freeN (chainLen e) ls) ρ e = true := by
      rw [Cleap.Bridge.AbsCases.checkX_freeN, hp]; exact firstOk_spec hc
    exact hno (Bool.and_eq_true_iff.mpr ⟨rfl, hck⟩)

end Guards

/-! ## A certificate that no value is a result -/

/-- **A checked sum of the guards**: a certificate of the rule `freeN`, for one environment and one term. -/
structure GuardSum {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) where
  unknowns : Nat
  multipliers : List Int
  ok : checkX (.freeN unknowns multipliers) ρ e = true

/-- The same as a certificate of the table's library. -/
def GuardSum.cert {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (c : GuardSum ρ e) : libXV.Cert := .inl (.freeN c.unknowns c.multipliers)

theorem GuardSum.excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (c : GuardSum ρ e) : Excl ρ e :=
  (Cleap.Bridge.AbsCases.checkX_sound c.ok).excl

/-! ## The stages -/

/-- Why a stage wasn't asked. -/
inductive Why where
  /-- The table's reply is an answer, or the request has none to look for. -/
  | answered
  /-- An earlier stage has closed the request. -/
  | closed
  /-- The stage's rule isn't in the table. -/
  | off
  /-- The result isn't read as one private number and a constant, or the value isn't a number. -/
  | unread
  deriving DecidableEq, Repr

/-- **What a stage did.** The replies are those of step M14, and only `pair` and `sum` close a request. -/
inductive Stage where
  | notAsked (why : Why)
  | asked (reply : Reply)
  deriving DecidableEq, Repr

def Stage.text : Stage → String
  | .notAsked .answered => "not asked, the table has answered"
  | .notAsked .closed => "not asked, closed before"
  | .notAsked .off => "not asked, its rule is not in the table"
  | .notAsked .unread => "not asked, the result is not read"
  | .asked r => r.text

/-- One budget for each of the two sums. -/
structure Limits where
  guards : Budget
  value : Budget
  deriving DecidableEq, Repr

/-- The limits that the report recommends: 500 rows at one time, 500 combinations, numbers to 10⁹, for each stage. -/
def advised : Limits := ⟨⟨500, 500, 10 ^ 9⟩, ⟨500, 500, 10 ^ 9⟩⟩

section Stages

variable {Γ : Ctx} {a : Ty} (Q : Fallback) (ρ : Env Γ) (e : Tm Γ a) (v : Val a)

/-- The reply of stage 2. The unknowns at the front of a term can always be taken off, so the last case doesn't occur. -/
def guardReply : Reply :=
  match peel (chainLen e) e with
  | some body => rest Q (chainLen e) (rowsOf (chainLen e) ρ (leadAtoms body))
  | none => .twoRows

variable {Q ρ e v}

theorem guardReply_ok {ls : List Int} (h : (guardReply Q ρ e).vector = some ls) : checkX (.freeN (chainLen e) ls) ρ e = true := by
  rw [Cleap.Bridge.AbsCases.checkX_freeN]
  unfold guardReply at h
  split at h
  · rename_i hp; rw [hp]; exact rest_ok h
  · cases h

/-- The certificate of stage 2, if its reply `r` has one. The reply is an argument so that one search serves both. -/
def guardSum? (r : Reply) (hr : r = guardReply Q ρ e) : Option (GuardSum ρ e) :=
  match h : r.vector with
  | some ls => some ⟨chainLen e, ls, guardReply_ok (hr ▸ h)⟩
  | none => none

/-- The reply of stage 3: **the elimination alone**, on the rows of the guards and the two of the equation. -/
def valueReply (Q : Fallback) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Reply :=
  let s := valueSystem ρ e v
  let zero := List.replicate s.1 0
  match Q s.1 (rowsAt s.2 zero) with
  | .stopped l a k w => .stopped l a k w
  | .done vs w => match firstOk (sumOk s.2 zero) vs with
    | some ls => .sum ls w
    | none => .noSum vs.length w

theorem valueReply_ok {ls : List Int} (hr : (valueCons ρ e v).isEmpty = false) (h : (valueReply Q ρ e v).vector = some ls) :
    valueSumOk ρ e v ls = true := by
  unfold valueReply at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hq
      cases h
      unfold valueSumOk
      rw [hr]
      exact firstOk_spec hq
    · cases h

/-- The certificate of stage 3, if the equation is read and its reply `r` has one. -/
def valueSum? (hc : (valueCons ρ e v).isEmpty = false) (r : Reply) (hr : r = valueReply Q ρ e v) : Option (SumCert ρ e v) :=
  match h : r.vector with
  | some ls => some ⟨ls, valueReply_ok hc (hr ▸ h)⟩
  | none => none

end Stages

/-! ## A request for one value -/

/-- **What the three stages say together about one value.** -/
inductive Verdict {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) where
  /-- The table's reply stands: an answer, or still open. -/
  | kept
  /-- No value is a result, this one neither. -/
  | noResult (c : GuardSum ρ e)
  /-- This value is no result. It says nothing about the others. -/
  | excluded (c : SumCert ρ e v)

/-- **The new reply beside the old one**, with what each stage did. -/
structure Both {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) where
  old : Status libXV.Cert libXV.Root
  verdict : Verdict ρ e v
  guards : Stage
  value : Stage

def freeN : libXV.Root := .inl .freeN
def valueClash : libXV.Root := .inr .valueClash

section Value

variable {Γ : Ctx} {a : Ty}

/-- Stage 3, for a request that is still open. -/
def third (Q : Fallback) (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Verdict ρ e v × Stage :=
  if valueClash ∈ tbl.names then
    match hr : (valueCons ρ e v).isEmpty with
    | true => (.kept, .notAsked .unread)
    | false =>
      let r := valueReply Q ρ e v
      (match valueSum? hr r rfl with | some c => .excluded c | none => .kept, .asked r)
  else (.kept, .notAsked .off)

/-- **The three stages.** `m` is the member that the command's source of members gives, as in `statusAt`. -/
def bothWith (G V : Fallback) (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (listAll : Bool) (m : Option (List Nat)) :
    Both ρ e v :=
  let old := statusAt libXVChecker tbl ρ e v false listAll m
  if isOpen old then
    if freeN ∈ tbl.names then
      let r := guardReply G ρ e
      match guardSum? r rfl with
      | some c => ⟨old, .noResult c, .asked r, .notAsked .closed⟩
      | none => let t := third V tbl ρ e v; ⟨old, t.1, .asked r, t.2⟩
    else let t := third V tbl ρ e v; ⟨old, t.1, .notAsked .off, t.2⟩
  else ⟨old, .kept, .notAsked .answered, .notAsked .answered⟩

/-- With the elimination of step M14 that makes one combination for the last unknown. -/
def both (L : Limits) (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (listAll : Bool := false)
    (m : Option (List Nat) := none) : Both ρ e v :=
  bothWith (elimSharp L.guards) (elimSharp L.value) tbl ρ e v listAll m

variable {G V : Fallback} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {listAll : Bool} {m : Option (List Nat)}

/-- **The old reply is there unchanged**, listing, reasons and gaps included. -/
theorem both_status : (bothWith G V tbl ρ e v listAll m).old = statusAt libXVChecker tbl ρ e v false listAll m := by
  unfold bothWith
  dsimp only
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- **An answer of the table ends the matter.** -/
theorem both_old (h : isOpen (statusAt libXVChecker tbl ρ e v false listAll m) = false) :
    bothWith G V tbl ρ e v listAll m = ⟨statusAt libXVChecker tbl ρ e v false listAll m, .kept, .notAsked .answered, .notAsked .answered⟩ := by
  unfold bothWith
  dsimp only
  rw [h]
  rfl

/-- **What a verdict proves**: the exclusion of the requested value, where that is total. -/
theorem Verdict.excl {d : Verdict ρ e v} (h : (d matches .kept) = false) (hv : Total v) : ¬ Derives ρ e v := by
  cases d with
  | kept => cases h
  | noResult c => exact c.excl v hv
  | excluded c => exact c.excl hv

/-- **A result is never excluded**, whatever the eliminations propose. -/
theorem both_of_derives (hv : Total v) (hd : Derives ρ e v) : (bothWith G V tbl ρ e v listAll m).verdict = .kept := by
  cases h : (bothWith G V tbl ρ e v listAll m).verdict with
  | kept => rfl
  | noResult c => exact absurd hd (c.excl v hv)
  | excluded c => exact absurd hd (c.excl hv)

theorem third_noResult {c : GuardSum ρ e} : (third V tbl ρ e v).1 ≠ .noResult c := by
  unfold third
  split
  · split
    · intro h; cases h
    · dsimp only; split <;> intro h <;> cases h
  · intro h; cases h

/-- **Without `freeN` in the table no sum of guards is used.** -/
theorem both_noFree (h : freeN ∉ tbl.names) (c : GuardSum ρ e) : (bothWith G V tbl ρ e v listAll m).verdict ≠ .noResult c := by
  unfold bothWith
  dsimp only
  split
  · exact third_noResult
  · intro h; cases h

/-- **Without `valueClash` in the table no sum with the equation is used.** -/
theorem both_noValue (h : valueClash ∉ tbl.names) (c : SumCert ρ e v) : (bothWith G V tbl ρ e v listAll m).verdict ≠ .excluded c := by
  have ht : (third V tbl ρ e v).1 = .kept := by unfold third; rw [ite_eq_right h]
  unfold bothWith
  dsimp only
  split
  · split
    · split
      · intro h; cases h
      · dsimp only; rw [ht]; intro h; cases h
    · dsimp only; rw [ht]; intro h; cases h
  · intro h; cases h

/-- An open reply means that the checker had no certificate. -/
theorem check_none_of_open (h : isOpen (statusAt libXVChecker tbl ρ e v false listAll m) = true) : libXVChecker.check tbl ρ e v = none := by
  unfold statusAt at h
  split at h
  · cases h
  · unfold ruleStatusAt at h
    split at h
    · cases h
    · assumption

/-- **Stage 2 says what the whole finder of step M14 would say**, though it doesn't search the pairs again. -/
theorem guards_answer {body : Tm (natCtx (chainLen e) Γ) a} (h : isOpen (statusAt libXVChecker tbl ρ e v false listAll m) = true)
    (hr : freeN ∈ tbl.names) (hp : peel (chainLen e) e = some body) :
    (bothWith G V tbl ρ e v listAll m).guards = .asked (answer G (chainLen e) (rowsOf (chainLen e) ρ (leadAtoms body))) := by
  have hg : guardReply G ρ e = answer G (chainLen e) (rowsOf (chainLen e) ρ (leadAtoms body)) := by
    unfold guardReply; rw [hp]; exact (rest_eq (pairs_failed (check_none_of_open h) hr hp)).symm
  unfold bothWith
  dsimp only
  rw [ite_eq_left h, ite_eq_left hr, ← hg]
  split <;> rfl

end Value

/-! ## A request for any result -/

/-- **There is no place here for the exclusion of one value.** -/
inductive AnyVerdict {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) where
  | kept
  | noResult (c : GuardSum ρ e)

structure BothAny {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) where
  old : AnyStatus libXV.Cert libXV.Root (Val a)
  verdict : AnyVerdict ρ e
  guards : Stage

/-- As `isOpen`, for any result. -/
def isOpenAny {C R W : Type} : AnyStatus C R W → Bool
  | .noRule | .noCertificate _ => true
  | _ => false

section Any

variable {Γ : Ctx} {a : Ty}

/-- **The first two stages**, for a request for any result. `g` is what the command's source of witnesses gives. -/
def bothAny (G : Fallback) (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (g : Option (SelectionLaw × Val a) := none) : BothAny ρ e :=
  let old := anyStatusAt libXVChecker tbl ρ e none g
  if isOpenAny old then
    if freeN ∈ tbl.names then
      let r := guardReply G ρ e
      ⟨old, match guardSum? r rfl with | some c => .noResult c | none => .kept, .asked r⟩
    else ⟨old, .kept, .notAsked .off⟩
  else ⟨old, .kept, .notAsked .answered⟩

variable {G : Fallback} {tbl : Table libXV.Root} {ρ : Env Γ} {e : Tm Γ a} {g : Option (SelectionLaw × Val a)}

theorem bothAny_status : (bothAny G tbl ρ e g).old = anyStatusAt libXVChecker tbl ρ e none g := by
  unfold bothAny
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem bothAny_old (h : isOpenAny (anyStatusAt libXVChecker tbl ρ e none g) = false) :
    bothAny G tbl ρ e g = ⟨anyStatusAt libXVChecker tbl ρ e none g, .kept, .notAsked .answered⟩ := by
  unfold bothAny
  dsimp only
  rw [h]
  rfl

/-- **What it proves**: there is no result at all. -/
theorem AnyVerdict.excl {d : AnyVerdict ρ e} (h : (d matches .kept) = false) : Excl ρ e := by
  cases d with
  | kept => cases h
  | noResult c => exact c.excl

end Any

end Cleap.Bridge.M17Both
