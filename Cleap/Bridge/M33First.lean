import Cleap.Bridge.M17Both
import Cleap.Bridge.M19Cert
import Cleap.Bridge.M27Both
import Cleap.Bridge.M30Bound

/-!
# Cleap.Bridge.M33First: several finders for one request, one after another (step M33, an experiment)

doc/TASK-LEAN-AFTER-588.md M33; doc/reports/REPORT-M33.md. Which finder should a client ask first? Here the command's own checker, the elimination
of step M27 and the finder of step M30 answer the same request in one type, so that they can be compared and put in any order. **No finder is
changed, and no rule or table reads this module.** `#logic_neg_find` uses the requests and their meaning (step LU4).

* `Ask`, `Yes`: the request, for any result or for one total value, and what "yes" means.
* `Reply`: "no" or "yes" with evidence that was checked on the term, or a miss. **A miss names what its finder may say** (`Miss`): an elimination
  that came to its end says that no multipliers exist (`elimAny_ended`), and says nothing about the request.
* `table`, `elim`, `bound`: the three finders. Points of step M30 are evaluated in the term, so no grammar is a premise.
* `inTurn`: finders one after another, up to the first that answers. **The order never changes what is answered**, nor whether it is "yes" or "no"
  (`inTurn_perm`). It can change the evidence, the time and the misses on the way.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.AbsRules (Excl leadAtoms)
open Cleap.Bridge.AbsCases (chainLen peel rowsOf refutesN checkX)
open Cleap.Bridge.NegTable (Table TableChecker Inp)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.ValueAnswer (reachOk reachOk_sound)
open Cleap.Bridge.AnyWitness (valueAt? valueAt?_sound)

namespace Cleap.Bridge.M33First

/-! ## Requests -/

/-- What is asked of a term: whether it has a total result, or whether one total value is a result. -/
inductive Ask (a : Ty) where
  | any
  | value (v : Val a) (total : Total v)

section Request

variable {Γ : Ctx} {a : Ty}

/-- The answer "yes". -/
def Yes (ρ : Env Γ) (e : Tm Γ a) : Ask a → Prop
  | .any => ∃ v, Total v ∧ Derives ρ e v
  | .value v _ => Derives ρ e v

/-- "No" to the request for any result is the exclusion that the rules prove. -/
theorem no_any {ρ : Env Γ} {e : Tm Γ a} : ¬ Yes ρ e .any ↔ Excl ρ e :=
  ⟨fun h v hv hd => h ⟨v, hv, hd⟩, fun h ⟨v, hv, hd⟩ => h v hv hd⟩

/-! ## Evidence -/

/-- Evidence for "no": what the command's library accepts or a sum with the value's equation (step M19), or a derivation with rounding (step M23). -/
inductive Against where
  | cert (w : M19Cert.Evidence)
  | derivation (D : M23Round.Derivation)
  deriving DecidableEq

/-- **The check of evidence for "no"**, on the original term. For any result a certificate must be of that scope. -/
def Against.ok (ρ : Env Γ) (e : Tm Γ a) : Ask a → Against → Bool
  | .any, .cert w => decide (w.scope = .noResult) && w.ok ρ e .bot
  | .value v _, .cert w => w.ok ρ e v
  | .any, .derivation D => (M23Round.checkGuards ρ e D).isNone
  | .value v _, .derivation D => (M23Round.checkValue ρ e v D).isNone

/-- **The check of numbers for "yes"**, outermost binder first: every guard and the result are evaluated in the term. -/
def reaches (ρ : Env Γ) (e : Tm Γ a) (us : List Nat) : Ask a → Bool
  | .any => (valueAt? us ρ e).isSome
  | .value v _ => reachOk us ρ e v

variable {ρ : Env Γ} {e : Tm Γ a} {q : Ask a}

theorem Against.no {w : Against} (h : w.ok ρ e q = true) : ¬ Yes ρ e q := by
  cases q with
  | any =>
    cases w with
    | cert w =>
      have h := Bool.and_eq_true_iff.mp h
      have hs : w.scope = .noResult := of_decide_eq_true h.1
      refine no_any.mpr fun v hv => w.excl (v := v) ?_ hv
      cases w with
      | rule c => exact (M19Cert.certOk_any v .bot hs).trans h.2
      | guards D => exact h.2
      | sum _ | value _ => cases hs
    | derivation D => exact no_any.mpr (M23Round.guards_excl (Option.isNone_iff_eq_none.mp h))
  | value v hv =>
    cases w with
    | cert w => exact w.excl h hv
    | derivation D => exact M23Round.value_excl (Option.isNone_iff_eq_none.mp h) hv

theorem reaches_yes {us : List Nat} (h : reaches ρ e us q = true) : Yes ρ e q := by
  cases q with
  | any =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v, (valueAt?_sound hv).1, (valueAt?_sound hv).2.derives⟩
  | value v _ => exact (reachOk_sound h).derives

/-! ## Replies -/

/-- **What a finder says where it has no answer.** None of these is an answer to the request. -/
inductive Miss where
  /-- The command has no certificate and no result. `exact`: it says that none of its rules applies. -/
  | table (exact : Bool)
  /-- An elimination came to its end, or no pair of at most two guards passes. For the guards this says that no
  multipliers pass (`elimAny_ended`). For the rows with a value's equation that isn't proved here. -/
  | noSum
  /-- An elimination met this limit. -/
  | elim (limit : M14Find.Limit)
  /-- The finder of step M30 stopped. -/
  | bound (why : M30Bound.Stop)
  /-- The equation of the value isn't read. -/
  | unread
  /-- What was found isn't accepted on the term, which has something that the rows leave out. -/
  | refused
  /-- The command answers only where every input is defined. -/
  | partialInput
  deriving DecidableEq, Repr

inductive Reply (ρ : Env Γ) (e : Tm Γ a) (q : Ask a) where
  | no (w : Against) (ok : w.ok ρ e q = true)
  | yes (us : List Nat) (ok : reaches ρ e us q = true)
  /-- A result of the command that didn't come with private numbers which check, as for a term with choices. -/
  | result (h : Yes ρ e q)
  | miss (why : List Miss)

/-- The answer, if there is one. -/
def Reply.answer : Reply ρ e q → Option Bool
  | .no .. => some false
  | .yes .. | .result _ => some true
  | .miss _ => none

theorem Reply.says : ∀ {r : Reply ρ e q} {b : Bool}, r.answer = some b → (b = true ↔ Yes ρ e q)
  | .no _ h, _, rfl => ⟨fun h => (nomatch h), fun hy => absurd hy (Against.no h)⟩
  | .yes _ h, _, rfl => ⟨fun _ => reaches_yes h, fun _ => rfl⟩
  | .result h, _, rfl => ⟨fun _ => h, fun _ => rfl⟩

/-- **Two answers to one request agree**, wherever they come from. -/
theorem Reply.agree {r s : Reply ρ e q} {b c : Bool} (hr : r.answer = some b) (hs : s.answer = some c) : b = c :=
  Bool.eq_iff_iff.mpr ((Reply.says hr).trans (Reply.says hs).symm)

/-- **The only way from evidence to "no"**: it is checked on the term. -/
def no? (ρ : Env Γ) (e : Tm Γ a) (q : Ask a) (w : Against) : Reply ρ e q :=
  if h : w.ok ρ e q = true then .no w h else .miss [.refused]

/-- **The only way from numbers to "yes"**. -/
def yes? (ρ : Env Γ) (e : Tm Γ a) (q : Ask a) (us : List Nat) : Reply ρ e q :=
  if h : reaches ρ e us q = true then .yes us h else .miss [.refused]

/-! ## In turn -/

/-- **One finder after another**, up to the first answer. A miss has the misses of all, in their order. -/
def inTurn : List (Unit → Reply ρ e q) → Reply ρ e q
  | [] => .miss []
  | f :: fs => match f () with
    | .miss ws => match inTurn fs with
      | .miss ws' => .miss (ws ++ ws')
      | r => r
    | r => r

theorem inTurn_cons (f : Unit → Reply ρ e q) (fs : List (Unit → Reply ρ e q)) :
    (inTurn (f :: fs)).answer = (f ()).answer.or (inTurn fs).answer := by
  show (match f () with | .miss ws => (match inTurn fs with | .miss ws' => .miss (ws ++ ws') | r => r) | r => r : Reply ρ e q).answer = _
  cases f () with
  | miss ws => cases inTurn fs <;> rfl
  | no | yes | result => rfl

/-- **Something is answered exactly when one of the finders answers it.** -/
theorem inTurn_answer {b : Bool} : ∀ {fs : List (Unit → Reply ρ e q)}, (inTurn fs).answer = some b ↔ ∃ f ∈ fs, (f ()).answer = some b
  | [] => ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | f :: fs => by
    rw [inTurn_cons]
    constructor
    · intro h
      cases hf : (f ()).answer with
      | some c => rw [hf] at h; exact ⟨f, .head _, hf.trans h⟩
      | none => rw [hf] at h; obtain ⟨g, hg, h⟩ := inTurn_answer.mp h; exact ⟨g, .tail _ hg, h⟩
    · intro ⟨g, hg, h⟩
      cases hf : (f ()).answer with
      | some c => exact congrArg some (Reply.agree hf h)
      | none =>
        cases hg with
        | head => rw [hf] at h; cases h
        | tail _ hg => exact inTurn_answer.mpr ⟨g, hg, h⟩

/-- **The order changes no answer.** What is left to decide between two orders is the evidence and the cost. -/
theorem inTurn_perm {fs gs : List (Unit → Reply ρ e q)} (h : fs.Perm gs) : (inTurn fs).answer = (inTurn gs).answer :=
  Option.ext fun _ => ⟨fun ha => let ⟨f, hf, h'⟩ := inTurn_answer.mp ha; inTurn_answer.mpr ⟨f, h.mem_iff.mp hf, h'⟩,
    fun ha => let ⟨f, hf, h'⟩ := inTurn_answer.mp ha; inTurn_answer.mpr ⟨f, h.mem_iff.mpr hf, h'⟩⟩

/-- **One more finder loses nothing.** -/
theorem inTurn_mono {fs gs : List (Unit → Reply ρ e q)} (h : ∀ f ∈ fs, f ∈ gs) {b : Bool} (ha : (inTurn fs).answer = some b) :
    (inTurn gs).answer = some b :=
  let ⟨f, hf, h'⟩ := inTurn_answer.mp ha; inTurn_answer.mpr ⟨f, h f hf, h'⟩

/-! ## The elimination of step M27 -/

/-- A sum of the guards, with the pairs first, as step M14 asks for it. -/
def guardSum (b : M14Find.Budget) (ρ : Env Γ) (e : Tm Γ a) : M14Find.Reply :=
  match peel (chainLen e) e with
  | some body => M14Find.answer (M27Both.finder b) (chainLen e) (rowsOf (chainLen e) ρ (leadAtoms body))
  | none => .twoRows

def missed : M14Find.Reply → Miss
  | .stopped l .. => .elim l
  | _ => .noSum

/-- **The elimination on the guards.** -/
def elimAny (b : M14Find.Budget) (ρ : Env Γ) (e : Tm Γ a) (q : Ask a) : Reply ρ e q :=
  let r := guardSum b ρ e
  match r.vector with
  | some ls => no? ρ e q (.cert (.rule (.inl (.freeN (chainLen e) ls))))
  | none => .miss [missed r]

/-- **The elimination with the two rows of the value's equation** (step M17). -/
def elimValue (b : M14Find.Budget) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (hv : Total v) : Reply ρ e (.value v hv) :=
  if (LeastPoint.valueCons ρ e v).isEmpty then .miss [.unread] else
  let r := M17Both.valueReply (M27Both.finder b) ρ e v
  match r.vector with
  | some ls => no? ρ e _ (.cert (.sum ls))
  | none => .miss [missed r]

/-- **The finder of step M27 for a request**: the guards, and for a value then its equation. It never says "yes". -/
def elim (b : M14Find.Budget) (ρ : Env Γ) (e : Tm Γ a) : (q : Ask a) → Reply ρ e q
  | .any => elimAny b ρ e .any
  | .value v hv => inTurn [fun _ => elimAny b ρ e _, fun _ => elimValue b ρ e v hv]

theorem no?_answer {w : Against} : (no? ρ e q w).answer ≠ some true := by
  unfold no?; split <;> exact fun h => (nomatch h)

theorem elim_never_yes (b : M14Find.Budget) : ∀ q : Ask a, (elim b ρ e q).answer ≠ some true := by
  have hg : ∀ q : Ask a, (elimAny b ρ e q).answer ≠ some true := by
    intro q; unfold elimAny; dsimp only; split
    · exact no?_answer
    · exact fun h => (nomatch h)
  intro q
  cases q with
  | any => exact hg _
  | value v hv =>
    intro h
    obtain ⟨f, hf, h⟩ := inTurn_answer.mp h
    cases hf with
    | head => exact hg _ h
    | tail _ hf => cases hf with
      | tail _ hf => cases hf
      | head =>
        revert h
        show (elimValue b ρ e v hv).answer ≠ some true
        unfold elimValue; split
        · exact fun h => (nomatch h)
        · dsimp only; split
          · exact no?_answer
          · exact fun h => (nomatch h)

/-- **What the miss `noSum` on the guards says**: no multipliers at all are a certificate of the rule `freeN`. With at most two guards the pairs show it,
and otherwise the end of the elimination. -/
theorem elimAny_ended {b : M14Find.Budget} {q : Ask a} (h : elimAny b ρ e q = .miss [.noSum]) (ls : List Int) :
    checkX (.freeN (chainLen e) ls) ρ e = false := by
  rw [Cleap.Bridge.AbsCases.checkX_freeN]
  unfold elimAny at h
  dsimp only at h
  split at h
  · unfold no? at h; split at h <;> cases h
  · rename_i hv
    unfold guardSum at h hv
    cases hp : peel (chainLen e) e with
    | none => rfl
    | some body =>
      rw [hp] at h hv
      dsimp only at h hv ⊢
      cases hr : M14Find.answer (M27Both.finder b) (chainLen e) (rowsOf (chainLen e) ρ (leadAtoms body)) with
      | pair | sum => rw [hr] at hv; cases hv
      | stopped => rw [hr] at h; cases h
      | twoRows => exact M14Find.answer_twoRows hr ls
      | noSum => exact (M27Both.finder_spec b _ ρ _).2.2.2.2 (by rw [hr]; rfl) ls

/-! ## The finder of step M30 -/

/-- **The finder of step M30 for a request.** Its point has the innermost unknown first, and it is evaluated in the term. -/
def bound (lim : M30Bound.Limits) (ρ : Env Γ) (e : Tm Γ a) : (q : Ask a) → Reply ρ e q
  | .any => match (M30Bound.seek lim ρ e).1 with
    | .excluded D ok => .no (.derivation D) (Option.isNone_iff_eq_none.mpr ok)
    | .point y .. => yes? ρ e _ y.reverse
    | .stopped why => .miss [.bound why]
  | .value v hv => match (M30Bound.seekValue lim ρ e v).1 with
    | .excluded D ok => .no (.derivation D) (Option.isNone_iff_eq_none.mpr ok)
    | .point y .. => yes? ρ e (.value v hv) y.reverse
    | .stopped why => .miss [.bound why]

end Request

/-! ## Today's command -/

section Table

variable {Γ : Ctx} {a : Ty} {input : Inp Γ} {e : Tm Γ a}

/-- **What the command replies at an input**: a result from its own source, else the first certificate that the query's checker finds for its table, else a
miss. The sources are those that `#logic_neg_table` passes, and `ck` is the checker that it was given. -/
def table (ck : TableChecker libXV) (tbl : Table libXV.Root) (input : Inp Γ) (e : Tm Γ a) (q : Ask a) : Reply (Inp.env input) e q :=
  if Inp.Total input then
    match q with
    | .any => match LineMember.anySource e input with
      | some w => .result ⟨w.v, w.total, w.mem⟩
      | none => match h : ck.absent tbl (Inp.env input) e with
        | some c => .no (.cert (.rule c)) (Bool.and_eq_true_iff.mp (M19Cert.confirmAny_of_absent h) |>.elim fun hs ho =>
            Bool.and_eq_true_iff.mpr ⟨hs, (Bool.and_eq_true_iff.mp ho).2⟩)
        | none => .miss [.table (ck.absentExact tbl (Inp.env input) e)]
    | .value v _ => match LineMember.source e input v with
      | some m => .result m.reach.derives
      | none => match h : ck.check tbl (Inp.env input) e v with
        | some c => .no (.cert (.rule c)) (Bool.and_eq_true_iff.mp (M19Cert.confirm_of_check h)).2
        | none => .miss [.table (ck.exactAt tbl (Inp.env input) e v)]
  else .miss [.partialInput]

end Table

end Cleap.Bridge.M33First
