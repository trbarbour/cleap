import Cleap.Bridge.M45Lazy
import Cleap.Bridge.M53Mixed

/-!
# Cleap.Bridge.M69Score: which unknown goes first, by the conditions that would be left (step M69, an experiment)

doc/TASK-LEAN-AFTER-726.md M69; doc/reports/REPORT-M69.md. Step M53 takes hidden unknowns out in a given order and stops at the first condition on a remainder.
Where every order stops, the choice decides what question is left. Here each candidate gets a score from what it would leave, and a policy takes the least one.
**No rule and no table reads this module.**

* `Score`, `scoreOf`: the conditions, the modulus, the bits of the largest number, and the unknowns that still occur. `conditions_zero`: no condition means that only rows are left.
* `Policy`: which part of the score counts first. `pick_least`: the choice is one of the candidates, and none has a smaller key.
* `plan`: the order that a policy makes. It isn't trusted: step M53's driver runs it (`planned`).
* `remains`: what is left as one list of needs, with its modulus, whatever the end is. Nothing is dropped (`remains_iff`).
* `pin`, `ask`: is `m` a value of the first unknown? Step M45 searches the cases of what is left.
* `asked_iff`: **the question is about the original rows, so its answer doesn't depend on the order.** `ask_agree`: two orders can't contradict each other.
  They can differ in cost, and in whether there is an answer at all.
* `derives_iff_says`: the answer for the original term. `ask_witness`: the hidden numbers put back.
-/

namespace Cleap.Bridge.M69Score

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop Reply
open Cleap.Bridge.M35Chain (leaves)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M53Mixed

/-! ## Scores -/

/-- What a candidate would leave. -/
structure Score where
  /-- Conditions on a remainder. -/
  conditions : Nat
  /-- The modulus of these conditions, and 1 if there is none. -/
  modulus : Nat
  /-- The binary digits of the largest number in what is left, without its sign. -/
  bits : Nat
  /-- The unknowns that still occur in what is left. -/
  retained : Nat
  deriving DecidableEq, Repr

def Need.rows : Need → List Row
  | .row r => [r]
  | .parity l u => [l, u]

def isCondition : Need → Bool
  | .row _ => false
  | .parity _ _ => true

def digits (k : Nat) : Nat := if k = 0 then 0 else Nat.log2 k + 1

/-- The score of the needs of `n` unknowns with the magnitude `d`. -/
def scoreOf (n d : Nat) (qs : List Need) : Score :=
  let rows := qs.flatMap Need.rows
  let conditions := qs.countP isCondition
  { conditions
    modulus := if conditions = 0 then 1 else d
    bits := digits (rows.foldl (fun m r => r.1.foldl (fun m c => max m c.natAbs) (max m r.2.natAbs)) 0)
    retained := (List.range n).countP fun j => rows.any fun r => cAt r.1 j != 0 }

/-- **No condition means that only rows are left**, and then step M53's chain can go on. -/
theorem conditions_zero {n d : Nat} {qs : List Need} : (scoreOf n d qs).conditions = 0 ↔ ∃ rs, rowsOnly qs = some rs := by
  show qs.countP isCondition = 0 ↔ _
  constructor
  · intro h
    cases hr : rowsOnly qs with
    | some rs => exact ⟨rs, rfl⟩
    | none =>
      obtain ⟨l, u, hm⟩ := rowsOnly_none.mp hr
      exact absurd h (Nat.ne_of_gt (List.countP_pos_iff.mpr ⟨_, hm, rfl⟩))
  · rintro ⟨rs, hr⟩
    refine Nat.eq_zero_of_not_pos fun h => ?_
    obtain ⟨q, hq, hc⟩ := List.countP_pos_iff.mp h
    rw [rowsOnly_some hr] at hq
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
    cases hc

/-! ## Policies -/

/-- Lists of numbers, the first difference decides. A shorter list comes first. -/
def before : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && before as bs)

theorem before_iff {a b : Nat} {as bs : List Nat} : before (a :: as) (b :: bs) = true ↔ a < b ∨ a = b ∧ before as bs = true := by
  rw [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]

theorem before_refl : ∀ as : List Nat, before as as = true
  | [] => rfl
  | _ :: as => before_iff.mpr (.inr ⟨rfl, before_refl as⟩)

theorem before_total : ∀ as bs : List Nat, before as bs = true ∨ before bs as = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | a :: as, b :: bs => by
    rw [before_iff, before_iff]
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inl (.inl h)
    · exact (before_total as bs).imp (fun hl => .inr ⟨h, hl⟩) (fun hl => .inr ⟨h.symm, hl⟩)
    · exact .inr (.inl h)

theorem before_trans : ∀ {as bs cs : List Nat}, before as bs = true → before bs cs = true → before as cs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rw [before_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact .inl (Nat.lt_trans h1 h2)
    · exact .inl (h2 ▸ h1)
    · exact .inl (h1 ▸ h2)
    · exact .inr ⟨h1.trans h2, before_trans h1' h2'⟩

/-- **Which part of the score counts first.** The parts after it break ties, and then the written order. -/
inductive Policy where
  /-- The first candidate as it is written. -/
  | written
  /-- The conditions, then the bits, then the unknowns that are left: the order in the brief. -/
  | conditions
  | bits
  | retained
  /-- The modulus, then the conditions: the number of remainder cases for each other unknown. -/
  | modulus
  deriving DecidableEq, Repr

def Policy.key : Policy → Score → List Nat
  | .written, _ => []
  | .conditions, s => [s.conditions, s.bits, s.retained]
  | .bits, s => [s.bits, s.conditions, s.retained]
  | .retained, s => [s.retained, s.conditions, s.bits]
  | .modulus, s => [s.modulus, s.conditions, s.bits]

/-- The first of the entries with the least key. -/
def pick {α : Type} (key : α → List Nat) : List α → Option α
  | [] => none
  | x :: xs => match pick key xs with
    | none => some x
    | some y => if before (key x) (key y) then some x else some y

/-- **The choice is one of the candidates, and no other has a smaller key.** -/
theorem pick_least {α : Type} {key : α → List Nat} : ∀ {xs : List α} {x : α}, pick key xs = some x → x ∈ xs ∧ ∀ y ∈ xs, before (key x) (key y) = true
  | a :: xs, x, h => by
    unfold pick at h
    cases hp : pick key xs with
    | none =>
      rw [hp] at h; cases h
      cases xs with
      | nil => exact ⟨.head _, fun y hy => by cases hy with | head => exact before_refl _ | tail _ h => cases h⟩
      | cons b xs =>
        unfold pick at hp
        split at hp
        · cases hp
        · split at hp <;> cases hp
    | some b =>
      rw [hp] at h
      obtain ⟨h1, h2⟩ := pick_least hp
      have h : (if before (key a) (key b) then some a else some b) = some x := h
      split at h
      · rename_i hl; cases h
        refine ⟨.head _, fun y hy => ?_⟩
        cases hy with
        | head => exact before_refl _
        | tail _ hy => exact before_trans hl (h2 y hy)
      · rename_i hl; cases h
        refine ⟨.tail _ h1, fun y hy => ?_⟩
        cases hy with
        | head => exact (before_total _ _).resolve_left hl
        | tail _ hy => exact h2 y hy

/-! ## The order that a policy makes -/

/-- An unknown that can go, by its original place, with what would be left. -/
structure Cand where
  name : Nat
  left : Left
  score : Score

/-- **Every hidden unknown is tried on the rows of this moment.** One that would leave more needs than the limit isn't a candidate. -/
def candidates (limit : Nat) (names : List Nat) (rows : List Row) (hidden : List Nat) : List Cand :=
  hidden.filterMap fun x => match takeOutAny names.length (names.idxOf x) rows with
    | .error _ => none
    | .ok l => if leaves l.parts ≤ limit then some ⟨x, l, scoreOf (names.length - 1) l.magnitude l.needs⟩ else none

theorem candidates_mem {limit : Nat} {names : List Nat} {rows : List Row} {hidden : List Nat} {c : Cand} (h : c ∈ candidates limit names rows hidden) :
    c.name ∈ hidden ∧ takeOutAny names.length (names.idxOf c.name) rows = .ok c.left ∧ leaves c.left.parts ≤ limit := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp h
  split at h
  · cases h
  · rename_i l hl
    split at h
    · rename_i hw; cases h; exact ⟨hx, hl, hw⟩
    · cases h

/-- **The order**: the best candidate, and the next one for as long as only rows are left. `fuel` is at least the number of hidden unknowns. -/
def plan (p : Policy) (limit : Nat) : (fuel : Nat) → (names : List Nat) → List Row → (hidden : List Nat) → List Nat
  | 0, _, _, _ => []
  | fuel + 1, names, rows, hidden => match pick (fun c => p.key c.score) (candidates limit names rows hidden) with
    | none => []
    | some c => c.name :: match rowsOnly c.left.needs with
      | none => []
      | some next => plan p limit fuel (names.erase c.name) next (hidden.erase c.name)

theorem plan_hidden {p : Policy} {limit : Nat} : ∀ {fuel : Nat} {names : List Nat} {rows : List Row} {hidden : List Nat}, ∀ x ∈ plan p limit fuel names rows hidden, x ∈ hidden
  | fuel + 1, names, rows, hidden, x, h => by
    unfold plan at h
    split at h
    · cases h
    · rename_i c hc
      cases h with
      | head => exact (candidates_mem (pick_least hc).1).1
      | tail _ h =>
        split at h
        · cases h
        · exact List.mem_of_mem_erase (plan_hidden x h)

/-- **The rows of `n` unknowns, with the hidden ones taken out as the policy says.** The order is only a proposal: step M53's driver does the work and is exact. -/
def planned (p : Policy) (limit n : Nat) (hidden : List Nat) (rows : List Row) : Outcome n rows :=
  run limit n (plan p limit hidden.length (List.range n) rows hidden) rows

/-! ## What is left, whatever the end is -/

variable {n : Nat} {rows : List Row}

/-- The modulus and the needs. Where only rows are left, the modulus is 1. -/
def remains (o : Outcome n rows) : Nat × List Need := match o.fin with
  | .residual _ _ l _ _ => (l.magnitude, l.needs)
  | _ => (1, o.out.map .row)

theorem remains_iff (o : Outcome n rows) (y : List Nat) : AllHold (remains o).1 (remains o).2 y ↔ o.Holds y := by
  obtain ⟨c, e, _, _⟩ := o
  cases e with
  | residual => exact Iff.rfl
  | _ => exact rowsOnly_iff (rowsOnly_map _) y

/-- The first unknown put in as the number `m`. -/
def pinRow (m : Nat) : Row → Row
  | ([], k) => ([], k)
  | (c :: cs, k) => (cs, c * m + k)

def pin (m : Nat) : Need → Need
  | .row r => .row (pinRow m r)
  | .parity l u => .parity (pinRow m l) (pinRow m u)

theorem value_pin (m : Nat) (r : Row) (ys : List Nat) : value (pinRow m r) ys = value r (m :: ys) := by
  obtain ⟨cs, k⟩ := r
  cases cs with
  | nil => cases ys <;> rfl
  | cons c cs => show dot cs ys + (c * m + k) = c * m + dot cs ys + k; omega

theorem pin_iff (d m : Nat) (q : Need) (ys : List Nat) : (pin m q).Holds d ys ↔ q.Holds d (m :: ys) := by
  cases q with
  | row r => show value (pinRow m r) ys ≤ 0 ↔ value r (m :: ys) ≤ 0; rw [value_pin]
  | parity l u =>
    show (d : Int) * ceil d (value (pinRow m l) ys) + value (pinRow m u) ys ≤ 0 ↔ _
    rw [value_pin, value_pin]; exact Iff.rfl

theorem pin_all (d m : Nat) (qs : List Need) (ys : List Nat) : AllHold d (qs.map (pin m)) ys ↔ AllHold d qs (m :: ys) :=
  ⟨fun h q hq => (pin_iff d m q ys).mp (h _ (List.mem_map.mpr ⟨q, hq, rfl⟩)),
    fun h q hq => by obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq; exact (pin_iff d m q ys).mpr (h q hq')⟩

/-- What is left when the first unknown is `m`. -/
def pinned (o : Outcome n rows) (m : Nat) : List Need := (remains o).2.map (pin m)

/-- The numbers for the unknowns that are left besides the first. -/
def Rest (o : Outcome n rows) (m : Nat) (ys : List Nat) : Prop := ys.length = o.size - 1 ∧ AllHold (remains o).1 (pinned o m) ys

/-- The first unknown is still the first. -/
def KeepsFirst (o : Outcome n rows) : Prop := o.kept.head? = some 0

theorem KeepsFirst.size_pos {o : Outcome n rows} (h : KeepsFirst o) : o.size = o.size - 1 + 1 := by
  have hl : o.kept.length = o.size := forget_length o List.length_range
  have h : o.kept.head? = some 0 := h
  cases hk : o.kept with
  | nil => rw [hk] at h; cases h
  | cons k ks => rw [hk] at hl; rw [← hl]; rfl

/-- **The question is one about the original rows**: does some solution have `m` as its first number? Neither the order nor the end occurs on the right. -/
theorem asked_iff {o : Outcome n rows} (hk : KeepsFirst o) (m : Nat) :
    (∃ ys, Rest o m ys) ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ at0 z 0 = m := by
  have hs := hk.size_pos
  obtain ⟨ks, hks⟩ : ∃ ks, o.kept = 0 :: ks := by
    have hk : o.kept.head? = some 0 := hk
    cases hc : o.kept with
    | nil => rw [hc] at hk; cases hk
    | cons k ks => rw [hc] at hk; cases hk; exact ⟨ks, rfl⟩
  constructor
  · rintro ⟨ys, hl, h⟩
    have h := (remains_iff o _).mp ((pin_all _ m _ ys).mp h)
    obtain ⟨z, hz, hh, he⟩ := (outcome_iff o (y := m :: ys) (by rw [List.length_cons, hl]; omega)).mp h
    rw [forget_eq_kept o hz, hks, List.map_cons] at he
    exact ⟨z, hz, hh, (List.cons.inj he).1⟩
  · rintro ⟨z, hz, hh, rfl⟩
    have hf : o.forget z = at0 z 0 :: ks.map (at0 z) := by rw [forget_eq_kept o hz, hks, List.map_cons]
    have hl := forget_length o hz
    rw [hf, List.length_cons] at hl
    exact ⟨ks.map (at0 z), by omega, (pin_all _ _ _ _).mpr ((remains_iff o _).mpr ((outcome_iff o (by rw [List.length_cons]; exact hl)).mpr ⟨z, hz, hh, hf⟩))⟩

/-! ## The question and its answers -/

/-- What a question gets. -/
abbrev Answer (o : Outcome n rows) (m : Nat) : Type := M45Lazy.Cover (remains o).1 (o.size - 1) (pinned o m)

/-- **Is `m` a value of the first unknown?** Step M45 searches the cases of the remainders of what is left. -/
def ask (lim : M45Lazy.Limits) (o : Outcome n rows) (m : Nat) : Answer o m × M45Lazy.Work := M45Lazy.cover lim _ _ _

def says {o : Outcome n rows} {m : Nat} : Answer o m → Option Bool
  | .point .. => some true
  | .excluded .. => some false
  | .stopped _ => none

theorem says_iff {o : Outcome n rows} {m : Nat} {a : Answer o m} {b : Bool} (h : says a = some b) : (∃ ys, Rest o m ys) ↔ b = true := by
  cases a with
  | point y hl hy => cases h; exact ⟨fun _ => rfl, fun _ => ⟨y, hl, hy⟩⟩
  | excluded es ok => cases h; exact ⟨fun ⟨y, hy⟩ => absurd ⟨y, hy⟩ (M45Lazy.check_sound ok), nofun⟩
  | stopped => cases h

/-- **Two orders can't contradict each other**, whatever their ends are. -/
theorem ask_agree {o o' : Outcome n rows} (hk : KeepsFirst o) (hk' : KeepsFirst o') {m : Nat} {a : Answer o m} {a' : Answer o' m} {b b' : Bool}
    (h : says a = some b) (h' : says a' = some b') : b = b' :=
  Bool.eq_iff_iff.mpr ((says_iff h).symm.trans ((asked_iff hk m).trans ((asked_iff hk' m).symm.trans (says_iff h'))))

/-- **The hidden numbers put back**: a point of what is left gives a solution of the original rows with `m` as its first number. -/
theorem ask_witness {o : Outcome n rows} (hk : KeepsFirst o) {m : Nat} {ys : List Nat} (h : Rest o m ys) :
    (o.lift (m :: ys)).length = n ∧ Holds rows (o.lift (m :: ys)) ∧ o.kept.map (at0 (o.lift (m :: ys))) = m :: ys := by
  have hs := hk.size_pos
  obtain ⟨h1, h2, h3⟩ := lift_solution o (y := m :: ys) (by rw [List.length_cons, h.1]; omega) ((remains_iff o _).mp ((pin_all _ m _ ys).mp h.2))
  exact ⟨h1, h2, by rw [← forget_eq_kept o h1]; exact h3⟩

/-! ## The first unknown stays -/

theorem head_erase {x : Nat} (hx : x ≠ 0) : ∀ {xs : List Nat}, xs.head? = some 0 → (xs.erase x).head? = some 0
  | a :: xs, h => by
    cases h
    rw [M35Chain.erase_cons_if, ite_eq_right fun e => hx e.symm]; rfl

theorem head_foldl : ∀ {taken xs : List Nat}, 0 ∉ taken → xs.head? = some 0 → (taken.foldl List.erase xs).head? = some 0
  | [], _, _, h => h
  | x :: taken, xs, h0, h => head_foldl (taken := taken) (xs := xs.erase x) (fun hm => h0 (.tail _ hm)) (head_erase (fun e => h0 (e ▸ .head _)) h)

/-- An order without the first unknown keeps it. -/
theorem run_first {limit : Nat} {order : List Nat} (hn : 0 < n) (h : 0 ∉ order) : KeepsFirst (run limit n order rows) := by
  show (run limit n order rows).kept.head? = some 0
  rw [run_kept]
  refine head_foldl (fun h0 => h ?_) ?_
  · rw [← (run_order (limit := limit) (n := n) (order := order) (rows := rows)).1]; exact List.mem_append.mpr (.inl h0)
  · cases n with
    | zero => cases hn
    | succ n => rw [List.range_succ_eq_map]; rfl

theorem planned_first {p : Policy} {limit : Nat} {hidden : List Nat} (hn : 0 < n) (h : 0 ∉ hidden) : KeepsFirst (planned p limit n hidden rows) :=
  run_first hn fun h0 => h (plan_hidden 0 h0)

/-! ## The original term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)

section Term

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- **The answer for the original term**, in step M29's grammar, where the first unknown is the result. -/
theorem derives_iff_says (hf : FirstResult ρ e = true) {o : Outcome (system (numIx ρ) 0 e).1 (rowsOf (system (numIx ρ) 0 e).2)} (hk : KeepsFirst o)
    {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) {r : Answer o m} {b : Bool} (h : says r = some b) : Derives ρ e v ↔ b = true := by
  rw [derives_iff_visible hf o hk hv hm, ← says_iff h]
  have hs := hk.size_pos
  exact ⟨fun ⟨ys, hl, hy⟩ => ⟨ys, by rw [← hl]; rfl, (pin_all _ m _ ys).mpr ((remains_iff o _).mpr hy)⟩,
    fun ⟨ys, hl, hy⟩ => ⟨ys, by rw [hl]; exact hs.symm, (remains_iff o _).mp ((pin_all _ m _ ys).mp hy)⟩⟩

end Term

end Cleap.Bridge.M69Score
