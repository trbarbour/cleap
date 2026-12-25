import Cleap.Bridge.M23Round
import Cleap.Bridge.M25Box
import Cleap.Bridge.M31Query

/-!
# Cleap.Bridge.M31Partition: which requests have a result, as one statement (step M31, an experiment)

doc/TASK-LEAN-AFTER-562.md M31; doc/reports/REPORT-M31.md. Step M26 decided the 562 requests of set E with several kinds of evidence, and joined
them with a script. Here the join is a theorem about the requests themselves. **No rule and no table reads this module.**

* `Request`: a seed, a place in the set drawn from it, and what is asked. Its term is `Request.term`, which **draws the system from the seed**. So a
  table can't bring a system of its own, and evidence is always about the original term.
* `Partition`: the specification. The requests are different, each is on exactly one side, one side has results and the other has none.
  `Partition.unique`: there is at most one.
* `Evidence`: numbers, a sum, a derivation with rounding, or a box. Each is checked by the check of its own step, on the term.
* `run`: goes through a list of requests and a table together. It says what is wrong, and where.
* `run_append`: **the join.** Two parts that are accepted one after the other are accepted as one. `run_partition`: what is accepted is a partition.
-/

open Cleap.Source (Tm)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M13Sum (sumOk sumOk_sound)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M31Query

namespace Cleap.Bridge.M31Partition

/-! ## Set E, drawn from its seed -/

/-- The state of the generator, which is that of Lean's `StdGen`. `scripts/m31` compares the systems with those of step M17's program. -/
structure State where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def State.next (s : State) : State := ⟨40014 * s.a % 2147483563, 40692 * s.b % 2147483399⟩

/-- `k` steps at once. -/
def State.skip (s : State) (k : Nat) : State := ⟨40014 ^ k * s.a % 2147483563, 40692 ^ k * s.b % 2147483399⟩

/-- The number that a state gives, from 0. -/
def State.raw (s : State) : Nat := (s.a + (2147483561 - s.b)) % 2147483562

/-- `m` numbers from `-r` to `r`, the last one in front. -/
def ints (r : Nat) : Nat → State → List Int → List Int × State
  | 0, s, cs => (cs, s)
  | m + 1, s, cs => let t := s.next; ints r m t (((t.raw % (2 * r + 1) : Nat) - r : Int) :: cs)

/-- `m` guards over `n` unknowns, the last one in front: coefficients from -2 to 2, and a constant from -3 to 3. -/
def guards (n : Nat) : Nat → State → Guards → Guards × State
  | 0, s, gs => (gs, s)
  | m + 1, s, gs =>
    let (cs, t) := ints 2 n s []
    let u := t.next
    guards n m u ((cs, ((u.raw % 7 : Nat) - 3 : Int)) :: gs)

/-- 3 to 5 unknowns, and 4 to 7 guards. -/
def sizes (s : State) : Nat × Nat := (3 + s.next.raw % 3, 4 + s.next.next.raw % 4)

/-- **One system**: the number of unknowns and the guards. -/
def system₁ (s : State) : Nat × Guards := ((sizes s).1, (guards (sizes s).1 (sizes s).2 s.next.next []).1)

/-- The state after one system. -/
def after (s : State) : State := (guards (sizes s).1 (sizes s).2 s.next.next []).2

def start (seed : Nat) : State := ⟨seed % 2147483562 + 1, seed / 2147483562 % 2147483398 + 1⟩

/-- The state before the system at a place. -/
def stateAt (seed : Nat) : Nat → State
  | 0 => start seed
  | i + 1 => after (stateAt seed i)

/-- **The system at a place** of the set that is drawn from a seed. -/
def systemAt (seed index : Nat) : Nat × Guards := system₁ (stateAt seed index)

theorem ints_length (r : Nat) : ∀ (m : Nat) (s : State) (cs : List Int), (ints r m s cs).1.length = m + cs.length
  | 0, _, _ => (Nat.zero_add _).symm
  | m + 1, s, cs => by
    show (ints r m s.next (_ :: cs)).1.length = _
    rw [ints_length r m, List.length_cons]; omega

theorem guards_width (n : Nat) : ∀ (m : Nat) (s : State) (gs : Guards), (∀ g ∈ gs, g.1.length = n) → ∀ g ∈ (guards n m s gs).1, g.1.length = n
  | 0, _, _, h => h
  | m + 1, s, gs, h => guards_width n m _ _ fun g hg => by
    cases hg with
    | head => exact ints_length 2 n s []
    | tail _ hg => exact h g hg

theorem systemAt_fits (seed index : Nat) : Fits (systemAt seed index).1 (systemAt seed index).2 :=
  ⟨Nat.lt_of_lt_of_le (Nat.succ_pos 2) (Nat.le_add_right _ _), guards_width _ _ _ _ nofun⟩

/-! ### The state after a system, without drawing it -/

/-- The state after one system: two numbers for its sizes, and a number for each coefficient and each constant. -/
def jump (s : State) : State := let (n, m) := sizes s; s.skip (2 + m * (n + 1))

theorem next_skip (s : State) (k : Nat) : s.next.skip k = s.skip (k + 1) := by
  unfold State.next State.skip
  simp only [Nat.pow_succ, Nat.mul_assoc]
  rw [Nat.mul_mod (40014 ^ k) (_ % _), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod (40692 ^ k) (_ % _), Nat.mod_mod, ← Nat.mul_mod]

theorem ints_skip (r k : Nat) : ∀ (m : Nat) (s : State) (cs : List Int), (ints r m s cs).2.skip k = s.skip (m + k)
  | 0, s, _ => by rw [Nat.zero_add]; rfl
  | m + 1, s, cs => by
    show (ints r m s.next _).2.skip k = _
    rw [ints_skip r k m, next_skip]; congr 1; omega

theorem guards_skip (n k : Nat) : ∀ (m : Nat) (s : State) (gs : Guards), (guards n m s gs).2.skip k = s.skip (m * (n + 1) + k)
  | 0, s, _ => by rw [Nat.zero_mul, Nat.zero_add]; rfl
  | m + 1, s, gs => by
    show (guards n m (ints 2 n s []).2.next _).2.skip k = _
    rw [guards_skip n k m, next_skip, ints_skip, Nat.succ_mul]; congr 1; omega

/-- A state that was reached by a step. Then no step is needed to have both numbers below their moduli. -/
def State.Low (s : State) : Prop := s.skip 0 = s

theorem next_low (s : State) : s.next.Low := by
  unfold State.Low State.next State.skip
  simp only [Nat.pow_zero, Nat.one_mul, Nat.mod_mod]

theorem ints_low (r : Nat) : ∀ (m : Nat) (s : State) (cs : List Int), s.Low → (ints r m s cs).2.Low
  | 0, _, _, h => h
  | m + 1, s, _, _ => ints_low r m s.next _ (next_low s)

theorem guards_low (n : Nat) : ∀ (m : Nat) (s : State) (gs : Guards), s.Low → (guards n m s gs).2.Low
  | 0, _, _, h => h
  | m + 1, _, _, _ => guards_low n m _ _ (next_low _)

/-- **Nothing is lost by the jump.** -/
theorem jump_eq (s : State) : jump s = after s := by
  have h : (after s).Low := guards_low _ _ _ _ (next_low _)
  rw [← show (after s).skip 0 = after s from h]
  unfold after
  rw [guards_skip, next_skip, next_skip]
  unfold jump
  dsimp only
  congr 1; omega

def jumps : Nat → State → State
  | 0, s => s
  | k + 1, s => jumps k (jump s)

theorem jumps_eq {seed : Nat} : ∀ (k i : Nat), jumps k (stateAt seed i) = stateAt seed (i + k)
  | 0, _ => rfl
  | k + 1, i => by
    show jumps k (jump (stateAt seed i)) = _
    rw [jump_eq, show after (stateAt seed i) = stateAt seed (i + 1) from rfl, jumps_eq k (i + 1)]; congr 1; omega

/-! ## Requests -/

/-- **The key of a request.** With another seed or another question it is another request. -/
structure Request where
  seed : Nat
  index : Nat
  ask : Ask
  deriving DecidableEq, Repr

/-- **The original term**: `let …; guard &> … &> x`, with the system drawn from the seed. -/
def Request.term (r : Request) : Tm [] .nat := query (systemAt r.seed r.index).1 (systemAt r.seed r.index).2

def Request.Yes (r : Request) : Prop := M31Query.Yes r.term r.ask

/-- **The specification**: the requests are different, each of them is on one side and only once, and the sides are right. -/
structure Partition (requests yes no : List Request) : Prop where
  distinct : requests.Nodup
  /-- The two sides together are the requests: nothing is missing, repeated or added. -/
  whole : (yes ++ no).Perm requests
  yes : ∀ r ∈ yes, r.Yes
  no : ∀ r ∈ no, ¬ r.Yes

section Spec

variable {requests yes no yes' no' : List Request} {r : Request}

theorem Partition.mem_iff (p : Partition requests yes no) : r ∈ requests ↔ r ∈ yes ∨ r ∈ no :=
  p.whole.mem_iff.symm.trans List.mem_append

/-- **The first side has exactly the requests with a "yes".** -/
theorem Partition.yes_iff (p : Partition requests yes no) (h : r ∈ requests) : r ∈ yes ↔ r.Yes :=
  ⟨p.yes r, fun hr => (p.mem_iff.mp h).elim id fun hn => absurd hr (p.no r hn)⟩

theorem Partition.no_iff (p : Partition requests yes no) (h : r ∈ requests) : r ∈ no ↔ ¬ r.Yes :=
  ⟨p.no r, fun hr => (p.mem_iff.mp h).elim (fun hy => absurd (p.yes r hy) hr) id⟩

theorem Partition.disjoint (p : Partition requests yes no) (h : r ∈ yes) : r ∉ no := fun hn => p.no r hn (p.yes r h)

/-- **There is only one**, whatever evidence it was made from. -/
theorem Partition.unique (p : Partition requests yes no) (q : Partition requests yes' no') : (r ∈ yes ↔ r ∈ yes') ∧ (r ∈ no ↔ r ∈ no') := by
  have hy {a b a' b' : List Request} (p : Partition requests a b) (q : Partition requests a' b') (h : r ∈ a) : r ∈ a' :=
    (q.yes_iff (p.mem_iff.mpr (.inl h))).mpr (p.yes r h)
  have hn {a b a' b' : List Request} (p : Partition requests a b) (q : Partition requests a' b') (h : r ∈ b) : r ∈ b' :=
    (q.no_iff (p.mem_iff.mpr (.inr h))).mpr (p.no r h)
  exact ⟨⟨hy p q, hy q p⟩, hn p q, hn q p⟩

end Spec

/-! ## Evidence -/

/-- **What decides a request.** The first kind says yes, the others say no. -/
inductive Evidence where
  /-- Numbers for the unknowns, the innermost first. The first is the result (step M26). -/
  | point (numbers : List Nat)
  /-- How often each row is taken in a sum that can't hold (steps M14, M17, M24, M27). -/
  | sum (multipliers : List Int)
  /-- Sums and divisions with rounding (step M23). -/
  | rounding (derivation : Derivation)
  /-- A bounding sum for each unknown, and the work for the search in the box (step M25). -/
  | box (multipliers : List (List Int)) (work : Nat)
  deriving DecidableEq, Repr

def Evidence.positive : Evidence → Bool
  | .point .. => true
  | _ => false

/-- **The check of the step that the evidence comes from**, on the rows of the question. -/
def Evidence.check (n : Nat) (gs : Guards) (a : Ask) : Evidence → Bool
  | .point y => y.length == n && (rowsOf n gs a).all (·.holds y)
  | .sum ls => sumOk (rowsOf n gs a) (List.replicate n 0) ls
  | .rounding D => (M23Round.check n (rowsOf n gs a) D).isNone
  | .box lss work => (M25Box.judge true n (rowsOf n gs a) lss work).excludes

/-- **Accepted evidence is right** about the term and the question that was asked. -/
theorem Evidence.sound {n : Nat} {gs : Guards} {a : Ask} (hf : Fits n gs) : ∀ {E : Evidence}, E.check n gs a = true →
    if E.positive then Yes (query n gs) a else ¬ Yes (query n gs) a
  | .point y, h => by
    have h := Bool.and_eq_true_iff.mp h
    exact (yes_iff hf a).mpr ⟨y, eq_of_beq h.1, List.all_eq_true.mp h.2⟩
  | .sum _, h => fun hy => let ⟨y, hl, hy⟩ := (yes_iff hf a).mp hy; sumOk_sound h hy (hl ▸ LE.zeros y)
  | .rounding _, h => fun hy => let ⟨_, _, hy⟩ := (yes_iff hf a).mp hy; M23Round.check_sound (Option.isNone_iff_eq_none.mp h) hy
  | .box .., h => fun hy => let ⟨_, hl, hy⟩ := (yes_iff hf a).mp hy; M25Box.judge_excludes h hl hy

/-- **Two pieces of evidence for one request never disagree.** So a table may keep several, and nothing about them has to be compared. -/
theorem Evidence.agree {n : Nat} {gs : Guards} {a : Ask} (hf : Fits n gs) {E F : Evidence} (hE : E.check n gs a = true)
    (hF : F.check n gs a = true) : E.positive = F.positive := by
  have h1 := Evidence.sound hf hE
  have h2 := Evidence.sound hf hF
  revert h1 h2
  cases E.positive <;> cases F.positive <;> intro h1 h2
  · rfl
  · exact absurd (show Yes (query n gs) a from h2) h1
  · exact absurd (show Yes (query n gs) a from h1) h2
  · rfl

/-! ## The table and its check -/

/-- One line: the request, the evidence that counts, and more of it if there is any. -/
structure Entry where
  request : Request
  witness : Evidence
  others : List Evidence := []
  deriving DecidableEq, Repr

/-- **Why a table is refused.** -/
inductive Fault where
  /-- The next request has no line. -/
  | missing (expected : Request)
  /-- The line is about another request than the next one. -/
  | another (expected found : Request)
  /-- There is a line, and no request is left. -/
  | extra (found : Request)
  /-- The list of requests itself has another seed than the run. -/
  | seed (request : Request)
  /-- The list of requests itself goes back, or has one twice. -/
  | order (request : Request)
  /-- The evidence at this place, 0 for the witness, isn't accepted at the term. -/
  | evidence (request : Request) (number : Nat)
  deriving DecidableEq, Repr

/-- Where a run is: the next place in the set, and the state before it. -/
structure Mark where
  place : Nat
  state : State
  deriving DecidableEq, Repr

/-- The mark is one of the seed. -/
def Mark.At (m : Mark) (seed : Nat) : Prop := stateAt seed m.place = m.state

def begin (seed : Nat) : Mark := ⟨0, start seed⟩

theorem begin_at (seed : Nat) : (begin seed).At seed := rfl

/-- The first evidence that isn't accepted. -/
def firstBad (n : Nat) (gs : Guards) (a : Ask) : Nat → List Evidence → Option Nat
  | _, [] => none
  | i, E :: Es => if E.check n gs a then firstBad n gs a (i + 1) Es else some i

/-- **The check of a part**, from a mark on. It draws the systems on the way, and gives the mark after the last request. -/
def run (seed : Nat) : Mark → List Request → List Entry → Except Fault Mark
  | m, [], [] => .ok m
  | _, r :: _, [] => .error (.missing r)
  | _, [], t :: _ => .error (.extra t.request)
  | m, r :: rs, t :: ts =>
    if t.request ≠ r then .error (.another r t.request)
    else if r.seed ≠ seed then .error (.seed r)
    else if r.index < m.place then .error (.order r)
    else
      let s := jumps (r.index - m.place) m.state
      match firstBad (system₁ s).1 (system₁ s).2 r.ask 0 (t.witness :: t.others) with
      | some i => .error (.evidence r i)
      | none => run seed ⟨r.index + 1, jump s⟩ rs ts

/-- Whether a part is accepted and leads to a mark. -/
def leads (seed : Nat) (m : Mark) (rs : List Request) (ts : List Entry) (to : Mark) : Bool := match run seed m rs ts with
  | .ok m' => decide (m' = to)
  | .error _ => false

theorem leads_run {seed : Nat} {m to : Mark} {rs : List Request} {ts : List Entry} (h : leads seed m rs ts to = true) :
    run seed m rs ts = .ok to := by
  unfold leads at h
  split at h
  · rename_i hr; rw [hr, of_decide_eq_true h]
  · cases h

/-- **The join.** Where a part is accepted, the rest is checked from its mark, as if there had been one run. -/
theorem run_append {seed : Nat} {rs' : List Request} {ts' : List Entry} : ∀ {rs : List Request} {ts : List Entry} {m m' : Mark},
    run seed m rs ts = .ok m' → run seed m (rs ++ rs') (ts ++ ts') = run seed m' rs' ts'
  | [], [], _, _, h => by cases h; rfl
  | _ :: _, [], _, _, h | [], _ :: _, _, _, h => nomatch h
  | r :: rs, t :: ts, m, m', h => by
    simp only [List.cons_append]
    unfold run at h
    rw [run]
    split at h
    · cases h
    · rename_i h1
      rw [ite_eq_right h1]
      split at h
      · cases h
      · rename_i h2
        rw [ite_eq_right h2]
        split at h
        · cases h
        · rename_i h3
          rw [ite_eq_right h3]
          dsimp only at h ⊢
          split at h
          · cases h
          · exact run_append h

theorem firstBad_none {n : Nat} {gs : Guards} {a : Ask} : ∀ {Es : List Evidence} {i : Nat}, firstBad n gs a i Es = none →
    ∀ E ∈ Es, E.check n gs a = true
  | [], _, _, _, h => nomatch h
  | E :: Es, i, h, F, hF => by
    unfold firstBad at h
    split at h
    · rename_i hE
      cases hF with
      | head => exact hE
      | tail _ hF => exact firstBad_none h F hF
    · cases h

/-- What a line of an accepted table says. All its evidence is about the term of the request. -/
structure Entry.Right (t : Entry) : Prop where
  checked : ∀ E ∈ t.witness :: t.others, E.check (systemAt t.request.seed t.request.index).1 (systemAt t.request.seed t.request.index).2 t.request.ask = true

theorem Entry.Right.yes {t : Entry} (h : t.Right) (hp : t.witness.positive = true) : t.request.Yes := by
  have := Evidence.sound (systemAt_fits ..) (h.checked _ (.head _)); rwa [ite_eq_left hp] at this

theorem Entry.Right.no {t : Entry} (h : t.Right) (hp : t.witness.positive = false) : ¬ t.request.Yes := by
  have := Evidence.sound (systemAt_fits ..) (h.checked _ (.head _)); rwa [ite_eq_right (hp ▸ Bool.false_ne_true)] at this

/-- **What an accepted part establishes**: its lines are the requests in their order, which go up, and all the evidence is right. The mark at the end
is again one of the seed, so the next part may start there. -/
theorem run_sound {seed : Nat} : ∀ {rs : List Request} {ts : List Entry} {m m' : Mark}, m.At seed → run seed m rs ts = .ok m' →
    m'.At seed ∧ ts.map (·.request) = rs ∧ (∀ r ∈ rs, r.seed = seed ∧ m.place ≤ r.index) ∧ rs.Pairwise (·.index < ·.index) ∧ ∀ t ∈ ts, t.Right
  | [], [], _, _, hm, h => by cases h; exact ⟨hm, rfl, nofun, .nil, nofun⟩
  | _ :: _, [], _, _, _, h | [], _ :: _, _, _, _, h => nomatch h
  | r :: rs, t :: ts, m, m', hm, h => by
    unfold run at h
    split at h
    · cases h
    · rename_i h1
      have h1 : t.request = r := Decidable.not_not.mp h1
      split at h
      · cases h
      · rename_i h2
        have h2 : r.seed = seed := Decidable.not_not.mp h2
        split at h
        · cases h
        · rename_i h3
          have h3 := Nat.not_lt.mp h3
          dsimp only at h
          split at h
          · cases h
          · rename_i h4
            have hs : jumps (r.index - m.place) m.state = stateAt seed r.index := by
              rw [← show stateAt seed m.place = m.state from hm, jumps_eq]; congr 1; omega
            rw [hs] at h h4
            have hn : Mark.At ⟨r.index + 1, jump (stateAt seed r.index)⟩ seed := (jump_eq _).symm
            obtain ⟨k1, k2, k3, k4, k5⟩ := run_sound hn h
            refine ⟨k1, by rw [List.map_cons, h1, k2], ?_, .cons (fun q hq => (k3 q hq).2) k4, ?_⟩
            · intro q hq
              cases hq with
              | head => exact ⟨h2, h3⟩
              | tail _ hq => exact ⟨(k3 q hq).1, Nat.le_trans h3 (Nat.le_of_succ_le (k3 q hq).2)⟩
            · intro u hu
              cases hu with
              | head =>
                refine ⟨fun E hE => ?_⟩
                have := firstBad_none h4 E hE
                rw [h1]
                unfold systemAt
                rw [h2]; exact this
              | tail _ hu => exact k5 u hu

/-! ## The two sides -/

/-- The requests with a "yes", and those with a "no", as the witnesses say. -/
def yesOf (ts : List Entry) : List Request := (ts.filter (·.witness.positive)).map (·.request)
def noOf (ts : List Entry) : List Request := (ts.filter (!·.witness.positive)).map (·.request)

theorem sides_perm : ∀ ts : List Entry, (yesOf ts ++ noOf ts).Perm (ts.map (·.request))
  | [] => .nil
  | t :: ts => by
    have ih := sides_perm ts
    unfold yesOf noOf at ih ⊢
    cases h : t.witness.positive
    · rw [List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true), List.filter_cons_of_pos (by rw [h]; rfl)]
      exact List.perm_middle.trans (ih.cons _)
    · rw [List.filter_cons_of_pos (p := fun t : Entry => t.witness.positive) h, List.filter_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]
      exact ih.cons _

/-- **An accepted table is a partition of its requests.** -/
theorem run_partition {seed : Nat} {rs : List Request} {ts : List Entry} {m m' : Mark} (hm : m.At seed) (h : run seed m rs ts = .ok m') :
    Partition rs (yesOf ts) (noOf ts) := by
  obtain ⟨-, h1, -, h2, h3⟩ := run_sound hm h
  refine ⟨h2.imp fun {a b} (h : a.index < b.index) (e : a = b) => Nat.lt_irrefl _ (e ▸ h), h1 ▸ sides_perm ts, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have ht := List.mem_filter.mp ht
    exact (h3 t ht.1).yes ht.2
  · intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have ht := List.mem_filter.mp ht
    exact (h3 t ht.1).no (Bool.not_eq_true' _ ▸ ht.2)

end Cleap.Bridge.M31Partition
