import Cleap.Bridge.M7Member

/-!
# Cleap.Bridge.M21Point: from numbers that satisfy the rows to a derivation (step M21, an experiment)

doc/TASK-LEAN-PARALLEL-478.md M21; doc/reports/REPORT-M21.md. **No rule and no table reads this module.**

* **The gap** (M21.1). The rows of a request are read off the term, and `valueSystem_sol` says that a derivation gives numbers that satisfy
  them. That is what an exclusion needs. An answer needs the converse, which isn't true of every term. `Readable` names a grammar where it
  is: a total environment; private numbers bound first; comparisons as guards; the result one private number, perhaps plus a constant.
  `derives_iff_rows` is both directions. `M21Tests` has the terms outside it whose rows hold and which don't give the value.
* **The search** (M21.2). `box` goes through the numbers `0..B` for each unknown: the unknowns in the order of the rows (innermost binder
  first), each from its least number up. So the first solution met is the first in dictionary order (`box_says`). `sweep` does it for a
  list of sides, in turn. One unit of work is one number tried for one unknown.
* **What a miss says** (`Swept`): nothing in the box of a side that was gone through, and nothing at all beyond it. It isn't an exclusion.
* **Numbers from elsewhere** (M21.2, M21.4). A `Suggestion` has no proof in its type. `accept` checks it at a request and gives the
  library's own `Member ρ e v`, or the reason of the refusal. `orPoints` puts suggestions behind the library's finder.
* **Certificates keep their scope** (M21.4): `orPoints_old`, `orPoints_certified`, `certified_refuses`.
-/

namespace Cleap.Bridge.M21Point

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.NegTable (EnvTotal envIsTotal envIsTotal_iff Reaches Member MemberSource Inp RuleLib Table TableChecker statusAt)
open Cleap.Bridge.SumFibre (numIx sumView? afterLead num?_inj)
open Cleap.Bridge.AbsRules (leadAtoms)
open Cleap.Bridge.AnyWitness (valueAt? valueAt?_of_sol sumBody)
open Cleap.Bridge.ValueAnswer (reachOk reachOk_sound bodyOk atomTrue)
open Cleap.Bridge.WitnessLaw (isSum sumVal)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-! ## Rows and derivations -/

/-- **The grammar**: every public value is total, and the equation of the requested value is read. The second says that the term is
`let x := free; … guard &> … result` where the guards before the result are comparisons and the result is one private number, perhaps plus
a constant, and that the value is a number (`readable_body`). -/
def Readable (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Bool := envIsTotal ρ && !(valueCons ρ e v).isEmpty

/-- An equation is read only of a sum. -/
theorem sumBody_of_equation {pub : Nat → Int} : ∀ {n : Nat} {Δ : Ctx} {e : Tm Δ .nat} {p : List Int × Int},
    equation pub n e = some p → sumBody e = true := by
  intro n Δ e
  generalize hc : Ty.nat = c at e
  fun_induction equation pub n e with
  | case1 _ _ _ _ ih => intro p h; subst hc; unfold sumBody; exact ih rfl h
  | case2 _ _ _ e hne =>
    intro p h
    subst hc
    obtain ⟨d, hd, -⟩ := Option.map_eq_some_iff.mp h
    unfold sumBody
    split
    · exact (hne _ rfl).elim
    · show (sumView? _).isSome = true
      rw [hd]; rfl

/-- **What the grammar gives**: the environment is total, the result is a sum, and the value and the equation are numbers. -/
theorem readable_body (h : Readable ρ e v = true) : EnvTotal ρ ∧ sumBody e = true ∧
    ∃ (cs : List Int) (k : Int) (m : Nat), equation (numIx ρ) 0 e = some (cs, k) ∧ v.num? = some m ∧
      valueCons ρ e v = [⟨0, cs, k - m⟩, ⟨0, cs.map (-·), m - k⟩] := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨(envIsTotal_iff ρ).mp h1, ?_⟩
  have h2 : (valueCons ρ e v).isEmpty = false := by simpa only [Bool.not_eq_true'] using h2
  unfold valueCons at h2 ⊢
  split at h2
  · rename_i cs k m he hm
    split at h2
    · rename_i hc
      refine ⟨?_, cs, k, m, he, hm, ite_eq_left hc⟩
      cases a with
      | nat => exact sumBody_of_equation he
      | _ => cases v <;> cases hm
    · cases h2
  · cases h2

/-- What evaluates to the value passes the check of a member. -/
theorem reachOk_of_valueAt? {us : List Nat} : ∀ {Γ : Ctx} {c : Ty} {ρ : Env Γ} {e : Tm Γ c} {v : Val c},
    valueAt? us ρ e = some v → reachOk us ρ e v = true := by
  intro Γ c ρ e
  fun_induction valueAt? us ρ e with
  | case1 _ _ h => intro v hv; simp only [reachOk, bodyOk, h, hv, decide_true, Bool.and_self]
  | case2 => exact fun h => nomatch h
  | case3 _ _ _ _ ih => exact ih
  | case4 => exact fun h => nomatch h

/-- **The implication that was missing** (M21.1): in the grammar, numbers that satisfy the rows of the request are accepted by the check of
a member. The numbers are in the order of the rows, innermost binder first, and a member has them outermost first. -/
theorem reachOk_of_rows (h : Readable ρ e v = true) {y : List Nat} (hl : y.length = (valueSystem ρ e v).1)
    (hy : Sol (valueSystem ρ e v).2 y) : reachOk y.reverse ρ e v = true := by
  obtain ⟨hρ, hb, cs, k, m, he, hm, hc⟩ := readable_body h
  have h0 : nums 0 ρ = [] := by cases ρ <;> rfl
  have hr : y.reverse.reverse ++ nums 0 ρ = y := by rw [List.reverse_reverse, h0, List.append_nil]
  obtain ⟨w, hw, hq⟩ := valueAt?_of_sol (us := y.reverse) (Under.zero ρ) hρ hb
    (by rw [List.length_reverse]; exact hl)
    (by rw [hr]; exact fun c hc => hy c (List.mem_append_left _ hc))
  obtain ⟨m', hm', heq⟩ := hq cs k he
  rw [hr] at heq
  have h1 := hy _ (List.mem_append_right _ (hc ▸ List.Mem.head _))
  have h2 := hy _ (List.mem_append_right _ (hc ▸ List.Mem.tail _ (List.Mem.head _)))
  simp only [Con.holds, decide_eq_true_eq, dot_neg] at h1 h2
  have : m' = m := by omega
  exact reachOk_of_valueAt? (num?_inj hm' (this ▸ hm) ▸ hw)

/-- **Both directions** (M21.1): in the grammar, a total value is a result exactly when some numbers satisfy the rows. -/
theorem derives_iff_rows (h : Readable ρ e v = true) (hv : Total v) :
    Derives ρ e v ↔ ∃ y : List Nat, y.length = (valueSystem ρ e v).1 ∧ Sol (valueSystem ρ e v).2 y :=
  ⟨valueSystem_sol hv, fun ⟨_, hl, hy⟩ => (reachOk_sound (reachOk_of_rows h hl hy)).derives⟩

/-! ## One box -/

/-- What a search says: numbers, or that it went through everything, each with the work left; or that the work ran out. -/
inductive Boxed where
  | found (y : List Nat) (left : Nat)
  | empty (left : Nat)
  | spent
  deriving DecidableEq, Repr

/-- A row with a number for its first unknown. -/
def put (x : Nat) (c : Con) : Con :=
  match c.cs with
  | [] => c
  | d :: ds => ⟨c.guard, ds, d * x + c.k⟩

/-- The least that `Σ c · x` can be with every number at most `B`. -/
def low (B : Nat) : List Int → Int
  | [] => 0
  | c :: cs => (if c < 0 then c * B else 0) + low B cs

/-- The least number for the first unknown that a row leaves possible in the box. -/
def fromRow (B : Nat) (c : Con) : Nat :=
  match c.cs with
  | [] => 0
  | d :: ds => if d < 0 then up (c.k + low B ds) (-d) else 0

/-- One more than the largest number for the first unknown that a row leaves possible in the box, and 0 where it leaves none. -/
def toRow (B : Nat) (c : Con) : Nat :=
  match c.cs with
  | [] => if c.k ≤ 0 then B + 1 else 0
  | d :: ds =>
    if 0 < d then (-(c.k + low B ds) / d + 1).toNat
    else if d = 0 ∧ 0 < c.k + low B ds then 0 else B + 1

/-- Where the numbers for the first unknown start: the largest of what the rows say. -/
def start (B : Nat) : List Con → Nat
  | [] => 0
  | c :: gs => max (fromRow B c) (start B gs)

/-- One more than where they stop: the smallest of what the rows say, and of the box. -/
def stop (B : Nat) : List Con → Nat
  | [] => B + 1
  | c :: gs => min (toRow B c) (stop B gs)

/-- `count` numbers from `x` for the first unknown, each at the cost of one unit. -/
def walk (next : List Con → Nat → Boxed) (gs : List Con) : (count x left : Nat) → Boxed
  | 0, _, left => .empty left
  | _ + 1, _, 0 => .spent
  | count + 1, x, left + 1 =>
    match next (gs.map (put x)) left with
    | .found y l => .found (x :: y) l
    | .empty l => walk next gs count (x + 1) l
    | .spent => .spent

/-- **The box**: every list of `n` numbers up to `B`, in dictionary order, with `left` units of work. -/
def box (B : Nat) : (n : Nat) → List Con → (left : Nat) → Boxed
  | 0, gs, left => if gs.all (Con.holds · []) then .found [] left else .empty left
  | n + 1, gs, left => walk (box B n) gs (stop B gs - start B gs) (start B gs) left

/-! ### What it says -/

theorem put_holds (x : Nat) (c : Con) (y : List Nat) : (put x c).holds y = c.holds (x :: y) := by
  obtain ⟨g, cs, k⟩ := c
  cases cs with
  | nil => cases y <;> rfl
  | cons d ds =>
    refine decide_eq_decide.mpr ?_
    show dot ds y + (d * x + k) ≤ 0 ↔ d * x + dot ds y + k ≤ 0
    exact ⟨fun h => by omega, fun h => by omega⟩

theorem put_sol {x : Nat} {gs : List Con} {y : List Nat} : Sol (gs.map (put x)) y ↔ Sol gs (x :: y) := by
  constructor
  · exact fun h c hc => put_holds x c y ▸ h _ (List.mem_map_of_mem hc)
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact (put_holds x d y).trans (h d hd)

/-- Every number is at most `B`. -/
def Within (B : Nat) (y : List Nat) : Prop := ∀ x ∈ y, x ≤ B

theorem low_nonpos (B : Nat) : ∀ cs : List Int, low B cs ≤ 0
  | [] => Int.le_refl 0
  | c :: cs => by
    have := low_nonpos B cs
    unfold low
    split
    · have : c * (B : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · omega

theorem low_le {B : Nat} : ∀ {cs : List Int} {y : List Nat}, Within B y → low B cs ≤ dot cs y
  | [], _, _ => by unfold low dot; exact Int.le_refl 0
  | c :: cs, [], _ => low_nonpos B (c :: cs)
  | c :: cs, x :: y, h => by
    have ih := low_le (cs := cs) fun z hz => h z (.tail _ hz)
    have hx : (x : Int) ≤ B := Int.ofNat_le.mpr (h x (.head _))
    unfold low dot
    split
    · have := Int.mul_le_mul_of_nonpos_left (show c ≤ 0 by omega) hx
      omega
    · have : 0 ≤ c * (x : Int) := Int.mul_nonneg (by omega) (by omega)
      omega

theorem lt_toRow {B x : Nat} {c : Con} {y : List Nat} (hx : x ≤ B) (hy : Within B y) (h : c.holds (x :: y) = true) : x < toRow B c := by
  obtain ⟨g, cs, k⟩ := c
  cases cs with
  | nil =>
    have h : 0 + k ≤ 0 := of_decide_eq_true h
    show x < if k ≤ 0 then B + 1 else 0
    rw [ite_eq_left (by omega)]; omega
  | cons d ds =>
    have := low_le (cs := ds) hy
    have h : d * x + dot ds y + k ≤ 0 := of_decide_eq_true h
    simp only [toRow]
    split
    · rename_i hd
      have : (x : Int) ≤ -(k + low B ds) / d := (Int.le_ediv_iff_mul_le hd).mpr (by rw [Int.mul_comm]; omega)
      omega
    · split
      · rename_i hd
        rw [hd.1, Int.zero_mul] at h; omega
      · omega

theorem fromRow_le {B x : Nat} {c : Con} {y : List Nat} (hy : Within B y) (h : c.holds (x :: y) = true) : fromRow B c ≤ x := by
  obtain ⟨g, cs, k⟩ := c
  cases cs with
  | nil => exact Nat.zero_le _
  | cons d ds =>
    have := low_le (cs := ds) hy
    have h : d * x + dot ds y + k ≤ 0 := of_decide_eq_true h
    simp only [fromRow]
    split
    · have := up_le (s := k + low B ds) (m := -d) (d := x) (by omega) (by omega) (by rw [Int.neg_mul]; omega)
      omega
    · exact Nat.zero_le _

theorem start_le {B x : Nat} {y : List Nat} (hy : Within B y) : ∀ {gs : List Con}, Sol gs (x :: y) → start B gs ≤ x
  | [], _ => Nat.zero_le _
  | c :: _, h => Nat.max_le.mpr ⟨fromRow_le hy (h c (.head _)), start_le hy fun d hd => h d (.tail _ hd)⟩

theorem lt_stop {B x : Nat} {y : List Nat} (hx : x ≤ B) (hy : Within B y) : ∀ {gs : List Con}, Sol gs (x :: y) → x < stop B gs
  | [], _ => Nat.lt_succ_of_le hx
  | c :: _, h => Nat.lt_min.mpr ⟨lt_toRow hx hy (h c (.head _)), lt_stop hx hy fun d hd => h d (.tail _ hd)⟩

theorem stop_le (B : Nat) : ∀ gs : List Con, stop B gs ≤ B + 1
  | [] => Nat.le_refl _
  | _ :: gs => Nat.le_trans (Nat.min_le_right _ _) (stop_le B gs)

/-- Dictionary order, on lists of one length. -/
inductive First : List Nat → List Nat → Prop
  | nil : First [] []
  | less {x z : Nat} {y w : List Nat} : x < z → First (x :: y) (z :: w)
  | same {x : Nat} {y w : List Nat} : First y w → First (x :: y) (x :: w)

/-- **What a search of `n` numbers over the rows may claim**, by its reply. Running out claims nothing. -/
def Says (B n : Nat) (gs : List Con) : Boxed → Prop
  | .found y _ => y.length = n ∧ Within B y ∧ Sol gs y ∧ ∀ z : List Nat, z.length = n → Within B z → Sol gs z → First y z
  | .empty _ => ∀ z : List Nat, z.length = n → Within B z → ¬ Sol gs z
  | .spent => True

theorem walk_says {B n : Nat} {next : List Con → Nat → Boxed} (hn : ∀ gs left, Says B n gs (next gs left)) {gs : List Con} :
    ∀ {count x left : Nat}, (0 < count → x + count ≤ B + 1) →
      (∀ z w, w.length = n → z ≤ B → Within B w → Sol gs (z :: w) → x ≤ z ∧ z < x + count) →
      Says B (n + 1) gs (walk next gs count x left)
  | 0, x, left, _, hx => by
    intro z hl hz hs
    cases z with
    | nil => cases hl
    | cons z w =>
      have := hx z w (Nat.succ.inj hl) (hz z (.head _)) (fun u hu => hz u (.tail _ hu)) hs
      omega
  | count + 1, x, 0, _, _ => trivial
  | count + 1, x, left + 1, hc, hx => by
    have hc := hc (Nat.succ_pos _)
    have h := hn (gs.map (put x)) left
    unfold walk
    cases hr : next (gs.map (put x)) left with
    | spent => exact trivial
    | empty l =>
      -- no solution starts with `x`, so each starts with more
      rw [hr] at h
      refine walk_says hn (fun _ => by omega) fun z w hl hz hw hs => ?_
      have h1 := hx z w hl hz hw hs
      by_cases h2 : z = x
      · exact absurd (put_sol.mpr (h2 ▸ hs)) (h w hl hw)
      · exact ⟨by omega, by omega⟩
    | found y l =>
      rw [hr] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨congrArg (· + 1) h1, fun u hu => ?_, put_sol.mp h3, fun z hl hz hs => ?_⟩
      · cases hu with
        | head => omega
        | tail _ hu => exact h2 u hu
      · cases z with
        | nil => cases hl
        | cons z w =>
          have hl := Nat.succ.inj hl
          have hw : Within B w := fun u hu => hz u (.tail _ hu)
          have h5 := hx z w hl (hz z (.head _)) hw hs
          by_cases h6 : z = x
          · subst h6; exact .same (h4 w hl hw (put_sol.mpr hs))
          · exact .less (by omega)

/-- **The box is searched completely** (M21.2): what is found is the first solution in dictionary order, and where nothing is found no numbers
up to `B` satisfy the rows. -/
theorem box_says (B : Nat) : ∀ (n : Nat) (gs : List Con) (left : Nat), Says B n gs (box B n gs left)
  | 0, gs, left => by
    unfold box
    split
    · rename_i h
      refine ⟨rfl, (fun _ h => nomatch h), List.all_eq_true.mp h, fun z hl _ _ => ?_⟩
      rw [List.length_eq_zero_iff.mp hl]; exact .nil
    · rename_i h
      intro z hl _ hs
      rw [List.length_eq_zero_iff.mp hl] at hs
      exact h (List.all_eq_true.mpr hs)
  | n + 1, gs, left => by
    have := stop_le B gs
    refine walk_says (box_says B n) (fun _ => by omega) fun z w _ hz hw hs => ?_
    have h1 := start_le hw hs
    have h2 := lt_stop hz hw hs
    exact ⟨h1, by omega⟩

/-! ## Boxes in turn -/

/-- The reply of a search through several boxes. `cleared` is the last side whose box was gone through. -/
inductive Swept where
  /-- Numbers in the order of the rows, from the box of `side`. -/
  | found (side : Nat) (y : List Nat) (left : Nat)
  /-- Every box was gone through. **It says nothing beyond the last.** -/
  | missed (cleared : Option Nat) (left : Nat)
  /-- The work ran out in the box of `side`. -/
  | spent (cleared : Option Nat) (side : Nat)
  deriving DecidableEq, Repr

/-- The boxes of the sides in their order, sharing the units of work. -/
def sweep (n : Nat) (gs : List Con) : (sides : List Nat) → (cleared : Option Nat) → (left : Nat) → Swept
  | [], cleared, left => .missed cleared left
  | B :: Bs, cleared, left =>
    match box B n gs left with
    | .found y l => .found B y l
    | .empty l => sweep n gs Bs (some B) l
    | .spent => .spent cleared B

/-- No numbers up to the side satisfy the rows. -/
def Clear (n : Nat) (gs : List Con) (cleared : Option Nat) : Prop :=
  ∀ B, cleared = some B → ∀ z : List Nat, z.length = n → Within B z → ¬ Sol gs z

/-- **What a sweep may claim.** No reply says that the rows have no solution. -/
def Swept.Says (n : Nat) (gs : List Con) : Swept → Prop
  | .found B y _ => y.length = n ∧ Within B y ∧ Sol gs y ∧ ∀ z : List Nat, z.length = n → Within B z → Sol gs z → First y z
  | .missed c _ | .spent c _ => Clear n gs c

theorem sweep_says {n : Nat} {gs : List Con} : ∀ {sides : List Nat} {c : Option Nat} {left : Nat}, Clear n gs c →
    (sweep n gs sides c left).Says n gs
  | [], _, _, h => h
  | B :: Bs, c, left, h => by
    have hb := box_says B n gs left
    unfold sweep
    cases hr : box B n gs left with
    | found y l => rw [hr] at hb; exact hb
    | spent => exact h
    | empty l =>
      rw [hr] at hb
      exact sweep_says fun B' hB => by cases hB; exact hb

/-- **The bounds of the experiment**: the largest number is `2 ^ i - 1` in turn, up to 255. -/
def sides : List Nat := [0, 1, 3, 7, 15, 31, 63, 127, 255]

/-- The units of work for one request, all its boxes together. -/
def work : Nat := 100000

/-- **The search for one request** (M21.2), where the grammar is the one that its rows decide. -/
def seek? (sides : List Nat) (work : Nat) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Option Swept :=
  if Readable ρ e v then some (sweep (valueSystem ρ e v).1 (valueSystem ρ e v).2 sides none work) else none

/-! ## Numbers from anywhere, at a request -/

/-- **Numbers that someone suggests**, in the order of the rows (innermost binder first). Nothing in this type says that they are right. -/
structure Suggestion where
  numbers : List Nat
  /-- Who suggests them. It is for the reader, and no check reads it. -/
  origin : String
  deriving DecidableEq, Repr

/-- Why numbers aren't accepted at a request. Guards are counted from 1. -/
inductive Refusal where
  | length (needed supplied : Nat)
  | guard (number : Nat)
  /-- The guards hold, and the result is another number. -/
  | result (got : Option Nat)
  /-- The guards hold, and the result isn't evaluated: it isn't a sum of numbers. -/
  | unread
  deriving DecidableEq, Repr

/-- The check with its reason: every guard and the result are evaluated in the **term**, at the request's environment. -/
def why? (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (y : List Nat) : Option Refusal :=
  if reachOk y.reverse ρ e v then none
  else some <|
    if y.length ≠ (system (numIx ρ) 0 e).1 then .length (system (numIx ρ) 0 e).1 y.length
    else match Cleap.Bridge.AnyWitness.firstFail? y.reverse ρ e with
      | some g => .guard g
      | none => match valueAt? y.reverse ρ e with
        | some w => .result w.num?
        | none => .unread

theorem why?_none {y : List Nat} : why? ρ e v y = none ↔ reachOk y.reverse ρ e v = true := by
  unfold why?
  split
  · rename_i h; exact ⟨(fun _ => h), fun _ => rfl⟩
  · rename_i h; exact ⟨(fun h => nomatch h), fun h' => absurd h' h⟩

/-- **A suggestion checked at a request.** What comes back is the library's `Member`: the environment, the term and the value are in its type,
and so is the derivation. -/
def accept (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (s : Suggestion) : Except Refusal (Member ρ e v) :=
  match h : why? ρ e v s.numbers with
  | none => .ok { unknowns := s.numbers.reverse, reach := reachOk_sound (why?_none.mp h) }
  | some r => .error r

/-- What the check accepts is accepted, with these numbers. -/
theorem accept_ok {s : Suggestion} (h : reachOk s.numbers.reverse ρ e v = true) :
    ∃ m, accept ρ e v s = .ok m ∧ m.unknowns = s.numbers.reverse := by
  unfold accept
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i h'; rw [why?_none.mpr h] at h'; cases h'

/-- **Everything that the search finds is accepted at the request itself** (M21.2). -/
theorem seek?_accept {sides : List Nat} {work B l : Nat} {y : List Nat} {o : String} (h : seek? sides work ρ e v = some (.found B y l)) :
    ∃ m, accept ρ e v ⟨y, o⟩ = .ok m ∧ m.unknowns = y.reverse := by
  unfold seek? at h
  split at h
  · rename_i hr
    have hs := sweep_says (n := (valueSystem ρ e v).1) (gs := (valueSystem ρ e v).2) (sides := sides) (c := none) (left := work) nofun
    rw [Option.some.inj h] at hs
    exact accept_ok (reachOk_of_rows hr hs.1 hs.2.2.1)
  · cases h

/-- **What a miss says about the request**: numbers for a derivation, where there are any, aren't all in the box. It doesn't exclude the
value. -/
theorem seek?_missed {sides : List Nat} {work B l : Nat} (h : seek? sides work ρ e v = some (.missed (some B) l)) (hv : Total v)
    (hd : Derives ρ e v) : ∃ y : List Nat, y.length = (valueSystem ρ e v).1 ∧ Sol (valueSystem ρ e v).2 y ∧ ¬ Within B y := by
  unfold seek? at h
  split at h
  · have hs := sweep_says (n := (valueSystem ρ e v).1) (gs := (valueSystem ρ e v).2) (sides := sides) (c := none) (left := work) nofun
    rw [Option.some.inj h] at hs
    obtain ⟨y, hl, hy⟩ := valueSystem_sol hv hd
    exact ⟨y, hl, hy, fun hw => hs B rfl y hl hw hy⟩
  · cases h

/-! ## Beside the library's replies -/

/-- The first suggestion that checks. -/
def firstPoint? (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : List Suggestion → Option (Member ρ e v)
  | [] => none
  | s :: ss => match accept ρ e v s with
    | .ok m => some m
    | .error _ => firstPoint? ρ e v ss

/-- **Suggestions behind a finder** (M21.4): asked only where it has no member. This is a `MemberSource`, which is what `replyAt` takes. -/
def orPoints {body : Tm Γ a} (s : MemberSource body) (ps : List Suggestion) : MemberSource body := fun input v =>
  match s input v with
  | some m => some m
  | none => firstPoint? (Inp.env input) body v ps

section Reply
variable {body : Tm Γ a} {s : MemberSource body} {ps : List Suggestion} {input : Inp Γ} {L : RuleLib} {ck : TableChecker L}
  {tbl : Table L.Root}

/-- **A member that the library finds stays**, with its numbers. -/
theorem orPoints_old {m : Member (Inp.env input) body v} (h : s input v = some m) : orPoints s ps input v = some m := by
  unfold orPoints; rw [h]

/-- **Where the table has a certificate no suggestion is accepted**, whoever makes it. -/
theorem certified_refuses {c : L.Cert} (h : ck.check tbl ρ e v = some c) (hv : Total v) (p : Suggestion) :
    ∃ r, accept ρ e v p = .error r := by
  cases hp : accept ρ e v p with
  | error r => exact ⟨r, rfl⟩
  | ok m => exact absurd m.reach.derives (L.excl (ck.sound h).2 hv)

theorem firstPoint?_none (h : ∀ p ∈ ps, ∃ r, accept ρ e v p = .error r) : firstPoint? ρ e v ps = none := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨r, hr⟩ := h p (.head _)
    unfold firstPoint?
    rw [hr]
    exact ih fun q hq => h q (.tail _ hq)

/-- **Where the finder has nothing, a suggestion that checks is the reply**, with its numbers, outermost binder first. -/
theorem orPoints_new {m : Member (Inp.env input) body v} (h : s input v = none) (hm : firstPoint? (Inp.env input) body v ps = some m)
    (direct asked : Bool) :
    statusAt ck tbl (Inp.env input) body v direct asked ((orPoints s ps input v).map (·.unknowns)) =
      .hasResult (v.num?.getD 0) m.unknowns := by
  unfold orPoints; rw [h, hm]; rfl

/-- **So a certified reply is the same reply**, with its certificate and its listing (M21.4). A certificate about one value keeps saying what
it says when another value gets a member. -/
theorem orPoints_certified {c : L.Cert} (h : ck.check tbl (Inp.env input) body v = some c) (hv : Total v) (direct asked : Bool) :
    statusAt ck tbl (Inp.env input) body v direct asked ((orPoints s ps input v).map (·.unknowns)) =
      statusAt ck tbl (Inp.env input) body v direct asked ((s input v).map (·.unknowns)) := by
  unfold orPoints
  cases s input v with
  | some m => rfl
  | none => rw [firstPoint?_none fun p _ => certified_refuses h hv p]

end Reply

end Cleap.Bridge.M21Point
