import Cleap.Bridge.NegFindChange
import Cleap.Bridge.M163Any

/-!
# Cleap.Bridge.M171Change: how one chosen input has to change, in a query that gives names to sums (step M171, an experiment)

doc/TASK-LEAN-AFTER-1314.md M171; doc/reports/REPORT-M171.md. `#logic_neg_find (changing := x)` opens an input in the rows of a plain list of guards only. Step M163's reader, `plan`, goes over the query once and keeps
for each name **one coefficient for each unknown and a constant**. So an input can stay open there with no new reader: **it is the first unknown, bound before the query's own.**

* `openRows`: `plan` with input `i` as the first unknown and the other inputs as constants.
* `plan_fix`: **putting a number in afterwards gives exactly what the reader gives when it is there from the start.** `openRows_put` says so of an input: these are the rows of the query as it is asked with the new number.
* `openRows_iff`: so the query has a result at the number `m` of this input exactly where some private numbers and `m` satisfy the rows.
* `answer?`, `answer_ok`: step M167's answer, from these rows. Where a guard or the result isn't read there are no rows, and **no answer**, also not from the guards that are read.

No rule, table or command uses this.
-/

namespace Cleap.Bridge.M171Change

open Cleap.Source (Ctx Ty Tm Var Val Env Rel Total Derives)
open Cleap.Bridge.LeastPoint (Con Sol dot)
open Cleap.Bridge.M23Round (Derivation Refused check check_sound)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (Bound inputs)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M163Plan (Lin Plan Ops lins sum find row scale addN plan eval cons shiftCon)
open Cleap.Bridge.M163Any (anyRows constants)
open Cleap.Bridge.M167Repair (Far Works Answer reach short reach_iff short_iff isNumber)
open Cleap.Bridge.NegFind.Change (numbers putN numbers_eq reads_put)

/-! ## Putting a number in for the first unknown

With `n` more unknowns after it, the first unknown's coefficient is at position `n`. -/

/-- A sum with `m` for the unknown at position `n`. -/
def Lin.fix (n m : Nat) (d : Lin) : Lin := ⟨d.cs.take n, d.k + d.cs.getD n 0 * m⟩

/-- A row with `m` for the unknown at position `n`. -/
def fixCon (n m : Nat) (c : Con) : Con := ⟨c.guard, c.cs.take n, c.k + c.cs.getD n 0 * m⟩

theorem take_addN : ∀ (n : Nat) (cs ds : List Nat), (addN cs ds).take n = addN (cs.take n) (ds.take n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp [addN]
  | _ + 1, _ :: _, [] => by simp [addN]
  | n + 1, _ :: cs, _ :: ds => congrArg _ (take_addN n cs ds)

theorem getD_addN : ∀ (n : Nat) (cs ds : List Nat), (addN cs ds).getD n 0 = cs.getD n 0 + ds.getD n 0
  | _, [], _ => by simp [addN]
  | _, _ :: _, [] => by simp [addN]
  | 0, _ :: _, _ :: _ => rfl
  | n + 1, _ :: cs, _ :: ds => getD_addN n cs ds

theorem take_scale (c : Int) : ∀ (n : Nat) (ds : List Nat) (zs : List Int), (scale c ds zs).take n = scale c (ds.take n) (zs.take n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => by simp [scale]
  | n + 1, _ :: ds, [] => congrArg _ ((take_scale c n ds []).trans (by rw [List.take_nil]))
  | n + 1, _ :: ds, _ :: zs => congrArg _ (take_scale c n ds zs)

theorem getD_scale (c : Int) : ∀ (n : Nat) (ds : List Nat) (zs : List Int), (scale c ds zs).getD n 0 = c * (ds.getD n 0 : Nat) + zs.getD n 0
  | _, [], _ => by simp [scale]
  | 0, _ :: _, [] => by simp [scale]
  | 0, _ :: _, _ :: _ => rfl
  | n + 1, _ :: ds, [] => getD_scale c n ds []
  | n + 1, _ :: ds, _ :: zs => getD_scale c n ds zs

/-- **The reader of sums does the same after a change of what the names stand for** that keeps to its three operations. -/
theorem sum_map {α β : Type} {o : Ops α} {o' : Ops β} (f : α → β) (h0 : f o.zero = o'.zero) (h1 : ∀ d, f (o.succ d) = o'.succ (f d)) (h2 : ∀ d e, f (o.add d e) = o'.add (f d) (f e))
    {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option α)) : sum o' (σ.map (Option.map f)) e = (sum o σ e).map f := by
  fun_induction sum o σ e with
  | case1 _ _ σ x => exact M163Plan.find_map _ σ x
  | case2 => exact congrArg some h0.symm
  | case3 _ σ e ih =>
    rw [sum, ih]
    cases sum o σ e with
    | none => rfl
    | some d => exact congrArg some (h1 d).symm
  | case4 _ σ e z d d' hd' hd ih ih' =>
    rw [sum, ih, ih', hd, hd']
    exact congrArg some (h2 d d').symm
  | case5 _ σ e z hn ih ih' =>
    rw [sum, ih, ih']
    cases h : sum o σ e with
    | none => rfl
    | some d => cases h' : sum o σ z with
      | none => rfl
      | some d' => exact (hn d d' h h').elim
  | case6 _ _ _ σ e body ih ih' => rw [sum, ih]; exact ih'
  | case7 _ _ σ e h1 h2 h3 h4 h5 =>
    rw [sum]
    · rfl
    all_goals assumption

variable {n m : Nat}

theorem sum_fix {Δ : Ctx} {c : Ty} (e : Tm Δ c) (σ : List (Option Lin)) : sum lins (σ.map (Option.map (Lin.fix n m))) e = (sum lins σ e).map (Lin.fix n m) := by
  refine sum_map (Lin.fix n m) ?_ (fun d => ?_) (fun d e => ?_) e σ
  · simp [Lin.fix, lins]
  · simp only [Lin.fix, lins, Lin.succ, Lin.mk.injEq, true_and]; omega
  · simp only [Lin.fix, lins, Lin.add, take_addN, getD_addN, Lin.mk.injEq, true_and, Nat.add_mul]; omega

theorem row_fix {σ : List (Option Lin)} {Δ : Ctx} : ∀ (ts : List (Int × Var Δ .nat)),
    row n (σ.map (Option.map (Lin.fix n m))) ts = (row (n + 1) σ ts).map fun r => (r.1.take n, r.2 + r.1.getD n 0 * (m : Int))
  | [] => by simp [row, List.take_replicate]
  | (c, x) :: ts => by
    unfold row
    rw [M163Plan.find_map, row_fix ts]
    cases find σ x with
    | none => rfl
    | some d => cases row (n + 1) σ ts with
      | none => rfl
      | some r =>
        simp only [Option.map_some, Lin.fix, take_scale, getD_scale, Option.some.injEq, Prod.mk.injEq, true_and, Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
        omega

theorem cons_fix (g : Nat) (cs : List Int) (k : Int) (r : Rel) : cons g (cs.take n) (k + cs.getD n 0 * (m : Int)) r = (cons g cs k r).map (fixCon n m) := by
  have h : ∀ (cs : List Int) (n : Nat), (cs.map (-·)).getD n 0 = -cs.getD n 0 := by
    intro cs
    induction cs with
    | nil => intro n; rfl
    | cons c cs ih => intro n; cases n with
      | zero => rfl
      | succ n => exact ih n
  cases r with
  | le => rfl
  | eq =>
    simp only [cons, List.map_cons, List.map_nil, fixCon, List.map_take, h, List.cons.injEq, Con.mk.injEq, true_and, and_true, Int.neg_mul]
    omega

/-- What the reader found, with `m` for the first unknown. -/
def Plan.fix (m : Nat) (p : Plan) : Plan := ⟨p.unknowns - 1, p.rows.map (fixCon (p.unknowns - 1) m), Lin.fix (p.unknowns - 1) m p.result⟩

/-- **A number put in afterwards is as good as one that was there from the start**: the rows are the same, one by one, and so is the result. -/
theorem plan_fix {Δ : Ctx} {a : Ty} (e : Tm Δ a) {N g : Nat} (σ : List (Option Lin)) (acc : List Con) : ∀ {n : Nat}, N = n + 1 →
    plan n g (σ.map (Option.map (Lin.fix n m))) (acc.map (fixCon n m)) e = (plan N g σ acc e).map (Plan.fix m) := by
  fun_induction plan N g σ acc e with
  | case1 _ _ N g σ acc body ih =>
    rintro n rfl
    rw [plan, ← ih (n := n + 1) rfl]
    simp only [List.map_cons, List.map_map, Option.map_some]
    congr 1
    · refine congr (congrArg _ (congrArg some ?_)) (List.map_congr_left fun d _ => ?_)
      · simp [Lin.fix, Lin.last]
      · cases d with
        | none => rfl
        | some d => rfl
  | case2 _ _ N g σ acc b e body hne ih =>
    rintro n rfl
    rw [plan, ← ih rfl, List.map_cons, sum_fix]
    exact hne
  | case3 _ _ N g σ acc r ts k e cs k' hr ih =>
    rintro n rfl
    rw [plan, row_fix, hr, ← ih rfl]
    simp only [Option.map_some, List.map_append, ← cons_fix]
    rw [show k' + cs.getD n 0 * ↑m + k = k' + k + cs.getD n 0 * ↑m by omega]
  | case4 _ _ N g σ acc r ts k e hr =>
    rintro n rfl
    rw [plan, row_fix, hr]; rfl
  | case5 _ _ N g σ acc e h1 h2 h3 =>
    rintro n rfl
    rw [plan]
    · rw [sum_fix, ← List.map_reverse]
      cases sum lins σ e <;> rfl
    all_goals assumption

theorem dot_fix : ∀ (cs : List Int) (x : List Nat), dot cs (x ++ [m]) = dot (cs.take x.length) x + cs.getD x.length 0 * m
  | [], x => by simp [dot]
  | c :: cs, [] => by show c * (m : Int) + dot cs [] = 0 + c * m; rw [M163Plan.dot_nil]; omega
  | c :: cs, y :: ys => by
    show c * (y : Int) + dot cs (ys ++ [m]) = c * (y : Int) + dot (cs.take ys.length) ys + cs.getD ys.length 0 * m
    rw [dot_fix cs ys]; omega

theorem sol_fix {gs : List Con} {x : List Nat} (hx : x.length = n) : Sol (gs.map (fixCon n m)) x ↔ Sol gs (x ++ [m]) := by
  subst hx
  have h (c : Con) : (fixCon x.length m c).holds x = c.holds (x ++ [m]) := by
    simp only [Con.holds, fixCon, dot_fix]
    exact decide_eq_decide.mpr (by constructor <;> intro _ <;> omega)
  simp only [Sol, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h]

/-! ## One open input -/

/-- What the inputs stand for: input `i` is the unknown, and the others are constants. -/
def opened : {Γ : Ctx} → Nums Γ → Nat → List (Option Lin)
  | _, .nil, _ => []
  | .nat :: _, .cons _ ns, 0 => some .last :: constants ns
  | a :: _, .cons n ns, 0 => constants (.cons n ns : Nums (a :: _))
  | _, .cons n ns, i + 1 => n.map (⟨[], ·⟩) :: opened ns i

/-- **The number of unknowns and the rows, with input `i` open.** It is the last unknown. `none` where something of the query isn't read. -/
def openRows {Γ : Ctx} {a : Ty} (ns : Nums Γ) (e : Tm Γ a) (i : Nat) : Option (Nat × List Con) := (plan 1 1 (opened ns i) [] e).map fun p => (p.unknowns, p.rows)

theorem fix_constants {Γ : Ctx} (ns : Nums Γ) : (constants ns).map (Option.map (Lin.fix 0 m)) = constants ns := by
  simp only [constants, List.map_map]
  refine List.map_congr_left fun d _ => ?_
  cases d <;> simp [Lin.fix]

theorem opened_put : ∀ {Γ : Ctx} (ns : Nums Γ) (i : Nat), (opened ns i).map (Option.map (Lin.fix 0 m)) = constants (putN ns i m)
  | _, .nil, _ => rfl
  | a :: _, .cons n ns, 0 => by
    cases a <;> first | exact fix_constants (.cons n ns) | skip
    show some (Lin.fix 0 m .last) :: _ = some ⟨[], m⟩ :: constants ns
    rw [fix_constants]; simp [Lin.fix, Lin.last]
  | a :: _, .cons n ns, i + 1 => by
    have h : (n.map fun k => (⟨[], k⟩ : Lin)).map (Lin.fix 0 m) = n.map (⟨[], ·⟩) := by cases n <;> simp [Lin.fix]
    have h : (n.map fun k => (⟨[], k⟩ : Lin)).map (Lin.fix 0 m) :: (opened ns i).map (Option.map (Lin.fix 0 m)) = n.map (⟨[], ·⟩) :: constants (putN ns i m) := by
      rw [h, opened_put ns i]
    cases a <;> exact h

section Meaning

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ a} {i : Nat}

/-- **Opening an input and putting `m` in gives the rows of the query as it is asked with `m`.** -/
theorem openRows_put (m : Nat) : anyRows (putN ns i m) e = (openRows ns e i).map fun s => (s.1 - 1, s.2.map (fixCon (s.1 - 1) m)) := by
  unfold anyRows openRows
  rw [← opened_put, show plan 0 1 _ [] e = _ from plan_fix e (opened ns i) [] rfl, Option.map_map, Option.map_map]
  rfl

/-- **The query has a result at the number `m` of input `i` exactly where some private numbers and `m` satisfy the rows.** -/
theorem openRows_iff (h : Reads ρ ns) {N : Nat} {gs : List Con} (hr : openRows ns e i = some (N, gs)) (m : Nat) :
    (∃ v, Total v ∧ Derives (put ρ i m) e v) ↔ ∃ x : List Nat, x.length = N - 1 ∧ Sol gs (x ++ [m]) := by
  rw [M163Any.any_iff (reads_put h i m) (by rw [openRows_put, hr]; rfl)]
  exact exists_congr fun x => and_congr_right fun hx => sol_fix hx

/-- **Evidence against a whole range**: no number of this input that keeps to the bounds has a result. -/
theorem range_none (h : Reads ρ ns) {N : Nat} {gs : List Con} (hr : openRows ns e i = some (N, gs)) (hN : 0 < N) {bs : List Bound} {D : Derivation}
    (hD : check N (gs ++ bs.map (Bound.row N (N - 1))) D = none) {m : Nat} (hm : ∀ b ∈ bs, b.Holds [m]) : ¬ ∃ v, Total v ∧ Derives (put ρ i m) e v := fun hv => by
  obtain ⟨x, hx, hs⟩ := (openRows_iff h hr m).mp hv
  refine check_sound hD (y := x ++ [m]) fun c hc => ?_
  rcases List.mem_append.mp hc with hc | hc
  · exact hs c hc
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have := Bound.row_holds (x := x) (hm b hb)
    rw [List.length_append, hx, show N - 1 + [m].length = N from Nat.sub_add_cancel hN] at this
    exact this

end Meaning

/-! ## The answer -/

/-- Why there is no answer. -/
inductive Withheld where
  /-- There is no such input, or it isn't a number, or its number isn't known. -/
  | input
  /-- A guard, a name in a guard, or the result isn't read. -/
  | unread
  /-- The proposed number is today's, or in the other direction. -/
  | direction
  | refused (r : Refused)
  deriving DecidableEq, Repr

/-- Today's number of input `i`. -/
def today? : {Γ : Ctx} → Nums Γ → Nat → Option Nat
  | _, .nil, _ => none
  | .nat :: _, .cons n _, 0 => n
  | _ :: _, .cons _ _, 0 => none
  | _, .cons _ ns, i + 1 => today? ns i

theorem today_eq : ∀ {Γ : Ctx} {ns : Nums Γ} {i a : Nat}, today? ns i = some a → (numbers ns).getD i 0 = a
  | [], .nil, _, _, h => nomatch h
  | b :: _, .cons n _, 0, _, h => by
    cases b <;> first | exact absurd (show none = some _ from h) nofun | exact congrArg (·.getD 0) (show n = some _ from h)
  | b :: _, .cons _ ns, i + 1, a, h => by
    have h : today? ns i = some a := by cases b <;> exact h
    exact (show (numbers (.cons _ ns)).getD (i + 1) 0 = (numbers ns).getD i 0 from rfl).trans (today_eq h)

/-- **The answer**, from what a search proposes (`M167Repair.Found`). A plan that is wrong or missing only costs the word "exactly". -/
def answer? {Γ : Ctx} (ns : Nums Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (f : M167Repair.Found) : Except Withheld Answer :=
  match today? ns i, openRows ns e i with
  | none, _ => .error .input
  | _, none | _, some (0, _) => .error .unread
  | some a, some (p + 1, gs) => match f with
    | .never D => match check (p + 1) (gs ++ [reach side a].map (Bound.row (p + 1) p)) D with
      | some r => .error (.refused r)
      | none => .ok .never
    | .upTo n D us =>
      if n ≠ a ∧ Far side a n then match check (p + 1) (gs ++ [reach side a, short side n].map (Bound.row (p + 1) p)) D with
        | some r => .error (.refused r)
        | none => .ok (if us.any fun us => (eval us (M163Any.inputs (putN ns i n)) e).isSome then .exactly n else .atLeast n)
      else .error .direction

section Meaning

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side} {f : M167Repair.Found} {a : Answer}

/-- **What an answer says holds**, in step M167's words about the query's own term and environment. -/
theorem answer_ok (h : Reads ρ ns) (ha : answer? ns e i side f = .ok a) : a.Means ρ e i side := by
  unfold answer? at ha
  split at ha
  · cases ha
  · cases ha
  · cases ha
  · rename_i t p gs ht hr
    have ht : (inputs ρ).getD i 0 = t := by rw [← numbers_eq h]; exact today_eq ht
    have none_ {bs : List Bound} {D : Derivation} (hD : check (p + 1) (gs ++ bs.map (Bound.row (p + 1) p)) D = none) := fun m => range_none h hr (Nat.succ_pos p) hD (m := m)
    split at ha
    · split at ha
      · cases ha
      · rename_i hD
        cases ha
        intro m ⟨hm, hv⟩
        rw [ht] at hm
        exact none_ hD m (fun b hb => List.mem_singleton.mp hb ▸ reach_iff.mpr hm) hv
    · split at ha
      · rename_i n D us hn
        split at ha
        · cases ha
        · rename_i hD
          have least : ∀ m, Works ρ e i side m → Far side n m := fun m ⟨hm, hv⟩ => Decidable.byContradiction fun hf => by
            rw [ht] at hm
            refine none_ hD m (fun b hb => ?_) hv
            cases hb with
            | head => exact reach_iff.mpr hm
            | tail _ hb => exact List.mem_singleton.mp hb ▸ short_iff.mpr hf
          subst ht
          cases ha
          split
          · rename_i hp
            cases us with
            | none => cases hp
            | some us =>
              obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hp
              obtain ⟨v, h1, h2⟩ := M163Plan.eval_at us _ e (M163Any.gives (reads_put h i n)) hr
              exact ⟨hn.1, ⟨hn.2, v, M163Plan.total_of_num? h1, h2.derives⟩, least⟩
          · exact ⟨hn.1, hn.2, least⟩
      · cases ha

/-- The same from the reading of the request that the plain reply has too. -/
theorem answer_reading {input : NegTable.Inp Γ} (h : NegFind.Reading input (.any : M33First.Ask .nat) ns none) (ha : answer? ns e i side f = .ok a) : a.Means (NegTable.Inp.env input) e i side :=
  answer_ok h.inputs ha

end Meaning

end Cleap.Bridge.M171Change
