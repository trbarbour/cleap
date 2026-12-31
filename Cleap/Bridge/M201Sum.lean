import Cleap.Bridge.M170Value
import Cleap.Bridge.M191Parts

/-!
# Cleap.Bridge.M201Sum: how much is excluded where an alternative's result is a sum (step M201)

doc/TASK-LEAN-AFTER-1508.md M201; doc/reports/REPORT-M201.md. Step M191 explains the table's evidence for a query with a choice, one tree of splits for each alternative. It can compare the requested value with the guards only if the
result is one unknown, or one more or less. Here the result may be any sum, such as `x + x`, read by step M163's plan: **one coefficient for each unknown**. So `x + x` and a name for it are `2·x`, and `x + y` stays a sum of two.

* `only`: the alternative with some of its guards, counted along its text, also after a name. `only_derives`: it has all results of the alternative.
* `explainSum`: **the check of a tree on the alternative with the shown guards alone**, with the two rows "the result is at most `m`" and "at least `m`". `sum_ok`: so what it says holds there, and of the alternative as it was written.
* `Piece`, `explainPieces`, `pieces_ok`: one explanation for each alternative, step M191's or this one. **The query excludes exactly what every alternative excludes.**
* `sumTree`: the tree of the table's evidence. It puts the value in first and raises least numbers, as step M191 does. If the value is shared out between two unknowns, there is a case for each number of the first. Nothing else is searched for.

**Nothing here is trusted but the check.** `#logic_neg_show (explaining)` uses this (step M201A, `Cleap.Bridge.M191Explain`).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M201Sum

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.ValRule (LineCert)
open Cleap.Bridge.Alts (lines lines_iff)
open Cleap.Bridge.M50Numbers (Nums Reads read reads_read)
open Cleap.Bridge.M149Multipliers (taken guards)
open Cleap.Bridge.M158Value (Scope)
open Cleap.Bridge.M163Plan (Lin Plan)
open Cleap.Bridge.M168Split (Joint Out)
open Cleap.Bridge.M170Value (planOf pair sol_pair valueRows rows_iff)
open Cleap.Bridge.M177Tree
open Cleap.Bridge.M191Parts

/-! ## An alternative with some of its guards -/

/-- **The term with the guards that `keep` names**, by their places in its text from `g` on. Names and unknowns stay. -/
def only (keep : Nat → Bool) : Nat → {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | g, _, _, .guard (.atom r ts k) e => if keep g then .guard (.atom r ts k) (only keep (g + 1) e) else only keep (g + 1) e
  | g, _, _, .let_ e body => .let_ e (only keep g body)
  | _, _, _, e => e

/-- **Fewer guards, more results.** -/
theorem only_derives {keep : Nat → Bool} {g : Nat} {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ e v → Derives ρ (only keep g e) v := by
  fun_induction only keep g e with
  | case1 _ _ _ _ _ _ _ _ ih =>
    intro ρ v hd
    rcases Derives.guard_iff.mp hd with rfl | ⟨hc, hd⟩
    · exact .bot
    · exact .guard hc (ih hd)
  | case2 _ _ _ _ _ _ _ _ ih =>
    intro ρ v hd
    rcases Derives.guard_iff.mp hd with rfl | ⟨_, hd⟩
    · exact .bot
    · exact ih hd
  | case3 _ _ _ _ _ _ ih =>
    intro ρ v hd
    obtain ⟨u, hu, hd⟩ := Derives.let_iff.mp hd
    exact .let_ hu (ih hd)
  | case4 => exact id

/-! ## The check of one tree -/

/-- What one leaf excludes. The value's rows are the ones at `r` and `r + 1`. -/
def scopeAt (r : Nat) (ls : List Int) : Scope := if taken ls r then .upTo else if taken ls (r + 1) then .from else .every

/-- What the tree excludes. -/
def jointAt (r : Nat) : Tree → Joint
  | .leaf x => ofScope (scopeAt r x.rows)
  | .split _ _ b a => both (jointAt r b) (jointAt r a)

/-- **Exactly what every leaf excludes.** -/
theorem jointAt_iff {r m m' : Nat} : ∀ {t : Tree}, (jointAt r t).Out m m' ↔ ∀ ls ∈ t.rows, Out m m' (scopeAt r ls)
  | .leaf x => ofScope_out.trans ⟨fun h _ hl => by cases List.mem_singleton.mp hl; exact h, fun h => h _ (.head _)⟩
  | .split _ _ b a => by
    show (both _ _).Out m m' ↔ ∀ ls ∈ b.rows ++ a.rows, _
    rw [both_iff, jointAt_iff, jointAt_iff]
    simp only [List.mem_append, or_imp, forall_and]

/-- The tree is accepted for these rows and the number `m`, and no leaf takes both rows of the value. -/
def accepted (p : Plan) (m : Nat) (t : Tree) : Bool :=
  treeOk p.unknowns (p.rows ++ pair p.unknowns p.result m) [] t && t.rows.all fun ls => !(taken ls p.rows.length && taken ls (p.rows.length + 1))

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {b : Tm Γ a} {v : Val a}

/-- **What an accepted tree excludes, the term excludes.** -/
theorem accepted_means {ns : Nums Γ} (h : Reads ρ ns) {p : Plan} (hp : planOf ns b = some p) {m : Nat} (hm : v.num? = some m) {t : Tree} (ht : accepted p m t = true) :
    (jointAt p.rows.length t).Means ρ b v := by
  intro v' m₀ m' _ hm₀ hm' ho hd
  cases hm.symm.trans hm₀
  obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨y, hl, hy⟩ := (rows_iff h (e := b) hm' (show valueRows ns b (some m') = some (p.unknowns, p.rows ++ pair p.unknowns p.result m') by unfold valueRows; rw [hp]; rfl)).mp hd
  obtain ⟨hy, hr⟩ := M163Plan.sol_append.mp hy
  have hr := sol_pair.mp hr
  obtain ⟨q, hq, hk⟩ := reached (y := y) ht nofun
  have hx : q.2.rows ∈ t.rows := by rw [rows_leaves t []]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
  have ho := jointAt_iff.mp ho _ hx
  have hb := List.all_eq_true.mp hb _ hx
  refine leaf_refutes (leaves_ok ht q hq) hl hk fun i g hg hi => ?_
  by_cases hlt : i < p.rows.length
  · rw [List.getElem?_append_left hlt] at hg
    exact hy g (List.mem_of_getElem? hg)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hg
    have hz : LeastPoint.dot (M163Plan.scale 1 p.result.cs (List.replicate p.unknowns 0)) y + p.result.k = m' := by
      have := (sol_pair (n := p.unknowns)).mpr hr
      simp only [pair, Sol, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Con.holds, decide_eq_true_eq, dot_neg] at this
      omega
    match hj : i - p.rows.length with
    | 0 =>
      rw [hj] at hg; cases hg
      rw [show i = p.rows.length by omega] at hi
      rw [scopeAt, ite_eq_left hi] at ho
      have ho : m' ≤ m := ho
      exact decide_eq_true (by show LeastPoint.dot (M163Plan.scale 1 p.result.cs (List.replicate p.unknowns 0)) y + (p.result.k - m : Int) ≤ 0; omega)
    | 1 =>
      rw [hj] at hg; cases hg
      rw [show i = p.rows.length + 1 by omega] at hi
      rw [hi, Bool.and_true, Bool.not_eq_true'] at hb
      rw [scopeAt, ite_eq_right (by rw [hb]; exact Bool.false_ne_true), ite_eq_left hi] at ho
      have ho : m ≤ m' := ho
      exact decide_eq_true (by show LeastPoint.dot ((M163Plan.scale 1 p.result.cs (List.replicate p.unknowns 0)).map (-·)) y + -(p.result.k - m : Int) ≤ 0; rw [dot_neg]; omega)
    | j + 2 => rw [hj] at hg; cases hg

/-- **What is said of one alternative**: the places of its guards that are used, what it excludes, and the cases. -/
structure Found where
  shown : List Nat
  scope : Joint
  cases : List Case
  deriving DecidableEq, Repr

/-- The guards whose rows a list of multipliers takes, by their places from 0. Another guard than the first `count` isn't named, and then the tree is refused. -/
def used (count : Nat) (p : Plan) (lss : List (List Int)) : List Nat := (List.range count).filter fun g => p.rows.zipIdx.any fun (c, i) => c.guard == g + 1 && lss.any (taken · i)

/-- **The tree is checked on the alternative with the shown guards alone.** -/
def explainSum (ρ : Env Γ) (b : Tm Γ a) (v : Val a) (t : Tree) : Except Refused Found :=
  match v.num?, planOf (read ρ) b with
  | some m, some p =>
    let shown := used (guardsOf b).length p t.rows
    match planOf (read ρ) (only (shown.contains ·) 0 b) with
    | none => .error .unread
    | some q =>
      let t := t.keep fun i => p.rows[i]?.all fun c => shown.contains (c.guard - 1)
      if accepted q m t then
        .ok ⟨shown, jointAt q.rows.length t, (t.leaves []).map fun l => ⟨l.1, (used shown.length q [l.2.rows]).map (shown.getD · 0), scopeAt q.rows.length l.2.rows⟩⟩
      else .error .wrong
  | _, _ => .error .unread

/-- What such an explanation establishes. -/
structure Found.Right (ρ : Env Γ) (b : Tm Γ a) (v : Val a) (x : Found) : Prop where
  /-- With the shown guards alone. -/
  shorter : x.scope.Means ρ (only (x.shown.contains ·) 0 b) v
  original : x.scope.Means ρ b v
  exact_ : ∀ {m m'}, x.scope.Out m m' ↔ ∀ c ∈ x.cases, Out m m' c.scope
  there : ∀ g ∈ x.shown, g < (guardsOf b).length

/-- **It is right**, whatever made the tree. -/
theorem sum_ok {t : Tree} {x : Found} (h : explainSum ρ b v t = .ok x) : x.Right ρ b v := by
  unfold explainSum at h
  split at h
  · rename_i m p hm hp
    dsimp only at h
    split at h
    · cases h
    · rename_i q hq
      split at h
      · rename_i ht
        cases h
        have hs : (jointAt _ _).Means ρ _ v := accepted_means (reads_read ρ) hq hm ht
        refine ⟨hs, fun hv h1 h2 ho hd => hs hv h1 h2 ho (only_derives b hd), fun {m m'} => ?_, fun g hg => List.mem_range.mp (List.mem_filter.mp hg).1⟩
        refine jointAt_iff.trans ?_
        rw [rows_leaves _ []]
        simp only [List.forall_mem_map]
      · cases h
  · cases h

/-! ## One explanation for each alternative -/

/-- The tree of one alternative: step M191's with its mark, or one about a sum. -/
inductive Evidence where
  | plain (mark : Bool) (t : Tree)
  | sum (t : Tree)
  deriving DecidableEq, Repr

inductive Piece where
  | plain (x : Part)
  | sum (x : Found)
  deriving DecidableEq, Repr

def Piece.scope : Piece → Joint
  | .plain x => x.scope
  | .sum x => x.scope

def Piece.shown : Piece → List Nat
  | .plain x => x.shown
  | .sum x => x.shown

def Piece.Right (ρ : Env Γ) (b : Tm Γ a) (v : Val a) : Piece → Prop
  | .plain x => x.Right ρ b v
  | .sum x => x.Right ρ b v

theorem Piece.Right.means : ∀ {x : Piece}, x.Right ρ b v → x.scope.Means ρ b v
  | .plain _, h => Part.Right.means h
  | .sum _, h => Found.Right.original h

def explainPiece (ρ : Env Γ) (b : Tm Γ a) (v : Val a) : Evidence → Except Refused Piece
  | .plain mark t => (explainPart ρ b v (mark, t)).map .plain
  | .sum t => (explainSum ρ b v t).map .sum

theorem explainPiece_ok {t : Evidence} {x : Piece} (h : explainPiece ρ b v t = .ok x) : x.Right ρ b v := by
  cases t with
  | plain mark t =>
    dsimp only [explainPiece] at h
    cases h1 : explainPart ρ b v (mark, t) with
    | error => rw [h1] at h; cases h
    | ok y => rw [h1] at h; cases h; exact explainPart_ok h1
  | sum t =>
    dsimp only [explainPiece] at h
    cases h1 : explainSum ρ b v t with
    | error => rw [h1] at h; cases h
    | ok y => rw [h1] at h; cases h; exact sum_ok h1

/-- Tree by tree, alternative by alternative. `i` is the number of alternatives before. -/
def explainFrom (ρ : Env Γ) (v : Val a) : Nat → List (List Bool × Tm Γ a) → List Evidence → Except Miss (List Piece)
  | _, [], [] => .ok []
  | i, p :: ps, t :: ts => match explainPiece ρ p.2 v t with
    | .error w => .error (.refused i w)
    | .ok x => match explainFrom ρ v (i + 1) ps ts with
      | .ok xs => .ok (x :: xs)
      | .error m => .error m
  | _, _, _ => .error .count

/-- **The check.** The alternatives are computed from the query, so evidence can't leave one out. -/
def explainPieces (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ts : List Evidence) : Except Miss (List Piece) := explainFrom ρ v 0 (lines e) ts

theorem explainFrom_ok : ∀ {i : Nat} {ps : List (List Bool × Tm Γ a)} {ts : List Evidence} {xs : List Piece}, explainFrom ρ v i ps ts = .ok xs →
    xs.length = ps.length ∧ ∀ (w : Nat) (p : List Bool × Tm Γ a), ps[w]? = some p → ∃ x, xs[w]? = some x ∧ x.Right ρ p.2 v
  | _, [], [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | i, p :: ps, t :: ts, xs, h => by
    unfold explainFrom at h
    split at h; · cases h
    next x h1 =>
    split at h
    · next ys h2 =>
      cases h
      obtain ⟨hl, hr⟩ := explainFrom_ok h2
      refine ⟨congrArg (· + 1) hl, fun w q hq => ?_⟩
      cases w with
      | zero => cases hq; exact ⟨x, rfl, explainPiece_ok h1⟩
      | succ w => exact hr w q hq
    · cases h
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by cases h

/-- What all alternatives exclude together. -/
def joined (xs : List Piece) : Joint := xs.foldr (fun x s => both x.scope s) .every

/-- **Exactly what each of them excludes**, no more and no less. -/
theorem joined_iff {m m' : Nat} : ∀ {xs : List Piece}, (joined xs).Out m m' ↔ ∀ x ∈ xs, x.scope.Out m m'
  | [] => iff_of_true trivial nofun
  | x :: xs => by
    show (both x.scope (joined xs)).Out m m' ↔ _
    rw [both_iff, joined_iff, List.forall_mem_cons]

/-- **What an accepted list establishes**: every piece for its own alternative, and for the query as it was written what they have in common. -/
structure Right (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (xs : List Piece) : Prop where
  all : xs.length = (lines e).length
  each : ∀ (w : Nat) (p : List Bool × Tm Γ a), (lines e)[w]? = some p → ∃ x, xs[w]? = some x ∧ x.Right ρ p.2 v
  query : (joined xs).Means ρ e v

theorem pieces_ok {e : Tm Γ a} {ts : List Evidence} {xs : List Piece} (h : explainPieces ρ e v ts = .ok xs) : Right ρ e v xs := by
  obtain ⟨hl, hr⟩ := explainFrom_ok h
  refine ⟨hl, hr, fun ht hm hm' ho hd => ?_⟩
  obtain ⟨p, hp, hd⟩ := (lines_iff e _).mp hd
  obtain ⟨w, hw⟩ := List.getElem?_of_mem hp
  obtain ⟨x, hx, hr⟩ := hr w p hw
  exact hr.means ht hm hm' (joined_iff.mp ho x (List.mem_of_getElem? hx)) hd

/-- **Each guard that is named of a sum has its place in the query**, and it is the guard there (`M191Parts.places_alts`). -/
theorem place_there {e : Tm Γ a} {w : Nat} {p : List Bool × Tm Γ a} (hp : (lines e)[w]? = some p) {x : Found} (hx : x.Right ρ p.2 v) {g : Nat} (hg : g ∈ x.shown) :
    ∃ ps j, (placesOf 0 e)[w]? = some ps ∧ ps[g]? = some j ∧ j < (guardsOf e).length := by
  have hg := hx.there g hg
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ hp)
  have hg : g < (guardsOf q.2).length := line_guards q.2 ▸ hg
  have h := congrArg (·[w]?) (places_alts e)
  simp only [List.getElem?_map, hq, Option.map_some] at h
  obtain ⟨ps, hps, h⟩ := Option.map_eq_some_iff.mp h.symm
  have h := congrArg (·[g]?) h
  simp only [at_, List.getElem?_map, List.getElem?_eq_getElem hg, Option.map_some] at h
  obtain ⟨j, hj, h⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ps, j, hps, hj, (List.getElem?_eq_some_iff.mp h).1⟩

/-! ## The trees, from the table's evidence -/

/-- For each alternative its unknowns, its guards' rows and the two rows of the value, by the plan. `none` where there is no plan. -/
def rowsOf (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : List (Option (Nat × List Con × List Con)) :=
  (lines e).map fun l => do
    let p ← planOf (read ρ) l.2
    let m ← v.num?
    return (p.unknowns, p.rows, pair p.unknowns p.result m)

/-- **The value shared out between two unknowns**: a case for each number of the first, and in each the second is raised and the rest climbs. -/
def shareTree (n : Nat) (guards value : List Con) : Except Why Tree :=
  let rows := guards ++ value
  let at_ := guards.length + 1
  match climb rows.length (rows.zipIdx.filter fun r => oneNeg r.1.cs) fuel (List.replicate n 0) with
  | some ((x, none), _) => match splitAt? rows x at_ false with
    | some points => convert n rows (.split at_ false :: points.map fun _ => .climb)
    | none => .error .malformed
  | _ => .error .malformed

/-- **The tree of evidence about a value**, for a result that is a sum. Evidence that names no value isn't for this. -/
def sumTree (n : Nat) (guards value : List Con) : LineCert → Except Why Tree
  | .valueGuard | .outsideImage | .valueClash .. | .fibreCover _ | .valueTree _ => match clashTree n guards value with
    | .ok t => .ok t
    | .error _ => shareTree n guards value
  | _ => .error .otherRule

end Cleap.Bridge.M201Sum
