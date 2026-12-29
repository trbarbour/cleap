import Cleap.Bridge.M30Bound
import Cleap.Bridge.M160Replay

/-!
# Cleap.Bridge.M173Refute: past a condition on remainders, only to show that there is no solution (step M173, an experiment)

doc/TASK-LEAN-AFTER-1314.md M173; doc/reports/REPORT-M173.md. Step M53 stops at the first condition on remainders, because it keeps an exact relation. For "no solution" that isn't needed: **what has no solution
without the condition has none with it.** Here the unknowns go on being taken out, from rows that say less than the originals, until a row can't hold. No rule of the library and no table reads this module.

* `Made`: a row that comes from at most two others, with the sum that gives it. So a row without an origin can't be written. `link`: all rows that are left when one unknown goes.
* `lift`: a derivation about the rows of a link, as one about those before it, which step M23's check accepts.
* **`refute`: a derivation, or why there is none.** Its type is the whole claim. No reply has a point, and none says that the rows can hold.
* `Care`: `plain` takes the unknowns out in the order of the list and keeps every row. `tidy` takes the one next that leaves the fewest rows, and leaves rows out that others imply. What is left out can only lose an answer.
* **`onward`: step M53's outcome, and `refute` from where it stopped.** `onward_keeps`: no contradiction of step M53 is lost. `onward_none`: a derivation rules out each solution of the original rows.
* `seen_right`: a quick look for a solution first loses nothing. `oneSum`: the first question of step M30's finder alone, to compare.
* `settled_right`: where the search stops because all rows hold at 0, no search could have found a contradiction.
-/

namespace Cleap.Bridge.M173Refute

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding Holds Row
open Cleap.Bridge.AbsCases (lin2 unit)
open Cleap.Bridge.M25Box (Row Holds)
open Cleap.Bridge.M29Range (consOf consOf_holds)
open Cleap.Bridge.M52Norm (norm common common_emod)
open Cleap.Bridge.M53Mixed (Outcome run)
open Cleap.Bridge.M70Before (Right find_more firstLeft_of)
open Cleap.Bridge.M88Plan
open Cleap.Bridge.M109Parents (firstRow)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M125Lazy (shows)
open Cleap.Bridge.M160Replay

variable {n : Nat} {rows : List Row}

/-! ## One unknown goes -/

/-- `a` times one row and `b` times another. -/
def mix (a : Nat) (r : Row) (b : Nat) (u : Row) : Row := (lin2 a r.1 b u.1, a * r.2 + b * u.2)

theorem lin2_scaled (m : Int) (b : Nat) : ∀ (xs ys : List Int), lin2 m xs 1 (ys.map ((b : Int) * ·)) = lin2 m xs b ys
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show (m * x + 1 * (b * y)) :: lin2 m xs 1 (ys.map ((b : Int) * ·)) = (m * x + b * y) :: lin2 m xs b ys
    rw [lin2_scaled m b xs ys, Int.one_mul]

theorem mix_eq (a : Nat) (r : Row) (b : Nat) (u : Row) : plus a r (M44Scale.scale b u) = mix a r b u := Prod.ext (lin2_scaled a b r.1 u.1) rfl

/-- **A row that is left when an unknown goes**, and where it comes from: it was there, or it is a sum of rows that were there or say `0 ≤ x`. -/
inductive Made (n : Nat) (rows : List Row) where
  | kept (k : Nat) (r : Row) (at_ : rows[k]? = some r)
  | sum (parts : List (Int × Src)) (raw : Row) (gives : derive n (find n (consOf rows) [] 0) (.sum parts) = .ok raw)

/-- What it says. A sum is divided by the common divisor of its coefficients. -/
def Made.row : Made n rows → Row
  | .kept _ r _ => r
  | .sum _ raw _ => norm raw

/-- A row with its place. -/
structure Seat (n : Nat) (rows : List Row) where
  place : Nat
  row : Row
  at_ : rows[place]? = some row
  wide : row.1.length = n

/-- All rows with their places. -/
def seats (hw : Wide n rows) : List (Seat n rows) :=
  rows.zipIdx.attach.map fun ⟨(r, k), h⟩ => have h := List.mem_zipIdx_iff_getElem?.mp h; ⟨k, r, h, hw r (List.mem_of_getElem? h)⟩

theorem source_ok {gs : List Row} {k : Nat} {r : Row} (h : gs[k]? = some r) (hl : r.1.length = n) {ls : List Line} {b : Nat} : find n (consOf gs) ls b (.row k) = .ok r := find_row h hl

/-- An upper bound for the unknown at `i` alone: `0 ≤ x`, as often as the row has it. -/
def Seat.alone (s : Seat n rows) (i : Nat) (hi : i < n) : Made n rows :=
  let c := (cAt s.row.1 i).natAbs
  .sum [((1 : Nat), .row s.place), (c, .unknown i)] (mix 1 s.row c (unit n i (-1), 0)) (by
    rw [← mix_eq]; exact sum_two (source_ok s.at_ s.wide) (ite_eq_left hi) (unit_length ..))

/-- A lower and an upper bound, so often that the unknown goes. -/
def Seat.pair (s t : Seat n rows) (i : Nat) : Made n rows :=
  let a := (cAt s.row.1 i).natAbs
  let b := (cAt t.row.1 i).natAbs
  let g := Nat.gcd a b
  .sum [((b / g : Nat), .row s.place), ((a / g : Nat), .row t.place)] (mix (b / g) s.row (a / g) t.row) (by
    rw [← mix_eq]; exact sum_two (source_ok s.at_ s.wide) (source_ok t.at_ t.wide) t.wide)

/-- The rows without the unknown, those that bound it from below, and from above. -/
structure Parts (n : Nat) (rows : List Row) where
  free : List (Seat n rows)
  lowers : List (Seat n rows)
  uppers : List (Seat n rows)

def split (i : Nat) (ss : List (Seat n rows)) : Parts n rows :=
  ss.foldr (fun s p => let c := cAt s.row.1 i; if c = 0 then { p with free := s :: p.free } else if c < 0 then { p with lowers := s :: p.lowers } else { p with uppers := s :: p.uppers }) ⟨[], [], []⟩

/-- How many rows will be left. -/
def count (i : Nat) (ss : List (Seat n rows)) : Nat :=
  let (f, l, u) := ss.foldl (init := (0, 0, 0)) fun (f, l, u) s => let c := cAt s.row.1 i; if c = 0 then (f + 1, l, u) else if c < 0 then (f, l + 1, u) else (f, l, u + 1)
  f + u + l * u

/-- **All rows that are left.** They follow from the rows before. The other direction isn't claimed. -/
def Parts.link (p : Parts n rows) (i : Nat) (hi : i < n) : List (Made n rows) :=
  p.free.map (fun s => .kept s.place s.row s.at_) ++ p.uppers.map (·.alone i hi) ++ p.lowers.flatMap fun s => p.uppers.map (s.pair · i)

/-! ## Back over one link -/

/-- **The lines for the rows at the places `ks`**, after `ls`, and where these rows are. -/
def writeMade (made : List (Made n rows)) : List Line → List Nat → List Line × Env
  | ls, [] => (ls, [])
  | ls, k :: ks => match made[k]? with
    | none => writeMade made ls ks
    | some (.kept j _ _) => let (ls', env) := writeMade made ls ks; (ls', (k, .row j) :: env)
    | some (.sum parts raw _) =>
      let ls1 := ls ++ [⟨.sum parts, raw⟩]
      if norm raw = raw then let (ls', env) := writeMade made ls1 ks; (ls', (k, .line ls.length) :: env)
      else let (ls', env) := writeMade made (ls1 ++ [⟨.div (common raw.1) (.line ls.length), norm raw⟩]) ks; (ls', (k, .line ls1.length) :: env)

/-- What `writeMade` gives. -/
def Wrote (made : List (Made n rows)) (ls : List Line) (ks : List Nat) (x : List Line × Env) : Prop :=
  (∃ more, x.1 = ls ++ more) ∧ Right n (consOf rows) x.1 ∧ (∀ k ∈ ks, k < made.length → k ∈ x.2.map (·.1)) ∧
    ∀ e ∈ x.2, ∃ m, made[e.1]? = some m ∧ find n (consOf rows) x.1 x.1.length e.2 = .ok m.row

theorem Wrote.push {made : List (Made n rows)} {ls ls1 : List Line} {k : Nat} {ks : List Nat} {x : List Line × Env} {m : Made n rows} {s : Src} (hk : made[k]? = some m)
    (h1 : ∃ more, ls1 = ls ++ more) (hs : find n (consOf rows) ls1 ls1.length s = .ok m.row) (h : Wrote made ls1 ks x) : Wrote made ls (k :: ks) (x.1, (k, s) :: x.2) := by
  obtain ⟨⟨m2, e2⟩, hr, hc, he⟩ := h
  obtain ⟨m1, rfl⟩ := h1
  refine ⟨⟨m1 ++ m2, by rw [← List.append_assoc]; exact e2⟩, hr, fun j hj hl => ?_, fun e hm => ?_⟩
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact .head _
    · exact .tail _ (hc j hj hl)
  · rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨m, hk, ?_⟩
      show find n (consOf rows) x.1 x.1.length s = _
      rw [e2]; exact find_append hs
    · exact he e hm

theorem writeMade_ok (hw : Wide n rows) (made : List (Made n rows)) : ∀ (ks : List Nat) (ls : List Line), Right n (consOf rows) ls → Wrote made ls ks (writeMade made ls ks)
  | [], ls, h => ⟨⟨[], (List.append_nil _).symm⟩, h, nofun, nofun⟩
  | k :: ks, ls, h => by
    unfold writeMade
    split
    · rename_i hk
      obtain ⟨h1, h2, h3, h4⟩ := writeMade_ok hw made ks ls h
      refine ⟨h1, h2, fun j hj hl => ?_, h4⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact absurd hl (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hk))
      · exact h3 j hj hl
    · rename_i j r hj hk
      exact (writeMade_ok hw made ks ls h).push (m := .kept j r hj) hk ⟨[], (List.append_nil _).symm⟩ (find_row hj (hw r (List.mem_of_getElem? hj)))
    · rename_i parts raw hg hk
      have first := h.push (M70Before.derive_more (fun s r e => find_more (ls := []) (Nat.zero_le _) e) hg)
      dsimp only
      split
      · rename_i hn
        exact (writeMade_ok hw made ks _ first.1).push hk ⟨_, rfl⟩ (first.2.trans (congrArg Except.ok hn.symm))
      · rename_i hn
        have h0 : common raw.1 ≠ 0 := fun e => hn (ite_eq_left e)
        have second := first.1.push (how := .div (common raw.1) (.line ls.length)) (r := norm raw) (by
          dsimp only [derive]
          rw [ite_eq_right h0, first.2]
          dsimp only
          rw [firstLeft_of fun c hc => common_emod hc]
          exact congrArg Except.ok (ite_eq_right h0).symm)
        exact (writeMade_ok hw made ks _ second.1).push hk ⟨_, List.append_assoc ..⟩ second.2

/-- **A derivation about the rows of a link, as one about the rows before it.** Only what it names is written. -/
def lift (hw : Wide n rows) (made : List (Made n rows)) (D : Good n (made.map Made.row)) : Good n rows :=
  let x := writeMade made [] (distinct (named D.1))
  ⟨graft x.1 x.2 D.1, by
    obtain ⟨-, h1, h2, h3⟩ := writeMade_ok hw made (distinct (named D.1)) [] nofun
    refine graft_check h1 (fun k hk r hr => ?_) D.2
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hr)
    obtain ⟨m', hm', hf⟩ := h3 _ (srcAt_mem (h2 k (mem_distinct.mpr hk) (List.getElem?_eq_some_iff.mp hm).1))
    cases hm.symm.trans hm'
    exact hf⟩

/-- The rows of a link have the right width. -/
theorem made_wide (hw : Wide n rows) (made : List (Made n rows)) : Wide n (made.map Made.row) := fun r hr => by
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hr
  cases m with
  | kept k r h => exact hw r (List.mem_of_getElem? h)
  | sum parts raw h =>
    refine (M52Norm.norm_length raw).trans (M70Before.derive_follows (rows := rows) (fun s r e => ?_) h).length
    exact M70Before.pairs_consOf rows ▸ M70Before.find_follows (gs := consOf rows) (ls := []) (before := 0) (fun _ _ h => absurd h (Nat.not_lt_zero _)) s r e

/-! ## The search -/

/-- Why there is no derivation. **None of these says that the rows can hold.** -/
inductive Stop where
  /-- All rows hold at 0. No way of adding them up can end in a contradiction. -/
  | settled
  /-- All unknowns are out, and each row that is left can hold. -/
  | finished
  /-- More rows than the limit would be left. -/
  | wide (needed : Nat)
  /-- Step M53 stopped at the limit, and not at a condition on remainders. -/
  | before
  deriving DecidableEq, Repr

inductive Care where
  | plain
  | tidy
  deriving DecidableEq, Repr

/-- The row holds wherever `t` does, coefficient by coefficient. -/
def implied (r t : Row) : Bool := decide (r.2 ≤ t.2) && (List.zipWith (fun a b => decide (a ≤ b)) r.1 t.1).all id

/-- The row holds everywhere. -/
def everywhere (r : Row) : Bool := decide (r.2 ≤ 0) && r.1.all (decide <| · ≤ 0)

/-- **Rows that say nothing new are left out.** Whatever is left out, the rest still follows. -/
def tidied (made : List (Made n rows)) : List (Made n rows) := made.foldl (init := []) fun kept m =>
  let r := m.row
  if everywhere r || kept.any (implied r ·.row) then kept else m :: kept.filter fun k => !implied k.row r

/-- All rows hold where every unknown is 0. -/
def settled (rows : List Row) : Bool := rows.all fun r => decide (r.2 ≤ 0)

/-- The unknown that goes next, and those after it. -/
def Care.next (c : Care) (ss : List (Seat n rows)) (i : Nat) (is : List Nat) : Nat × List Nat := match c with
  | .plain => (i, is)
  | .tidy =>
    let cost := fun i => (count i ss, i)
    let best := (is.foldl (fun (b : (Nat × Nat)) j => let c := cost j; if c.1 < b.1 then c else b) (cost i)).2
    (best, (i :: is).erase best)

/-- **The search**: `left` unknowns at most, those in `order`. -/
def refute (c : Care) (limit : Nat) : (left : Nat) → (order : List Nat) → (rows : List Row) → Wide n rows → Except Stop (Good n rows)
  | left, order, rows, hw => match h : firstRow rows with
    | some k => .ok ⟨⟨[], .row k⟩, last_check hw h⟩
    | none => if settled rows then .error .settled else match left, order with
      | left + 1, i :: is =>
        let ss := seats hw
        let (i, is) := c.next ss i is
        let needed := count i ss
        if limit < needed then .error (.wide needed) else
        if hi : i < n then
          let p := split i ss
          let made := match c with
            | .plain => p.link i hi
            | .tidy => tidied (p.link i hi)
          (refute c limit left is (made.map Made.row) (made_wide hw made)).map (lift hw made)
        else .error .finished
      | _, _ => .error .finished

/-- **It is only right about "no solution".** -/
theorem refute_none {c : Care} {limit left : Nat} {order : List Nat} {hw : Wide n rows} {D : Good n rows} (_ : refute c limit left order rows hw = .ok D) (y : List Nat) : ¬ Holds rows y :=
  fun hy => check_sound D.2 (consOf_holds.mpr hy)

/-- **Where all rows hold at 0 there is nothing to find**, by this search or another. -/
theorem settled_right (h : settled rows = true) (D : Good n rows) : False := check_sound D.2 (y := []) (consOf_holds.mpr fun r hr => by
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  show dot r.1 [] + r.2 ≤ 0
  cases r.1 with
  | nil => show (0 : Int) + r.2 ≤ 0; omega
  | cons _ _ => show (0 : Int) + r.2 ≤ 0; omega)

/-! ## A solution seen first -/

/-- Each row that doesn't hold yet at `y` gets more of the unknown that helps it most. -/
def pass : List Row → List Nat → List Nat
  | [], y => y
  | r :: rows, y =>
    let v := dot r.1 y + r.2
    if v ≤ 0 then pass rows y else
    let (c, j) := r.1.foldl (init := ((0 : Int), 0, 0)) (fun (c, j, k) d => if d < c then (d, k, k + 1) else (c, j, k + 1)) |> fun (c, j, _) => (c, j)
    if c = 0 then pass rows y else pass rows (y.modify j (· + ((v - c - 1) / -c).toNat))

/-- All rows hold at `y`. -/
def holdsAt (rows : List Row) (y : List Nat) : Bool := rows.all fun r => decide (dot r.1 y + r.2 ≤ 0)

/-- **Whether a few passes from 0 end at a solution.** The solution isn't handed on. It only says that there is nothing to look for. -/
def seen (n : Nat) (rows : List Row) : Nat → Bool
  | passes => go passes (List.replicate n 0)
where
  go : Nat → List Nat → Bool
    | 0, y => holdsAt rows y
    | k + 1, y => holdsAt rows y || go k (pass rows y)

theorem holdsAt_iff {y : List Nat} : holdsAt rows y = true ↔ Holds rows y := by
  unfold holdsAt
  rw [List.all_eq_true]
  exact ⟨fun h r hr => of_decide_eq_true (h r hr), fun h r hr => decide_eq_true (h r hr)⟩

theorem seen_go {y : List Nat} {k : Nat} (h : seen.go rows k y = true) : ∃ y, Holds rows y := by
  induction k generalizing y with
  | zero => exact ⟨y, holdsAt_iff.mp h⟩
  | succ k ih => exact (Bool.or_eq_true .. ▸ (show (holdsAt rows y || seen.go rows k (pass rows y)) = true from h)).elim (fun h => ⟨y, holdsAt_iff.mp h⟩) ih

/-- **Where a solution was seen, no search has a derivation**, so to stop there loses nothing. -/
theorem seen_right {k : Nat} (h : seen n rows k = true) (D : Good n rows) : False :=
  let ⟨_, hy⟩ := seen_go h
  check_sound D.2 (consOf_holds.mpr hy)

/-! ## The same question without taking unknowns out -/

/-- **Step M30's finder, only its first question**: is there one sum of rows that can't hold? The simplex method answers it for solutions in fractions. Step M23's check says whether the sum is right, so nothing else is trusted. -/
def oneSum (pivots n : Nat) (rows : List Row) : Option (Good n rows) :=
  match (M30Bound.start n (rows.zipIdx.map fun (r, k) => (.row k, r))).settle pivots with
  | (.clash t r, _) => match M30Bound.push n (consOf rows) [] (.sum (M30Bound.lowest ((t.den, r.owner) :: t.parts r))) with
    | some (lines, s, _) => if h : check n (consOf rows) ⟨lines, s⟩ = none then some ⟨_, h⟩ else none
    | none => none
  | _ => none

/-! ## After step M53 -/

/-- The unknowns that are left, the one where step M53 stopped first and the first one last. -/
def places (m : Nat) : Option Nat → List Nat
  | none => List.range' 1 (m - 1) ++ [0]
  | some i => i :: (List.range' 1 (m - 1) ++ [0]).erase i

/-- A derivation about the rows at the end of a chain, as one about the first rows. -/
def Good.back (o : Outcome n rows) (hw : Wide n rows) (D : Good o.m o.out) : Good n rows :=
  ⟨translate true o.chain D.1, M142Edits.translate_rows (M142Edits.rowsOf_cons rows) (fun g hg => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg; exact hw r hr) o.chain D.2⟩

/-- **Step M53's outcome, and on from there.** Its own contradictions come first, with step M160's derivation. At a condition on remainders the unknown is still in the rows, so nothing of the condition is used. -/
def onward (c : Care) (limit : Nat) (o : Outcome n rows) (hw : Wide n rows) : Except Stop (Good n rows) :=
  if h : shows o = true then .ok (evidence o hw h) else
  let go := fun i => (refute c limit o.m (places o.m i) o.out (out_wide o.chain hw)).map (Good.back o hw)
  match o.fin with
  | .complete => go none
  | .residual _ i _ _ _ => go (some i)
  | .wide .. | .absent _ => .error .before

/-- **No contradiction of step M53 is lost.** -/
theorem onward_keeps {c : Care} {limit : Nat} {o : Outcome n rows} {hw : Wide n rows} (h : shows o = true) : ∃ D, onward c limit o hw = .ok D := ⟨_, dite_eq_left h⟩

/-- **Step M53's contradictions, and else one sum of the original rows.** It asks what `onward` asks, but in one step and with nothing left of the chain. -/
def joined (pivots : Nat) (o : Outcome n rows) (hw : Wide n rows) : Option (Good n rows) :=
  if h : shows o = true then some (evidence o hw h) else oneSum pivots n rows

/-- Here too nothing of step M53 is lost. -/
theorem joined_keeps {pivots : Nat} {o : Outcome n rows} {hw : Wide n rows} (h : shows o = true) : ∃ D, joined pivots o hw = some D := ⟨_, dite_eq_left h⟩

/-- And a derivation rules out each solution. -/
theorem joined_none {pivots : Nat} {o : Outcome n rows} {hw : Wide n rows} {D : Good n rows} (_ : joined pivots o hw = some D) (y : List Nat) : ¬ Holds rows y :=
  fun hy => check_sound D.2 (consOf_holds.mpr hy)

/-- **A derivation rules out each solution of the original rows**, although the rows that it went through say less. -/
theorem onward_none {c : Care} {limit : Nat} {o : Outcome n rows} {hw : Wide n rows} {D : Good n rows} (_ : onward c limit o hw = .ok D) (y : List Nat) : ¬ Holds rows y :=
  fun hy => check_sound D.2 (consOf_holds.mpr hy)

end Cleap.Bridge.M173Refute
