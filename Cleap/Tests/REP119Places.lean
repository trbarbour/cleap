import Cleap.Bridge.REP119Cut
import Cleap.Tests.REP94Four

/-!
# Cleap.Tests.REP119Places: where the common fields of two extra lists can be (step REP119)

doc/TASK-LEAN-AFTER-1147.md; results in doc/reports/REPORT-REP119.md.

The seven fields are `0` to `6`, in the order of the pairs. `Cut ws (Upto 6) p q` says that the tails over each part of the
fields are a tight table, unless the part has all of `p` or all of `q`.

* **`fits_iff`**: there are such tails if and only if the common fields of `p` and `q` are all in one of four runs: the
  first three, the second to fifth, the third to sixth, or the last three. Nothing else about `p` and `q` counts.
* `parted_ok`: the certificate for one direction. Eight pairs of fields can't both be common, since one or two demands have
  different tails in the two faces. **`in_run`** has the same for any seven fields, with their order given.
* `pieces_ok`: the certificate for the other direction. There are four sets of tails, and in each **all** parts with five
  fields are tight (`fits_run`). So the tests with five fields never exclude a placement.
* `left`, `placed`: how many sets of common fields, and how many placements of the seven sizes, are left.
* Controls: `no_longer`, `needs_both`, `good_stays`, `wrong_table`, `missing_tail`.
-/

namespace Cleap.Tests.REP119

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Absent
open Cleap.Tests.REP74 (six tails six_tight)
open Cleap.Tests.REP94 (complete)

/-- The four runs of places. -/
def runs : List (List Nat) := [[0, 1, 2], [1, 2, 3, 4], [2, 3, 4, 5], [4, 5, 6]]

/-! ## Eight pairs are impossible -/

/-- Two places that can't both be common, and the demands that show it: the field that is known, and the other fields. -/
def bad : List ((Nat × Nat) × List (Nat × Word)) :=
  [((0, 3), [(1, [2, 4, 5, 6])]), ((0, 4), [(1, [2, 3, 5, 6])]), ((0, 5), [(1, [3, 2, 4, 6])]), ((0, 6), [(1, [2, 4, 5, 3])]),
   ((1, 5), [(0, [2, 4, 6, 3]), (0, [3, 2, 4, 6])]), ((1, 6), [(0, [2, 4, 5, 3])]), ((2, 6), [(0, [1, 3, 4, 5])]),
   ((3, 6), [(0, [1, 2, 4, 5])])]

/-- **The certificate**: for each of the 36 choices of two tables one of the demands has different tails. -/
theorem parted_ok : (bad.all fun b => parted six 6 326 b.1.1 b.1.2 b.2) = true := by decide +kernel

/-- All sublists. -/
def subs : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => subs l ++ (subs l).map (x :: ·)

theorem filter_subs (P : Nat → Bool) : ∀ l : List Nat, l.filter P ∈ subs l
  | [] => List.mem_singleton.mpr rfl
  | x :: l => by
    cases e : P x with
    | true => rw [List.filter_cons_of_pos e]; exact List.mem_append_right _ (List.mem_map_of_mem (filter_subs P l))
    | false =>
      rw [List.filter_cons_of_neg fun h => nomatch e.symm.trans h]
      exact List.mem_append_left _ (filter_subs P l)

/-- Places are in one run, or two of them are a bad pair. -/
theorem run_or_bad : ∀ l ∈ subs (Upto 6), (∃ r ∈ runs, ∀ m ∈ l, m ∈ r) ∨ ∃ b ∈ bad, b.1.1 ∈ l ∧ b.1.2 ∈ l := by
  decide +kernel

/-- **The fields whose faces are tight are in one run.** -/
theorem faces_run {ws : List Word} {ms : List Nat} (R : Runs ws (Upto 6)) (F : Faces ws (Upto 6) ms) :
    ∃ r ∈ runs, ∀ m ∈ ms, m ∈ r := by
  have into {m : Nat} : m ∈ (Upto 6).filter (fun x => decide (x ∈ ms)) ↔ m ∈ ms :=
    List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨F.only m h, decide_eq_true h⟩⟩
  rcases run_or_bad _ (filter_subs (fun x => decide (x ∈ ms)) _) with ⟨r, hr, h⟩ | ⟨b, hb, h₁, h₂⟩
  · exact ⟨r, hr, fun m hm => h m (into.mpr hm)⟩
  · exact (F.apart complete R (List.all_eq_true.mp parted_ok b hb) (into.mp h₁) (into.mp h₂)).elim

/-- **For any seven fields**, listed in the order `xs` of the pairs: the common fields of `p` and `q` have places in one run. -/
theorem in_run {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α} (hx : xs.Nodup) (h₇ : xs.length = 7)
    (all : ∀ x, x ∈ xs) (R : Runs ws xs) (h : Cut ws xs p q) :
    ∃ r ∈ runs, ∀ m ∈ p, m ∈ q → ∃ i ∈ r, xs[i]? = some m := by
  have F := h.faces (ms := p.filter fun x => decide (x ∈ q)) (fun _ _ x _ => all x) (fun x _ => all x) fun m hm =>
    ⟨(List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2⟩
  obtain ⟨f, hf, e, F⟩ := Faces.numbers hx h₇ all F.tight
  have R' : Runs (ws.map (List.map f)) (xs.map f) :=
    List.pairwise_map.mpr (R.imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
  obtain ⟨r, hr, h⟩ := faces_run (e ▸ R') F
  refine ⟨r, hr, fun m hp hq => ⟨f m, h _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, decide_eq_true hq⟩)), ?_⟩⟩
  have hm : f m ∈ Upto 6 := e ▸ List.mem_map_of_mem (all m)
  have : (xs.map f)[f m]? = some (f m) := by rw [e]; exact List.getElem?_range (List.mem_range.mp hm)
  rw [List.getElem?_map] at this
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp this
  exact hf _ _ e ▸ hy

/-! ## Everything else fits -/

/-- The face without `m`, with the table `b`. -/
def face (m b : Nat) : Piece := ⟨[m], b, (Upto 6).filter (fun x => !Nat.beq x m) ++ [m]⟩

/-- The part without `x` and `y`: the tails of table 2 without its third field. -/
def five (x y : Nat) : Piece :=
  let s := (Upto 6).filter fun z => !Nat.beq z x && !Nat.beq z y
  ⟨[x, y], 2, s.take 2 ++ x :: s.drop 2 ++ [y]⟩

/-- For each run the tables of its faces, and the parts that none of these faces has. -/
def pieces : List (List Nat × List Piece) :=
  [([0, 1, 2], [face 0 2, face 1 2, face 2 2, five 3 4, five 3 5, five 3 6, five 4 5, five 4 6, five 5 6]),
   ([1, 2, 3, 4], [face 1 2, face 2 3, face 3 0, face 4 0, five 0 5, five 0 6, five 5 6]),
   ([2, 3, 4, 5], [face 2 0, face 3 0, face 4 5, face 5 1, five 0 1, five 0 6, five 1 6]),
   ([4, 5, 6], [face 4 0, face 5 0, face 6 4, five 0 1, five 0 2, five 0 3, five 1 2, five 1 3, five 2 3])]

/-- The table of a piece. -/
def table (k : Piece) : List Word := tails (nth (.leaf []) six k.table)

/-- The tails of all pieces, each once: a piece adds those that have a field of each earlier `miss`. -/
def join : List (List Nat) → List Piece → List Word
  | _, [] => []
  | seen, k :: ks => ((k.tails 6 (table k)).filter fun v => seen.all fun s => s.any (has · v)) ++ join (k.miss :: seen) ks

/-- **The certificate**: in the tails of all pieces each piece is as it should be, and the pairs run forwards. -/
theorem pieces_ok : (pieces.all fun p => (fun ws => decide (Runs ws (Upto 6)) && lettersBelow 7 ws &&
    p.2.all fun k => Nat.blt k.table 6 && k.ok 6 (table k) ws) (join [] p.2)) = true := by decide +kernel

/-- For each two fields one of the pieces has all the others. -/
theorem pieces_five : ∀ p ∈ pieces, ∀ x ∈ Upto 6, ∀ y ∈ Upto 6, x ≠ y → ∃ k ∈ p.2, ∀ z ∈ Upto 6, z ≠ x → z ≠ y →
    z ∈ k.part 6 := by decide +kernel

theorem pieces_face : ∀ p ∈ pieces, ∀ m ∈ p.1, ∃ k ∈ p.2, ∀ z ∈ Upto 6, z ≠ m → z ∈ k.part 6 := by decide +kernel

theorem table_tight {k : Piece} (hb : k.table < 6) : Tight (table k) (List.range 6) := by
  unfold table
  exact (six_tight _ (mem_nth (.leaf []) (l := six) hb)).1

/-- What the certificate says about one run. The tails `ws` are a variable here, so nothing computes them. -/
theorem piece_down {ws : List Word} {k : Piece} (h : (Nat.blt k.table 6 && k.ok 6 (table k) ws) = true) {ys : List Nat}
    (hs : ∀ y ∈ ys, y ∈ k.part 6) : Tight (keep ys ws) ys :=
  have h := and_iff.mp h
  have hb : k.table < 6 := Nat.le_of_ble_eq_true h.1
  have T : Tight (keep (k.part 6) ws) (k.part 6) := Piece.tight (Nat.succ_pos 5) (table_tight hb) h.2
  keep_keep hs ▸ T.keep hs

/-- **One set of tails for each run**: the faces without a field of the run are tight, and so is every part with five
fields. -/
theorem fits_run : ∀ r ∈ runs, ∃ ws : List Word, Runs ws (Upto 6) ∧ (∀ v ∈ ws, ∀ x ∈ v, x ∈ Upto 6) ∧
    (∀ m ∈ r, Tight (keep (without m (Upto 6)) ws) (without m (Upto 6))) ∧
    ∀ x ∈ Upto 6, ∀ y ∈ Upto 6, x ≠ y →
      Tight (keep (without y (without x (Upto 6))) ws) (without y (without x (Upto 6))) := fun r hr => by
  obtain ⟨p, hp, rfl⟩ := (by decide : ∀ r ∈ runs, ∃ p ∈ pieces, p.1 = r) r hr
  have ok := List.all_eq_true.mp pieces_ok p hp
  generalize join [] p.2 = ws at ok
  obtain ⟨h, ok⟩ := and_iff.mp ok
  obtain ⟨R, L⟩ := and_iff.mp h
  have ok := List.all_eq_true.mp ok
  refine ⟨ws, of_decide_eq_true R, fun v hv x hx => List.mem_range.mpr (letters_of L hv x hx), fun m hm => ?_,
    fun x hx y hy ne => ?_⟩
  · obtain ⟨k, hk, h⟩ := pieces_face p hp m hm
    exact piece_down (ok k hk) fun z hz => h z (mem_without.mp hz).1 (mem_without.mp hz).2
  · obtain ⟨k, hk, h⟩ := pieces_five p hp x hx y hy ne
    exact piece_down (ok k hk) fun z hz =>
      have a := mem_without.mp hz
      h z (mem_without.mp a.1).1 (mem_without.mp a.1).2 a.2

/-- **The whole answer**: tails whose tight parts are as they should be exist if and only if the common fields are in one
run. The sizes of `p` and `q`, and the places of their other fields, don't count. -/
theorem fits_iff {p q : List Nat} (hp : ∀ x ∈ p, x ∈ Upto 6) (hq : ∀ x ∈ q, x ∈ Upto 6) :
    (∃ ws : List Word, Runs ws (Upto 6) ∧ (∀ v ∈ ws, ∀ x ∈ v, x ∈ Upto 6) ∧ Cut ws (Upto 6) p q) ↔
      ∃ r ∈ runs, ∀ m ∈ p, m ∈ q → m ∈ r := by
  constructor
  · rintro ⟨ws, R, over, h⟩
    obtain ⟨r, hr, h⟩ := faces_run R (h.faces (ms := p.filter fun x => decide (x ∈ q)) over hp fun m hm =>
      ⟨(List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2⟩)
    exact ⟨r, hr, fun m hp hq => h m (List.mem_filter.mpr ⟨hp, decide_eq_true hq⟩)⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨ws, R, over, one, two⟩ := fits_run r hr
    exact ⟨ws, R, over, cut_of hp hq (fun m hp hq => one m (h m hp hq)) two⟩

/-! ## Numbers -/

/-- The sets of `c` places that are in one run. -/
def fitting (c : Nat) : List (List Nat) :=
  (subs (Upto 6)).filter fun l => l.length == c && runs.any fun r => l.all (r.contains ·)

/-- **How many are left**: 7 of 7 with one common field, 13 of 21 with two, 9 of 35 with three, 2 of 35 with four. -/
theorem left : (List.range 8).map (fun c => ((fitting c).length, ((subs (Upto 6)).filter (·.length == c)).length)) =
    [(1, 1), (7, 7), (13, 21), (9, 35), (2, 35), (0, 21), (0, 7), (0, 1)] := by decide +kernel

/-- The seven sizes that the review names: fields of `p`, of `q`, and common ones. -/
def shapes : List (Nat × Nat × Nat) := [(4, 4, 1), (4, 4, 2), (4, 4, 3), (5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)]

/-- The placements of `p` and `q` with these sizes whose common fields are in the list `cs`. If `p` and `q` have one length,
only one of the two orders counts. -/
def placements (cs : List (List Nat)) (s : Nat × Nat × Nat) : List (List Nat × List Nat × List Nat) :=
  let rest (l : List Nat) := (Upto 6).filter fun x => !l.contains x
  cs.flatMap fun c => ((subs (rest c)).filter (·.length == s.1 - s.2.2)).flatMap fun p =>
    ((subs (rest (c ++ p))).filter fun q => q.length == s.2.1 - s.2.2 &&
      (!Nat.beq s.1 s.2.1 || Nat.blt (p.headD 0) (q.headD 0))).map fun q => (c, p, q)

/-- **The placements**, all and those that are left. -/
theorem placed : shapes.map (fun s => ((placements ((subs (Upto 6)).filter (·.length == s.2.2)) s).length,
      (placements (fitting s.2.2) s).length)) =
    [(70, 70), (315, 195), (210, 54), (210, 130), (420, 108), (105, 27), (140, 36)] := by decide +kernel

/-! ## Controls -/

/-- **No run is longer**: with one more common field no tails fit. -/
theorem no_longer : ∀ r ∈ runs, ∀ m ∈ Upto 6, m ∉ r → ¬ ∃ r' ∈ runs, ∀ x ∈ m :: r, x ∈ r' := by decide

/-- **One demand isn't enough for the second and the sixth place**, so the second one is needed. -/
theorem needs_both : (bad.filter (·.2.length == 2)).all (fun b => b.2.all fun d =>
    parted six 6 326 b.1.1 b.1.2 [d] == false) = true ∧ (bad.filter (·.2.length == 2)).length = 1 := by decide +kernel

/-- **A good pair isn't refused**: none of the demands that are used here parts the first two places. -/
theorem good_stays : parted six 6 326 0 1 (bad.flatMap (·.2)) = false := by decide +kernel

/-- **A wrong table is found**: with another table for one face the check fails, in each run. -/
theorem wrong_table : (pieces.all fun p => p.2.any fun k => !k.ok 6 (table k) (join [] (p.2.map fun k =>
    if k.miss.length = 1 then { k with table := (k.table + 1) % 6 } else k))) = true := by decide +kernel

/-- **A missing tail is found**, too: without the empty tail no piece is as it should be. -/
theorem missing_tail : (pieces.all fun p => p.2.all fun k => !k.ok 6 (table k) ((join [] p.2).filter fun v => !v.isEmpty)) =
    true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Cut.faces' depends on axioms: [propext] -/
#guard_msgs in #print axioms Absent.Cut.faces
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.cut_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Absent.cut_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Absent.Faces.words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Faces.apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Absent.Faces.apart
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Absent.Piece.tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Absent.Piece.tight
/-- info: 'Cleap.Tests.REP119.parted_ok' does not depend on any axioms -/
#guard_msgs in #print axioms parted_ok
/-- info: 'Cleap.Tests.REP119.filter_subs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms filter_subs
/-- info: 'Cleap.Tests.REP119.run_or_bad' depends on axioms: [propext] -/
#guard_msgs in #print axioms run_or_bad
/-- info: 'Cleap.Tests.REP119.faces_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms faces_run
/-- info: 'Cleap.Tests.REP119.in_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms in_run
/-- info: 'Cleap.Tests.REP119.pieces_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms pieces_ok
/-- info: 'Cleap.Tests.REP119.pieces_five' depends on axioms: [propext] -/
#guard_msgs in #print axioms pieces_five
/-- info: 'Cleap.Tests.REP119.pieces_face' depends on axioms: [propext] -/
#guard_msgs in #print axioms pieces_face
/-- info: 'Cleap.Tests.REP119.table_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms table_tight
/-- info: 'Cleap.Tests.REP119.piece_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms piece_down
/-- info: 'Cleap.Tests.REP119.fits_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fits_run
/-- info: 'Cleap.Tests.REP119.fits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fits_iff
/-- info: 'Cleap.Tests.REP119.left' does not depend on any axioms -/
#guard_msgs in #print axioms left
/-- info: 'Cleap.Tests.REP119.placed' does not depend on any axioms -/
#guard_msgs in #print axioms placed
/-- info: 'Cleap.Tests.REP119.no_longer' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_longer
/-- info: 'Cleap.Tests.REP119.needs_both' does not depend on any axioms -/
#guard_msgs in #print axioms needs_both
/-- info: 'Cleap.Tests.REP119.good_stays' does not depend on any axioms -/
#guard_msgs in #print axioms good_stays
/-- info: 'Cleap.Tests.REP119.wrong_table' depends on axioms: [propext] -/
#guard_msgs in #print axioms wrong_table
/-- info: 'Cleap.Tests.REP119.missing_tail' depends on axioms: [propext] -/
#guard_msgs in #print axioms missing_tail

end Cleap.Tests.REP119
