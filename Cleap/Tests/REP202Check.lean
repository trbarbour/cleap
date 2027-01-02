import Cleap.Bridge.REP202Line
import Cleap.Tests.REP197Check

/-!
# Cleap.Tests.REP202Check: known faces and orders, also for a list with three fields (step REP202)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP202"; results in doc/reports/REPORT-REP202.md. Step REP197's `excludes` asks for four lists
with four fields or more, since it names the fields along one line. Here one of the lists may have three fields.

* **`refuted`**: step REP197's search, for one way to name the fields: along a line, or with a ring of three (step REP202's `places`).
  Each face has its own order.
* **`excludes`**: no way to name them is left. With a list of three fields these are the line and five rings.
* **`excludes_sound`**: then no table has this pattern, if the rules hold.
-/

namespace Cleap.Tests.REP202

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Cleap.Trace.Obs.FieldsEnv.Rest (left mem_left)
open Cleap.Trace.Obs.FieldsEnv.Ring
open Rest.Lists (mask pattern miss miss_map miss_mask Extras)
open Open.Several.Bare (every of_every)
open Absent (Word pos)
open Seven (raise)
open REP150 (S₆ good₆)
open REP186 (Face tables cut heeds mark tight_none known_of mem_tables)
open REP152 (key tight_of pick_congr)
open REP197 (Chosen size every_of mem_lookup skip size_own)

set_option Elab.async false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 200000

/-! ## The table of the faces

Step REP186's `cut` takes the kernel about 15 s. Here the build computes its value, so each later check reads the numbers. -/

/-- The value of `cut`, for the compiler. The kernel checks it in `table_eq`. -/
def value : List ((Word × Nat) × List Nat) :=
  let pick (n : Nat) (l : List Nat) : Nat := l.foldr (fun i s => 2 * s + (n >>> i &&& 1)) 0
  let cuts := (List.range 6).map REP152.cuts
  let turned := REP152.known.flatMap fun k => k.2.map fun n => (Single.back k.1, pick n REP152.backward)
  (REP152.none₆.map ([], ·) ++ (REP186.forth ++ turned.filter fun x => !REP186.forth.contains x)).map fun x => (x, cuts.map (pick x.2))

elab "value%" : term => return Lean.toExpr (show List ((List Nat × Nat) × List Nat) from value)

/-- The tables for a face, each with what is left of it without a second field. -/
def table : List ((Word × Nat) × List Nat) := value%

theorem table_eq : table = cut := by decide +kernel

/-! ## The check -/

/-- The name at a place. -/
def name (p : Word) (i : Nat) : Nat := p.getD i 0

/-- The face without `a`, whose fields stand in the order `p`. -/
noncomputable def faceOf (p : Word) (a : Nat) (x : (Word × Nat) × List Nat) : Face :=
  ⟨a, x.1.1.map (name p), x.1.2, mark (x.1.1.map (name p)), x.2⟩

noncomputable def faces (o : Option Nat) (a : Nat) : List Face := table.map (faceOf (order o a) a)

/-- **Can two faces belong to one table?** -/
noncomputable def agree (o : Option Nat) (x y : Face) : Bool :=
  Nat.beq (x.keys.getD (pos y.at_ (order o x.at_)) 0) (y.keys.getD (pos x.at_ (order o y.at_)) 0) &&
    (Nat.beq x.mark y.mark || (heeds x.lack y.at_ && heeds y.lack x.at_))

/-- With a ring, just its three names are in list `s`. -/
def allows (o : Option Nat) (s a : Nat) (m : List Bool) : Bool := match o with
  | none => true
  | some _ => m.getD s false == cuts o a

/-- The choice, with the masks in the order of their names. -/
def sorted (C : Chosen) : Chosen := ⟨((List.range 7).map fun a => (a, (C.masks.lookup a).getD [])).reverse, C.faces, C.lists⟩

/-- Two fields with the same mask, one after the other, get their names in order. -/
def rises (C : Chosen) (a : Nat) (m : List Bool) : Bool := match C.masks with
  | [] => true
  | (b, m') :: _ => !(m' == m) || Nat.blt b a

/-- **Is there no way** to give the fields `bag` the names `as`, with faces that agree, and with orders that fit? It goes from field to
field, so the fields with faces can come first. -/
noncomputable def refuted (o : Option Nat) (s : Nat) (T : List Rule) (ms : List (List Bool)) :
    List (List Bool) → List Nat → Chosen → Bool
  | [], _, C => (sorted C).unfit T
  | m :: bag, as, C => every (fun a => !(rises C a m && (allows o s a m && C.takes a m)) || match miss m [0, 1, 2, 3] with
    | [] => every (fun x => !x.lack.isEmpty || (!every (agree o x) C.faces ||
        refuted o s T ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, C.lists⟩)) (faces o a)
    | [j] => every (fun x => !C.gives ms j x || (!every (agree o x) C.faces ||
        refuted o s T ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, (j, x.lack) :: C.lists⟩)) (faces o a)
    | _ => refuted o s T ms bag (as.erase a) ⟨(a, m) :: C.masks, C.faces, C.lists⟩) as

/-- The part of the search in which the field `m` has the name `a` and a face of `fs`. So a long search can be proved in parts. -/
noncomputable def branch (o : Option Nat) (s : Nat) (T : List Rule) (ms : List (List Bool)) (m : List Bool)
    (bag : List (List Bool)) (as : List Nat) (C : Chosen) (a : Nat) (fs : List Face) : Bool :=
  !(rises C a m && (allows o s a m && C.takes a m)) || match miss m [0, 1, 2, 3] with
    | [] => every (fun x => !x.lack.isEmpty || (!every (agree o x) C.faces ||
        refuted o s T ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, C.lists⟩)) fs
    | [j] => every (fun x => !C.gives ms j x || (!every (agree o x) C.faces ||
        refuted o s T ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, (j, x.lack) :: C.lists⟩)) fs
    | _ => refuted o s T ms bag (as.erase a) ⟨(a, m) :: C.masks, C.faces, C.lists⟩

section
variable {o : Option Nat} {s : Nat} {T : List Rule} {ms : List (List Bool)} {m : List Bool} {bag : List (List Bool)}
  {as : List Nat} {C : Chosen}

theorem refuted_cons (h : ∀ a ∈ as, branch o s T ms m bag as C a (faces o a) = true) : refuted o s T ms (m :: bag) as C = true :=
  every_of h

/-- The faces can be tried in two parts. -/
theorem branch_split {a : Nat} (n : Nat) {fs : List Face} (h₁ : branch o s T ms m bag as C a (fs.take n) = true)
    (h₂ : branch o s T ms m bag as C a (fs.drop n) = true) : branch o s T ms m bag as C a fs = true := by
  have both {f : Face → Bool} (h₁ : every f (fs.take n) = true) (h₂ : every f (fs.drop n) = true) : every f fs = true :=
    every_of fun x hx => by
      rw [← List.take_append_drop n fs] at hx
      exact (List.mem_append.mp hx).elim (of_every h₁ x) (of_every h₂ x)
  unfold branch at h₁ h₂ ⊢
  cases c : !(rises C a m && (allows o s a m && C.takes a m)) with
  | true => rfl
  | false =>
    rw [c] at h₁ h₂
    rw [Bool.false_or] at h₁ h₂ ⊢
    generalize miss m [0, 1, 2, 3] = l at h₁ h₂ ⊢
    match l, h₁, h₂ with
    | [], h₁, h₂ => exact both h₁ h₂
    | [_], h₁, h₂ => exact both h₁ h₂
    | _ :: _ :: _, h₁, _ => exact h₁

end

/-- Those with `p` first. -/
def front {α : Type} (p : α → Bool) (l : List α) : List α := l.filter p ++ l.filter (! p ·)

/-- The fields in all lists, then the others with faces, then the rest: so there are few faces to try at first. -/
def facesFirst (ms : List (List Bool)) : List (List Bool) :=
  front (fun m => (miss m [0, 1, 2, 3]).isEmpty) (front (fun m => Nat.ble (miss m [0, 1, 2, 3]).length 1) ms)

/-- The ways to name the fields, if the lists `ss` have three of them. -/
def ways : List Nat → List (Option Nat × Nat)
  | [] => [(none, 0)]
  | [s] => (none, s) :: (List.range 5).map fun k => (some k, s)
  | _ => []

/-- The lists with three fields or fewer. -/
def shorts (ms : List (List Bool)) : List Nat := (List.range 4).filter fun j => !Nat.ble 4 (size ms j)

/-- **Whether the check says something of a pattern**: each list has three fields or more, just one has three, and no face lacks it
alone. -/
def apt (ms : List (List Bool)) : Bool :=
  Nat.ble (shorts ms).length 1 && ((List.range 4).all (fun j => Nat.ble 3 (size ms j)) &&
    ms.all fun m => match miss m [0, 1, 2, 3] with
      | [j] => Nat.ble 4 (size ms j)
      | _ => true)

/-- **The check of a pattern**: it is apt, and there is no way. -/
noncomputable def excludes (T : List Rule) (ms : List (List Bool)) : Bool :=
  apt ms && every (fun w => refuted w.1 w.2 T ms (facesFirst ms) (List.range 7) ⟨[], [], []⟩) (ways (shorts ms))

/-! ## The orders of the faces -/

/-- The ways to stand. -/
def Way (o : Option Nat) : Prop := ∀ k, o = some k → k < 5

theorem every_way {P : Option Nat → Prop} (h : P none) (h' : ∀ k < 5, P (some k)) {o : Option Nat} (w : Way o) : P o :=
  match o, w with
  | none, _ => h
  | some k, w => h' k (w k rfl)

theorem order_all {o : Option Nat} (w : Way o) : ∀ a < 7, (order o a).Nodup ∧ (order o a).length = 6 ∧
    (∀ x < 7, x ∈ order o a ↔ x ≠ a) ∧ (∀ x ∈ order o a, x < 7) ∧
      (cuts o a = true → (order o a).Pairwise fun x y => before o x y = true) :=
  every_way (P := fun o => ∀ a < 7, (order o a).Nodup ∧ (order o a).length = 6 ∧ (∀ x < 7, x ∈ order o a ↔ x ≠ a) ∧
    (∀ x ∈ order o a, x < 7) ∧ (cuts o a = true → (order o a).Pairwise fun x y => before o x y = true))
    (by decide +kernel) (by decide +kernel) w

/-- **Two faces have the same order without both fields.** -/
theorem same_cut {o : Option Nat} (w : Way o) : ∀ a < 7, ∀ b < 7, a ≠ b → cuts o a = true → cuts o b = true →
    pos b (order o a) < 6 ∧ ∀ x < 5, name (order o a) (raise (pos b (order o a)) x) = name (order o b) (raise (pos a (order o b)) x) :=
  every_way (P := fun o => ∀ a < 7, ∀ b < 7, a ≠ b → cuts o a = true → cuts o b = true →
    pos b (order o a) < 6 ∧ ∀ x < 5, name (order o a) (raise (pos b (order o a)) x) = name (order o b) (raise (pos a (order o b)) x))
    (by decide +kernel) (by decide +kernel) w

/-! ## The face in its own order -/

/-- That `x` is the face `a` of this table, whose fields stand in the order `p`. -/
def Shows (vs rs : List Word) (p : Word) (a : Nat) (x : Word × Nat) : Prop :=
  x ∈ tables ∧ (left a rs = [] ∧ x.1 = [] ∨ left a rs = [x.1.map (name p)] ∧ x.1 ≠ []) ∧
    ∀ w ∈ S₆.words, w.map (name p) ∈ vs ↔ x.2.testBit (S₆.code w) = true

/-- What the check needs of a table whose fields are named. -/
structure Table (vs rs : List Word) : Prop where
  surplus : Rest.Surplus vs (List.range 7) rs
  empty : [] ∈ vs
  distinct : vs.Nodup
  clean : ∀ r ∈ rs, r.Nodup ∧ ∀ x ∈ r, x < 7
  absent : ∀ r ∈ rs, r ∉ vs

theorem name_pos {p : Word} : ∀ {x : Nat}, x ∈ p → name p (pos x p) = x := by
  induction p with
  | nil => exact nofun
  | cons y p ih =>
    intro x h
    unfold pos
    by_cases e : x = y
    · rw [ite_eq_left e, e]; rfl
    · rw [ite_eq_right e]; exact ih ((List.mem_cons.mp h).resolve_left e)

/-- **The face `a`**, if one list lacks `a` at most, and this list has four fields or more. -/
theorem face_of {vs rs : List Word} (N : Table vs rs) {p : Word} {a : Nat} (hp : p.Nodup) (h₆ : p.length = 6)
    (hm : ∀ x < 7, x ∈ p ↔ x ≠ a) (o₇ : ∀ x ∈ p, x < 7) (R : Runs vs p) (one : (left a rs).length ≤ 1)
    (long : ∀ r ∈ left a rs, 4 ≤ r.length) : ∃ x, Shows vs rs p a x := by
  have kl : keep p rs = left a rs := by
    unfold keep Rest.left
    refine List.filter_congr fun r hr => ?_
    have o := (N.clean r hr).2
    rw [Bool.eq_iff_iff, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h m => (hm a (o a m)).mp (of_decide_eq_true (h a m)) rfl,
      fun h x hx => decide_eq_true ((hm x (o x hx)).mpr fun e => h (e ▸ hx))⟩
  have S := N.surplus.keep (Absent.range_nodup 7) hp fun x hx => List.mem_range.mpr (o₇ x hx)
  rw [kl] at S
  have clean : ∀ r ∈ left a rs, r.Nodup ∧ ∀ x ∈ r, x ∈ p := fun r hr => by
    obtain ⟨m, o⟩ := mem_keep.mp (kl ▸ hr)
    exact ⟨(N.clean r m).1, o⟩
  have ho : [] ∈ keep p vs := mem_keep.mpr ⟨N.empty, nofun⟩
  have long' : ∀ r ∈ left a rs, r.Nodup ∧ 4 ≤ r.length := fun r hr => ⟨(clean r hr).1, long r hr⟩
  have hf : ∀ x ∈ p, ∀ y ∈ p, pos x p = pos y p → x = y := fun x hx y hy => Absent.pos_inj hx hy
  have e : p.map (fun x => pos x p) = List.range 6 := by
    have h := Absent.pos_list (s := 0) hp
    rw [h₆] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have back {w : Word} (hw : ∀ x ∈ w, x ∈ p) : (w.map fun x => pos x p).map (name p) = w := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => name_pos (hw x hx)).trans (List.map_id' w)
  have at_ {i : Nat} (hi : i < 6) : name p i ∈ p ∧ pos (name p i) p = i := by
    have : i ∈ p.map fun x => pos x p := e ▸ List.mem_range.mpr hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp this
    rw [name_pos hx]; exact ⟨hx, rfl⟩
  have forth {w : Word} (hw : ∀ x ∈ w, x < 6) : (w.map (name p)).map (fun x => pos x p) = w := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => (at_ (hw x hx)).2).trans (List.map_id' w)
  have T := S.map hp (fun r hr => (clean r hr).2) hf
  have T := Lacks.of_surplus T (nodup_map hp hf) (List.mem_map.mpr ⟨[], ho, rfl⟩)
    (List.pairwise_map.mpr ((N.distinct.sublist List.filter_sublist).imp_of_mem fun ha hb ne e =>
      ne (Rest.names_inj hf (S.over _ ha) (S.over _ hb) e)))
    (fun g hg => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
      intro h
      obtain ⟨v, hv, e⟩ := List.mem_map.mp h
      exact N.absent r (mem_left.mp hr).1 (Rest.names_inj hf (S.over _ hv) (clean r hr).2 e ▸ (mem_keep.mp hv).1))
  rw [e] at T
  have pair {i j : Nat} (h : i < j) (hj : j < 6) : [name p i, name p j] ∈ keep p vs :=
    (Rest.two_mem (at_ (Nat.lt_trans h hj)).1 (at_ hj).1).mpr
      (Single.runs_pos R (at_ (Nat.lt_trans h hj)).1 (at_ hj).1 (by rw [(at_ (Nat.lt_trans h hj)).2, (at_ hj).2]; exact h))
  have word {w : Word} (hw : w ∈ S₆.words) : w.map (name p) ∈ vs ↔ w ∈ (keep p vs).map (List.map fun x => pos x p) := by
    have o : ∀ x ∈ w, x < 6 := fun x hx => List.mem_range.mp ((good₆.only w hw).2.1 x hx)
    constructor
    · intro h
      refine List.mem_map.mpr ⟨_, mem_keep.mpr ⟨h, fun y hy => ?_⟩, forth o⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (at_ (o x hx)).1
    · intro h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      obtain ⟨m, o⟩ := mem_keep.mp hv
      rw [back o]; exact m
  have two {i j : Nat} (h : i < j) (hj : j < 6) : [i, j] ∈ (keep p vs).map (List.map fun x => pos x p) :=
    List.mem_map.mpr ⟨_, pair h hj, by
      rw [List.map_cons, List.map_cons, (at_ (Nat.lt_trans h hj)).2, (at_ hj).2]; rfl⟩
  match l : left a rs, one with
  | [], _ =>
    rw [l] at T
    have R : Runs ((keep p vs).map (List.map fun x => pos x p)) (List.range 6) := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      rw [List.getElem_range, List.getElem_range]
      exact two hij (by rwa [List.length_range] at hj)
    obtain ⟨n, hn, i⟩ := tight_of (tight_none T (Absent.range_nodup 6) (by decide)) R T
    exact ⟨([], n), List.mem_append_left _ (List.mem_map.mpr ⟨n, hn, rfl⟩), .inl ⟨l, rfl⟩, fun w hw => (word hw).trans (i w hw)⟩
  | [s], _ =>
    rw [l] at T
    have ms : s ∈ left a rs := l ▸ .head _
    obtain ⟨n, o⟩ := clean s ms
    have sure : ∀ v ∈ Single.sure, v ∈ (keep p vs).map (List.map fun x => pos x p) := fun v hv => by
      rcases Single.of_sure hv with rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩
      · exact List.mem_map.mpr ⟨[], ho, rfl⟩
      · exact two h₁ h₂
      · exact List.mem_map.mpr ⟨_, S.line_three hp ho long' (pair h₁ (Nat.lt_trans h₂ h₃)) (pair h₂ h₃), by
          rw [List.map_cons, List.map_cons, List.map_cons, (at_ h₃).2, (at_ (Nat.lt_trans h₂ h₃)).2,
            (at_ (Nat.lt_trans h₁ (Nat.lt_trans h₂ h₃))).2]; rfl⟩
    obtain ⟨m, hm, i⟩ := known_of (q := s.map fun x => pos x p) ⟨T, sure⟩ (nodup_map n fun x hx y hy => hf x (o x hx) y (o y hy))
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact e ▸ List.mem_map_of_mem (o x hx)) (by rw [List.length_map]; exact long s ms)
    refine ⟨(s.map fun x => pos x p, m), mem_tables hm, .inr ⟨by rw [l, back o], fun e => ?_⟩, fun w hw => (word hw).trans (i w hw)⟩
    have := congrArg List.length (show (s.map fun x => pos x p) = [] from e)
    rw [List.length_map, List.length_nil] at this
    have := long s ms
    omega

/-! ## Two faces of one table agree -/

noncomputable def full (o : Option Nat) (a : Nat) (x : Word × Nat) : Face := faceOf (order o a) a (x, (List.range 6).map (key x.2))

section
variable {vs rs : List Word} {o : Option Nat} {a b : Nat} {x y : Word × Nat}

theorem full_mem (hx : Shows vs rs (order o a) a x) : full o a x ∈ faces o a := List.mem_map.mpr ⟨_, table_eq ▸ List.mem_map.mpr ⟨_, hx.1, rfl⟩, rfl⟩

theorem heeded (hx : Shows vs rs (order o a) a x) (hy : Shows vs rs (order o b) b y) :
    heeds (full o a x).lack b = true ∨ (full o a x).lack = (full o b y).lack := by
  rcases hx.2.1 with ⟨_, e⟩ | ⟨e, _⟩
  · exact .inl (by show heeds (x.1.map _) b = true; rw [e]; rfl)
  by_cases m : b ∈ (full o a x).lack
  · exact .inl (Bool.or_eq_true_iff.mpr (.inr (List.elem_iff.mpr m)))
  have hr : (full o a x).lack ∈ left b rs := mem_left.mpr ⟨(mem_left.mp (e ▸ .head _ : x.1.map (name (order o a)) ∈ left a rs)).1, m⟩
  rcases hy.2.1 with ⟨e', _⟩ | ⟨e', _⟩
  · rw [e'] at hr; cases hr
  · rw [e'] at hr; exact .inr (List.mem_singleton.mp hr)

theorem agreed (w : Way o) (ha : a < 7) (hb : b < 7) (ne : a ≠ b) (ca : cuts o a = true) (cb : cuts o b = true)
    (hx : Shows vs rs (order o a) a x) (hy : Shows vs rs (order o b) b y) : agree o (full o a x) (full o b y) = true := by
  have at_ {o : Option Nat} {a k : Nat} {x : Word × Nat} (hk : k < 6) : (full o a x).keys.getD k 0 = key x.2 k := by
    show ((List.range 6).map _).getD k 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · show Nat.beq ((full o a x).keys.getD (pos b (order o a)) 0) ((full o b y).keys.getD (pos a (order o b)) 0) = true
    obtain ⟨i, same⟩ := same_cut w a ha b hb ne ca cb
    obtain ⟨j, _⟩ := same_cut w b hb a ha ne.symm cb ca
    rw [at_ i, at_ j, show key x.2 (pos b (order o a)) = key y.2 (pos a (order o b)) from ?_]
    · exact Nat.beq_refl _
    have small : ∀ k < 6, ∀ x < 5, raise k x < 6 := by decide
    have inj : ∀ k < 6, ∀ x < 5, ∀ y < 5, raise k x = raise k y → x = y := by decide
    refine pick_congr fun v hv => ?_
    obtain ⟨hv, lt⟩ := List.mem_filter.mp hv
    have lt : ∀ x ∈ v, x < 5 := fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp lt x hx)
    have inw {k : Nat} (hk : k < 6) : v.map (raise k) ∈ S₆.words :=
      good₆.all _ (nodup_map (good₆.only v hv).1 fun x hx y hy e => inj k hk x (lt x hx) y (lt y hy) e) (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (small k hk y (lt y hy))) (by rw [List.length_map]; exact (good₆.only v hv).2.2)
    rw [Bool.eq_iff_iff, ← hx.2.2 _ (inw i), ← hy.2.2 _ (inw j), List.map_map, List.map_map,
      show v.map (name (order o a) ∘ raise (pos b (order o a))) = v.map (name (order o b) ∘ raise (pos a (order o b))) from
        List.map_congr_left fun x hx => same x (lt x hx)]
  · show (Nat.beq (mark (full o a x).lack) (mark (full o b y).lack) || (heeds (full o a x).lack b && heeds (full o b y).lack a)) = true
    by_cases e : (full o a x).lack = (full o b y).lack
    · rw [e, Nat.beq_refl]; rfl
    · rw [(heeded hx hy).resolve_right e, (heeded hy hx).resolve_right (Ne.symm e)]; exact Bool.or_true _

end

/-! ## The check is right -/

theorem lookup_map {β : Type} (f : Nat → β) {a : Nat} : ∀ {done : List Nat}, a ∈ done →
    (done.map fun a => (a, f a)).lookup a = some (f a)
  | b :: done, h => by
    rw [List.map_cons, List.lookup_cons]
    by_cases e : a = b
    · rw [show (a == b) = true from decide_eq_true e, e]
    · rw [show (a == b) = false from decide_eq_false e]; exact lookup_map f ((List.mem_cons.mp h).resolve_left e)

section
variable {vs rs : List Word} {o : Option Nat} {s : Nat} (w : Way o)
  (F : ∀ a < 7, (left a rs).length ≤ 1 → cuts o a = true ∧ ∃ x, Shows vs rs (order o a) a x)
  (al : ∀ a < 7, allows o s a (mask rs a) = true) (h₄ : rs.length = 4)
  {T : List Rule} {ms : List (List Bool)} (H : Obeys T ((List.range 7).map (mask rs)) fun i => rs.getD i [])
  (hs : ∀ j, (rs.getD j []).length = size ms j)
include w F al h₄ H hs

/-- **A table refutes no pattern of its own**, whatever part of it is chosen already. Step REP197's proof, for any of the ways, and from
field to field. -/
theorem never : ∀ (as : List Nat) (bag : List (List Bool)) (names : List Nat) (C : Chosen) (done : List Nat),
    (done.reverse ++ as).Pairwise (fun a b => mask rs a = mask rs b → a < b) → (done ++ as).Perm (List.range 7) → as.map (mask rs) = bag → as.Perm names → C.masks = done.map (fun a => (a, mask rs a)) →
    (∀ x ∈ C.faces, ∃ a ∈ done, cuts o a = true ∧ ∃ y, Shows vs rs (order o a) a y ∧ x = full o a y) →
    (∀ l ∈ C.lists, l.2 = rs.getD l.1 []) → refuted o s T ms bag names C ≠ true
  | [], _, names, C, done, _, hd, rfl, _, hm, _, hl, h => by
    rw [List.append_nil] at hd
    have q : (sorted C).masks.reverse.map (·.2) = (List.range 7).map (mask rs) := by
      show (List.reverse (List.reverse _)).map _ = _
      rw [List.reverse_reverse, List.map_map, hm]
      exact List.map_congr_left fun a ha => congrArg (·.getD []) (lookup_map (mask rs) (hd.mem_iff.mpr ha))
    have h : (sorted C).unfit T = true := h
    unfold Chosen.unfit at h
    rw [q] at h
    have h : (!solve (edges T ((List.range 7).map (mask rs))) (((Orders.lists _ _).filter fun i => (C.lists.lookup i).isNone).map fun i =>
      (i, orders (support ((List.range 7).map (mask rs)) i))) C.lists) = true := h
    rw [solve_of H.1 H.2 _ _ fun i p e => hl _ (mem_lookup e)] at h
    cases h
  | a :: as, _, names, C, done, up, hd, rfl, hb, hm, hf, hl, h => by
    have up' : ((a :: done).reverse ++ as).Pairwise (fun a b => mask rs a = mask rs b → a < b) := by
      rw [List.reverse_cons, List.append_assoc]; exact up
    have rise : rises C a (mask rs a) = true := by
      unfold rises
      rw [hm]
      cases done with
      | nil => rfl
      | cons b done =>
        show (!(mask rs b == mask rs a) || Nat.blt b a) = true
        by_cases e : mask rs b = mask rs a
        · rw [e, beq_self_eq_true]
          exact Nat.blt_eq.mpr ((List.pairwise_append.mp up).2.2 b (by rw [List.reverse_cons]; exact List.mem_append_right _ (.head _)) a (.head _) e)
        · rw [beq_eq_false_iff_ne.mpr e]; rfl
    have hd' : ((a :: done) ++ as).Perm (List.range 7) := List.perm_middle.symm.trans hd
    have a₇ : a < 7 := List.mem_range.mp (hd.mem_iff.mp (List.mem_append_right _ (.head _)))
    have dis : ∀ b ∈ done, b < 7 ∧ a ≠ b := fun b hb => ⟨List.mem_range.mp (hd.mem_iff.mp (List.mem_append_left _ hb)), fun e =>
      (List.nodup_append.mp (hd.nodup_iff.mpr (Absent.range_nodup 7))).2.2 b hb a (.head _) e.symm⟩
    have mb : a ∈ names := hb.mem_iff.mp (.head _)
    have hb' : as.Perm (names.erase a) := (hb.trans (Extra.take_out mb)).cons_inv
    have hm' : (a, mask rs a) :: C.masks = (a :: done).map fun a => (a, mask rs a) := by rw [hm]; rfl
    have h : every _ names = true := h
    have h := skip (of_every h a mb) (Bool.and_eq_true_iff.mpr ⟨rise, Bool.and_eq_true_iff.mpr ⟨al a a₇, List.all_eq_true.mpr fun l hl' => by
      rw [mask_bit, hl l hl']; exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (List.elem_iff.trans decide_eq_true_iff.symm))⟩⟩)
    have all : [0, 1, 2, 3].map (fun i => rs.getD i []) = rs := match rs, h₄ with
      | [_, _, _, _], _ => rfl
    have l : left a rs = (miss (mask rs a) [0, 1, 2, 3]).map fun i => rs.getD i [] := by
      rw [← miss_map, all, miss_mask]
    have old : ∀ x ∈ C.faces, ∃ b ∈ a :: done, cuts o b = true ∧ ∃ y, Shows vs rs (order o b) b y ∧ x = full o b y := fun x hx =>
      have ⟨b, hb, y⟩ := hf x hx; ⟨b, .tail _ hb, y⟩
    have more {y : Word × Nat} (c : cuts o a = true) (hy : Shows vs rs (order o a) a y) : ∀ x ∈ full o a y :: C.faces,
        ∃ b ∈ a :: done, cuts o b = true ∧ ∃ y, Shows vs rs (order o b) b y ∧ x = full o b y :=
      List.forall_mem_cons.mpr ⟨⟨a, .head _, c, y, hy, rfl⟩, old⟩
    have fits {y : Word × Nat} (c : cuts o a = true) (hy : Shows vs rs (order o a) a y) : every (agree o (full o a y)) C.faces = true :=
      every_of fun x hx => by
        obtain ⟨b, hb, c', z, hz, rfl⟩ := hf x hx
        exact agreed w a₇ (dis b hb).1 (dis b hb).2 c c' hy hz
    split at h
    next e =>
      rw [e] at l
      obtain ⟨c, y, hy⟩ := F a a₇ (l ▸ Nat.zero_le _)
      have none : (full o a y).lack.isEmpty = true := by
        rcases hy.2.1 with ⟨_, e⟩ | ⟨e, _⟩
        · show (y.1.map _).isEmpty = true; rw [e]; rfl
        · rw [l] at e; cases e
      have h := skip (of_every h _ (full_mem hy)) none
      exact never as _ _ ⟨_, _ :: _, _⟩ _ up' hd' rfl hb' hm' (more c hy) hl (skip h (fits c hy))
    next j e =>
      rw [e] at l
      obtain ⟨c, y, hy⟩ := F a a₇ (l ▸ Nat.le_refl _)
      have own : (full o a y).lack = rs.getD j [] := by
        rcases hy.2.1 with ⟨e, _⟩ | ⟨e, _⟩
        · rw [l] at e; cases e
        · rw [l] at e; exact (List.cons.inj e).1.symm
      have gives : C.gives ms j (full o a y) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr (own ▸ hs j), Bool.and_eq_true_iff.mpr
          ⟨List.all_eq_true.mpr fun m hc => ?_, List.all_eq_true.mpr fun l hl' => ?_⟩⟩
        · rw [hm] at hc
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
          rw [own, mask_bit]; exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (List.elem_iff.trans decide_eq_true_iff.symm))
        · cases b : Nat.beq l.1 j with
          | false => rfl
          | true => exact Absent.same_iff.mpr ((hl l hl').trans (Nat.eq_of_beq_eq_true b ▸ own.symm))
      have h := skip (of_every h _ (full_mem hy)) gives
      exact never as _ _ ⟨_, _ :: _, (j, _) :: _⟩ _ up' hd' rfl hb' hm' (more c hy) (List.forall_mem_cons.mpr ⟨own, hl⟩) (skip h (fits c hy))
    next => exact never as _ _ ⟨_, _, _⟩ _ up' hd' rfl hb' hm' old hl h

end

/-! ## Any table -/

theorem front_perm {α : Type} (p : α → Bool) : ∀ l : List α, (front p l).Perm l
  | [] => .nil
  | x :: l => by
    unfold front
    cases e : p x with
    | true => rw [List.filter_cons_of_pos e, List.filter_cons_of_neg (by rw [e]; decide)]; exact (front_perm p l).cons x
    | false =>
      rw [List.filter_cons_of_neg (by rw [e]; decide), List.filter_cons_of_pos (by rw [e]; rfl)]
      exact List.perm_middle.trans ((front_perm p l).cons x)

/-- **The fields can be put in any order of their masks**, those with equal masks by their names. -/
theorem arranged {β : Type} [DecidableEq β] (f : Nat → β) : ∀ {l : List β} {xs : List Nat}, xs.Pairwise (· < ·) → l.Perm (xs.map f) →
    ∃ as : List Nat, as.Perm xs ∧ as.map f = l ∧ as.Pairwise fun a b => f a = f b → a < b
  | [], xs, _, p => ⟨[], by rw [List.map_eq_nil_iff.mp p.symm.eq_nil], rfl, .nil⟩
  | m :: l, xs, up, p => by
    have ⟨a, ha⟩ : ∃ a, xs.find? (fun a => decide (f a = m)) = some a := by
      obtain ⟨a, ha, e⟩ := List.mem_map.mp (p.mem_iff.mp (.head _))
      exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨a, ha, decide_eq_true e⟩)
    obtain ⟨e, bs, cs, rfl, no⟩ := List.find?_eq_some_iff_append.mp ha
    have e := of_decide_eq_true e
    have q : (bs ++ a :: cs).Perm (a :: (bs ++ cs)) := List.perm_middle
    have up' := List.pairwise_append.mp up
    obtain ⟨as, p', e', w⟩ := arranged f (l := l) (xs := bs ++ cs)
      (List.pairwise_append.mpr ⟨up'.1, (List.pairwise_cons.mp up'.2.1).2, fun b hb c hc => up'.2.2 b hb c (.tail _ hc)⟩)
      ((p.trans (q.map f)).trans (.of_eq (by rw [List.map_cons, e]))).cons_inv
    refine ⟨a :: as, (p'.cons a).trans q.symm, by rw [List.map_cons, e, e'], List.pairwise_cons.mpr ⟨fun b hb h => ?_, w⟩⟩
    rcases List.mem_append.mp (p'.mem_iff.mp hb) with hb | hb
    · have := no b hb
      rw [decide_eq_true (h.symm.trans e)] at this; cases this
    · exact (List.pairwise_cons.mp up'.2.1).1 b hb

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **A pattern that the check refuses has no table**, in any order of the fields, if the rules hold. -/
theorem excludes_sound {T : List Rule} (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7)
    (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) : excludes T (pattern ys rs) ≠ true := fun h => by
  obtain ⟨apt, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨few, apt⟩ := Bool.and_eq_true_iff.mp apt
  obtain ⟨three, long⟩ := Bool.and_eq_true_iff.mp apt
  have hr (i : Nat) : (rs.getD i []).Nodup ∧ ∀ x ∈ rs.getD i [], x ∈ xs := by
    rw [List.getD_eq_getElem?_getD]
    cases e : rs[i]? with
    | none => exact ⟨.nil, nofun⟩
    | some r => exact E.clean r (List.mem_of_getElem? e)
  have hs := size_own (hy.nodup_iff.mpr hx) (fun i => (hr i).1) fun i x h => hy.mem_iff.mpr ((hr i).2 x h)
  have place {r : List α} (hr : r ∈ rs) : ∃ i < 4, rs.getD i [] = r := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact ⟨i, h₄ ▸ hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩
  have three : ∀ r ∈ rs, r.Nodup ∧ 3 ≤ r.length := fun r hr' => by
    obtain ⟨i, hi, rfl⟩ := place hr'
    exact ⟨(hr i).1, hs i ▸ Nat.ble_eq.mp (List.all_eq_true.mp three i (List.mem_range.mpr hi))⟩
  -- the short list, if there is one
  have short {i : Nat} (hi : i < 4) (l : (rs.getD i []).length = 3) : i ∈ shorts (pattern ys rs) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [← hs i, l]; rfl⟩
  obtain ⟨s, sh, sw⟩ : ∃ s, (∀ r ∈ rs, r.length = 3 → r = rs.getD s []) ∧
      ((shorts (pattern ys rs) = [] ∧ s = 0) ∨ shorts (pattern ys rs) = [s]) := by
    match e : shorts (pattern ys rs), few with
    | [], _ => exact ⟨0, (fun r hr l => by
        obtain ⟨i, hi, rfl⟩ := place hr
        cases (e ▸ short hi l : i ∈ [])), .inl ⟨rfl, rfl⟩⟩
    | [s], _ => exact ⟨s, (fun r hr l => by
        obtain ⟨i, hi, rfl⟩ := place hr
        rw [List.mem_singleton.mp (e ▸ short hi l : i ∈ [s])]), .inr rfl⟩
  obtain ⟨zs, P, o, run, ring⟩ := places E.surplus hx h₇ E.empty three sh
  have w : Way o := fun k e => (ring k e).1
  have nz := P.nodup_iff.mpr hx
  have inj : ∀ x ∈ xs, ∀ y ∈ xs, pos x zs = pos y zs → x = y := fun x hx y hy => Absent.pos_inj (P.mem_iff.mpr hx) (P.mem_iff.mpr hy)
  have names : zs.map (pos · zs) = List.range 7 := by
    have e := (List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans (Absent.pos_list nz)
    rw [e, P.length_eq, h₇, List.range_eq_range']
  have field {a : Nat} (ha : a < 7) : ∃ x ∈ xs, pos x zs = a := by
    obtain ⟨x, hx, e⟩ := List.mem_map.mp (names ▸ List.mem_range.mpr ha : a ∈ zs.map (pos · zs))
    exact ⟨x, P.mem_iff.mp hx, e⟩
  have low {x : α} (hx : x ∈ xs) : pos x zs < 7 := h₇ ▸ P.length_eq ▸ Single.pos_lt (P.mem_iff.mpr hx)
  have get (i : Nat) : (rs.map (List.map (pos · zs))).getD i [] = (rs.getD i []).map (pos · zs) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rs[i]? <;> rfl
  have of_name {r : List α} (o : ∀ y ∈ r, y ∈ xs) {x : α} (hx : x ∈ xs) : pos x zs ∈ r.map (pos · zs) ↔ x ∈ r :=
    ⟨fun h => by obtain ⟨y, hy, e⟩ := List.mem_map.mp h; exact inj y (o y hy) x hx e ▸ hy, List.mem_map_of_mem⟩
  have masks {x : α} (hx : x ∈ xs) : mask (rs.map (List.map (pos · zs))) (pos x zs) = mask rs x := by
    show (rs.map _).map _ = rs.map _
    rw [List.map_map]
    exact List.map_congr_left fun r hr => decide_eq_decide.mpr (of_name (E.clean r hr).2 hx)
  have same : (List.range 7).map (mask (rs.map (List.map (pos · zs)))) = pattern zs rs := by
    rw [← names, List.map_map]
    exact List.map_congr_left fun x hx' => masks (P.mem_iff.mp hx')
  -- the table with these names
  have S := E.surplus.map hx (fun r hr => (E.clean r hr).2) inj
  have N : Table (ws.map (List.map (pos · zs))) (rs.map (List.map (pos · zs))) := by
    have q : (xs.map (pos · zs)).Perm (List.range 7) := names ▸ P.symm.map _
    refine ⟨⟨S.nodup, fun v hv x hx => q.mem_iff.mp (S.over v hv x hx), fun m hm => (S.all m (q.mem_iff.mpr hm)).trans
      (.append_left _ (Extra.same_perm (Extra.targets_nodup (Absent.range_nodup 7) m) (Extra.targets_nodup (nodup_map hx inj) m) fun u => ?_))⟩,
      List.mem_map.mpr ⟨[], E.empty, rfl⟩, List.pairwise_map.mpr (E.distinct.imp_of_mem fun ha hb ne e =>
        ne (Rest.names_inj inj (E.surplus.over _ ha) (E.surplus.over _ hb) e)), fun r hr => ?_, fun r hr => ?_⟩
    · rw [Extra.mem_targets, Extra.mem_targets]
      exact and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr q.mem_iff Iff.rfl))
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
      obtain ⟨n, o⟩ := E.clean r hr'
      refine ⟨nodup_map n fun x hx y hy => inj x (o x hx) y (o y hy), fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact low (o y hy)
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
      intro h
      obtain ⟨v, hv, e⟩ := List.mem_map.mp h
      exact E.absent r hr' (ne r hr') (Rest.names_inj inj (E.surplus.over _ hv) (E.clean r hr').2 e ▸ hv)
  have all : [0, 1, 2, 3].map (fun i => (rs.map (List.map (pos · zs))).getD i []) = rs.map (List.map (pos · zs)) := match rs, h₄ with
    | [_, _, _, _], _ => rfl
  have s₄ : s < 4 := by
    rcases sw with ⟨_, e⟩ | e
    · omega
    · exact List.mem_range.mp (List.mem_filter.mp (e ▸ List.mem_singleton_self s : s ∈ shorts _)).1
  have inS {k : Nat} (e : o = some k) {a : Nat} (ha : a < 7) : a ∈ (rs.map (List.map (pos · zs))).getD s [] ↔ cuts o a = true := by
    obtain ⟨x, hx, rfl⟩ := field ha
    rw [get, of_name (hr s).2 hx, (ring k e).2 x hx, e]
    exact (and_congr (Nat.ble_eq ▸ Iff.rfl) (Nat.ble_eq ▸ Iff.rfl)).trans Bool.and_eq_true_iff.symm
  have F : ∀ a < 7, (left a (rs.map (List.map (pos · zs)))).length ≤ 1 → cuts o a = true ∧
      ∃ x, Shows (ws.map (List.map (pos · zs))) (rs.map (List.map (pos · zs))) (order o a) a x := fun a ha one => by
    have long : ∀ r ∈ left a (rs.map (List.map (pos · zs))), 4 ≤ r.length := fun r hr' => by
      obtain ⟨x, hx, rfl⟩ := field ha
      have l : left (pos x zs) (rs.map (List.map (pos · zs))) = (miss (mask rs x) [0, 1, 2, 3]).map
          fun i => (rs.map (List.map (pos · zs))).getD i [] := by
        rw [← masks hx, ← miss_map, all, miss_mask]
      have f := List.all_eq_true.mp long (mask rs x) (List.mem_map_of_mem (hy.mem_iff.mpr hx))
      rw [l] at one hr'
      match e : miss (mask rs x) [0, 1, 2, 3], one with
      | [], _ => rw [e] at hr'; cases hr'
      | [j], _ =>
        rw [e] at hr' f
        rw [List.mem_singleton.mp hr']
        show 4 ≤ ((rs.map (List.map (pos · zs))).getD j []).length
        rw [get, List.length_map, hs j]
        exact Nat.ble_eq.mp f
    have cut : cuts o a = true := by
      match e : o with
      | none => rfl
      | some k =>
        refine (inS rfl ha).mp (Decidable.byContradiction fun no => ?_)
        -- otherwise the face lacks the short list
        have m : (rs.map (List.map (pos · zs))).getD s [] ∈ rs.map (List.map (pos · zs)) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map, h₄]; exact s₄)]
          exact List.getElem_mem _
        have := long _ (mem_left.mpr ⟨m, no⟩)
        rw [get, List.length_map] at this
        have three := (ring k rfl).2
        have k₅ := (ring k rfl).1
        have le : ((rs.getD s []).map (pos · zs)).length ≤ [k, k + 1, k + 2].length :=
          length_le_of_nodup (nodup_map (hr s).1 fun x hx y hy => inj x ((hr s).2 x hx) y ((hr s).2 y hy)) fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have h := (three y ((hr s).2 y hy)).mp hy
            have : pos y zs = k ∨ pos y zs = k + 1 ∨ pos y zs = k + 2 := by omega
            rcases this with e | e | e <;> rw [e]
            · exact .head _
            · exact .tail _ (.head _)
            · exact .tail _ (.tail _ (.head _))
        rw [List.length_map] at le
        exact absurd (Nat.le_trans this le) (Nat.lt_irrefl 3)
    obtain ⟨n, l, m, lt, pw⟩ := order_all w a ha
    refine ⟨cut, face_of N n l m lt ((pw cut).imp_of_mem fun hi hj h => ?_) one long⟩
    obtain ⟨x, hx, rfl⟩ := field (lt _ hi)
    obtain ⟨y, hy, rfl⟩ := field (lt _ hj)
    exact List.mem_map.mpr ⟨_, run x hx y hy h, rfl⟩
  have al : ∀ a < 7, allows o s a (mask (rs.map (List.map (pos · zs))) a) = true := fun a ha => by
    match e : o with
    | none => rfl
    | some k =>
      show (_ == cuts (some k) a) = true
      rw [mask_bit]
      exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (inS rfl ha)))
  have way : (o, s) ∈ ways (shorts (pattern ys rs)) := by
    rcases sw with ⟨e, rfl⟩ | e
    · -- without a short list there is no ring
      match e' : o with
      | none => rw [e]; exact .head _
      | some k =>
        exfalso
        obtain ⟨k₅, mem⟩ := ring k rfl
        have i : 0 ∉ shorts (pattern ys rs) := e ▸ List.not_mem_nil
        have big : 4 ≤ (rs.getD 0 []).length := Nat.le_of_not_lt fun h => i (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), by
          rw [← hs 0]; cases c : Nat.ble 4 (rs.getD 0 []).length with
          | false => rfl
          | true => exact absurd (Nat.ble_eq.mp c) (Nat.not_le.mpr h)⟩)
        have le : ((rs.getD 0 []).map (pos · zs)).length ≤ [k, k + 1, k + 2].length :=
          length_le_of_nodup (nodup_map (hr 0).1 fun x hx y hy => inj x ((hr 0).2 x hx) y ((hr 0).2 y hy)) fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have h := (mem y ((hr 0).2 y hy)).mp hy
            have : pos y zs = k ∨ pos y zs = k + 1 ∨ pos y zs = k + 2 := by omega
            rcases this with e | e | e <;> rw [e]
            · exact .head _
            · exact .tail _ (.head _)
            · exact .tail _ (.tail _ (.head _))
        rw [List.length_map] at le
        exact absurd (Nat.le_trans big le) (Nat.lt_irrefl 3)
    · rw [e]
      match e' : o with
      | none => exact .head _
      | some k => exact .tail _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (w k rfl), rfl⟩)
  -- the names of the fields, those with faces first
  obtain ⟨as, q, e, up⟩ := arranged (mask (rs.map (List.map (pos · zs)))) (l := facesFirst (pattern ys rs)) (by decide : (List.range 7).Pairwise (· < ·))
    (((front_perm _ _).trans (front_perm _ _)).trans (by rw [same]; exact (hy.trans P.symm).map _))
  refine never w F al ((List.length_map _).trans h₄) (T := T) (ms := pattern ys rs) ?_ (fun j => ?_) as _ _ _ [] up q e q rfl
    (List.forall_mem_nil _) (List.forall_mem_nil _) (of_every h _ way)
  · rw [same, funext get]
    exact own_orders known E hx h₇ h₄ ne P
  · rw [get, List.length_map]; exact hs j

end

end Cleap.Tests.REP202
