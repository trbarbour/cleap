import Cleap.Bridge.REP208Sets
import Cleap.Tests.REP192Search
import Cleap.Tests.REP202Check

/-!
# Cleap.Tests.REP208Check: known faces, orders, and a field without a face (step REP208)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP208"; results in doc/reports/REPORT-REP208.md. A field that two lists lack has no face in step
REP186's table. But without this field there is a table for six fields too. Its words without one more field are known from a face of that
field. So a small search can tell that there is no such table. Step REP202's check, for fields in line, asks this as well.

* **`Lesson`**: what is known of the table without a field: the words without some other fields, and the two lists, each known or in any
  order. **`Lesson.Holds`**: there is no such table. `Lesson.ends`: the check of step REP208's search.
* **`excludes`**: there is no way to name the fields, with faces that agree, orders that fit the rules, and without a lesson that applies.
* **`excludes_sound`**: then no table has this pattern, if the rules and the lessons hold.
-/

namespace Cleap.Tests.REP208

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Cleap.Trace.Obs.FieldsEnv.Rest (left mem_left)
open Rest.Lists (mask pattern miss miss_map miss_mask Extras)
open Open Open.Sets
open Open.Several.Bare (every of_every)
open Absent (Word pos)
open Seven (raise lower face raise_lower lower_raise mem_face)
open REP150 (S₆ good₆)
open REP152 (key cuts named Is fit pick pick_bit)
open REP186 (Face faceOf cut Shows face_of rest_face rest_left)
open REP192 (wordOf words_at)
open REP197 (Chosen size every_of mem_lookup skip size_own full full_mem agreed)
open REP202 (rises sorted front_perm arranged facesFirst lookup_map)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Lessons -/

/-- A list: known, or with these fields in any order. -/
structure Side where
  word : Word
  known : Bool

def Side.lists (s : Side) : List Word := bif s.known then [s.word] else orders s.word

/-- **What is known of a table for six fields.** `given` has pairs: a field, and which words without it are in the table. -/
structure Lesson where
  given : List (Nat × Nat)
  p : Side
  q : Side

/-- The value of `cuts` for each field, for the compiler. The kernel checks it in `numbers_eq`. -/
def value : List (List Nat) := (List.range 6).map cuts

elab "value%" : term => return Lean.toExpr value

/-- The numbers of the words without a field. -/
def numbers : List (List Nat) := value%

theorem numbers_eq : numbers = (List.range 6).map cuts := by decide +kernel

/-- The numbers whose place has a bit in `k`. -/
def chosen (k : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, n :: l => bif k.testBit i then n :: chosen k (i + 1) l else chosen k (i + 1) l

theorem mem_chosen {k n : Nat} : ∀ {l : List Nat} {i : Nat}, n ∈ chosen k i l → ∃ e, l[e]? = some n ∧ k.testBit (i + e) = true
  | x :: l, i, h => by
    unfold chosen at h
    have next (h : n ∈ chosen k (i + 1) l) : ∃ e, (x :: l)[e]? = some n ∧ k.testBit (i + e) = true := by
      obtain ⟨e, h, b⟩ := mem_chosen h
      exact ⟨e + 1, h, by rw [show i + (e + 1) = i + 1 + e by omega]; exact b⟩
    cases b : k.testBit i with
    | false => rw [b] at h; exact next h
    | true =>
      rw [b] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, rfl, b⟩
      · exact next h

/-- The numbers of the known words. -/
def Lesson.words (l : Lesson) : List Nat := l.given.flatMap fun g => chosen g.2 0 (numbers.getD g.1 [])

/-- **There is no such table.** -/
def Lesson.Holds (l : Lesson) : Prop := (∀ s ∈ [l.p, l.q], s.word.Nodup ∧ ∀ x ∈ s.word, x < 6) ∧
  ∀ (ws : List Word) (p q : Word), p ∈ l.p.lists → q ∈ l.q.lists → Lacks ws [p, q] (List.range 6) → (∀ n ∈ l.words, wordOf n ∈ ws) → False

/-- A list of different fields. -/
def clean (w : Word) : Bool := decide w.Nodup && w.all (Nat.blt · 6)

/-- **Whether a plan shows that a lesson holds.** -/
noncomputable def Lesson.ends (l : Lesson) (t : Plan) : Bool :=
  (clean l.p.word && clean l.q.word) && ((l.p.lists.all clean && l.q.lists.all clean) &&
    (l.words.all (Nat.blt · 1957) && refutes S₆ wordOf l.p.lists l.q.lists l.words t))

theorem clean_iff {w : Word} (h : clean w = true) : w.Nodup ∧ ∀ x ∈ w, x < 6 :=
  have h := Bool.and_eq_true_iff.mp h
  ⟨of_decide_eq_true h.1, fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp h.2 x hx)⟩

theorem Lesson.ends_sound {l : Lesson} {t : Plan} (h : l.ends t = true) : l.Holds := by
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨o, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨small, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨o₁, o₂⟩ := Bool.and_eq_true_iff.mp o
  have over {ps : List Word} (h : ps.all clean = true) : ∀ p ∈ ps, p.Nodup ∧ ∀ x ∈ p, x ∈ S₆.xs := fun p hp =>
    have h := clean_iff (List.all_eq_true.mp h p hp)
    ⟨h.1, fun x hx => List.mem_range.mpr (h.2 x hx)⟩
  exact ⟨List.forall_mem_cons.mpr ⟨clean_iff c₁, List.forall_mem_singleton.mpr (clean_iff c₂)⟩, fun ws p q hp hq S hn =>
    refutes_sound good₆ (by decide) words_at (over o₁) (over o₂) h hp hq S fun n hm =>
      ⟨Nat.blt_eq.mp (List.all_eq_true.mp small n hm), hn n hm⟩⟩

/-! ## The check -/

/-- Can list `j` be this one, without the field `b`? -/
def Side.fits (s : Side) (C : Chosen) (b j : Nat) : Bool :=
  bif s.known then C.lists.any fun l => Nat.beq l.1 j && Absent.same l.2 (s.word.map (raise b))
  else C.masks.all fun c => (s.word.map (raise b)).elem c.1 == c.2.getD j false

/-- Is this lesson about the table without `b`, whose lists are `i` and `j`? -/
def Lesson.applies (l : Lesson) (C : Chosen) (b i j : Nat) : Bool :=
  (l.p.fits C b i && l.q.fits C b j) && l.given.all fun g => C.faces.any fun x =>
    Nat.beq x.at_ (raise b g.1) && Nat.beq (x.keys.getD (named x.at_ b) 0) g.2

/-- **Does one of the lessons apply?** -/
def hopeless (ls : List Lesson) (C : Chosen) : Bool := (List.range 7).any fun b =>
  match miss ((C.masks.lookup b).getD []) [0, 1, 2, 3] with
  | [i, j] => ls.any fun l => l.applies C b i j || l.applies C b j i
  | _ => false

/-- A lesson applies, or no orders fit the rules. -/
def stop (T : List Rule) (ls : List Lesson) (C : Chosen) : Bool := hopeless ls C || (sorted C).unfit T

/-- The faces without a field, from the table that step REP202's kernel check has read. -/
noncomputable def faces (a : Nat) : List Face := REP202.table.map (faceOf a)

/-- **Is there no way** to give the fields `bag` the names `as`, with faces that agree, and so that `stop` doesn't refuse it? It is step
REP202's search for fields in line. -/
noncomputable def refuted (stop : Chosen → Bool) (ms : List (List Bool)) : List (List Bool) → List Nat → Chosen → Bool
  | [], _, C => stop C
  | m :: bag, as, C => every (fun a => !(rises C a m && C.takes a m) || match miss m [0, 1, 2, 3] with
    | [] => every (fun x => !x.lack.isEmpty || (!every (REP186.agree x) C.faces ||
        refuted stop ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, C.lists⟩)) (faces a)
    | [j] => every (fun x => !C.gives ms j x || (!every (REP186.agree x) C.faces ||
        refuted stop ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, (j, x.lack) :: C.lists⟩)) (faces a)
    | _ => refuted stop ms bag (as.erase a) ⟨(a, m) :: C.masks, C.faces, C.lists⟩) as

/-- The part of the search in which the field `m` has the name `a` and a face of `fs`. So a long search can be proved in parts. -/
noncomputable def branch (stop : Chosen → Bool) (ms : List (List Bool)) (m : List Bool) (bag : List (List Bool)) (as : List Nat)
    (C : Chosen) (a : Nat) (fs : List Face) : Bool :=
  !(rises C a m && C.takes a m) || match miss m [0, 1, 2, 3] with
    | [] => every (fun x => !x.lack.isEmpty || (!every (REP186.agree x) C.faces ||
        refuted stop ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, C.lists⟩)) fs
    | [j] => every (fun x => !C.gives ms j x || (!every (REP186.agree x) C.faces ||
        refuted stop ms bag (as.erase a) ⟨(a, m) :: C.masks, x :: C.faces, (j, x.lack) :: C.lists⟩)) fs
    | _ => refuted stop ms bag (as.erase a) ⟨(a, m) :: C.masks, C.faces, C.lists⟩

theorem refuted_cons {stop : Chosen → Bool} {ms : List (List Bool)} {m : List Bool} {bag : List (List Bool)} {as : List Nat} {C : Chosen}
    (h : ∀ a ∈ as, branch stop ms m bag as C a (faces a) = true) : refuted stop ms (m :: bag) as C = true := every_of h

/-- **The check of a pattern**: each list has four fields or more, and there is no way. -/
noncomputable def excludes (T : List Rule) (ls : List Lesson) (ms : List (List Bool)) : Bool :=
  ((List.range 4).all fun j => Nat.ble 4 (size ms j)) && refuted (stop T ls) ms (facesFirst ms) (List.range 7) ⟨[], [], []⟩

/-! ## A table without one field -/

/-- **Any table has a number**, with a bit for each word. -/
theorem number (ws : List Word) : ∃ n : Nat, ∀ w ∈ S₆.words, w ∈ ws ↔ n.testBit (S₆.code w) = true := by
  refine ⟨some_ ((S₆.words.filter fun w => decide (w ∈ ws)).map fun w => bit (S₆.code w)), fun w hw => ?_⟩
  rw [some_bit]
  constructor
  · intro h
    exact ⟨_, List.mem_map_of_mem (List.mem_filter.mpr ⟨hw, decide_eq_true h⟩), bit_iff.mpr rfl⟩
  · rintro ⟨_, h, b⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨mv, hv⟩ := List.mem_filter.mp hv
    exact Reuse.code_inj good₆ hw mv (bit_iff.mp b) ▸ of_decide_eq_true hv

/-- What a choice says of a table, once all fields have names. -/
structure Own (vs rs : List Word) (C : Chosen) : Prop where
  masks : ∃ done : List Nat, C.masks = done.map (fun a => (a, mask rs a)) ∧ ∀ a, a ∈ done ↔ a < 7
  faces : ∀ x ∈ C.faces, ∃ a < 7, ∃ y, Shows vs rs a y ∧ x = full a y
  lists : ∀ l ∈ C.lists, l.2 = rs.getD l.1 []

section
variable {vs rs : List Word} {C : Chosen} (O : Own vs rs C)
include O

/-- A list of the table is one of those that the lesson speaks of. -/
theorem Side.fits_sound {s : Side} (hs : s.word.Nodup ∧ ∀ x ∈ s.word, x < 6) {b j : Nat} (hb : b < 7)
    (hr : (rs.getD j []).Nodup ∧ ∀ x ∈ rs.getD j [], x < 7) (no : b ∉ rs.getD j []) (h : s.fits C b j = true) :
    (rs.getD j []).map (lower b) ∈ s.lists := by
  have back : (s.word.map (raise b)).map (lower b) = s.word := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => (lower_raise b hb x (hs.2 x hx)).1).trans (List.map_id' _)
  have forth {x : Nat} (hx : x ∈ rs.getD j []) : raise b (lower b x) = x := raise_lower b hb x (hr.2 x hx) fun e => no (e ▸ hx)
  unfold Side.fits at h
  unfold Side.lists
  cases k : s.known with
  | true =>
    rw [k] at h
    obtain ⟨l, hl, h⟩ := List.any_eq_true.mp h
    obtain ⟨e, h⟩ := Bool.and_eq_true_iff.mp h
    have h := Absent.same_iff.mp h
    rw [O.lists l hl, Nat.eq_of_beq_eq_true e] at h
    rw [h, back]; exact .head _
  | false =>
    rw [k] at h
    obtain ⟨done, e, all⟩ := O.masks
    have has {a : Nat} (ha : a < 7) : a ∈ s.word.map (raise b) ↔ a ∈ rs.getD j [] := by
      have h := beq_iff_eq.mp (List.all_eq_true.mp h (a, mask rs a) (e ▸ List.mem_map_of_mem ((all a).mpr ha)))
      rw [show (mask rs a).getD j false = decide (a ∈ rs.getD j []) from Orders.mask_bit rs a j] at h
      exact List.elem_iff.symm.trans ((Bool.eq_iff_iff.mp h).trans decide_eq_true_iff)
    refine mem_orders (nodup_map hr.1 fun x hx y hy e => ?_) hs.1 fun f => ?_
    · rw [← forth hx, ← forth hy, e]
    · constructor
      · intro h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        obtain ⟨y, hy, e⟩ := List.mem_map.mp ((has (hr.2 x hx)).mpr hx)
        rw [← e, (lower_raise b hb y (hs.2 y hy)).1]; exact hy
      · intro h
        have r := lower_raise b hb f (hs.2 f h)
        exact List.mem_map.mpr ⟨_, (has r.2.1).mp (List.mem_map_of_mem h), r.1⟩

/-- **The table without `b` has the known words.** -/
theorem given_sound {b i k : Nat} (hb : b < 7) (h : (C.faces.any fun x =>
    Nat.beq x.at_ (raise b i) && Nat.beq (x.keys.getD (named x.at_ b) 0) k) = true) : ∀ n ∈ chosen k 0 (numbers.getD i []), wordOf n ∈ face b vs := by
  obtain ⟨n', is⟩ := number (face b vs)
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp h
  obtain ⟨a, ha, y, hy, rfl⟩ := O.faces x hx
  obtain ⟨e', h'⟩ := Bool.and_eq_true_iff.mp h
  have e : a = raise b i := Nat.eq_of_beq_eq_true e'
  have q : (full a y).keys.getD (named a b) 0 = k := Nat.eq_of_beq_eq_true h'
  clear h' e'
  have at_ {k : Nat} (hk : k < 6) : (full a y).keys.getD k 0 = key y.2 k := by
    show ((List.range 6).map _).getD k 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  clear hx
  have same : i < 6 ∧ key n' i = k := by
    unfold raise at e
    by_cases c : i < b
    · rw [ite_eq_left c] at e
      subst e
      have f := fit (a := b) (c := a) hb c is hy.2.2
      rw [show named a b = b - 1 from ite_eq_right (by omega), at_ (by omega), ← f] at q
      exact ⟨by omega, q⟩
    · rw [ite_eq_right c] at e
      subst e
      have f := fit (a := i + 1) (c := b) ha (by omega) hy.2.2 is
      rw [show named (i + 1) b = b from ite_eq_left (by omega), at_ (by omega), f] at q
      exact ⟨by omega, q⟩
  intro n hn
  obtain ⟨i₆, same⟩ := same
  rw [numbers_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i₆] at hn
  obtain ⟨e, he, t⟩ := mem_chosen (l := cuts i) hn
  rw [Nat.zero_add, ← same] at t
  have t : n'.testBit n = true := by
    have t : (pick n' (cuts i)).testBit e = true := t
    rw [pick_bit, he] at t; exact t
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? he)
  obtain ⟨hv, lt⟩ := List.mem_filter.mp hv
  have small : ∀ k < 6, ∀ x < 5, raise k x < 6 := by decide
  have inj : ∀ k < 6, ∀ x < 5, ∀ y < 5, raise k x = raise k y → x = y := by decide
  have lt : ∀ x ∈ v, x < 5 := fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp lt x hx)
  have g := good₆.only v hv
  have m : v.map (raise i) ∈ S₆.words := good₆.all _ (nodup_map g.1 fun x hx y hy => inj i i₆ x (lt x hx) y (lt y hy)) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (small i i₆ y (lt y hy))) (by rw [List.length_map]; exact g.2.2)
  have w := words_at _ (Reuse.code_lt good₆ m)
  have := Reuse.code_inj good₆ (List.mem_of_getElem? w) m (Learn.code_at good₆ w)
  rw [this]
  exact (is _ m).mpr t

variable (N : Parts.Named 7 vs rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4)
include N c h₄

/-- **No lesson that holds applies to a table.** -/
theorem hopeless_sound {ls : List Lesson} (hl : ∀ l ∈ ls, l.Holds) : hopeless ls C ≠ true := fun h => by
  obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
  have hb := List.mem_range.mp hb
  obtain ⟨done, e, all⟩ := O.masks
  rw [e, lookup_map (mask rs) ((all b).mpr hb)] at h
  have all : [0, 1, 2, 3].map (fun i => rs.getD i []) = rs := match rs, h₄ with
    | [_, _, _, _], _ => rfl
  have l : left b rs = (miss (mask rs b) [0, 1, 2, 3]).map fun i => rs.getD i [] := by
    rw [← miss_map, all, miss_mask]
  have P := N.part (n := 6) (fun g hg x hx => Nat.le_of_lt_succ ((c g hg).2.1 x hx)) (Nat.le_of_lt_succ hb)
  rw [rest_face fun v hv x hx => N.lt hv x hx, rest_left, l] at P
  have h : (match miss (mask rs b) [0, 1, 2, 3] with
    | [i, j] => ls.any fun l => l.applies C b i j || l.applies C b j i
    | _ => false) = true := h
  match m : miss (mask rs b) [0, 1, 2, 3] with
  | [] | [_] | _ :: _ :: _ :: _ => rw [m] at h; cases h
  | [i, j] =>
    rw [m] at h P l
    obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
    obtain ⟨clean, holds⟩ := hl t ht
    have T : Lacks (face b vs) [(rs.getD i []).map (lower b), (rs.getD j []).map (lower b)] (List.range 6) := P.table
    have T' : Lacks (face b vs) [(rs.getD j []).map (lower b), (rs.getD i []).map (lower b)] (List.range 6) := by
      refine ⟨T.empty, T.distinct, T.nodup, T.over, fun g hg => T.absent g (by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact .tail _ (.head _)
        · exact List.mem_singleton.mp hg ▸ .head _), fun m hm u hu hs => (T.quota m hm u hu hs).trans ?_⟩
      unfold serving
      exact congrArg _ ((List.Perm.swap _ _ []).filter _).length_eq
    have side {k : Nat} (hk : rs.getD k [] ∈ left b rs) {s : Side} (hs : s ∈ [t.p, t.q]) (h : s.fits C b k = true) :
        (rs.getD k []).map (lower b) ∈ s.lists :=
      have ⟨m, no⟩ := mem_left.mp hk
      Side.fits_sound O (clean s hs) hb ⟨(c _ m).1, (c _ m).2.1⟩ no h
    have known {i j : Nat} (h : t.applies C b i j = true) : ∀ n ∈ t.words, wordOf n ∈ face b vs := fun n hn => by
      obtain ⟨g, hg, hn⟩ := List.mem_flatMap.mp hn
      exact given_sound O hb (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 g hg) n hn
    have hi : rs.getD i [] ∈ left b rs := l ▸ .head _
    have hj : rs.getD j [] ∈ left b rs := l ▸ .tail _ (.head _)
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have f := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
      exact holds _ _ _ (side hi (.head _) f.1) (side hj (.tail _ (.head _)) f.2) T (known h)
    · have f := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
      exact holds _ _ _ (side hj (.head _) f.1) (side hi (.tail _ (.head _)) f.2) T' (known h)

end

/-- **The orders of a table fit the rules that hold.** -/
theorem unfit_sound {vs rs : List Word} {C : Chosen} (O : Own vs rs C) {T : List Rule}
    (H : Obeys T ((List.range 7).map (mask rs)) fun i => rs.getD i []) : (sorted C).unfit T ≠ true := fun h => by
  obtain ⟨done, hm, all⟩ := O.masks
  have q : (sorted C).masks.reverse.map (·.2) = (List.range 7).map (mask rs) := by
    show (List.reverse (List.reverse _)).map _ = _
    rw [List.reverse_reverse, List.map_map, hm]
    exact List.map_congr_left fun a ha => congrArg (·.getD []) (lookup_map (mask rs) ((all a).mpr (List.mem_range.mp ha)))
  unfold Chosen.unfit at h
  rw [q] at h
  have h : (!solve (edges T ((List.range 7).map (mask rs))) (((Orders.lists _ _).filter fun i => (C.lists.lookup i).isNone).map fun i =>
    (i, orders (support ((List.range 7).map (mask rs)) i))) C.lists) = true := h
  rw [solve_of H.1 H.2 _ _ fun i p e => O.lists _ (mem_lookup e)] at h
  cases h

/-! ## The check is right -/

section
variable {vs rs : List Word} (N : Parts.Named 7 vs rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4)
  {stop : Chosen → Bool} (leaf : ∀ C, Own vs rs C → stop C ≠ true) {ms : List (List Bool)} (hs : ∀ j, (rs.getD j []).length = size ms j)
include N c h₄ leaf hs

/-- **The search refutes no pattern of a table**, whatever part of it is chosen already, if `stop` never refuses what a table says. Step
REP202's proof. -/
theorem never : ∀ (as : List Nat) (bag : List (List Bool)) (names : List Nat) (C : Chosen) (done : List Nat),
    (done.reverse ++ as).Pairwise (fun a b => mask rs a = mask rs b → a < b) → (done ++ as).Perm (List.range 7) → as.map (mask rs) = bag →
    as.Perm names → C.masks = done.map (fun a => (a, mask rs a)) →
    (∀ x ∈ C.faces, ∃ a ∈ done, ∃ y, Shows vs rs a y ∧ x = full a y) →
    (∀ l ∈ C.lists, l.2 = rs.getD l.1 []) → refuted stop ms bag names C ≠ true
  | [], _, names, C, done, _, hd, rfl, _, hm, hf, hl, h => by
    rw [List.append_nil] at hd
    exact leaf C ⟨⟨done, hm, fun a => hd.mem_iff.trans List.mem_range⟩, fun x hx =>
      have ⟨a, ha, y⟩ := hf x hx; ⟨a, List.mem_range.mp (hd.mem_iff.mp ha), y⟩, hl⟩ h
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
    have h := skip (of_every h a mb) (Bool.and_eq_true_iff.mpr ⟨rise, List.all_eq_true.mpr fun l hl' => by
      rw [Orders.mask_bit, hl l hl']; exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (List.elem_iff.trans decide_eq_true_iff.symm))⟩)
    have all : [0, 1, 2, 3].map (fun i => rs.getD i []) = rs := match rs, h₄ with
      | [_, _, _, _], _ => rfl
    have l : left a rs = (miss (mask rs a) [0, 1, 2, 3]).map fun i => rs.getD i [] := by
      rw [← miss_map, all, miss_mask]
    have old : ∀ x ∈ C.faces, ∃ b ∈ a :: done, ∃ y, Shows vs rs b y ∧ x = full b y := fun x hx =>
      have ⟨b, hb, y⟩ := hf x hx; ⟨b, .tail _ hb, y⟩
    have more {y : Word × Nat} (hy : Shows vs rs a y) : ∀ x ∈ full a y :: C.faces,
        ∃ b ∈ a :: done, ∃ y, Shows vs rs b y ∧ x = full b y :=
      List.forall_mem_cons.mpr ⟨⟨a, .head _, y, hy, rfl⟩, old⟩
    have fits {y : Word × Nat} (hy : Shows vs rs a y) : every (REP186.agree (full a y)) C.faces = true :=
      every_of fun x hx => by
        obtain ⟨b, hb, z, hz, rfl⟩ := hf x hx
        exact agreed a₇ (dis b hb).1 (dis b hb).2 hy hz
    have mem {y : Word × Nat} (hy : Shows vs rs a y) : full a y ∈ faces a := by
      unfold faces; rw [REP202.table_eq]; exact full_mem hy
    split at h
    next e =>
      rw [e] at l
      obtain ⟨y, hy⟩ := face_of N c a₇ (l ▸ Nat.zero_le _)
      have none : (full a y).lack.isEmpty = true := by
        rcases hy.2.1 with ⟨_, e⟩ | ⟨e, _⟩
        · show (y.1.map _).isEmpty = true; rw [e]; rfl
        · rw [l] at e; cases e
      have h := skip (of_every h _ (mem hy)) none
      exact never as _ _ ⟨_, _ :: _, _⟩ _ up' hd' rfl hb' hm' (more hy) hl (skip h (fits hy))
    next j e =>
      rw [e] at l
      obtain ⟨y, hy⟩ := face_of N c a₇ (l ▸ Nat.le_refl _)
      have own : (full a y).lack = rs.getD j [] := by
        rcases hy.2.1 with ⟨e, _⟩ | ⟨e, _⟩
        · rw [l] at e; cases e
        · rw [l] at e; exact (List.cons.inj e).1.symm
      have gives : C.gives ms j (full a y) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr (own ▸ hs j), Bool.and_eq_true_iff.mpr
          ⟨List.all_eq_true.mpr fun m hc => ?_, List.all_eq_true.mpr fun l hl' => ?_⟩⟩
        · rw [hm] at hc
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
          rw [own, Orders.mask_bit]; exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (List.elem_iff.trans decide_eq_true_iff.symm))
        · cases b : Nat.beq l.1 j with
          | false => rfl
          | true => exact Absent.same_iff.mpr ((hl l hl').trans (Nat.eq_of_beq_eq_true b ▸ own.symm))
      have h := skip (of_every h _ (mem hy)) gives
      exact never as _ _ ⟨_, _ :: _, (j, _) :: _⟩ _ up' hd' rfl hb' hm' (more hy) (List.forall_mem_cons.mpr ⟨own, hl⟩) (skip h (fits hy))
    next => exact never as _ _ ⟨_, _, _⟩ _ up' hd' rfl hb' hm' old hl h

end

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **A pattern that the check refuses has no table**, in any order of the fields, if the rules and the lessons hold. -/
theorem excludes_sound {T : List Rule} (known : ∀ r ∈ T, r.Holds) {ls : List Lesson} (taught : ∀ l ∈ ls, l.Holds) (E : Extras ws xs rs)
    (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) :
    excludes T ls (pattern ys rs) ≠ true := fun h => by
  obtain ⟨long, h⟩ := Bool.and_eq_true_iff.mp h
  have hr (i : Nat) : (rs.getD i []).Nodup ∧ ∀ x ∈ rs.getD i [], x ∈ xs := by
    rw [List.getD_eq_getElem?_getD]
    cases e : rs[i]? with
    | none => exact ⟨.nil, nofun⟩
    | some r => exact E.clean r (List.mem_of_getElem? e)
  have hs := size_own (hy.nodup_iff.mpr hx) (fun i => (hr i).1) fun i x h => hy.mem_iff.mpr ((hr i).2 x h)
  have long : ∀ r ∈ rs, 4 ≤ r.length := fun r hr' => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
    have := Nat.ble_eq.mp (List.all_eq_true.mp long i (List.mem_range.mpr (h₄ ▸ hi)))
    rwa [← hs i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  obtain ⟨zs, P, _, vs, N⟩ := Parts.named_of E.surplus hx E.empty E.distinct fun r hr =>
    ⟨(E.clean r hr).1, (E.clean r hr).2, long r hr, E.absent r hr (ne r hr)⟩
  have nz := P.nodup_iff.mpr hx
  have inj : ∀ x ∈ xs, ∀ y ∈ xs, pos x zs = pos y zs → x = y := fun x hx y hy => Absent.pos_inj (P.mem_iff.mpr hx) (P.mem_iff.mpr hy)
  have names : zs.map (pos · zs) = List.range 7 := by
    have e := (List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans (Absent.pos_list nz)
    rw [e, P.length_eq, h₇, List.range_eq_range']
  have get (i : Nat) : (rs.map (List.map (pos · zs))).getD i [] = (rs.getD i []).map (pos · zs) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rs[i]? <;> rfl
  -- the pattern doesn't depend on the names
  have same : (List.range 7).map (mask (rs.map (List.map (pos · zs)))) = pattern zs rs := by
    rw [← names, List.map_map]
    refine List.map_congr_left fun x hx' => ?_
    show (rs.map _).map _ = rs.map _
    rw [List.map_map]
    exact List.map_congr_left fun r hr => decide_eq_decide.mpr
      ⟨fun h => by obtain ⟨y, hy, e⟩ := List.mem_map.mp h; exact inj y ((E.clean r hr).2 y hy) x (P.mem_iff.mp hx') e ▸ hy, List.mem_map_of_mem⟩
  rw [h₇] at N
  have clean : ∀ r ∈ rs.map (List.map (pos · zs)), r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length := fun r hr => by
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    refine ⟨nodup_map (E.clean r hr').1 fun x hx y hy => inj x ((E.clean r hr').2 x hx) y ((E.clean r hr').2 y hy),
      fun x hx => ?_, by rw [List.length_map]; exact long r hr'⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h₇ ▸ P.length_eq ▸ Single.pos_lt (P.mem_iff.mpr ((E.clean r hr').2 y hy))
  have four := (List.length_map (as := rs) (List.map (pos · zs))).trans h₄
  obtain ⟨as, q, e, up⟩ := arranged (mask (rs.map (List.map (pos · zs)))) (l := facesFirst (pattern ys rs)) (by decide : (List.range 7).Pairwise (· < ·))
    (((front_perm _ _).trans (front_perm _ _)).trans (by rw [same]; exact (hy.trans P.symm).map _))
  refine never N clean four (fun C O => ?_) (ms := pattern ys rs) (fun j => ?_) as _ _ _ [] up q e q rfl
    (List.forall_mem_nil _) (List.forall_mem_nil _) h
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hopeless_sound O N clean four taught h
    · refine unfit_sound O (T := T) ?_ h
      rw [same, funext get]
      exact own_orders known E hx h₇ h₄ ne P
  · rw [get, List.length_map]; exact hs j

end

end Cleap.Tests.REP208
