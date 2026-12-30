import Cleap.Tests.REP136Triples
import Cleap.Bridge.REP140Three
import Cleap.Bridge.REP173Lone
import Cleap.Tests.REP173Certs
import Cleap.Tests.REP173Empty

/-!
# Cleap.Tests.REP173Four: three permutations and one short word (step REP173)

doc/TASK-LEAN-AFTER-1440.md (#1508), "REP173"; results in doc/reports/REPORT-REP173.md. Leave out one of seven fields
of a table. Some words are there more often than they have to be: the surplus of this view. Suppose that in each view
one surplus word lacks two of the other fields and the others have all of them. This never happens, whatever the size
of the table.

* `not_tail`: if the lone word is a tail, all seven faces are tight without it. By step REP94 at most four are.
* `not_empty`: the lone word isn't the only empty tail either. Its seven faces would be tables of step REP111, and
  four of those never agree.
* `four_least`: so it is no tail, and it has four fields at least (step REP95). By step REP94 it has four at most,
  because each of its fields has a tight face. So the four tight faces are the tails of `early` or of `late`.
* `word_is`: the lone word has its four fields backwards (step REP121), which leaves one word for each of the two.
* **`no_face`**: then one of the other three faces has no table (`Cleap.Tests.REP173Certs`).
* **`no_single`, `no_split`, `no_glued`**: the result, for a word that is given, for views alone, and for glued words.
* **`tables`** (an importing client): no table for seven fields has this pattern.
* **`views_fit`** (control): step REP136's views with an empty word have the pattern, and any two agree. So the views
  alone don't exclude it.
-/

namespace Cleap.Tests.REP173

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Absent Missing Reuse Alone
open Cleap.Tests.REP94 (words early late two_kinds four)
open Cleap.Tests.REP95 (S₆ good₆ cut)
open Cleap.Tests.REP74 (six)

/-! ## Names -/

section Names

variable {α : Type} [DecidableEq α] {xs s : List α} {ws : List (List α)} {g : Nat → α}

theorem words_mem {k : Kind} : ∀ {seen : List Nat} {w : Word}, w ∈ words seen k →
    ∃ b ∈ k, ∃ i, w = Kind.word six 6 b.1 b.2 i := by
  induction k with
  | nil => exact fun h => nomatch h
  | cons b k ih =>
    intro seen w h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, e⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact ⟨b, List.mem_cons_self, i, e.symm⟩
    · obtain ⟨b', hb, h⟩ := ih h
      exact ⟨b', List.mem_cons_of_mem _ hb, h⟩

/-- What has to be true of a kind, the word `q` and the field `x` that it lacks. -/
structure Fixed (k : Kind) (x : Nat) (q : Word) : Prop where
  pairs : ∀ i ∈ List.range 7, ∀ j ∈ List.range 7, i < j → [i, j] ∈ words [] k
  small : ∀ w ∈ words [] k, ∀ i ∈ w, i < 7
  lacks : x < 7 ∧ x ∉ k.map (·.1)
  low : ∀ b ∈ k, b.1 < 7
  size : k.length = 4
  letters : ∀ i ∈ q, i < 7
  only : ∀ t ∈ seqs (k.map (·.1)) 4, t.length = 4 → (t.Pairwise fun i j => j < i) → t = q
  named : q.map (pos · (last x)) = back
  fresh : (known k x).Nodup
  shut : ∀ C ∈ choices k x, Closed (List.range 6) back C

theorem early_fixed : Fixed early 5 [4, 3, 2, 1] :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide, rfl, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, closed_sound (Z := S₆) good₆ (by decide) (by decide) (by decide) early_closed⟩

theorem late_fixed : Fixed late 1 [5, 4, 3, 2] :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide, rfl, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, closed_sound (Z := S₆) good₆ (by decide) (by decide) (by decide) late_closed⟩

theorem last_ok : ∀ x < 7, (last x).Nodup ∧ (∀ i < 7, i ∈ last x) ∧ (∀ i ∈ last x, i < 7) ∧
    (∀ i < 7, i ≠ x ↔ pos i (last x) < 6) ∧ ∀ j < 6, ∃ i ∈ List.range 7, pos i (last x) = j := by decide +kernel

/-- Names keep places. -/
theorem pos_map {l : List Nat} (inj : ∀ i < 7, ∀ j < 7, g i = g j → i = j) (hl : ∀ i ∈ l, i < 7) {i : Nat}
    (hi : i < 7) : pos (g i) (l.map g) = pos i l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have ih := ih fun i h => hl i (List.mem_cons_of_mem _ h)
    show (if g i = g y then 0 else pos (g i) (l.map g) + 1) = if i = y then 0 else pos i l + 1
    by_cases e : i = y
    · rw [ite_eq_left e, ite_eq_left (congrArg g e)]
    · rw [ite_eq_right e, ite_eq_right fun h => e (inj i hi y (hl y List.mem_cons_self) h), ih]

/-- Seven names are all. -/
theorem names_all (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (inj : ∀ i < 7, ∀ j < 7, g i = g j → i = j)
    {l : List Nat} (hl : l.Nodup) (hs : ∀ i ∈ l, i < 7) (len : l.length = 7) (a : α) : a ∈ l.map g :=
  Decidable.byContradiction fun no => by
    have hd := FieldsEnv.nodup_map hl fun i hi j hj => inj i (hs i hi) j (hs j hj)
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hd⟩) fun x _ => all x
    rw [List.length_cons, List.length_map, len, h₇] at this
    exact absurd this (by decide)

/-- **The word of four fields is read off the pairs.** -/
theorem word_is {k : Kind} {x : Nat} {q : Word} (Q : Fixed k x q) (all : ∀ x, x ∈ xs)
    (inj : ∀ i < 7, ∀ j < 7, g i = g j → i = j) (hw : ∀ w ∈ words [] k, w.map g ∈ ws)
    (tight : ∀ y ∈ s, Tight (keep (without y xs) ws) (without y xs)) (hs : s.Nodup) (h₄ : s.length = 4)
    (ms : ∀ y, y ∈ s ↔ y ∈ k.map fun b => g b.1) (back : s.Pairwise fun a b => [b, a] ∈ ws) : s = q.map g := by
  let f : α → Nat := fun a => pos a ((List.range 7).map g)
  have lt : ∀ i ∈ List.range 7, i < 7 := fun i h => List.mem_range.mp h
  have fg : ∀ i < 7, f (g i) = i := fun i hi => (pos_map inj lt hi).trans
    ((by decide : ∀ i < 7, pos i (List.range 7) = i) i hi)
  have named : ∀ a ∈ s, ∃ i ∈ k.map (·.1), i < 7 ∧ g i = a := fun a h => by
    obtain ⟨b, hb, e⟩ := List.mem_map.mp ((ms a).mp h)
    exact ⟨b.1, List.mem_map_of_mem hb, Q.low b hb, e⟩
  have gf : ∀ a ∈ s, g (f a) = a := fun a h => by
    obtain ⟨i, _, hi, rfl⟩ := named a h
    rw [fg i hi]
  have e : (s.map f).map g = s := by
    rw [List.map_map]
    exact (List.map_congr_left gf).trans (List.map_id _)
  rw [← e]
  refine congrArg (List.map g) (Q.only _ ?_ ((List.length_map _).trans h₄) ?_)
  · refine mem_seqs_of (FieldsEnv.nodup_map hs fun a ha b hb h => by rw [← gf a ha, ← gf b hb, h]) (fun j hj => ?_)
      (Nat.le_of_eq ((List.length_map _).trans h₄))
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    obtain ⟨i, mi, hi, rfl⟩ := named a ha
    rwa [fg i hi]
  · refine List.pairwise_map.mpr ((hs.and back).imp_of_mem fun {a b} ha hb ⟨ne, h⟩ => ?_)
    obtain ⟨i, _, hi, rfl⟩ := named a ha
    obtain ⟨j, _, hj, rfl⟩ := named b hb
    rw [fg i hi, fg j hj]
    refine Decidable.byContradiction fun no => ?_
    have ij : i ≠ j := fun e => ne (e ▸ rfl)
    have h' : [g i, g j] ∈ ws := hw _ (Q.pairs i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) (by omega))
    -- some other field of `s` has a tight face, and both pairs are there
    obtain ⟨y, hy, yi, yj⟩ : ∃ y ∈ s, y ≠ g i ∧ y ≠ g j := by
      refine Decidable.byContradiction fun none => ?_
      have := length_le_of_nodup hs (xs := [g i, g j]) fun y hy => Decidable.byContradiction fun m => none ⟨y, hy,
        fun e => m (e ▸ List.mem_cons_self), fun e => m (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)⟩
      rw [h₄] at this
      exact absurd this (by show ¬ 4 ≤ 2; decide)
    have inside : ∀ a b, a ≠ y → b ≠ y → [a, b] ∈ ws → [a, b] ∈ keep (without y xs) ws := fun a b na nb h =>
      mem_keep.mpr ⟨h, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact mem_without.mpr ⟨all _, na⟩
        · cases List.mem_singleton.mp hz; exact mem_without.mpr ⟨all _, nb⟩⟩
    have ne' : g j ≠ g i := ne.symm
    have := (tight y hy).once (g i) (mem_without.mpr ⟨all _, yi.symm⟩) _ (inside _ _ yi.symm yj.symm h') _
      (inside _ _ yj.symm yi.symm h) (by
        rw [without_same, without_other ne', without_other ne', without_same])
    exact ne (List.cons.inj this).1

/-- **Such a word and one further face are too much.** -/
theorem no_face {k : Kind} {x : Nat} {q : Word} (Q : Fixed k x q) (hn : xs.Nodup) (h₇ : xs.length = 7)
    (all : ∀ x, x ∈ xs) (inj : ∀ i < 7, ∀ j < 7, g i = g j → i = j) (hw : ∀ w ∈ words [] k, w.map g ∈ ws)
    (e : s = q.map g) (ho : [] ∈ ws) (no : s ∉ ws)
    (S : Rest.Surplus (keep (without (g x) xs) ws) (without (g x) xs) [s]) : False := by
  subst e
  obtain ⟨ln, li, ll, l₆, lo⟩ := last_ok x Q.lacks.1
  have len := without_length hn (all (g x))
  have hy : (without (g x) xs).Nodup := hn.sublist List.filter_sublist
  have o : [] ∈ keep (without (g x) xs) ws := mem_keep.mpr ⟨ho, nofun⟩
  obtain ⟨O, e⟩ := S.oneMore hy (by omega) o
  have T := O.surplus hy (by omega) o (e ▸ fun h => no (mem_keep.mp h).1)
  rw [e] at T
  let f : α → Nat := fun a => pos a ((last x).map g)
  have fg : ∀ i < 7, f (g i) = pos i (last x) := fun i hi => pos_map inj ll hi
  have there := names_all h₇ all inj ln ll (by
    have := (by decide : ∀ x < 7, (last x).length = 7); exact this x Q.lacks.1)
  have T := (T.map (f := f) fun a b => pos_inj (there a) (there b)).congr (ys := List.range 6) fun j => by
    rw [List.mem_range]
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (there a)
      rw [fg i (ll i hi)]
      exact (l₆ i (ll i hi)).mp fun e => (mem_without.mp ha).2 (e ▸ rfl)
    · intro h
      obtain ⟨i, hi, e⟩ := lo j h
      have hi := List.mem_range.mp hi
      refine List.mem_map.mpr ⟨g i, mem_without.mpr ⟨all _, fun e' => ?_⟩, (fg i hi).trans e⟩
      exact (l₆ i hi).mpr (e ▸ h) (inj i hi x Q.lacks.1 e')
  have small : ∀ w : Word, (∀ i ∈ w, i < 7) → (w.map g).map f = w.map (pos · (last x)) := fun w h => by
    rw [List.map_map]
    exact List.map_congr_left fun i hi => fg i (h i hi)
  rw [small q Q.letters, Q.named] at T
  obtain ⟨C, hC, R⟩ := contexts_sound T (by decide) (by decide) (no := [back])
    (fun v hv => List.mem_singleton.mp hv ▸ T.absent) (ms := List.range 6) (fun _ h => h) (Gs := [known k x])
    ⟨_, List.mem_cons_self, Q.fresh, fun v hv => by
      obtain ⟨w, mw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨mw, nx⟩ := List.mem_filter.mp mw
      have sw := Q.small w mw
      refine List.mem_map.mpr ⟨w.map g, mem_keep.mpr ⟨hw w mw, fun a ha => ?_⟩, small w sw⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      refine mem_without.mpr ⟨all _, fun e => ?_⟩
      have : i = x := inj i (sw i hi) x Q.lacks.1 e
      rw [List.any_eq_true.mpr ⟨i, hi, (Nat.beq_eq.symm ▸ this.symm : Nat.beq x i = true)⟩] at nx
      cases nx⟩
  exact Q.shut C hC _ T R

/-! ## The word -/

variable {P : α → List (List α)}

omit [DecidableEq α] in
/-- Seven names of the fields, those of `Seven`. -/
theorem some_names (hn : xs.Nodup) (h₇ : xs.length = 7) : ∃ σ : Nat → α, REP111Empty.Seven σ xs :=
  match xs, h₇ with
  | x₀ :: xs, h₇ => by
    have at' : ∀ i, (hi : i < 7) → (x₀ :: xs).getD i x₀ = (x₀ :: xs)[i]'(h₇ ▸ hi) := fun i hi =>
      (List.getElem_eq_getD (h := h₇ ▸ hi) x₀).symm
    refine ⟨fun i => (x₀ :: xs).getD i x₀, ⟨fun i hi j hj e => ?_, fun i hi => ?_⟩⟩
    · exact hn.getElem_inj.mp ((at' i hi).symm.trans (e.trans (at' j hj)))
    · exact (at' i hi).symm ▸ List.getElem_mem _

/-- **The word is no tail**, but for the only empty one: without it all seven faces would be tight, and four is the
most. -/
theorem not_tail (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Present.Over ws xs P) (hs : s ∈ ws)
    (ho : [] ∈ ws.erase s) : ¬ Single P xs s := fun h => by
  have := four hn h₇ all hn (h.all_tight O hn (by omega) hs ho)
  omega

/-- **The empty word isn't the one**: all seven faces would be as in step REP111, and four of them never agree. -/
theorem not_empty (hn : xs.Nodup) (h₇ : xs.length = 7) (O : Present.Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (one : ws.count [] ≤ 1) : ¬ Single P xs [] := fun h => by
  obtain ⟨σ, hσ⟩ := some_names hn h₇
  refine not_four (F := fun w => w ∈ ws ∧ w ≠ []) hσ fun i hi => ?_
  have hx := hσ.sub i (Nat.lt_trans hi (by decide))
  have S := h.face O (fun w hw => (clean w hw).1) hn nofun hx List.not_mem_nil
  have T := empty_fam S (hn.sublist List.filter_sublist) (mem_keep.mpr ⟨O.empty, nofun⟩)
    (Nat.le_trans (List.filter_sublist.count_le _) one)
  have same {w : List α} : (w ∈ keep (without (σ i) xs) ws ∧ w ≠ []) ↔ (w ∈ ws ∧ w ≠ []) ∧ σ i ∉ w := by
    constructor
    · exact fun ⟨h, ne⟩ => ⟨⟨(mem_keep.mp h).1, ne⟩, fun m => (mem_without.mp ((mem_keep.mp h).2 _ m)).2 rfl⟩
    · refine fun ⟨⟨h, ne⟩, no⟩ => ⟨mem_keep.mpr ⟨h, fun y hy => mem_without.mpr ⟨(clean w h).2 y hy, ?_⟩⟩, ne⟩
      exact fun e => no (e ▸ hy)
  exact ⟨fun w hw => T.word w (same.mpr hw),
    fun m hm u hu hs => (T.some m hm u hu hs).imp fun _ h => ⟨same.mp h.1, h.2⟩,
    fun m hm w v hw hv => T.one m hm w v (same.mpr hw) (same.mpr hv), fun h => T.none (same.mpr h)⟩

/-- An absent word that is the only surplus on six fields has four fields or more (step REP95). -/
theorem four_least {ys : List α} (hy : ys.Nodup) (h₆ : 6 ≤ ys.length) (S : Rest.Surplus ws ys [s])
    (ho : [] ∈ ws) (no : s ∉ ws) (hs : s.Nodup) (os : ∀ x ∈ s, x ∈ ys) (all : ∀ x, x ∈ xs) : 4 ≤ s.length := by
  obtain ⟨O, e⟩ := S.oneMore hy (Nat.le_trans (by decide) h₆) ho
  have T := O.surplus hy (Nat.le_trans (by decide) h₆) ho (e ▸ no)
  rw [e] at T
  have inj : ∀ x y : α, pos x xs = pos y xs → x = y := fun x y => pos_inj (all x) (all y)
  have := REP95.at_least_four (FieldsEnv.nodup_map hy fun x _ y _ => inj x y) (by rwa [List.length_map])
    (FieldsEnv.nodup_map hs fun x _ y _ => inj x y) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact List.mem_map_of_mem (os x hx)) (T.map inj)
  rwa [List.length_map] at this

/-- **A tail that is no word of the table isn't the one either.** It has four fields, and their four tight faces are
known. They leave one word, and one of the other three faces has no table. -/
theorem not_absent (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Present.Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (hs : s.Nodup) (no : s ∉ ws) : ¬ Single P xs s := fun h => by
  have T : ∀ y ∈ s, Tight (keep (without y xs) ws) (without y xs) := fun y hy => h.tight O hn (by omega) (all y) hy
  have F : ∀ y, y ∉ s → Rest.Surplus (keep (without y xs) ws) (without y xs) [s] := fun y hy =>
    h.face O (fun w hw => (clean w hw).1) hn (fun x _ => all x) (all y) hy
  have few := four hn h₇ all hs T
  have hy : ∀ y : α, (without y xs).Nodup := fun _ => hn.sublist List.filter_sublist
  have len : ∀ y : α, 6 ≤ (without y xs).length := fun y => by have := without_length hn (all y); omega
  have o : ∀ y : α, [] ∈ keep (without y xs) ws := fun _ => mem_keep.mpr ⟨O.empty, nofun⟩
  have over : ∀ y, y ∉ s → ∀ x ∈ s, x ∈ without y xs := fun y hy x hx => mem_without.mpr ⟨all x, fun e => hy (e ▸ hx)⟩
  have h₄ : ∀ y, y ∉ s → s.length = 4 := fun y m => Nat.le_antisymm few
    (four_least (hy y) (len y) (F y m) (o y) (fun h => no (mem_keep.mp h).1) hs (over y m) all)
  have back : ∀ y, y ∉ s → s.Pairwise fun a b => [b, a] ∈ ws := fun y m =>
    (REP121.four_near (F y m) (hy y) (len y) (o y) hs (over y m) (h₄ y m) fun h => no (mem_keep.mp h).1).back.imp
      fun h => (mem_keep.mp h).1
  obtain ⟨y, m⟩ : ∃ y, y ∉ s := by
    match e : xs.filter fun x => decide (x ∉ s) with
    | [] =>
      have := length_le_of_nodup hn fun x hx => Decidable.byContradiction fun m =>
        nomatch (e ▸ List.mem_filter.mpr ⟨hx, decide_eq_true (p := x ∉ s) m⟩ : x ∈ [])
      exact absurd this (by omega)
    | y :: _ => exact ⟨y, of_decide_eq_true (List.mem_filter.mp (e ▸ List.mem_cons_self : y ∈ xs.filter _)).2⟩
  obtain ⟨g, inj, k, hk, ms, hw⟩ := two_kinds hn h₇ all hs (h₄ y m) T
  have inj : ∀ i < 7, ∀ j < 7, g i = g j → i = j := fun i hi j hj =>
    inj i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj)
  have hw : ∀ w ∈ words [] k, w.map g ∈ ws := fun w h => by
    obtain ⟨b, hb, i, rfl⟩ := words_mem h
    exact hw b hb i
  have done : ∀ {x q}, Fixed k x q → False := fun {x q} Q => by
    have e := word_is Q all inj hw T hs (h₄ y m) ms (back y m)
    refine no_face Q hn h₇ all inj hw e O.empty no (F (g x) fun h => ?_)
    obtain ⟨b, hb, e⟩ := List.mem_map.mp ((ms _).mp h)
    exact Q.lacks.2 (inj _ (Q.low b hb) _ Q.lacks.1 e ▸ List.mem_map_of_mem hb)
  rcases List.mem_cons.mp hk with rfl | hk
  · exact done early_fixed
  · cases List.mem_singleton.mp hk
    exact done late_fixed

/-- **No word is the one.** For seven fields it can't be that each view is one word, without the field of the view, and
others with all other fields, however many these are. Nothing is assumed about the size of the table. -/
theorem no_single (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Present.Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (hs : s.Nodup) : ¬ Single P xs s := fun h => by
  by_cases m : s ∈ ws
  · by_cases o : [] ∈ ws.erase s
    · exact not_tail hn h₇ all O m o h
    · have f := Bij.perm_front m
      have e : s = [] := ((List.mem_cons.mp (f.mem_iff.mp O.empty)).resolve_right o).symm
      subst e
      refine not_empty hn h₇ O clean (Nat.le_of_not_lt fun two => o ?_) h
      have c := f.count_eq []
      rw [List.count_cons_self] at c
      exact List.count_pos_iff.mp (by omega)
  · exact not_absent hn h₇ all O clean hs m h

/-- **The pattern is impossible**, seen in the views only: in each view one word lacks two of the other fields, and the
others have all of them. -/
theorem no_split (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Present.Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) : ¬ Split P xs := fun h => by
  obtain ⟨s, hs, h⟩ := h.single (O.fit hn) hn (by omega) fun m hm w hw => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((O.all m hm).mem_iff.mpr (List.mem_append_right _ hw))
    refine ⟨(clean v hv).1.sublist List.filter_sublist, fun x hx => ?_⟩
    exact ⟨(clean v hv).2 x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  exact no_single hn h₇ all O clean hs.1 h

/-- **The same for words that are glued already**: they can't all have every field but one. -/
theorem no_glued {T : List (List α)} (hn : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (O : Present.Over ws xs P)
    (clean : ∀ w ∈ ws, w.Nodup ∧ ∀ x ∈ w, x ∈ xs) (G : Rest.Glues P xs (s :: T)) :
    ¬ ∀ t ∈ T, ∀ x ∈ xs, x ∈ t := fun full =>
  no_single hn h₇ all O clean (G.clean s List.mem_cons_self).1 fun m hm =>
    ⟨T.map (without m), G.gives m hm, fun t ht x hx ne => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact mem_without.mpr ⟨full u hu x hx, ne⟩⟩

end Names

/-! ## A client: tables for seven fields -/

open Extra (spare)

/-- **No table for seven fields has this pattern**, whatever its size. For 1,961 tails, `k` is four. -/
theorem tables {k : Nat} {ws : List (List (Fin 7))} (h : Rest.More k ws (List.finRange 7)) :
    ¬ Split (spare ws (List.finRange 7)) (List.finRange 7) :=
  no_split (List.nodup_finRange 7) List.length_finRange List.mem_finRange
    (Present.over_spare (List.nodup_finRange 7) h.passes) fun w hw => ⟨h.nodup w hw, h.over w hw⟩

/-! ## The views alone don't exclude it -/

/-- The views of step REP136, each with an empty word. -/
def quartets (m : Fin 7) : List (List (Fin 7)) := [] :: REP136Triples.triples m

/-- A word has all fields but one. -/
def lacksOnly (m : Fin 7) (t : List (Fin 7)) : Bool :=
  (List.finRange 7).all fun x => decide (x = m) || t.any fun y => decide (x = y)

theorem triples_full {m : Fin 7} {t : List (Fin 7)} (ht : t ∈ REP136Triples.triples m) : Full (List.finRange 7) m t :=
  fun x hx ne => by
    have all : ∀ m, (REP136Triples.triples m).all (lacksOnly m) = true := by decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp (all m) t ht) x hx
    rw [decide_eq_false ne, Bool.false_or] at this
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp this
    exact of_decide_eq_true e ▸ hy

/-- **They have the pattern, with the empty word, and any two agree.** So only a property of tables can exclude it. -/
theorem views_fit : Single quartets (List.finRange 7) [] ∧ Split quartets (List.finRange 7) ∧
    Present.Fit quartets (List.finRange 7) := by
  have h : Single quartets (List.finRange 7) [] := fun m hm => ⟨REP136Triples.triples m, .refl _,
    fun _ ht => triples_full ht⟩
  refine ⟨h, fun m hm => ?_, fun i hi j hj ne => ?_⟩
  · obtain ⟨T, p, hT⟩ := h m hm
    exact ⟨[], T, p, (by decide +kernel : ∀ m : Fin 7, Thin (List.finRange 7) m []) m, hT⟩
  · exact (REP136Triples.triples_agree.agree i (List.mem_finRange i) j (List.mem_finRange j) ne).cons []

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP173.no_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_face
/-- info: 'Cleap.Tests.REP173.not_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_empty
/-- info: 'Cleap.Tests.REP173.not_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_tail
/-- info: 'Cleap.Tests.REP173.not_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_absent
/-- info: 'Cleap.Tests.REP173.no_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_single
/-- info: 'Cleap.Tests.REP173.no_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_split
/-- info: 'Cleap.Tests.REP173.no_glued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_glued
/-- info: 'Cleap.Tests.REP173.tables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tables
/-- info: 'Cleap.Tests.REP173.views_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms views_fit

end Cleap.Tests.REP173
