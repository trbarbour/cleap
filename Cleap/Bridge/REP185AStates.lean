import Cleap.Bridge.REP110Reduce
import Cleap.Bridge.REP185ATable

/-!
# Cleap.Bridge.REP185AStates: what is known of a table, step by step (step REP185A)

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md. The tables here are for the letters `0` to `6` and lack three lists. A pattern
says for each letter which of the lists have it (step REP175).

* **`Is A p`**: some table has the pattern `p` and all words of `A`.
* `Is.move`: the same table under other names, perhaps read backwards.
* **`Is.facet`**: for some of the letters, such that each absent list has another one, the words with these letters are a bijective table. A
  search gives all such tables (step REP72), so the table has the words of one of them.
* **`closed`**: a search for the letters but one, with the lists that don't have this one, ends a pattern.
* `Node`, `Way`: a graph of such steps. The module `REP185ARoute` follows its ways.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare

open Bij Rest.Lists Pairs
open Absent (Word)
open Reuse (Setup Tree Holds tables tables_on code_inj)

/-- The letters. -/
abbrev seven : List Nat := List.range 7

abbrev Pattern := List (List Bool)

/-! ## All orders of a list -/

/- Lean's own lemmas for these three use the axiom of choice. -/

theorem nothing {β : Type} {f : β → Bool} : ∀ {l : List β}, (∀ a ∈ l, ¬ f a = true) → l.filter f = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons, ite_eq_right (h a (.head _))]
    exact nothing fun b hb => h b (.tail _ hb)

theorem perm_erase {β : Type} [BEq β] [LawfulBEq β] {a : β} : ∀ {l : List β}, a ∈ l → l.Perm (a :: l.erase a)
  | b :: l, h => by
    rw [List.erase_cons]
    cases e : b == a with
    | true => rw [ite_eq_left rfl, eq_of_beq e]
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have h : a ∈ l := (List.mem_cons.mp h).resolve_left fun c => by rw [c, beq_self_eq_true] at e; cases e
      exact ((perm_erase h).cons b).trans (.swap _ _ _)

theorem of_perm {β : Type} [BEq β] [LawfulBEq β] : ∀ {l r : List β}, l.isPerm r = true → l.Perm r
  | [], [], _ => .nil
  | [], _ :: _, h => nomatch h
  | a :: l, r, h => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact ((of_perm h₂).cons a).trans (perm_erase (List.contains_iff_mem.mp h₁)).symm

section
variable {β : Type} [DecidableEq β]

/-- Each member once. -/
def heads : List β → List β
  | [] => []
  | x :: l => bif l.elem x then heads l else x :: heads l

theorem mem_heads {x : β} : ∀ {l : List β}, x ∈ l → x ∈ heads l
  | y :: l, h => by
    show x ∈ (bif l.elem y then heads l else y :: heads l)
    cases e : l.elem y with
    | true => exact (List.mem_cons.mp h).elim (fun c => mem_heads (c ▸ List.elem_iff.mp e)) mem_heads
    | false => exact (List.mem_cons.mp h).elim (fun c => c ▸ .head _) fun h => .tail _ (mem_heads h)

/-- **All orders of a list** of the given length, the equal ones once. -/
def orders : Nat → List β → List (List β)
  | 0, _ => [[]]
  | n + 1, l => (heads l).flatMap fun x => (orders n (l.erase x)).map (x :: ·)

theorem mem_orders : ∀ {l l' : List β}, l'.Perm l → l' ∈ orders l.length l
  | l, [], p => by rw [List.nil_perm.mp p]; exact .head _
  | l, x :: t, p => by
    have hx : x ∈ l := p.mem_iff.mp (.head _)
    have q := perm_front hx
    rw [q.length_eq]
    refine List.mem_flatMap.mpr ⟨x, mem_heads hx, List.mem_map_of_mem ?_⟩
    exact mem_orders (List.Perm.cons_inv (p.trans q))

end

/-- If an order of the images of a list is given, so are the members in this order. -/
theorem order_of {β γ : Type} {f : β → γ} {m n : List γ} (p : m.Perm n) : ∀ {l : List β}, l.map f = m → ∃ l' : List β, l'.Perm l ∧ l'.map f = n := by
  induction p with
  | nil => exact fun {l} h => ⟨l, .refl _, h⟩
  | cons a _ ih =>
    intro l h
    match l, h with
    | b :: l, h =>
      obtain ⟨e₀, h⟩ := List.cons.inj h
      obtain ⟨l', p, e⟩ := ih h
      exact ⟨b :: l', p.cons b, by rw [List.map_cons, e₀, e]⟩
  | swap a b l₀ =>
    intro l h
    match l, h with
    | c :: d :: l, h =>
      obtain ⟨e₀, h⟩ := List.cons.inj h
      obtain ⟨e₁, h⟩ := List.cons.inj h
      exact ⟨d :: c :: l, .swap .., by rw [List.map_cons, List.map_cons, e₀, e₁, h]⟩
  | trans _ _ ih ih' =>
    intro l h
    obtain ⟨l', p, h⟩ := ih h
    obtain ⟨l'', p', h⟩ := ih' h
    exact ⟨l'', p'.trans p, h⟩

/-! ## Patterns -/

/-- The fields of a list, in their order. -/
def fields (a : Word) : Word := seven.filter fun x => decide (x ∈ a)

/-- The fields of the three lists of a pattern. -/
def sets (p : Pattern) : List Word := [0, 1, 2].map fun j => seven.filter fun x => (p.getD x []).getD j false

theorem at_ {ss : List Word} {x : Nat} (hx : x < 7) : (pattern seven ss).getD x [] = mask ss x := by
  rw [List.getD_eq_getElem?_getD]
  show ((seven.map (mask ss))[x]?).getD [] = _
  rw [List.getElem?_map, List.getElem?_range hx]; rfl

theorem sets_eq : ∀ {ss : List Word}, ss.length = 3 → sets (pattern seven ss) = ss.map fields
  | [a, b, c], _ => by
    have key (j : Nat) (d : Word) (h : ∀ x, (mask [a, b, c] x).getD j false = decide (x ∈ d)) :
        (seven.filter fun x => ((pattern seven [a, b, c]).getD x []).getD j false) = fields d :=
      List.filter_congr fun x hx => by rw [at_ (List.mem_range.mp hx), h]
    exact congr (congrArg List.cons (key 0 a fun _ => rfl)) (congr (congrArg List.cons (key 1 b fun _ => rfl))
      (congrArg (List.cons · []) (key 2 c fun _ => rfl)))

theorem mem_fields {a : Word} (o : ∀ x ∈ a, x ∈ seven) {x : Nat} : x ∈ fields a ↔ x ∈ a :=
  List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨o x h, decide_eq_true h⟩⟩

theorem fields_nodup {a : Word} : (fields a).Nodup := (Reuse.nodup_range 7).sublist List.filter_sublist

/-! ## Tables with a pattern -/

/-- **Some table for the seven letters lacks three lists with this pattern, and has these words.** -/
def Is (A : List Word) (p : Pattern) : Prop := ∃ ws ss, Table ws ss seven ∧ (∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ seven) ∧ ss.length = 3 ∧
  pattern seven ss = p ∧ ∀ w ∈ A, w ∈ ws

/-- The pattern under other names: `ρ` has the old letter for each new one. -/
def after (p : Pattern) (ρ : List Nat) : Pattern := ρ.map fun x => p.getD x []

/-- A word under the old names, backwards if asked. -/
def old (ρ : List Nat) (back : Bool) (w : Word) : Word := bif back then (w.map (ρ.getD · 0)).reverse else w.map (ρ.getD · 0)

/-- Letters and their places. -/
theorem name_getD {q : List Nat} (hq : q.Nodup) {i : Nat} (hi : i < q.length) : name q (q.getD i 0) = i := by
  have e := congrArg (·[i]?) (name_list hq)
  rw [List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem hi] at e
  rw [← List.getElem_eq_getD (h := hi)]
  exact Option.some.inj e

theorem getD_name {q : List Nat} (hq : q.Nodup) {x : Nat} (hx : x ∈ q) : q.getD (name q x) 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_eq_getD (h := hi) 0, name_getD hq hi]

theorem name_word {q : List Nat} (hq : q.Nodup) : ∀ {w : Word}, (∀ x ∈ w, x < q.length) → (w.map (q.getD · 0)).map (name q) = w
  | [], _ => rfl
  | x :: w, h => by
    show name q (q.getD x 0) :: _ = _
    rw [name_getD hq (h x (.head _)), name_word hq fun y hy => h y (.tail _ hy)]

/-- **Other names.** -/
theorem Is.move {B : List Word} {p : Pattern} {ρ : List Nat} {back : Bool} (hρ : ρ.Perm seven) (h : Is (B.map (old ρ back)) p)
    (small : ∀ w ∈ B, ∀ x ∈ w, x < 7) : Is B (after p ρ) := by
  obtain ⟨ws, ss, T, c, l, rfl, h⟩ := h
  have hB : ∀ w ∈ B, (∀ x ∈ w, x < 7) ∧ old ρ back w ∈ ws := fun w hw => ⟨small w hw, h _ (List.mem_map_of_mem hw)⟩
  have hn : ρ.Nodup := hρ.nodup_iff.mpr (Reuse.nodup_range 7)
  have hl : ρ.length = 7 := hρ.length_eq
  -- with the direction the same
  suffices H : ∀ {ws ss : List Word}, Table ws ss seven → (∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ seven) → ss.length = 3 →
      (∀ w ∈ B, (∀ x ∈ w, x < 7) ∧ w.map (ρ.getD · 0) ∈ ws) → Is B (after (pattern seven ss) ρ) by
    cases back with
    | false => exact H T c l hB
    | true =>
      have e : pattern seven (ss.map List.reverse) = pattern seven ss := List.map_congr_left fun x _ => by
        unfold mask
        rw [List.map_map]
        exact List.map_congr_left fun a _ => decide_eq_decide.mpr List.mem_reverse
      rw [← e]
      refine H T.mirror (fun _ ha₀ => ?_) ((List.length_map _).trans l) fun w hw => ⟨(hB w hw).1, List.mem_map.mpr ⟨_, (hB w hw).2, List.reverse_reverse _⟩⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha₀
      exact ⟨nodup_back.mpr (c a ha).1, fun x hx => (c a ha).2 x (List.mem_reverse.mp hx)⟩
  intro ws ss T c l hB
  have T' := (T.congr fun x => (hρ.mem_iff (a := x)).symm).map (name_inj (q := ρ))
  rw [name_list hn, hl] at T'
  refine ⟨_, _, T', fun _ ha₀ => ?_, (List.length_map _).trans l, ?_, fun w hw => List.mem_map.mpr ⟨_, (hB w hw).2,
    name_word hn (hl ▸ (hB w hw).1)⟩⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha₀
    refine ⟨nodup_map (c a ha).1 fun x _ y _ => name_inj x y, fun _ hx₀ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx₀
    have := List.mem_map_of_mem (f := name ρ) (hρ.mem_iff.mpr ((c a ha).2 x hx))
    rwa [name_list hn, hl] at this
  · have e : after (pattern seven ss) ρ = pattern ρ ss := List.map_congr_left fun x hx => at_ (List.mem_range.mp (hρ.mem_iff.mp hx))
    rw [e, ← pattern_names (name_inj (q := ρ)) ρ ss, name_list hn, hl]

/-! ## Some of the letters -/

/-- Do all three lists have a letter outside of these? -/
def free (p : Pattern) (Y : List Nat) : Bool := (sets p).all fun a => a.any fun x => !Y.elem x

/-- The known words with these letters only, with the places of the letters for the letters. -/
def inside (Y : List Nat) (A : List Word) : List Word := (A.filter fun w => w.all Y.elem).map (List.map (name Y))

/-- **The words with these letters only are a bijective table** if each absent list has another letter. -/
theorem facet_fam {ws ss : List Word} (T : Table ws ss seven) (c : ∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ seven) (l : ss.length = 3) {Y : List Nat}
    (hY : Y.Nodup) (sub : ∀ y ∈ Y, y ∈ seven) (f : free (pattern seven ss) Y = true) :
    Fam (List.range Y.length) (· ∈ (keep Y ws).map (List.map (name Y))) := by
  have none : keep Y ss = [] := nothing fun a ha h => by
    unfold free at f
    rw [sets_eq l, List.all_map, List.all_eq_true] at f
    obtain ⟨x, hx, n⟩ := List.any_eq_true.mp (f a ha)
    have := List.all_eq_true.mp h x ((mem_fields (c a ha).2).mp hx)
    rw [List.elem_iff.mpr (of_decide_eq_true this)] at n; cases n
  have T' := (T.within sub).map (name_inj (q := Y))
  rw [none, name_list hY] at T'
  exact T'.fam

/-- The numbers of the words, as one set. -/
noncomputable def marks (Z₇ : Setup) (A : List Word) : Nat := List.rec 0 (fun w _ s => Nat.lor (bit (code Z₇ w)) s) A

theorem marks_sound {Z₇ : Setup} (G₇ : Z₇.Good) {A : List Word} (hA : ∀ w ∈ A, w ∈ Z₇.words) {u : Word} (hu : u ∈ Z₇.words)
    (h : (marks Z₇ A).testBit (code Z₇ u) = true) : u ∈ A := by
  obtain ⟨w, hw, e⟩ := union_bit.mp h
  have e := bit_iff.mp e
  rw [code_eq, code_eq] at e
  exact code_inj G₇ hu (hA w hw) e ▸ hw

/-- Is no letter twice in the word? -/
def plain : Word → Bool
  | [] => true
  | x :: w => !w.elem x && plain w

/-- Are these words for the seven letters? -/
def sound (A : List Word) : Bool := A.all fun w => w.all (Nat.blt · 7) && plain w

theorem plain_iff : ∀ {w : Word}, plain w = true → w.Nodup
  | [], _ => .nil
  | x :: w, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, plain_iff b⟩
    rw [List.elem_iff.mpr hx] at a; cases a

theorem sound_word {A : List Word} (h : sound A = true) {w : Word} (hw : w ∈ A) : w.Nodup ∧ ∀ x ∈ w, x < 7 := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h w hw)
  exact ⟨plain_iff b, fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp a x hx)⟩

theorem old_word {ρ : List Nat} (hρ : ρ.Perm seven) {back : Bool} {w : Word} (hn : w.Nodup) (small : ∀ x ∈ w, x < 7) :
    (old ρ back w).Nodup ∧ ∀ x ∈ old ρ back w, x ∈ seven := by
  have hr : ρ.Nodup := hρ.nodup_iff.mpr (Reuse.nodup_range 7)
  have hl : ρ.length = 7 := hρ.length_eq
  have n : (w.map (ρ.getD · 0)).Nodup := nodup_map hn fun x hx y hy e => by
    have := congrArg (name ρ) e
    rwa [name_getD hr (hl ▸ small x hx), name_getD hr (hl ▸ small y hy)] at this
  have o : ∀ x ∈ w.map (ρ.getD · 0), x ∈ seven := fun _ hx₀ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx₀
    have hi : x < ρ.length := hl ▸ small x hx
    show ρ.getD x 0 ∈ _
    rw [← List.getElem_eq_getD (h := hi)]
    exact hρ.mem_iff.mp (List.getElem_mem _)
  cases back with
  | false => exact ⟨n, o⟩
  | true => exact ⟨nodup_back.mpr n, fun x hx => o x (List.mem_reverse.mp hx)⟩

/-- Whether the state `known` and the table `s` on the letters `Y` have the words of `B` under other names. -/
noncomputable def gives (Z₇ Z : Setup) (known : Nat) (Y : List Nat) (s : Nat) (ρ : List Nat) (back : Bool) (B : List Word) : Bool :=
  B.all fun w => (fun u => bif u.all Y.elem then Nat.testBit s (Nat.add Z.size (code Z (u.map (name Y)))) else Nat.testBit known (code Z₇ u))
    (old ρ back w)

section
variable {Z₇ : Setup} (G₇ : Z₇.Good) (e₇ : Z₇.xs = seven) (l₇ : 7 ≤ Z₇.long)
include G₇ e₇ l₇

theorem word₇ {w : Word} (hn : w.Nodup) (o : ∀ x ∈ w, x ∈ seven) : w ∈ Z₇.words :=
  word_of G₇ (by rw [e₇]; exact l₇) hn (e₇ ▸ o)

/-- **The same words under other names.** -/
theorem Is.keeps {A : List Word} {p : Pattern} (I : Is A p) {ρ : List Nat} {back : Bool} (hρ : ρ.Perm seven) (sA : sound A = true)
    (g : (A.all fun w => Nat.testBit (marks Z₇ A) (code Z₇ (old ρ back w))) = true) : Is A (after p ρ) := by
  obtain ⟨ws, ss, T, c, l, rfl, hA⟩ := I
  refine Is.move (back := back) hρ ⟨ws, ss, T, c, l, rfl, fun _ hu => ?_⟩ fun w hw => (sound_word sA hw).2
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
  obtain ⟨n, o⟩ := old_word hρ (back := back) (sound_word sA hw).1 (sound_word sA hw).2
  exact hA _ (marks_sound G₇ (fun v hv => word₇ G₇ e₇ l₇ (T.nodup v (hA v hv)) (T.over v (hA v hv))) (word₇ G₇ e₇ l₇ n o) (List.all_eq_true.mp g w hw))

/-- **A step**: a table with the words `A` has those of one of the kids under other names. -/
theorem Is.facet {A : List Word} {p : Pattern} (I : Is A p) {Z : Setup} (G : Z.Good) {Y : List Nat} (hY : Y.Nodup) (sub : ∀ y ∈ Y, y ∈ seven)
    (eZ : Z.xs = List.range Y.length) (lZ : Y.length ≤ Z.long) (f : free p Y = true) {d : Nat} {cert sols : List Nat}
    (h : tables Z d (inside Y A) [] cert = some sols) {kids : List (List Word × List Nat × Bool)}
    (hk : ∀ s ∈ sols, ∃ k ∈ kids, k.2.1.Perm seven ∧ sound k.1 = true ∧
      ∀ w ∈ k.1, old k.2.1 k.2.2 w ∈ A ∨ gives Z₇ Z (marks Z₇ A) Y s k.2.1 k.2.2 [w] = true) :
    ∃ k ∈ kids, k.2.1.Perm seven ∧ Is k.1 (after p k.2.1) := by
  obtain ⟨ws, ss, T, c, l, rfl, hA⟩ := I
  have F := facet_fam T c l hY sub f
  rw [← eZ] at F
  have short {u : Word} (hn : u.Nodup) (o : ∀ x ∈ u, x ∈ Y) : u.map (name Y) ∈ Z.words := by
    refine word_of G (by rw [eZ, List.length_range]; exact lZ) (nodup_map hn fun x _ y _ => name_inj x y) fun _ hx₀ => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx₀
    rw [eZ, ← name_list hY]
    exact List.mem_map_of_mem (o x hx)
  obtain ⟨s, hs, H⟩ := tables_on G F h (fun _ h => nomatch h) fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hu, o⟩ := List.mem_filter.mp hu
    have o : ∀ x ∈ u, x ∈ Y := fun x hx => List.elem_iff.mp (List.all_eq_true.mp o x hx)
    exact ⟨short (T.nodup u (hA u hu)) o, List.mem_map_of_mem (mem_keep.mpr ⟨hA u hu, o⟩)⟩
  obtain ⟨⟨B, ρ, back⟩, hk, hρ, sB, g⟩ := hk s hs
  refine ⟨_, hk, hρ, Is.move (back := back) hρ ⟨ws, ss, T, c, l, rfl, fun _ hu => ?_⟩ fun w hw => (sound_word sB hw).2⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
  obtain ⟨n, o⟩ := old_word hρ (back := back) (sound_word sB hw).1 (sound_word sB hw).2
  rcases g w hw with g | g
  · exact hA _ g
  have g := List.all_eq_true.mp g w (.head _)
  dsimp only at g
  cases e : (old ρ back w).all Y.elem with
  | false =>
    rw [e] at g
    exact hA _ (marks_sound G₇ (fun v hv => word₇ G₇ e₇ l₇ (T.nodup v (hA v hv)) (T.over v (hA v hv))) (word₇ G₇ e₇ l₇ n o) g)
  | true =>
    rw [e] at g
    have o : ∀ x ∈ old ρ back w, x ∈ Y := fun x hx => List.elem_iff.mp (List.all_eq_true.mp e x hx)
    replace g : Nat.testBit s (Z.size + code Z ((old ρ back w).map (name Y))) = true := g
    rw [code_eq] at g
    obtain ⟨u, hu, e⟩ := List.mem_map.mp ((H _ (short n o)).mpr g)
    rw [← (List.map_inj_right fun _ _ => name_inj _ _).mp e]
    exact (mem_keep.mp hu).1

end

/-! ## Searches -/

/-- A search: the letter left out, the fields of the lists without it, the numbers of the known words, and the certificate. The words are for
the six places of the other letters. -/
structure Lesson where
  gap : Nat
  lists : List Word
  words : List Nat
  cert : List Nat

/-- The other letters. -/
def rest (y : Nat) : List Nat := seven.filter fun x => !Nat.beq x y

/-- All orders of a list with these fields, as a set. -/
noncomputable def candidates (Z : Setup) (a : Word) : Nat := marks Z (orders a.length a)

/-- **Does the search end?** -/
noncomputable def Lesson.right (Z : Setup) (k : Nat) (l : Lesson) : Bool :=
  refuted₁ Z (Tree.build k Z.words) (l.lists.map fun a => candidates Z (a.map (name (rest l.gap)))) l.words l.cert

/-- Does a table with the words `known` have the words of the search? -/
noncomputable def Lesson.known (Z₇ Z : Setup) (k known : Nat) (l : Lesson) : Bool := l.words.all fun n =>
  Option.rec false (fun w => Nat.testBit known (code Z₇ (w.map ((rest l.gap).getD · 0)))) (get (Tree.build k Z.words) n)

/-- Are these the lists of the pattern without the letter? -/
def Lesson.fits (l : Lesson) (p : Pattern) : Bool := (miss (p.getD l.gap []) (sets p)).isPerm l.lists

theorem candidates_sound {Z : Setup} {a g : Word} (h : g.Perm a) : (candidates Z a).testBit (Z.code g) = true :=
  union_bit.mpr ⟨g, mem_orders h, bit_iff.mpr code_eq.symm⟩

theorem rest_eq {y : Nat} : (rest y).Nodup ∧ ∀ x, x ∈ rest y ↔ x ∈ seven ∧ x ≠ y :=
  ⟨(Reuse.nodup_range 7).sublist List.filter_sublist, fun x => List.mem_filter.trans (and_congr_right fun _ => by
    cases e : Nat.beq x y with
    | true => exact ⟨nofun, fun h => (h (Nat.eq_of_beq_eq_true e)).elim⟩
    | false => exact ⟨fun _ h => (by rw [h, Nat.beq_refl] at e; cases e), fun _ => rfl⟩)⟩

theorem rest_length : ∀ y ∈ seven, (rest y).length = 6 := by decide

/-- **A search ends the pattern.** -/
theorem closed {Z₇ : Setup} (G₇ : Z₇.Good) (e₇ : Z₇.xs = seven) (l₇ : 7 ≤ Z₇.long) {Z : Setup} (G : Z.Good) (eZ : Z.xs = List.range 6)
    (lZ : 6 ≤ Z.long) {k : Nat} {l : Lesson} (hy : l.gap ∈ seven) (r : l.right Z k = true) {A : List Word} {p : Pattern}
    (hw : l.known Z₇ Z k (marks Z₇ A) = true) (f : l.fits p = true) : ¬ Is A p := by
  rintro ⟨ws, ss, T, c, h₃, rfl, hA⟩
  obtain ⟨hn, hm⟩ := rest_eq (y := l.gap)
  have h₆ := rest_length _ hy
  -- the lists without the letter, in the order of the search
  have left_ : keep (rest l.gap) ss = Rest.left l.gap ss := List.filter_congr fun a ha => by
    rw [Bool.eq_iff_iff]
    refine List.all_eq_true.trans (Iff.trans (b := l.gap ∉ a) ⟨fun h hx => ?_, fun h x hx => ?_⟩
      ⟨fun h => by rw [decide_eq_false h]; rfl, fun h hx => by rw [decide_eq_true hx] at h; cases h⟩)
    · exact ((hm _).mp (of_decide_eq_true (h _ hx))).2 rfl
    · exact decide_eq_true ((hm x).mpr ⟨(c a ha).2 x hx, fun e => h (e ▸ hx)⟩)
  unfold Lesson.fits at f
  rw [sets_eq h₃, at_ (List.mem_range.mp hy), miss_map, miss_mask] at f
  obtain ⟨gs, pg, eg⟩ := order_of (of_perm f) rfl
  have T' := ((T.within (ys := rest l.gap) fun x hx => ((hm x).mp hx).1).perm (left_ ▸ pg.symm)).map (name_inj (q := rest l.gap))
  rw [name_list hn, h₆, ← eZ] at T'
  have clean : ∀ a ∈ gs, a.Nodup ∧ (∀ x ∈ a, x ∈ rest l.gap) ∧ ∀ x ∈ a, x ∈ seven := fun a ha => by
    have ha := List.mem_filter.mp (pg.mem_iff.mp ha)
    have n : l.gap ∉ a := of_decide_eq_true ha.2
    exact ⟨(c a ha.1).1, fun x hx => (hm x).mpr ⟨(c a ha.1).2 x hx, fun e => n (e ▸ hx)⟩, (c a ha.1).2⟩
  have sets_ : Each Z (l.lists.map fun a => candidates Z (a.map (name (rest l.gap)))) (gs.map (List.map (name (rest l.gap)))) := by
    rw [← eg]
    clear eg pg T'
    induction gs with
    | nil => trivial
    | cons a gs ih =>
      refine ⟨candidates_sound (List.Perm.map _ (perm_same (clean a (.head _)).1 fields_nodup fun x => ?_)), ih fun b hb => clean b (.tail _ hb)⟩
      exact (mem_fields (clean a (.head _)).2.2).symm
  unfold Lesson.right at r
  rw [refuted₁_eq] at r
  refine refuted_sound G T' (by rw [eZ]; exact lZ) (fun _ hg => ?_) r sets_ fun v hv hc => ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    refine ⟨nodup_map (clean a ha).1 fun x _ y _ => name_inj x y, fun _ hx₀ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx₀
    have := List.mem_map_of_mem (f := name (rest l.gap)) ((clean a ha).2.1 x hx)
    rwa [name_list hn, h₆, ← eZ] at this
  · obtain ⟨vn, vo, _⟩ := G.only v hv
    have small : ∀ x ∈ v, x < (rest l.gap).length := fun x hx => by rw [h₆]; exact List.mem_range.mp (eZ ▸ vo x hx)
    have w := List.all_eq_true.mp hw _ hc
    rw [get_eq] at w
    cases e : (Tree.build k Z.words).get (Z.code v) with
    | none => rw [e] at w; cases w
    | some u =>
      rw [e] at w
      have : u = v := code_inj G (Tree.of_get e) hv (Learn.code_at G (Tree.get_at e))
      subst this
      have o : ∀ x ∈ u.map ((rest l.gap).getD · 0), x ∈ rest l.gap := fun _ hx₀ => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx₀
        show (rest l.gap).getD x 0 ∈ _
        rw [← List.getElem_eq_getD (h := small x hx)]
        exact List.getElem_mem _
      have n : (u.map ((rest l.gap).getD · 0)).Nodup := nodup_map vn fun x hx y hy e => by
        have := congrArg (name (rest l.gap)) e
        rwa [name_getD hn (small x hx), name_getD hn (small y hy)] at this
      have m := hA _ (marks_sound G₇ (fun v hv => word₇ G₇ e₇ l₇ (T.nodup v (hA v hv)) (T.over v (hA v hv)))
        (word₇ G₇ e₇ l₇ n fun x hx => ((hm x).mp (o x hx)).1) w)
      exact List.mem_map.mpr ⟨_, mem_keep.mpr ⟨m, o⟩, name_word hn small⟩

/-! ## A graph of steps -/

/-- A step from a state: the letters that it is about, a certificate with all tables for them, and the kids, each with its names. The search for a
proof tries it only if the letter `guard` is a field of all lists. (7: always. 8: if letter 0 is the only such letter.) -/
structure Way where
  guard : Nat
  letters : List Nat
  cert : List Nat
  kids : List (Nat × List Nat × Bool)

/-- A state: the words that are known, the names that keep them, and the searches and steps that start here. -/
structure Node where
  words : List Word
  names : List (List Nat × Bool)
  lessons : List Nat
  ways : List Way

end Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare
