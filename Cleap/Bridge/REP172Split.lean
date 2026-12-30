import Cleap.Bridge.REP82Pairs
import Cleap.Bridge.REP137Minority
import Cleap.Bridge.REP140Three

/-!
# Cleap.Bridge.REP172Split: four words that all presences cut in the same way (step REP172)

doc/TASK-LEAN-AFTER-1440.md; doc/NOTE-LEAN-1440-FOUR.md; doc/DESIGN.md D24, D33, Q22. For each field `m` four words without `m` are
given, as a multiset, so that any two of these views agree on what they share. When are they what is left of four words? Here any two
fields that some words have and others don't are always together, or always exactly one of them is there. Step REP171 has the other case.

* `Parts` and `Varies` are the common wording of steps REP169 to REP175.
* **`Labels`**: fields that cut the words of any view alike, each with a turn. `side`: the side of a word. `half`: the words of a side.
* **`split`**: with three labels each side is a family that agrees by itself. Any two views have a label in common (`Three`), and only
  this step needs three. So whatever two views can both be asked, they answer alike on each side.
* **`glue_halves`, `halves_glue`**: the family glues exactly if both sides do.
* `glue_one`, `glue_two`: one word is step REP71's, two are step REP82's. `glue_absent`: a field that is nowhere.
* **`one_split`**: with three varying fields the words are found, or one word is alone and the other three have every field (`Lone`).
-/

namespace Cleap.Trace.Obs.FieldsEnv.Split

open Minority (says Sees says_without)
open Rest (Glues)

variable {α : Type} [DecidableEq α]

/-! ## The definitions -/

/-- **`k` words for each field, that agree**: each without its field, and any two views on what they share, as multisets. -/
structure Parts (k : Nat) (P : α → List (List α)) (xs : List α) : Prop where
  size : ∀ m ∈ xs, (P m).length = k
  nodup : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup
  over : ∀ m ∈ xs, ∀ w ∈ P m, ∀ x ∈ w, x ∈ xs ∧ x ≠ m
  agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ((P i).map (without j)).Perm ((P j).map (without i))

/-- The field is in some words of a view and not in others. -/
def Varies (P : α → List (List α)) (xs : List α) (x : α) : Prop :=
  ∃ m ∈ xs, m ≠ x ∧ (∃ u ∈ P m, x ∈ u) ∧ ∃ v ∈ P m, x ∉ v

/-- Whether the word has the field, turned round if `t` says so. -/
def bit (l : α × Bool) (w : List α) : Bool := decide (l.1 ∈ w) != l.2

/-- **Labels**: fields with a turn each. In any view that has two of them, both cut the words in the same way. -/
def Labels (P : α → List (List α)) (xs : List α) (ls : List (α × Bool)) : Prop :=
  ∀ l ∈ ls, ∀ l' ∈ ls, ∀ m ∈ xs, m ≠ l.1 → m ≠ l'.1 → ∀ w ∈ P m, bit l w = bit l' w

theorem unturn : ∀ {a b t : Bool}, (a != t) = (b != t) → a = b := by decide

/-- **The side of a word** in the view without `m`: any label but `m` tells. -/
def side (ls : List (α × Bool)) (m : α) (w : List α) : Bool :=
  match ls.find? fun l => decide (m ≠ l.1) with
  | none => false
  | some l => bit l w

/-- The words of one side. -/
def half (P : α → List (List α)) (ls : List (α × Bool)) (b : Bool) (m : α) : List (List α) := (P m).filter fun w => side ls m w == b

variable {P : α → List (List α)} {xs : List α} {ls : List (α × Bool)} {k : Nat} {b : Bool}

theorem bit_without {l : α × Bool} {m : α} (h : m ≠ l.1) (w : List α) : bit l (without m w) = bit l w :=
  congrArg (· != l.2) (decide_eq_decide.mpr (mem_without.trans ⟨And.left, fun hw => ⟨hw, h.symm⟩⟩))

theorem side_eq (hL : Labels P xs ls) {l : α × Bool} (hl : l ∈ ls) {m : α} (hm : m ∈ xs) (ne : m ≠ l.1) {w : List α} (hw : w ∈ P m) :
    side ls m w = bit l w := by
  unfold side
  match e : ls.find? fun l => decide (m ≠ l.1) with
  | none => exact absurd (decide_eq_true ne) (List.find?_eq_none.mp e l hl)
  | some l' =>
    have s := List.find?_some e
    have := hL l' (List.mem_of_find?_eq_some e) l hl m hm (of_decide_eq_true s) ne w hw
    rw [e]; exact this

/-- **Any two views have a label in common.** That takes three labels. -/
def Three (ls : List (α × Bool)) : Prop := ∀ i j : α, ∃ l ∈ ls, i ≠ l.1 ∧ j ≠ l.1

theorem three_labels {r s z : α} {t t' t'' : Bool} (h₁ : r ≠ s) (h₂ : r ≠ z) (h₃ : s ≠ z) : Three [(r, t), (s, t'), (z, t'')] := by
  intro i j
  by_cases a : i = r ∨ j = r
  · by_cases c : i = s ∨ j = s
    · refine ⟨(z, t''), .tail _ (.tail _ (.head _)), fun e => ?_, fun e => ?_⟩ <;>
        rcases a with a | a <;> rcases c with c | c <;>
        first | exact h₁ (a.symm.trans c) | exact h₂ (a.symm.trans e) | exact h₃ (c.symm.trans e)
    · exact ⟨(s, t'), .tail _ (.head _), fun e => c (.inl e), fun e => c (.inr e)⟩
  · exact ⟨(r, t), .head _, fun e => a (.inl e), fun e => a (.inr e)⟩

/-- **The sides agree.** What two views share has the same words on each side. -/
theorem half_agree (h : Parts k P xs) (hL : Labels P xs ls) (h₃ : Three ls) {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) :
    ((half P ls b i).map (without j)).Perm ((half P ls b j).map (without i)) := by
  obtain ⟨l, hl, ni, nj⟩ := h₃ i j
  have go {i j : α} (hi : i ∈ xs) (ni : i ≠ l.1) (nj : j ≠ l.1) :
      (half P ls b i).map (without j) = ((P i).map (without j)).filter fun w => bit l w == b := by
    unfold half
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun w hw => ?_)
    show _ = (bit l (without j w) == b)
    rw [side_eq hL hl hi ni hw, bit_without nj]
  rw [go hi ni nj, go hj nj ni]
  exact (h.agree i hi j hj ne).filter _

/-- **Each side is a family that agrees**, and its size is the same in every view. -/
theorem split (h : Parts k P xs) (hL : Labels P xs ls) (h₃ : Three ls) (b : Bool) {m₀ : α} (h₀ : m₀ ∈ xs) :
    Parts (half P ls b m₀).length (half P ls b) xs where
  size m hm := by
    by_cases e : m = m₀
    · rw [e]
    · simpa only [List.length_map] using (half_agree h hL h₃ hm h₀ e).length_eq
  nodup m hm w hw := h.nodup m hm w (List.mem_filter.mp hw).1
  over m hm w hw := h.over m hm w (List.mem_filter.mp hw).1
  agree _ hi _ hj ne := half_agree h hL h₃ hi hj ne

theorem halves (m : α) : (P m).Perm (half P ls true m ++ half P ls false m) := by
  unfold half
  simp only [beq_true, beq_false]
  exact (List.filter_append_perm _ _).symm

/-- **Two sides that glue make a family that glues.** -/
theorem glue_halves {us vs : List (List α)} (hu : Glues (half P ls true) xs us) (hv : Glues (half P ls false) xs vs) :
    Glues P xs (us ++ vs) where
  clean r hr := (List.mem_append.mp hr).elim (hu.clean r) (hv.clean r)
  gives m hm := (halves m).trans (by rw [List.map_append]; exact (hu.gives m hm).append (hv.gives m hm))

/-- **And if a family glues, each side does.** -/
theorem halves_glue (hL : Labels P xs ls) (h₃ : Three ls) {rs : List (List α)} (G : Glues P xs rs) (b : Bool)
    (a : α) (room : ∀ i j : α, ∃ m ∈ xs, m ≠ i ∧ m ≠ j) : ∃ us, Glues (half P ls b) xs us := by
  obtain ⟨l, hl, _⟩ := h₃ a a
  have same {l' : α × Bool} (hl' : l' ∈ ls) {r : List α} (hr : r ∈ rs) : bit l r = bit l' r := by
    obtain ⟨m, hm, n₁, n₂⟩ := room l.1 l'.1
    have := hL l hl l' hl' m hm n₁ n₂ (without m r) ((G.gives m hm).mem_iff.mpr (List.mem_map_of_mem hr))
    rwa [bit_without n₁, bit_without n₂] at this
  refine ⟨rs.filter fun r => bit l r == b, fun r hr => G.clean r (List.mem_filter.mp hr).1, fun m hm => ?_⟩
  obtain ⟨l', hl', n, _⟩ := h₃ m m
  have e : half P ls b m = (P m).filter fun w => bit l' w == b := List.filter_congr fun w hw => by rw [side_eq hL hl' hm n hw]
  rw [e]
  refine ((G.gives m hm).filter _).trans (.of_eq ?_)
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun r hr => ?_)
  show (bit l' (without m r) == b) = _
  rw [bit_without n, same hl' hr]

/-! ## One word and two words -/

theorem glue_one (h : Parts 1 P xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) : ∃ r, Glues P xs [r] := by
  have one {m : α} (hm : m ∈ xs) : P m = [(P m).headD []] := by
    match e : P m, h.size m hm with
    | [w], _ => rfl
  have T : Extra.Parts (fun m => (P m).headD []) xs := by
    have mem {m : α} (hm : m ∈ xs) : (P m).headD [] ∈ P m := by
      match e : P m, h.size m hm with
      | [w], _ => exact List.mem_singleton.mpr rfl
    refine ⟨fun m hm => h.nodup m hm _ (mem hm), fun m hm x hx => h.over m hm _ (mem hm) x hx, fun i hi j hj ne => ?_⟩
    have := h.agree i hi j hj ne
    rw [one hi, one hj] at this
    exact List.singleton_perm_singleton.mp this
  exact ⟨_, fun r hr => List.mem_singleton.mp hr ▸ Extra.glue_nodup hn h₄ T, fun m hm => by
    rw [one hm, List.map_singleton, Extra.glue_fits hn h₄ T m hm]⟩

theorem glue_two (h : Parts 2 P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) : ∃ r s, Glues P xs [r, s] := by
  let Q (m : α) : List α × List α := ((P m).headD [], (P m).tail.headD [])
  have two {m : α} (hm : m ∈ xs) : P m = [(Q m).1, (Q m).2] := by
    show P m = [(P m).headD [], (P m).tail.headD []]
    match e : P m, h.size m hm with
    | [u, v], _ => rfl
  have T : TwoExtra.Parts₂ Q xs := by
    have a {m : α} (hm : m ∈ xs) : (Q m).1 ∈ P m ∧ (Q m).2 ∈ P m := by
      rw [two hm]; exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    refine ⟨fun m hm => ⟨h.nodup m hm _ (a hm).1, h.nodup m hm _ (a hm).2⟩, fun m hm x hx =>
      hx.elim (h.over m hm _ (a hm).1 x) (h.over m hm _ (a hm).2 x), fun i hi j hj ne => ?_⟩
    have := h.agree i hi j hj ne
    rw [two hi, two hj] at this
    exact TwoExtra.same₂_iff_perm.mpr this
  obtain ⟨⟨r, s⟩, h₁, h₂, fit, _⟩ := (TwoExtra.pairs_iff hn h₇).mp T
  refine ⟨r, s, fun t ht => ?_, fun m hm => ?_⟩
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact h₁
    · exact List.mem_singleton.mp ht ▸ h₂
  · rw [two hm]; exact (TwoExtra.same₂_iff_perm.mp (fit m hm)).symm

theorem without_id {x : α} {w : List α} (h : x ∉ w) : without x w = w := by
  unfold without
  exact List.filter_eq_self.mpr fun y hy => by simpa using fun e : y = x => h (e ▸ hy)

/-- **A field that is nowhere**: the view without it has the words. -/
theorem glue_absent (h : Parts k P xs) {x : α} (hx : x ∈ xs) (no : ∀ m ∈ xs, ∀ w ∈ P m, x ∉ w) : Glues P xs (P x) where
  clean r hr := ⟨h.nodup x hx r hr, fun y hy => (h.over x hx r hr y hy).1⟩
  gives m hm := by
    have id_ {n : α} (hn : n ∈ xs) : (P n).map (without x) = P n :=
      (List.map_congr_left fun w hw => without_id (no n hn w hw)).trans (List.map_id _)
    by_cases e : m = x
    · subst e; rw [id_ hm]
    · have := h.agree m hm x hx e
      rwa [id_ hm] at this

/-! ## All varying presences cut alike -/

/-- Two fields are always together, or always exactly one of them is there, in any view that has both. -/
def Alike (P : α → List (List α)) (xs : List α) (x y : α) : Prop :=
  ∀ m ∈ xs, m ≠ x → m ≠ y → (∀ w ∈ P m, x ∈ w ↔ y ∈ w) ∨ ∀ w ∈ P m, x ∈ w ↔ y ∉ w

/-- Whether some view has a word with just one of the two. -/
def turn (P : α → List (List α)) (xs : List α) (r x : α) : Bool :=
  decide (∃ m ∈ xs, (m ≠ r ∧ m ≠ x) ∧ ∃ w ∈ P m, decide (r ∈ w) ≠ decide (x ∈ w))

instance (P : α → List (List α)) (xs : List α) (x : α) : Decidable (Varies P xs x) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _ ∧ _ ∧ _))

/-- **The labels**: every field that varies, turned so that it says the same as `r`. -/
def labels (P : α → List (List α)) (xs : List α) (r : α) : List (α × Bool) :=
  (xs.filter fun x => decide (Varies P xs x)).map fun x => (x, turn P xs r x)

theorem mem_labels {r : α} {l : α × Bool} : l ∈ labels P xs r ↔ (l.1 ∈ xs ∧ Varies P xs l.1) ∧ l.2 = turn P xs r l.1 := by
  refine List.mem_map.trans ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨h, e⟩ => ⟨l.1, List.mem_filter.mpr ⟨h.1, decide_eq_true h.2⟩, by rw [← e]⟩⟩
  subst e
  exact ⟨⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩, rfl⟩

/-- A word of one view has a counterpart in another, with the same of the fields that both views have. -/
theorem carry (h : Parts k P xs) {m n : α} (hm : m ∈ xs) (hn : n ∈ xs) {w : List α} (hw : w ∈ P m) :
    ∃ v ∈ P n, ∀ x, m ≠ x → n ≠ x → (x ∈ v ↔ x ∈ w) := by
  by_cases e : m = n
  · exact ⟨w, e ▸ hw, fun _ _ _ => .rfl⟩
  obtain ⟨v, hv, e'⟩ := List.mem_map.mp ((h.agree m hm n hn e).mem_iff.mp (List.mem_map_of_mem hw))
  refine ⟨v, hv, fun x nm nn => ?_⟩
  have a : x ∈ without m v ↔ x ∈ v := mem_without.trans ⟨And.left, fun h => ⟨h, nm.symm⟩⟩
  have b : x ∈ without n w ↔ x ∈ w := mem_without.trans ⟨And.left, fun h => ⟨h, nn.symm⟩⟩
  exact a.symm.trans ((e' ▸ .rfl : x ∈ without m v ↔ x ∈ without n w).trans b)

theorem spare_field (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (x y z : α) : ∃ n ∈ xs, n ≠ x ∧ n ≠ y ∧ n ≠ z := by
  obtain ⟨n, hn', no⟩ := Extra.another (few := [x, y, z]) hn h₄
  exact ⟨n, hn', fun e => no (e ▸ .head _), fun e => no (e ▸ .tail _ (.head _)), fun e => no (e ▸ .tail _ (.tail _ (.head _)))⟩

section
variable (h : Parts k P xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length)
include h hn h₄

omit hn h₄ in
/-- A label says the same as `r`. -/
theorem bit_turn {r x : α} (a : Alike P xs r x) {m : α} (hm : m ∈ xs) (mr : m ≠ r) (mx : m ≠ x) {w : List α} (hw : w ∈ P m) :
    bit (x, turn P xs r x) w = decide (r ∈ w) := by
  unfold bit
  rcases a m hm mr mx with s | s
  · have : turn P xs r x = false := decide_eq_false fun ⟨m', hm', ⟨mr', mx'⟩, v, hv, ne⟩ => by
      obtain ⟨u, hu, c⟩ := carry h hm' hm hv
      exact ne (decide_eq_decide.mpr ((c r mr' mr).symm.trans ((s u hu).trans (c x mx' mx))))
    show (decide (x ∈ w) != turn P xs r x) = _
    rw [this, Bool.bne_false]
    exact decide_eq_decide.mpr (s w hw).symm
  · have : turn P xs r x = true := decide_eq_true ⟨m, hm, ⟨mr, mx⟩, w, hw, fun e =>
      have i := decide_eq_decide.mp e
      have t := i.symm.trans (s w hw)
      have no : x ∉ w := fun y => t.mp y y
      no (t.mpr no)⟩
    show (decide (x ∈ w) != turn P xs r x) = _
    rw [this, Bool.bne_true, ← decide_not]
    exact decide_eq_decide.mpr (s w hw).symm

/-- **Fields that are cut like `r` are labels.** -/
theorem labels_spec {r : α} (a : ∀ x ∈ xs, Varies P xs x → Alike P xs r x) : Labels P xs (labels P xs r) := by
  intro l hl l' hl' m hm ml ml' w hw
  obtain ⟨⟨hx, vx⟩, e⟩ := mem_labels.mp hl
  obtain ⟨⟨hy, vy⟩, e'⟩ := mem_labels.mp hl'
  obtain ⟨n, hn', nr, nl, nl'⟩ := spare_field hn h₄ r l.1 l'.1
  obtain ⟨v, hv, c⟩ := carry h hm hn' hw
  have p := bit_turn h (a _ hx vx) hn' nr nl hv
  have q := bit_turn h (a _ hy vy) hn' nr nl' hv
  rw [← e] at p
  rw [← e'] at q
  have same {l : α × Bool} (ml : m ≠ l.1) (nl : n ≠ l.1) : bit l v = bit l w := congrArg (· != l.2) (decide_eq_decide.mpr (c l.1 ml nl))
  exact (same ml nl).symm.trans ((p.trans q.symm).trans (same ml' nl'))

end

/-- Four words in two parts. -/
theorem cut : ∀ {a b : Nat}, 0 < a → 0 < b → 4 = a + b → a = 2 ∧ b = 2 ∨ a = 3 ∧ b = 1 ∨ b = 3 ∧ a = 1
  | 1, _, _, _, h => .inr (.inr ⟨by omega, rfl⟩)
  | 2, _, _, _, h => .inl ⟨rfl, by omega⟩
  | 3, _, _, _, h => .inr (.inl ⟨rfl, by omega⟩)
  | n + 4, b, _, hb, h => absurd h (by omega)

/-- What is left if one word is alone on its side and no field is missing throughout the others: the lone word `u`, and three words for
each field that have all the others. -/
structure Lone (P T : α → List (List α)) (xs u : List α) : Prop where
  clean : u.Nodup ∧ ∀ x ∈ u, x ∈ xs
  parts : Parts 3 T xs
  rest : ∀ m ∈ xs, (P m).Perm (without m u :: T m)
  full : ∀ m ∈ xs, ∀ w ∈ T m, ∀ x ∈ xs, m ≠ x → x ∈ w

/-- **One split.** Three fields vary, and every field that varies is cut like one of them. Then the four words are found, or one word is
alone, and the others have every field. In the second case the family glues exactly if the three words do. -/
theorem one_split (h : Parts 4 P xs) (hn : xs.Nodup) (h₇ : 7 ≤ xs.length) {r s z : α} (hr : r ∈ xs) (hs : s ∈ xs) (hz : z ∈ xs)
    (rs : r ≠ s) (rz : r ≠ z) (sz : s ≠ z) (vr : Varies P xs r) (vs : Varies P xs s) (vz : Varies P xs z)
    (a : ∀ x ∈ xs, Varies P xs x → Alike P xs r x) :
    (∃ us, Glues P xs us) ∨ ∃ u T, Lone P T xs u ∧ ((∃ us, Glues P xs us) ↔ ∃ us, Glues T xs us) := by
  have h₄ : 4 ≤ xs.length := Nat.le_trans (by decide) h₇
  have hL := labels_spec h hn h₄ a
  have h₃ : Three (labels P xs r) := fun i j => by
    obtain ⟨l, hl, n⟩ := three_labels (t := turn P xs r r) (t' := turn P xs r s) (t'' := turn P xs r z) rs rz sz i j
    refine ⟨l, ?_, n⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact mem_labels.mpr ⟨⟨hr, vr⟩, rfl⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact mem_labels.mpr ⟨⟨hs, vs⟩, rfl⟩
    · cases List.mem_singleton.mp hl
      exact mem_labels.mpr ⟨⟨hz, vz⟩, rfl⟩
  have room : ∀ i j : α, ∃ m ∈ xs, m ≠ i ∧ m ≠ j := fun i j =>
    have ⟨n, hn', a, b, _⟩ := spare_field hn h₄ i j j
    ⟨n, hn', a, b⟩
  -- both sides have a word
  obtain ⟨d, hd, dr, ⟨u, hu, ru⟩, v, hv, rv⟩ := id vr
  have at_ {w : List α} (hw : w ∈ P d) : side (labels P xs r) d w = decide (r ∈ w) :=
    (side_eq hL (l := (r, turn P xs r r)) (mem_labels.mpr ⟨⟨hr, vr⟩, rfl⟩) hd dr hw).trans (bit_turn h (a r hr vr) hd dr dr hw)
  have pos₁ : 0 < (half P (labels P xs r) true d).length := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨hu, by rw [at_ hu, decide_eq_true ru]; rfl⟩)
  have pos₀ : 0 < (half P (labels P xs r) false d).length := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨hv, by rw [at_ hv, decide_eq_false rv]; rfl⟩)
  have sum := (halves (P := P) (ls := labels P xs r) d).length_eq
  rw [List.length_append, h.size d hd] at sum
  have part (b : Bool) := split h hL h₃ b hd
  -- a side with three words
  have three (b : Bool) (e₃ : (half P (labels P xs r) b d).length = 3) (e₁ : (half P (labels P xs r) (!b) d).length = 1) :
      (∃ us, Glues P xs us) ∨ ∃ u T, Lone P T xs u ∧ ((∃ us, Glues P xs us) ↔ ∃ us, Glues T xs us) := by
    have A := part b
    have B := part !b
    rw [e₃] at A
    rw [e₁] at B
    obtain ⟨w, G⟩ := glue_one B hn h₄
    have join {us : List (List α)} (g : Glues (half P (labels P xs r) b) xs us) : ∃ us, Glues P xs us := by
      cases b with
      | true => exact ⟨_, glue_halves g G⟩
      | false => exact ⟨_, glue_halves G g⟩
    by_cases c : ∃ x ∈ xs, ∀ m ∈ xs, ∀ w ∈ half P (labels P xs r) b m, x ∉ w
    · obtain ⟨x, hx, no⟩ := c
      exact .inl (join (glue_absent A hx no))
    · refine .inr ⟨w, half P (labels P xs r) b, ⟨G.clean w List.mem_cons_self, A, fun m hm => ?_, fun m hm w hw x hx ne => ?_⟩,
        ⟨fun ⟨us, g⟩ => halves_glue hL h₃ g b r room, fun ⟨us, g⟩ => join g⟩⟩
      · have g := G.gives m hm
        have p := halves (P := P) (ls := labels P xs r) m
        cases b with
        | true => exact p.trans ((g.append_left _).trans List.perm_append_comm)
        | false => exact p.trans (g.append_right _)
      · refine Decidable.byContradiction fun nx => c ⟨x, hx, fun m' hm' w' hw' yx => nx ?_⟩
        have ne' : m' ≠ x := fun e => (A.over m' hm' w' hw' x yx).2 e.symm
        obtain ⟨hw, sw⟩ := List.mem_filter.mp hw
        obtain ⟨hw', sw'⟩ := List.mem_filter.mp hw'
        by_cases vx : Varies P xs x
        · have l : (x, turn P xs r x) ∈ labels P xs r := mem_labels.mpr ⟨⟨hx, vx⟩, rfl⟩
          rw [side_eq hL l hm ne hw] at sw
          rw [side_eq hL l hm' ne' hw'] at sw'
          have e : bit (x, turn P xs r x) w = bit (x, turn P xs r x) w' := (eq_of_beq sw).trans (eq_of_beq sw').symm
          exact (decide_eq_decide.mp (unturn e)).mpr yx
        · obtain ⟨v, hv, c⟩ := carry h hm' hm hw'
          exact absurd ⟨m, hm, ne, ⟨v, hv, (c x ne' ne).mpr yx⟩, w, hw, nx⟩ vx
  rcases cut pos₁ pos₀ sum with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
  · obtain ⟨p, q, g⟩ := glue_two (e ▸ part true) hn h₇
    obtain ⟨p', q', g'⟩ := glue_two (e' ▸ part false) hn h₇
    exact .inl ⟨_, glue_halves g g'⟩
  · exact three true e e'
  · exact three false e e'

end Cleap.Trace.Obs.FieldsEnv.Split
