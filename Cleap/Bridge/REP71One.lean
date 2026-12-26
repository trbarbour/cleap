import Cleap.Bridge.REP68Any
import Cleap.Bridge.REP71Glue

/-!
# Cleap.Bridge.REP71One: a table with one tail too many has one extra list (step REP71)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. The least number of tails for the fields that are left is
`low`. It is attained only by the tight tables of step REP61. Here a table has one tail more. All statements count tails
as often as they are listed.

* `OneMore`: the condition of step REP46, one tail more than the least number, and tails without repetitions.
  `clean`, **`clean_oneMore`**: any table with that condition and size becomes such a one, by crossing out what tells
  nothing.
* **`surplus`**, `one_surplus`: without a field `m` each list over the others is there once, and one list once more.
  `surplus` finds it.
* `puts`, **`targets_count`**: erase `j` from all lists over the fields but `i`. Then a list `v` is there `|v| + 2`
  times: from `v` itself, and from `j` put in at each of its `|v| + 1` places. For `i` and `j` exchanged it is the same.
  So **`surplus_agree`**: the extra lists agree in pairs.
* **`extra`**, `extra_without`, `extra_only`: with four fields or more there is exactly one list `w` whose parts are the
  extra lists, and it is computed.
* **`erase_tight`**: if `w` is in the table and isn't empty, or is there twice, the table without it is tight.
  **`two_cases`**: so where no tight table exists, `w` is absent, or it is the empty tail.
* `tight_extra`: a tight table with any list `w` added has the extra list `w`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Extra

variable {α : Type} [DecidableEq α]

/-! ## Counting -/

/-- What isn't used up by a list without repetitions. -/
theorem cover_perm {β : Type} : ∀ {A L : List β}, A.Nodup → (∀ x ∈ A, x ∈ L) → ∃ R, L.Perm (A ++ R)
  | [], L, _, _ => ⟨L, .refl _⟩
  | a :: A, L, hn, h => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (h a List.mem_cons_self)
    obtain ⟨R, hR⟩ := cover_perm (L := p ++ q) hn fun x hx => by
      rcases List.mem_append.mp (h x (List.mem_cons_of_mem _ hx)) with hp | hq
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ ((List.mem_cons.mp hq).resolve_left fun e => ha (e ▸ hx))
    exact ⟨R, List.perm_middle.trans (hR.cons a)⟩

/-- To take a member out and put it in front is a rearrangement. The core library's proof uses choice. -/
theorem take_out {β : Type} [BEq β] [LawfulBEq β] {v : β} : ∀ {l : List β}, v ∈ l → l.Perm (v :: l.erase v)
  | x :: l, h => by
    rw [List.erase_cons]
    cases e : x == v with
    | true => rw [ite_eq_left rfl, eq_of_beq e]
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have h := (List.mem_cons.mp h).resolve_left (Ne.symm (beq_eq_false_iff_ne.mp e))
      exact ((take_out h).cons x).trans (.swap v x _)

/-- Two lists without repetitions and with the same members are rearrangements. -/
theorem same_perm {β : Type} {A L : List β} (hA : A.Nodup) (hL : L.Nodup) (h : ∀ x, x ∈ L ↔ x ∈ A) : L.Perm A := by
  obtain ⟨R, hR⟩ := cover_perm hA fun x => (h x).mpr
  match R, hR with
  | [], hR => rwa [List.append_nil] at hR
  | r :: R, hR =>
    have hd := hR.nodup_iff.mp hL
    have hr := (h r).mp (hR.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self))
    exact ((List.nodup_append.mp hd).2.2 r hr r List.mem_cons_self rfl).elim

/-- Two lists without repetitions and with the same members have the same length. -/
theorem same_length {β : Type} {A B : List β} (hA : A.Nodup) (hB : B.Nodup) (h : ∀ x, x ∈ A ↔ x ∈ B) :
    A.length = B.length :=
  (same_perm hB hA h).length_eq

/-- `j` put into a list, at each place. -/
def puts (j : α) : List α → List (List α)
  | [] => [[j]]
  | x :: v => (j :: x :: v) :: (puts j v).map (x :: ·)

omit [DecidableEq α] in
theorem puts_length (j : α) : ∀ v : List α, (puts j v).length = v.length + 1
  | [] => rfl
  | x :: v => by rw [puts, List.length_cons, List.length_map, puts_length j v, List.length_cons]

omit [DecidableEq α] in
theorem mem_puts {j : α} : ∀ {v w : List α}, w ∈ puts j v ↔ ∃ p q, v = p ++ q ∧ w = p ++ j :: q
  | [], w => by
    constructor
    · intro h; exact ⟨[], [], rfl, List.mem_singleton.mp h⟩
    · rintro ⟨p, q, e, rfl⟩
      match p, q, e with
      | [], [], _ => exact List.mem_cons_self
  | x :: v, w => by
    rw [puts, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨[], x :: v, rfl, rfl⟩
      · obtain ⟨p, q, rfl, rfl⟩ := mem_puts.mp hu
        exact ⟨x :: p, q, rfl, rfl⟩
    · rintro ⟨p, q, e, rfl⟩
      match p, e with
      | [], e => cases e; exact .inl rfl
      | y :: p, e => cases e; exact .inr ⟨_, mem_puts.mpr ⟨p, q, rfl, rfl⟩, rfl⟩

omit [DecidableEq α] in
theorem puts_nodup {j : α} : ∀ {v : List α}, j ∉ v → (puts j v).Nodup
  | [], _ => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  | x :: v, h => by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.pairwise_map.mpr
      ((puts_nodup fun hj => h (List.mem_cons_of_mem _ hj)).imp fun ne e => ne (List.cons.inj e).2)⟩
    obtain ⟨_, _, e⟩ := List.mem_map.mp hm
    exact h ((List.cons.inj e).1 ▸ List.mem_cons_self)

/-- The lists without repetitions over the other fields. -/
abbrev targets (xs : List α) (m : α) : List (List α) := seqs (without m xs) xs.length

theorem mem_targets {xs : List α} {m : α} {u : List α} :
    u ∈ targets xs m ↔ u.Nodup ∧ ∀ x ∈ u, x ∈ xs ∧ x ≠ m := by
  constructor
  · exact fun h => ⟨nodup_of_mem_seqs h, fun x hx => mem_without.mp (of_mem_seqs h x hx)⟩
  · exact fun ⟨hn, h⟩ => mem_seqs_of hn (fun x hx => mem_without.mpr (h x hx))
      (length_le_of_nodup hn fun x hx => (h x hx).1)

theorem targets_nodup {xs : List α} (hn : xs.Nodup) (m : α) : (targets xs m).Nodup :=
  seqs_nodup _ (hn.sublist List.filter_sublist)

/-- **A list `v` comes `|v| + 2` times**: from itself, and from `j` put in at `|v| + 1` places. -/
theorem targets_count {xs : List α} (hn : xs.Nodup) {i j : α} (hj : j ∈ xs) (ne : j ≠ i) {v : List α} (hv : v.Nodup)
    (hs : ∀ x ∈ v, x ∈ xs ∧ x ≠ i ∧ x ≠ j) : ((targets xs i).map (without j)).count v = v.length + 2 := by
  have hjv : j ∉ v := fun h => (hs j h).2.2 rfl
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  refine (same_length ((targets_nodup hn i).sublist List.filter_sublist) (B := v :: puts j v)
    (List.nodup_cons.mpr ⟨fun h => ?_, puts_nodup hjv⟩) fun u => ?_).trans (by rw [List.length_cons, puts_length])
  · obtain ⟨p, q, _, e⟩ := mem_puts.mp h
    exact hjv (e ▸ List.mem_append_right _ List.mem_cons_self)
  · rw [List.mem_filter, mem_targets, List.mem_cons, mem_puts]
    constructor
    · rintro ⟨⟨hu, _⟩, e⟩
      exact put_in hu (eq_of_beq e)
    · rintro (rfl | ⟨p, q, rfl, rfl⟩)
      · exact ⟨⟨hv, fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩⟩, beq_iff_eq.mpr (without_self hjv)⟩
      · have hp : j ∉ p := fun h => hjv (List.mem_append_left _ h)
        have hq : j ∉ q := fun h => hjv (List.mem_append_right _ h)
        refine ⟨⟨List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hjv, hv⟩), fun x hx => ?_⟩, beq_iff_eq.mpr ?_⟩
        · rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hx) with rfl | hx
          · exact ⟨hj, ne⟩
          · exact ⟨(hs x hx).1, (hs x hx).2.1⟩
        · show without j (p ++ j :: q) = p ++ q
          rw [without_append, without_same, without_self hp, without_self hq]

/-! ## One tail too many -/

/-- **A table with one tail more than the least number.** -/
structure OneMore (ws : List (List α)) (xs : List α) : Prop where
  passes : Passes ws (wanted xs) xs
  size : ws.length = low xs.length + 1
  nodup : ∀ w ∈ ws, w.Nodup
  over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ xs

/-- **The list that is there once more**, when `m` is erased from all tails: the first that comes twice. -/
def surplus (ws : List (List α)) (m : α) : List α :=
  let us := ws.map (without m)
  (us.find? fun u => decide (2 ≤ us.count u)).getD []

variable {ws : List (List α)} {xs : List α}

theorem targets_length (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) {m : α} (hm : m ∈ xs) :
    (targets xs m).length = low xs.length := by
  have len := without_length hn hm
  unfold targets
  rw [seqs_length (hn.sublist List.filter_sublist : (without m xs).Nodup) (len ▸ Nat.le_succ _)]
  generalize without m xs = r at len
  match hk : xs.length, h₂ with
  | k + 2, _ =>
    rw [hk] at len
    exact congrArg arrangements (Nat.succ.inj len)

/-- With one list left over, that list alone comes twice. -/
theorem twice_iff {L T : List (List α)} {s : List α} (hT : T.Nodup) (hs : s ∈ T) (h : L.Perm (s :: T)) (u : List α) :
    2 ≤ L.count u ↔ u = s := by
  rw [h.count_eq, List.count_cons]
  have one := List.nodup_iff_count.mp hT u
  by_cases e : s = u
  · subst e
    rw [beq_self_eq_true, ite_eq_left rfl]
    exact iff_of_true (Nat.succ_le_succ (List.count_pos_iff.mpr hs)) rfl
  · rw [beq_eq_false_iff_ne.mpr e, ite_eq_right Bool.false_ne_true]
    exact iff_of_false (fun h => absurd (Nat.le_trans h one) (by decide)) (Ne.symm e)

/-- If one list is left over, `surplus` finds it. -/
theorem surplus_eq {m : α} {T : List (List α)} {s : List α} (hT : T.Nodup) (hs : s ∈ T)
    (h : (ws.map (without m)).Perm (s :: T)) : surplus ws m = s := by
  have two : ∀ u, decide (2 ≤ (ws.map (without m)).count u) = true ↔ u = s := fun u =>
    decide_eq_true_iff.trans (twice_iff hT hs h u)
  unfold surplus
  show (List.find? _ _).getD [] = s
  cases hf : (ws.map (without m)).find? fun u => decide (2 ≤ (ws.map (without m)).count u) with
  | none => exact absurd ((two s).mpr rfl) (List.find?_eq_none.mp hf s (h.mem_iff.mpr List.mem_cons_self))
  | some u =>
    have := List.find?_some hf
    exact (two u).mp this

/-- **Exactly one list is there once more.** The others over the fields but `m` are there once each. -/
theorem OneMore.one_surplus (h : OneMore ws xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) {m : α} (hm : m ∈ xs) :
    (ws.map (without m)).Perm (surplus ws m :: targets xs m) ∧ surplus ws m ∈ targets xs m := by
  obtain ⟨R, hR⟩ := cover_perm (targets_nodup hn m) (h.passes.onto hn hm)
  have len := hR.length_eq
  rw [List.length_map, h.size, List.length_append, targets_length hn h₂ hm] at len
  match R, Nat.add_left_cancel len with
  | [s], _ =>
    have hp := hR.trans List.perm_append_comm
    have hs : s ∈ targets xs m := by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr List.mem_cons_self)
      exact mem_targets.mpr ⟨(h.nodup w hw).sublist List.filter_sublist, fun x hx =>
        ⟨h.over w hw x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩
    have e := surplus_eq (targets_nodup hn m) hs hp
    exact ⟨e ▸ hp, e ▸ hs⟩

/-- Without two fields, each list is there `|v| + 2` times, and the extra one once more. -/
theorem OneMore.count_two (h : OneMore ws xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) {i j : α} (hi : i ∈ xs) (hj : j ∈ xs)
    (ne : j ≠ i) {v : List α} (hv : v.Nodup) (hs : ∀ x ∈ v, x ∈ xs ∧ x ≠ i ∧ x ≠ j) :
    ((ws.map (without i)).map (without j)).count v =
      v.length + 2 + if without j (surplus ws i) = v then 1 else 0 := by
  rw [((h.one_surplus hn h₂ hi).1.map (without j)).count_eq, List.map_cons, List.count_cons,
    targets_count hn hj ne hv hs]
  by_cases e : without j (surplus ws i) = v
  · rw [ite_eq_left e, ite_eq_left (beq_iff_eq.mpr e)]
  · rw [ite_eq_right e, ite_eq_right fun h => e (eq_of_beq h)]

/-- **The extra lists agree**: that for `i` without `j` is that for `j` without `i`. -/
theorem OneMore.surplus_agree (h : OneMore ws xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) : Parts (surplus ws) xs where
  nodup _ hm := (mem_targets.mp (h.one_surplus hn h₂ hm).2).1
  over _ hm := (mem_targets.mp (h.one_surplus hn h₂ hm).2).2
  agree i hi j hj ne := by
    have ⟨hd, hs⟩ := mem_targets.mp (h.one_surplus hn h₂ hi).2
    have hv : (without j (surplus ws i)).Nodup := hd.sublist List.filter_sublist
    have hv' : ∀ x ∈ without j (surplus ws i), x ∈ xs ∧ x ≠ i ∧ x ≠ j := fun x hx =>
      have hx := mem_without.mp hx
      ⟨(hs x hx.1).1, (hs x hx.1).2, hx.2⟩
    have a := h.count_two hn h₂ hi hj ne.symm hv hv'
    have b := h.count_two hn h₂ hj hi ne hv fun x hx => ⟨(hv' x hx).1, (hv' x hx).2.2, (hv' x hx).2.1⟩
    have c : (ws.map (without i)).map (without j) = (ws.map (without j)).map (without i) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun w _ => without_comm j i w
    rw [c, b, ite_eq_left rfl] at a
    by_cases e : without i (surplus ws j) = without j (surplus ws i)
    · exact e.symm
    · rw [ite_eq_right e] at a
      exact absurd (Nat.add_left_cancel a) (by decide)

/-! ## The extra list -/

/-- **The extra list of a table**, computed from what is left over without each field. -/
def extra (ws : List (List α)) (xs : List α) : List α := glue (surplus ws) xs

/-- **Its parts are the extra lists**, and it has no repetitions and only the fields. -/
theorem OneMore.extra_without (h : OneMore ws xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) :
    (∀ m ∈ xs, without m (extra ws xs) = surplus ws m) ∧ (extra ws xs).Nodup ∧ ∀ x ∈ extra ws xs, x ∈ xs :=
  have p := h.surplus_agree hn (Nat.le_trans (by decide) h₄)
  ⟨glue_fits hn h₄ p, glue_nodup hn h₄ p⟩

/-- **So one list `w` accounts for the whole surplus**, for every field, and no other list does. -/
theorem OneMore.extra_only (h : OneMore ws xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (w : List α) :
    (∀ m ∈ xs, (ws.map (without m)).Perm (without m w :: targets xs m)) ↔ w = extra ws xs := by
  have h₂ : 2 ≤ xs.length := Nat.le_trans (by decide) h₄
  have he := (h.extra_without hn h₄).1
  constructor
  · intro hw
    refine parts_unique hn (Nat.le_of_succ_le h₄) fun m hm => ?_
    rw [he m hm]
    have a := (hw m hm).count_eq (without m w)
    rw [(h.one_surplus hn h₂ hm).1.count_eq, List.count_cons, List.count_cons, beq_self_eq_true, ite_eq_left rfl] at a
    by_cases e : surplus ws m = without m w
    · exact e.symm
    · rw [ite_eq_right fun h => e (eq_of_beq h)] at a
      exact absurd (Nat.add_left_cancel a) (by decide)
  · rintro rfl m hm
    rw [he m hm]
    exact (h.one_surplus hn h₂ hm).1

/-! ## What is left to look for -/

theorem distinct_of_map {β γ : Type} {f : β → γ} {l : List β} (h : (l.map f).Nodup) : l.Nodup :=
  (List.pairwise_map.mp h).imp fun h e => h (congrArg f e)

/-- If the values of a function on a list differ, it takes no two members to one. -/
theorem once_of_map {β γ : Type} {f : β → γ} : ∀ {l : List β}, (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | z :: l, h, x, hx, y, hy, e => by
    obtain ⟨hz, h⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · exact hx.trans hy.symm
    · exact (hz (hx ▸ e ▸ List.mem_map_of_mem hy)).elim
    · exact (hz (hy ▸ e ▸ List.mem_map_of_mem hx)).elim
    · exact once_of_map h x hx y hy e

/-- **Without the extra list the table is tight**, if the list is in it and the empty tail stays. -/
theorem OneMore.erase_tight (h : OneMore ws xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (hw : extra ws xs ∈ ws)
    (ho : [] ∈ ws.erase (extra ws xs)) : Tight (ws.erase (extra ws xs)) xs := by
  have hp : ∀ m ∈ xs, ((ws.erase (extra ws xs)).map (without m)).Perm (targets xs m) := fun m hm =>
    List.Perm.cons_inv (((take_out hw).map (without m)).symm.trans
      ((h.extra_only hn h₄ _).mpr rfl m hm))
  have hd : ∀ m ∈ xs, ((ws.erase (extra ws xs)).map (without m)).Nodup := fun m hm =>
    (hp m hm).nodup_iff.mpr (targets_nodup hn m)
  obtain ⟨m₀, _, hm₀, _, _⟩ := two_of hn (Nat.le_trans (by decide) h₄)
  refine ⟨ho, distinct_of_map (hd m₀ hm₀), fun w hw => h.nodup w (List.mem_of_mem_erase hw),
    fun w hw => h.over w (List.mem_of_mem_erase hw), fun m hm u hu hs => ?_, fun m hm w hw v hv e => ?_⟩
  · exact List.mem_map.mp ((hp m hm).mem_iff.mpr (mem_targets.mpr ⟨hu, hs⟩))
  · exact once_of_map (hd m hm) w hw v hv e

theorem mem_erase_twice {v : List α} (hv : 2 ≤ ws.count v) : v ∈ ws ∧ v ∈ ws.erase v :=
  have h : v ∈ ws := List.count_pos_iff.mp (Nat.lt_of_succ_lt hv)
  ⟨h, List.count_pos_iff.mp (by
    rw [(take_out h).count_eq, List.count_cons_self] at hv
    exact Nat.le_of_succ_le_succ hv)⟩

/-- A member stays when another is taken out. -/
theorem stays {v u : List α} (hv : v ∈ ws) (hu : u ∈ ws) (ne : u ≠ v) : u ∈ ws.erase v :=
  (List.mem_cons.mp ((take_out hv).mem_iff.mp hu)).resolve_left ne

/-- A tail that is listed twice is the extra list. -/
theorem OneMore.extra_twice (h : OneMore ws xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) {v : List α}
    (hv : 2 ≤ ws.count v) : v = extra ws xs := by
  refine parts_unique hn (Nat.le_of_succ_le h₄) fun m hm => ?_
  obtain ⟨hp, hs⟩ := h.one_surplus hn (Nat.le_trans (by decide) h₄) hm
  rw [(h.extra_without hn h₄).1 m hm]
  refine (twice_iff (targets_nodup hn m) hs hp _).mp ?_
  obtain ⟨h₁, h₂⟩ := mem_erase_twice hv
  rw [(((take_out h₁).trans ((take_out h₂).cons v)).map (without m)).count_eq, List.map_cons,
    List.map_cons, List.count_cons_self, List.count_cons_self]
  exact Nat.le_add_left ..

/-- **Where there is no tight table, two cases are left**: the extra list is absent, or it is the empty tail. No tail is
listed twice then. -/
theorem OneMore.two_cases (h : OneMore ws xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) (no : ∀ vs, ¬ Tight vs xs) :
    (extra ws xs ∉ ws ∨ extra ws xs = []) ∧ ws.Nodup := by
  constructor
  · by_cases hw : extra ws xs ∈ ws
    · refine .inr (Decidable.byContradiction fun ne => no _ (h.erase_tight hn h₄ hw ?_))
      exact stays hw h.passes.1 (Ne.symm ne)
    · exact .inl hw
  · refine List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun hv => ?_
    have e := h.extra_twice hn h₄ hv
    obtain ⟨hw, hc⟩ := mem_erase_twice hv
    refine no _ (h.erase_tight hn h₄ (e ▸ hw) ?_)
    rw [← e]
    by_cases ho : v = []
    · exact ho ▸ hc
    · exact stays hw h.passes.1 (Ne.symm ho)

/-! ## Tables with a given extra list -/

/-- **A tight table with any list `w` added** has one tail too many, and its extra list is `w`. -/
theorem tight_extra (ht : Tight ws xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length) {w : List α} (hw : w.Nodup)
    (hs : ∀ x ∈ w, x ∈ xs) : OneMore (w :: ws) xs ∧ extra (w :: ws) xs = w := by
  have h₂ : 2 ≤ xs.length := Nat.le_trans (by decide) h₄
  obtain ⟨hp, hl⟩ := (tight_iff hn h₂).mp ht
  have h : OneMore (w :: ws) xs := by
    refine ⟨hp.mono fun _ => List.mem_cons_of_mem _, congrArg (· + 1) (Nat.le_antisymm hl (hp.length hn)), ?_, ?_⟩
    · exact fun v hv => (List.mem_cons.mp hv).elim (· ▸ hw) (ht.nodup v)
    · exact fun v hv => (List.mem_cons.mp hv).elim (· ▸ hs) (ht.over v)
  refine ⟨h, ((h.extra_only hn h₄ w).mp fun m hm => ?_).symm⟩
  refine List.Perm.cons _ (same_perm (targets_nodup hn m) (nodup_map ht.distinct (ht.once m hm)) fun u => ?_)
  rw [mem_targets, List.mem_map]
  exact ⟨fun ⟨v, hv, e⟩ => e ▸ ⟨(ht.nodup v hv).sublist List.filter_sublist, fun x hx =>
    ⟨ht.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩, fun ⟨hu, hs⟩ => ht.each m hm u hu hs⟩

/-! ## Any tails -/

/-- A tail without what tells nothing: names that are no fields, and fields that it has before. -/
def clean (xs : List α) (w : List α) : List α := fresh [] (w.filter fun x => decide (x ∈ xs))

theorem fresh_congr : ∀ {t a b : List α}, (∀ x ∈ t, x ∈ a ↔ x ∈ b) → fresh a t = fresh b t
  | [], _, _, _ => rfl
  | x :: t, a, b, h => by
    have hx := h x List.mem_cons_self
    have ht : ∀ y ∈ t, y ∈ a ↔ y ∈ b := fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold fresh
    by_cases e : x ∈ a
    · rw [ite_eq_left e, ite_eq_left (hx.mp e), fresh_congr ht]
    · rw [ite_eq_right e, ite_eq_right fun h => e (hx.mpr h), fresh_congr (a := x :: a) (b := x :: b) fun y hy => by
        rw [List.mem_cons, List.mem_cons, ht y hy]]

theorem fresh_without (m : α) : ∀ t seen : List α, without m (fresh seen t) = fresh seen (without m t)
  | [], _ => rfl
  | x :: t, seen => by
    have step : ∀ t, fresh seen (x :: t) = if x ∈ seen then fresh seen t else x :: fresh (x :: seen) t := fun _ => rfl
    by_cases e : x = m
    · subst e
      rw [without_same, step]
      by_cases h : x ∈ seen
      · rw [ite_eq_left h, fresh_without]
      · rw [ite_eq_right h, without_same, fresh_without]
        exact fresh_congr fun y hy =>
          ⟨fun h => (List.mem_cons.mp h).resolve_left (mem_without.mp hy).2, List.mem_cons_of_mem _⟩
    · rw [without_other e, step, step]
      by_cases h : x ∈ seen
      · rw [ite_eq_left h, ite_eq_left h, fresh_without]
      · rw [ite_eq_right h, ite_eq_right h, without_other e, fresh_without]

theorem clean_without (xs : List α) (m : α) (w : List α) : without m (clean xs w) = clean xs (without m w) := by
  unfold clean
  rw [fresh_without]
  unfold without
  rw [List.filter_filter, List.filter_filter]
  exact congrArg _ (List.filter_congr fun x _ => Bool.and_comm ..)

theorem clean_self {xs w : List α} (hw : w.Nodup) (hs : ∀ x ∈ w, x ∈ xs) : clean xs w = w := by
  unfold clean
  rw [List.filter_eq_self.mpr fun x hx => decide_eq_true (hs x hx)]
  exact fresh_self hw fun _ _ => List.not_mem_nil

theorem mem_clean {xs w : List α} {x : α} : x ∈ clean xs w ↔ x ∈ w ∧ x ∈ xs := by
  unfold clean
  rw [mem_fresh, List.mem_filter, decide_eq_true_iff]
  exact and_iff_left List.not_mem_nil

/-- **Any table with one tail too many**, cleaned, is one with tails without repetitions. -/
theorem clean_oneMore (h : Passes ws (wanted xs) xs) (hl : ws.length = low xs.length + 1) :
    OneMore (ws.map (clean xs)) xs where
  passes := by
    refine ⟨List.mem_map.mpr ⟨[], h.1, rfl⟩, fun m hm t ht => ?_⟩
    have ht' := (List.mem_filter.mp ht).1
    obtain ⟨⟨w, hw, e⟩, hh⟩ := h.2 m hm t ht
    refine ⟨⟨clean xs w, List.mem_map_of_mem hw, ?_⟩, fun hmt => ?_⟩
    · rw [clean_without, e, ← clean_without, clean_self (nodup_of_mem_seqs ht') (of_mem_seqs ht')]
    · obtain ⟨v, hv, hmv⟩ := hh hmt
      exact ⟨clean xs v, List.mem_map_of_mem hv, mem_clean.mpr ⟨hmv, hm⟩⟩
  size := (List.length_map _).trans hl
  nodup w hw := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact fresh_nodup _ _
  over w hw x hx := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact (mem_clean.mp hx).2

end Cleap.Trace.Obs.FieldsEnv.Extra
