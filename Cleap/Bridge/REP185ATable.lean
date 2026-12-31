import Cleap.Bridge.REP111Free
import Cleap.Bridge.REP151BOpen
import Cleap.Bridge.REP175Lists

/-!
# Cleap.Bridge.REP185ATable: tables without the empty tail, with some absent lists (step REP185A)

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md. A table of tails has the empty list and some absent lists as its extra
lists (`Extras`, step REP175). Without the empty tail, only the absent lists are left as extra lists: `Table`. It differs from step
REP110's `Lacks` only in that the empty tail isn't there.

* `of_extras`, `within`, `map`, `mirror`, `perm`, `congr`: such tables from others.
* **`fam`**: without absent lists it is one of step REP72's bijective tables (`Fam`).
* **`refuted_sound`**: the program of step REP151B searches these tables too. It uses nothing about the empty tail. Its proof is for `Lacks`, and
  here it is for `Table`, as step REP149 did for the program of step REP128. The program itself is imported.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open Bij Rest.Lists

variable {α : Type} [DecidableEq α]

/-- **A table without the empty tail**, and the lists that it lacks: a tail that such a list gives is given once more. -/
structure Table (ws gone : List (List α)) (xs : List α) : Prop where
  bare : [] ∉ ws
  distinct : ws.Nodup
  nodup : ∀ v ∈ ws, v.Nodup
  over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ xs
  absent : ∀ g ∈ gone, g ∉ ws
  quota : ∀ m ∈ xs, ∀ u : List α, u.Nodup → (∀ x ∈ u, x ∈ xs ∧ x ≠ m) → serving m u ws = 1 + serving m u gone

namespace Table

variable {ws gone : List (List α)} {xs ys : List α}

theorem serving_perm {m : α} {u : List α} {l l' : List (List α)} (p : l.Perm l') : serving m u l = serving m u l' := (p.filter _).length_eq

/-- **From a table whose extra lists are the empty one and absent ones.** -/
theorem of_extras {ss : List (List α)} (E : Rest.Lists.Extras ws xs ([] :: ss)) (hx : xs.Nodup) (ne : ∀ a ∈ ss, a ≠ []) : Table (ws.erase []) ss xs := by
  have f := perm_front E.empty
  have n := List.nodup_cons.mp (f.nodup_iff.mp E.distinct)
  have all {w : List α} (h : w ∈ ws.erase []) : w ∈ ws := f.mem_iff.mpr (.tail _ h)
  refine ⟨n.1, n.2, fun v h => E.surplus.nodup v (all h), fun v h => E.surplus.over v (all h), fun g h h' => E.absent g (.tail _ h) (ne g h) (all h'),
    fun m hm u hu hs => ?_⟩
  have one := (Extra.targets_nodup hx m).count (a := u)
  rw [ite_eq_left (Extra.mem_targets.mpr ⟨hu, hs⟩)] at one
  have c := (E.surplus.all m hm).count_eq u
  rw [List.count_append, one, ← Lacks.serving_count, ← Lacks.serving_count, serving_perm f] at c
  have cons (l : List (List α)) : serving m u ([] :: l) = serving m u [[]] + serving m u l := by
    unfold serving
    rw [show [] :: l = [[]] ++ l from rfl, List.filter_append, List.length_append]
  rw [cons, cons ss] at c
  omega

/-- **Fewer fields**, and only the lists with these fields. -/
theorem within (h : Table ws gone xs) (hs : ∀ y ∈ ys, y ∈ xs) : Table (keep ys ws) (keep ys gone) ys where
  bare n := h.bare (mem_keep.mp n).1
  distinct := h.distinct.sublist List.filter_sublist
  nodup v hv := h.nodup v (mem_keep.mp hv).1
  over v hv := (mem_keep.mp hv).2
  absent g hg hw := h.absent g (mem_keep.mp hg).1 (mem_keep.mp hw).1
  quota m hm u hu hi := by
    have key (l : List (List α)) : serving m u (keep ys l) = serving m u l := by
      unfold serving keep
      rw [List.filter_filter]
      refine congrArg _ (List.filter_congr fun v _ => ?_)
      by_cases e : without m v = u
      · rw [decide_eq_true e, Bool.true_and, List.all_eq_true]
        intro x hx
        by_cases c : x = m
        · exact decide_eq_true (c ▸ hm)
        · exact decide_eq_true (hi x (e ▸ mem_without.mpr ⟨hx, c⟩)).1
      · rw [decide_eq_false e, Bool.false_and]
    rw [key, key]
    exact h.quota m (hs m hm) u hu fun x hx => ⟨hs x (hi x hx).1, (hi x hx).2⟩

theorem congr (h : Table ws gone xs) (e : ∀ x, x ∈ xs ↔ x ∈ ys) : Table ws gone ys where
  bare := h.bare
  distinct := h.distinct
  nodup := h.nodup
  over v hv x hx := (e x).mp (h.over v hv x hx)
  absent := h.absent
  quota m hm u hu hs := h.quota m ((e m).mpr hm) u hu fun x hx => ⟨(e x).mpr (hs x hx).1, (hs x hx).2⟩

theorem perm {gone' : List (List α)} (h : Table ws gone xs) (p : gone.Perm gone') : Table ws gone' xs :=
  { h with
    absent := fun g hg => h.absent g (p.mem_iff.mpr hg)
    quota := fun m hm u hu hs => (h.quota m hm u hu hs).trans (congrArg _ (serving_perm p)) }

/-- **All tails read backwards.** -/
theorem mirror (h : Table ws gone xs) : Table (ws.map List.reverse) (gone.map List.reverse) xs where
  bare n := by
    obtain ⟨v, hv, e⟩ := List.mem_map.mp n
    exact h.bare (List.reverse_eq_nil_iff.mp e ▸ hv)
  distinct := nodup_map h.distinct fun _ _ _ _ e => List.reverse_inj.mp e
  nodup _ h' := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
    exact Bij.nodup_back.mpr (h.nodup v hv)
  over _ h' x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h'
    exact h.over v hv x (List.mem_reverse.mp hx)
  absent _ hg₀ hw := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent g hg (List.reverse_inj.mp e ▸ hv)
  quota m hm u hu hs := by
    rw [Lacks.serving_reverse, Lacks.serving_reverse]
    exact h.quota m hm u.reverse (Bij.nodup_back.mpr hu) fun x hx => hs x (List.mem_reverse.mp hx)

/-- **Other names for the fields.** -/
theorem map {β : Type} [DecidableEq β] {f : α → β} (hf : ∀ x y, f x = f y → x = y) (h : Table ws gone xs) :
    Table (ws.map (List.map f)) (gone.map (List.map f)) (xs.map f) where
  bare n := by
    obtain ⟨v, hv, e⟩ := List.mem_map.mp n
    exact h.bare (List.map_eq_nil_iff.mp e ▸ hv)
  distinct := nodup_map h.distinct fun _ _ _ _ e => List.map_inj_right (fun _ _ => hf _ _) |>.mp e
  nodup _ hv₀ := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    exact nodup_map (h.nodup v hv) fun x _ y _ => hf x y
  over _ hv₀ _ hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (h.over v hv y hy)
  absent _ hg₀ hw := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent g hg ((List.map_inj_right fun _ _ => hf _ _).mp e ▸ hv)
  quota _ hm₀ u hu hs := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
    obtain ⟨v, rfl⟩ : ∃ v : List α, v.map f = u := by
      clear hu
      induction u with
      | nil => exact ⟨[], rfl⟩
      | cons x u ih =>
        obtain ⟨v, rfl⟩ := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp (hs x List.mem_cons_self).1
        exact ⟨y :: v, rfl⟩
    rw [Lacks.serving_map hf, Lacks.serving_map hf]
    refine h.quota m hm v ((List.pairwise_map.mp hu).imp fun h e => h (congrArg f e)) fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := hs _ (List.mem_map_of_mem hx)
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h₁
    exact ⟨hf _ _ e ▸ hy, fun e => h₂ (congrArg f e)⟩

theorem each (h : Table ws gone xs) {m : α} (hm : m ∈ xs) {u : List α} (hu : u.Nodup) (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) :
    ∃ v ∈ ws, without m v = u := by
  have q := h.quota m hm u hu hs
  unfold serving at q
  match e : ws.filter fun v => decide (without m v = u) with
  | [] => rw [e, List.length_nil] at q; omega
  | v :: _ =>
    have := List.mem_filter.mp (e ▸ List.mem_cons_self : v ∈ ws.filter fun v => decide (without m v = u))
    exact ⟨v, this.1, of_decide_eq_true this.2⟩

/-- Some words of the table, each once, serve no demand more often than the table does. -/
theorem most (h : Table ws gone xs) {G : List (List α)} (hG : G.Nodup) (hs : ∀ v ∈ G, v ∈ ws) {m : α} (hm : m ∈ xs)
    {u : List α} (hu : u.Nodup) (hi : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) : serving m u G ≤ 1 + serving m u gone :=
  h.quota m hm u hu hi ▸ length_le_of_nodup (hG.sublist List.filter_sublist) fun x hx =>
    List.mem_filter.mpr ⟨hs x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩

/-- **Each field alone is a tail**, if no absent list has just this field. -/
theorem single (h : Table ws gone xs) {x : α} (hx : x ∈ xs) : [x] ∈ ws := by
  obtain ⟨w, hw, e⟩ := h.each hx (u := []) .nil fun _ h => nomatch h
  rcases put_in (h.nodup w hw) e with rfl | ⟨p, q, e', rfl⟩
  · exact (h.bare hw).elim
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
    exact hw

/-- **Without absent lists it is a bijective table.** -/
theorem fam (h : Table ws [] xs) : Fam xs (· ∈ ws) where
  word w hw := ⟨h.nodup w hw, h.over w hw⟩
  some m hm u hu hs := h.each hm hu hs
  one m hm w v hw hv e := by
    refine Decidable.byContradiction fun c => ?_
    have le := h.most (G := [w, v]) (List.nodup_cons.mpr ⟨fun h => c (List.mem_singleton.mp h), List.pairwise_singleton _ _⟩)
      (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hw) fun hx => List.mem_singleton.mp hx ▸ hv) hm
      (without_nodup (h.nodup v hv)) (without_over (h.over v hv))
    have two : serving m (without m v) [w, v] = 2 := by
      unfold serving
      rw [List.filter_cons, ite_eq_left (decide_eq_true e), List.filter_cons, ite_eq_left (decide_eq_true rfl)]; rfl
    rw [two] at le
    exact absurd (show 2 ≤ 1 + 0 from le) (by decide)
  none := h.bare

/-! ## The search -/

end Table

namespace Open.Several.Bare

open Absent (Word)
open Reuse (Setup Tree inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Learn (code_at)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

section
variable {Z : Setup} (G : Z.Good) {ws gs : List Word} (S : Table ws gs Z.xs) (hl : Z.xs.length ≤ Z.long)
  (hg : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs)

include G S hl in
theorem in_words {v : Word} (hv : v ∈ ws) : v ∈ Z.words := word_of G hl (S.nodup v hv) (S.over v hv)

include S in
/-- Different words that serve a demand: one of the lists serves it for each but the first. -/
theorem again {m : Nat} (hm : m ∈ Z.xs) {v : Word} (hv : v ∈ ws) {xs : List Word} (hn : (v :: xs).Nodup)
    (hx : ∀ x ∈ xs, x ∈ ws ∧ without m x = without m v) : xs.length ≤ serving m (without m v) gs := by
  have le := S.most hn (List.forall_mem_cons.mpr ⟨hv, fun x h => (hx x h).1⟩) hm (without_nodup (S.nodup v hv)) (without_over (S.over v hv))
  have all : serving m (without m v) (v :: xs) = (v :: xs).length := by
    unfold serving
    rw [List.filter_eq_self.mpr fun x h => decide_eq_true ?_]
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact (hx x h).2
  rw [all, List.length_cons] at le
  omega

include G S hl hg

theorem clash_sound {H : Word → Prop} {s f : Nat} {os₀ : List Nat} (h : Holds Z ws gs H s f os₀) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} : ∀ {l : List Nat}, (∀ m ∈ l, m ∈ Z.xs) → ∀ {os : List Nat}, Each Z os gs →
      ∃ os', clash s f (l.map fun m => (bit (code Z (m :: drop m v)), pick Z (set Z) (sets Z k) (m :: drop m v))) os = some os' ∧ Each Z os' gs
  | [], _, os, ho => ⟨os, rfl, ho⟩
  | m :: l, hm, os, ho => by
    have sub := fun m h => hm m (List.mem_cons_of_mem _ h)
    have hm := hm m List.mem_cons_self
    have mv := ask_of G hl (S.nodup v hv) (S.over v hv) hm
    have ih {os : List Nat} := clash_sound h hv new (k := k) sub (os := os)
    show ∃ os', (when% (Nat.beq (Nat.land s (bit (code Z (m :: drop m v)))) 0) (clash s f _ os)
      (Option.rec none (fun os => clash s f _ os) (need (when% (Nat.beq (Nat.land f (bit (code Z (m :: drop m v)))) 0) 1 2)
        (pick Z (set Z) (sets Z k) (m :: drop m v)) os)) : Option (List Nat)) = some os' ∧ _
    rw [drop_eq, code_eq, show sets Z k = Tree.build k (Z.words.map (set Z)) from rfl, pick_eq G mv, land_one, land_one]
    cases a : s.testBit (Z.code (m :: without m v)) with
    | false => exact ih ho
    | true =>
      have enough : (when% (!f.testBit (Z.code (m :: without m v))) 1 2 : Nat) ≤ serving m (without m v) gs := by
        cases b : f.testBit (Z.code (m :: without m v)) with
        | false =>
          obtain ⟨x, hx, e⟩ := (h.served m _ mv).mp a
          exact again S hm hv (xs := [x]) (List.nodup_cons.mpr ⟨fun i => new (List.mem_singleton.mp i ▸ hx), List.pairwise_singleton _ _⟩)
            fun y hy => List.mem_singleton.mp hy ▸ ⟨h.sub x hx, e⟩
        | true =>
          obtain ⟨x, y, hx, hy, ne, e, e'⟩ := (h.twice m _ mv).mp b
          refine again S hm hv (xs := [x, y]) (List.nodup_cons.mpr ⟨fun i => ?_, List.nodup_cons.mpr
            ⟨fun i => ne (List.mem_singleton.mp i), List.pairwise_singleton _ _⟩⟩) (List.forall_mem_cons.mpr ⟨⟨h.sub x hx, e⟩,
              List.forall_mem_cons.mpr ⟨⟨h.sub y hy, e'⟩, List.forall_mem_nil _⟩⟩)
          rcases List.mem_cons.mp i with i | i
          · exact new (i ▸ hx)
          · exact new (List.mem_singleton.mp i ▸ hy)
      obtain ⟨os', e, ho'⟩ := need_sound ho (fun g h => (hg g h).1) enough
      show ∃ os', (Option.rec none (fun os => clash s f _ os) (need _ (set Z (m :: without m v)) os) : Option (List Nat)) = some os' ∧ _
      rw [e]
      exact ih ho'

/-- **A new word of the table leaves each list in its set.** -/
theorem left_sound {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} : ∃ os', left Z.size s f os (entry Z k v) = some os' ∧ Each Z os' gs := by
  have mv := in_words G S hl hv
  obtain ⟨os₁, e₁, h₁⟩ := offs_sound (S := (entry Z k v).own) h.open_ fun g h' => by
    cases e : (entry Z k v).own.testBit (Z.code g) with
    | false => rfl
    | true =>
      obtain ⟨n, o⟩ := hg g h'
      exact (S.absent g h' (code_inj G (word_of G hl n o) mv ((bit_iff.mp e).trans code_eq) ▸ hv)).elim
  unfold left
  rw [e₁]
  have own : Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0 = true := land_zero.mpr fun b a c =>
    new ((h.known v mv).mp (by have e := shift_own.mp c; rw [code_eq] at e; exact e ▸ a))
  show ∃ os', (when% (Nat.beq (Nat.land s (entry Z k v).mask) 0) (some os₁) (when% (Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0)
    (clash s f (entry Z k v).asks os₁) none) : Option (List Nat)) = some os' ∧ _
  rw [own]
  cases Nat.beq (Nat.land s (entry Z k v).mask) 0 with
  | true => exact ⟨_, rfl, h₁⟩
  | false => exact clash_sound G S hl hg h hv new (fun _ h => h) h₁

omit hg in
theorem Holds.add {H : Word → Prop} {s f : Nat} {os os' : List Nat} (h : Holds Z ws gs H s f os) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    (ho : Each Z os' gs) {k : Nat} : Fits Z ws gs (Nat.lor s (entry Z k v).mask) (Nat.lor f (Nat.land s (entry Z k v).mask)) os' := by
  have mv := in_words G S hl hv
  have ask {m : Nat} {u : Word} (hd : m :: u ∈ Z.words) :
      (entry Z k v).mask.testBit (Z.code (m :: u)) = true ↔ without m v = u := by
    rw [mask_bit]
    constructor
    · rintro (e | ⟨m', hm', e⟩)
      · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G hd)).elim
      · obtain ⟨rfl, rfl⟩ := List.cons.inj (code_inj G hd (ask_of G hl (S.nodup v hv) (S.over v hv) hm') e)
        rfl
    · rintro rfl
      exact .inr ⟨m, (G.only _ hd).2.1 m List.mem_cons_self, rfl⟩
  refine ⟨fun x => H x ∨ x = v, fun x hx => hx.elim (h.sub x) (· ▸ hv), fun m u hd => ?_, fun m u hd => ?_, fun x hx => ?_, ho⟩
  · rw [lor_bit, h.served m u hd, ask hd]
    constructor
    · rintro (⟨x, hx, e⟩ | e)
      · exact ⟨x, .inl hx, e⟩
      · exact ⟨v, .inr rfl, e⟩
    · rintro ⟨x, hx | rfl, e⟩
      · exact .inl ⟨x, hx, e⟩
      · exact .inr e
  · rw [lor_bit, land_bit, h.twice m u hd, ask hd, h.served m u hd]
    constructor
    · rintro (⟨x, y, hx, hy, r⟩ | ⟨⟨x, hx, e'⟩, e⟩)
      · exact ⟨x, y, .inl hx, .inl hy, r⟩
      · exact ⟨x, v, .inl hx, .inr rfl, fun c => new (c ▸ hx), e', e⟩
    · rintro ⟨x, y, hx | rfl, hy | rfl, ne, e, e'⟩
      · exact .inl ⟨x, y, hx, hy, ne, e, e'⟩
      · exact .inr ⟨⟨x, hx, e⟩, e'⟩
      · exact .inr ⟨⟨y, hy, e'⟩, e⟩
      · exact (ne rfl).elim
  · rw [lor_bit, h.known x hx, mask_bit]
    refine or_congr Iff.rfl ⟨?_, fun e => .inl (by rw [e])⟩
    rintro (e | ⟨m', hm', e⟩)
    · exact code_inj G hx mv (Nat.add_left_cancel e)
    · exact (Nat.not_lt_of_le (Nat.le_add_right _ _) (e ▸ code_lt G (ask_of G hl (S.nodup v hv) (S.over v hv) hm'))).elim

theorem branch_new {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {v : Word} (hv : v ∈ ws) (new : ¬ H v)
    {k : Nat} {st : Stack} : ∀ {es : List Entry}, entry Z k v ∈ es → Stack.Has (Fits Z ws gs) (branch Z.size s f os es st)
  | e :: es, he => by
    show Stack.Has _ (Option.rec (branch Z.size s f os es st) (fun os' => .cons (Nat.lor s e.mask) (Nat.lor f (Nat.land s e.mask)) os'
      (branch Z.size s f os es st)) (left Z.size s f os e))
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨os', e, ho⟩ := left_sound G S hl hg h hv new (k := k)
      rw [e]
      exact .inl (Bare.Holds.add G S hl h hv new ho)
    · cases left Z.size s f os e with
      | none => exact branch_new h hv new he
      | some _ => exact .inr (branch_new h hv new he)

omit hg in
/-- A demand that an absent list serves has a word that isn't known, if it hasn't two known words. -/
theorem another {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {m : Nat} {u : Word} (hd : m :: u ∈ Z.words)
    (free : f.testBit (Z.code (m :: u)) = false) {g : Word} (hg : g ∈ gs) (e : without m g = u) : ∃ v ∈ ws, without m v = u ∧ ¬ H v := by
  obtain ⟨hn, hin, _⟩ := G.only _ hd
  obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
  have two : 2 ≤ serving m u ws := by
    rw [S.quota m (hin m List.mem_cons_self) u hu fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩]
    have : 0 < serving m u gs := List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, decide_eq_true e⟩)
    omega
  unfold serving at two
  have hn := S.distinct.sublist (List.filter_sublist (p := fun v => decide (without m v = u)))
  have mem {x : Word} (h : x ∈ ws.filter fun v => decide (without m v = u)) : x ∈ ws ∧ without m x = u :=
    ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  match l : ws.filter fun v => decide (without m v = u), two with
  | x :: y :: _, _ =>
    rw [l] at hn mem
    have hx := mem List.mem_cons_self
    have hy := mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have bits {v : Word} (hv : v ∈ ws) := h.known v (in_words G S hl hv)
    cases c : s.testBit (Z.size + Z.code x) with
    | false => exact ⟨x, hx.1, hx.2, fun h' => by rw [(bits hx.1).mpr h'] at c; cases c⟩
    | true =>
      cases c' : s.testBit (Z.size + Z.code y) with
      | false => exact ⟨y, hy.1, hy.2, fun h' => by rw [(bits hy.1).mpr h'] at c'; cases c'⟩
      | true =>
        have := (h.twice m u hd).mpr ⟨x, y, (bits hx.1).mp c, (bits hy.1).mp c',
          fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self), hx.2, hy.2⟩
        rw [free] at this; cases this

/-- **A step at a demand** loses no table. -/
theorem step_sound {H : Word → Prop} {s f : Nat} {os : List Nat} (h : Holds Z ws gs H s f os) {k n : Nat} {r : Row}
    (hr : (rows Z k).get n = some r) (real : Nat.beq r.one 0 = false) (free : Nat.beq (Nat.land f r.one) 0 = true) (t : Stack) :
    Stack.Has (Fits Z ws gs) (branch Z.size s f os r.words (rest s f os r t)) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (Tree.of_get hr)
  match d, hd with
  | [], _ => cases real
  | m :: u, hd =>
    obtain ⟨hn, hin, _⟩ := G.only _ hd
    obtain ⟨hmu, hu⟩ := List.nodup_cons.mp hn
    have hm : m ∈ Z.xs := hin m List.mem_cons_self
    have hs : ∀ x ∈ u, x ∈ Z.xs ∧ x ≠ m := fun x hx => ⟨hin x (List.mem_cons_of_mem _ hx), fun e => hmu (e ▸ hx)⟩
    rw [row_eq G hl hd] at free ⊢
    have free : f.testBit (Z.code (m :: u)) = false := by
      cases c : f.testBit (Z.code (m :: u)) with
      | false => rfl
      | true => exact (land_zero.mp free _ c (bit_iff.mpr rfl)).elim
    have he {v : Word} (hv : v ∈ ws) (e : without m v = u) : entry Z k v ∈ (u :: inserts m u).map (entry Z k) :=
      List.mem_map_of_mem (e ▸ mem_inserts (S.nodup v hv))
    by_cases some_ : ∃ g ∈ gs, without m g = u
    · obtain ⟨g, hg', e⟩ := some_
      obtain ⟨v, hv, e, new⟩ := another G S hl h hd free hg' e
      exact branch_new G S hl hg h hv new (he hv e)
    · cases c : s.testBit (Z.code (m :: u)) with
      | false =>
        obtain ⟨v, hv, rfl⟩ := S.each hm hu hs
        exact branch_new G S hl hg h hv (fun c' => by rw [(h.served m _ hd).mpr ⟨v, c', rfl⟩] at c; cases c) (he hv rfl)
      | true =>
        refine branch_old ?_
        obtain ⟨os', e, ho⟩ := offs_sound (S := set Z (m :: u)) h.open_ fun g h' => by
          cases b : (set Z (m :: u)).testBit (Z.code g) with
          | false => rfl
          | true =>
            obtain ⟨w, hw, e⟩ := set_bit.mp b
            have e := code_inj G (word_of G hl (hg g h').1 (hg g h').2) (word_of G hl (of_inserts hmu hu hw).1 fun x hx =>
              ((of_inserts hmu hu hw).2 x hx).elim (· ▸ hm) fun h => (hs x h).1) e
            exact (some_ ⟨g, h', e ▸ without_inserts hmu hw⟩).elim
        show Stack.Has _ (when% (Nat.beq (Nat.land s (bit (Z.code (m :: u)))) 0) t
          (Option.rec t (fun os => .cons s f os t) (offs (set Z (m :: u)) os)))
        rw [land_one, c, e]
        exact .inl ⟨H, h.sub, h.served, h.twice, h.known, ho⟩

/-- **The search loses no table**, whatever the certificate is. -/
theorem walk_sound {k : Nat} : ∀ {cs : List Nat} {st : Stack}, walk Z.size (get (rows Z k)) cs st = true → ¬ Stack.Has (Fits Z ws gs) st
  | [], .nil, _ => id
  | [], .cons .., h => nomatch h
  | _ :: _, .nil, h => nomatch h
  | c :: cs, .cons s f os t, h => by
    have ih {st : Stack} := walk_sound (k := k) (cs := cs) (st := st)
    replace h : (Option.rec (motive := fun _ => Bool) false (fun r => when% (Nat.beq r.one 0) false (when% (Nat.beq (Nat.land f r.one) 0)
      (walk Z.size (get (rows Z k)) cs (branch Z.size s f os r.words (rest s f os r t))) false)) (get (rows Z k) c) : Bool) = true := h
    rw [get_eq] at h
    intro hs
    cases e : (rows Z k).get c with
    | none => rw [e] at h; cases h
    | some r =>
      rw [e] at h
      replace h : (when% (Nat.beq r.one 0) false (when% (Nat.beq (Nat.land f r.one) 0) _ false) : Bool) = true := h
      cases c₁ : Nat.beq r.one 0 with
      | true => rw [c₁] at h; cases h
      | false =>
        cases c₂ : Nat.beq (Nat.land f r.one) 0 with
        | false => rw [c₁, c₂] at h; cases h
        | true =>
          rw [c₁, c₂] at h
          rcases hs with ⟨H, hs⟩ | hs
          · exact ih h (step_sound G S hl hg hs e c₁ c₂ t)
          · exact ih h (branch_old (rest_old hs))

theorem load_sound {k : Nat} {go : Nat → Nat → List Nat → Bool} (hgo : ∀ s f os, go s f os = true → ¬ Fits Z ws gs s f os) :
    ∀ {l : List Nat} {s f : Nat} {os : List Nat}, (∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws) →
      load Z.size (get (entries Z k)) go l s f os = true → ¬ Fits Z ws gs s f os
  | [], s, f, os, _, h => hgo s f os h
  | n :: l, s, f, os, hw, h => by
    have ih {s f : Nat} {os : List Nat} := load_sound (k := k) hgo (l := l) (s := s) (f := f) (os := os) fun v hv h =>
      hw v hv (List.mem_cons_of_mem _ h)
    replace h : (Option.rec (motive := fun _ => Bool) false (fun e =>
      when% (Nat.beq (Nat.land s (Nat.shiftLeft e.own Z.size)) 0) (Option.rec (motive := fun _ => Bool) true
        (fun os => load Z.size (get (entries Z k)) go l (Nat.lor s e.mask) (Nat.lor f (Nat.land s e.mask)) os) (left Z.size s f os e))
        (load Z.size (get (entries Z k)) go l s f os)) (get (entries Z k) n) : Bool) = true := h
    rw [get_eq] at h
    cases e : (entries Z k).get n with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      obtain ⟨v, hv, rfl, rfl⟩ : ∃ v ∈ Z.words, Z.code v = n ∧ entry Z k v = x := by
        have h := Tree.get_at e
        rw [List.getElem?_map] at h
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨v, List.mem_of_getElem? hv, code_at G hv, rfl⟩
      replace h : (when% (Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0) _ _ : Bool) = true := h
      cases c : Nat.beq (Nat.land s (Nat.shiftLeft (entry Z k v).own Z.size)) 0 with
      | false => rw [c] at h; exact ih h
      | true =>
        rw [c] at h
        rintro ⟨H, F⟩
        have new : ¬ H v := fun hv' => land_zero.mp c _ ((F.known v hv).mpr hv') (shift_own.mpr (by rw [code_eq]))
        have hw := hw v hv List.mem_cons_self
        obtain ⟨os', e, ho⟩ := left_sound G S hl hg F hw new (k := k)
        rw [e] at h
        exact ih h (Bare.Holds.add G S hl F hw new ho)

/-- **If the search ends, the table hasn't all of the words.** -/
theorem refuted_sound {k : Nat} {os l cs : List Nat} (h : refuted Z k os l cs = true) (ho : Each Z os gs) :
    ¬ ∀ v ∈ Z.words, Z.code v ∈ l → v ∈ ws := fun hw =>
  load_sound G S hl hg (fun _ _ _ h F => walk_sound G S hl hg (st := .cons _ _ _ .nil) h (.inl F)) hw h (start ho)

end

end Open.Several.Bare

end Cleap.Trace.Obs.FieldsEnv
