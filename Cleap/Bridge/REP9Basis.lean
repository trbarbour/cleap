import Cleap.Bridge.REP9Demand
library_module bridge

/-!
# Cleap.Bridge.REP9Basis: which observations suffice when a client can demand a constructor (step REP9.3)

doc/TASK-LEAN-AFTER-476.md, REP9; doc/DESIGN.md D24, D33, Q22. The clients are **all programs** of the language with the
constructor test (`Cleap/Bridge/REP9Source.lean`) with one name for the value that they use. So are the two programs
that they are used with.

* **`sclients_iff`**, for every type: two closed programs agree under every client, with the value shared
  (`let x := □; t`) and with the program run at each use (`let code x := □; t`), if and only if they agree under the
  tests, one for each sequence of positions without repetitions. `stests` is the finite list of them.
* **`pair_tests_iff`**: for a pair type the outer constructor is needed in one test only, where it is demanded alone.
* **`five_iff`**: for a pair of bits five tests are left: the four of step REP5, and `seen`. None can be left out
  (`Cleap/Tests/REP9Independent.lean`).

The proof is that of step REP5 for the marked programs. What is new is that its tests are clients of the extended
language (`Pos.leaf`), and which of them say nothing new.
-/

namespace Cleap.Trace.Seen

open KicsLean Cleap.Trace.Obs

section Clients

variable {a : Ty} {e e' : STm [] a}

/-- The two programs agree under every test without repetitions. -/
def STested (e e' : STm [] a) : Prop :=
  ∀ (l : Pos a) (ls : List (Pos a)), (l :: ls).Nodup → SAgree (.letS e (stup l ls)) (.letS e' (stup l ls))

/-- **Related demands are agreement for the tests of step REP5.** -/
theorem agree_tup {e e' : Tm [] a} {l : Leaf a} {ls : List (Leaf a)} :
    Agree (.letS e (tup l ls)) (.letS e' (tup l ls)) ↔
      ∀ ks, LikeLog (placeOf e) (placeOf e') (demands (l :: ls) (root e) [] ks) (demands (l :: ls) (root e') [] ks) := by
  refine forall_congr' fun ks => ?_
  rw [← outcome_iff (tup_log e l ls ks) (tup_log e' l ls ks), outcome_map, outcome_map]
  exact ⟨congrArg _, mapOut_inj (flat_inj ls)⟩

theorem agree_stup {l : Pos a} {ls : List (Pos a)} : SAgree (.letS e (stup l ls)) (.letS e' (stup l ls)) ↔
    Agree (.letS (mark e) (tup l.leaf (ls.map Pos.leaf))) (.letS (mark e') (tup l.leaf (ls.map Pos.leaf))) := by
  rw [agree_asked, agree_tup]
  exact forall_congr' fun ks => asked_iff

/-- The tests of the marked programs are the tests of the programs. -/
theorem tested_mark : STested e e' ↔ Tested (mark e) (mark e') := by
  have inj : ∀ {l m : Pos a}, l.leaf = m.leaf → l = m := fun {l m} h => by
    rw [← l.of_leaf, h, m.of_leaf]
  have inj' : ∀ {l m : Leaf a.mark}, Pos.of a l = Pos.of a m → l = m := fun {l m} h => by
    rw [← Pos.leaf_of a l, h, Pos.leaf_of]
  constructor
  · intro h l ls hn
    have h := agree_stup.mp (h (Pos.of a l) (ls.map (Pos.of a)) (nodup_map (f := Pos.of a) inj' (l := l :: ls) hn))
    rw [Pos.leaf_of, List.map_map, show Pos.leaf ∘ Pos.of a = id from funext (Pos.leaf_of a), List.map_id] at h
    exact h
  · exact fun h l ls hn => agree_stup.mpr (h l.leaf (ls.map Pos.leaf) (nodup_map (f := Pos.leaf) inj (l := l :: ls) hn))
where
  nodup_map {α β : Type} {f : α → β} (hf : ∀ {x y}, f x = f y → x = y) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
    | [], _ => List.nodup_nil
    | x :: l, h => by
      obtain ⟨hx, h⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map hf h⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact hx (hf he ▸ hy)

/-- **Which observations suffice**, for every type: two closed programs agree under all the tests without repetitions if
and only if they agree under every client that can demand constructors, bits, or both, and go on: with the value shared,
and with the program run at each use. -/
theorem sclients_iff : STested e e' ↔
    (∀ {b : Ty} (t : STm [.shared a] b), SAgree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : STm [.code a] b), SAgree (.letN e t) (.letN e' t)) :=
  ⟨fun h => ⟨fun t => agree_mark.mpr (shared_clients (tested_mark.mp h) (mark t)),
    fun t => agree_mark.mpr (code_clients (tested_mark.mp h) (mark t))⟩, fun h _ _ _ => h.1 _⟩

/-- The tests, as a finite list of clients. -/
def stests (a : Ty) : List ((b : Ty) × STm [.shared a] b) :=
  (seqs (Pos.all a) (Pos.all a).length).filterMap fun
    | [] => none
    | l :: ls => some ⟨_, stup l ls⟩

theorem stested_tests : STested e e' ↔ ∀ t ∈ stests a, SAgree (.letS e t.2) (.letS e' t.2) := by
  constructor
  · intro h t ht
    obtain ⟨ls, hs, ht⟩ := List.mem_filterMap.mp ht
    cases ls with
    | nil => cases ht
    | cons l ls => cases ht; exact h l ls (nodup_of_mem_seqs hs)
  · intro h l ls hn
    refine h ⟨_, stup l ls⟩ (List.mem_filterMap.mpr ⟨l :: ls, mem_seqs Pos.mem_all hn ?_, rfl⟩)
    exact length_le_of_nodup hn fun x _ => x.mem_all

/-- **Finitely many clients decide every client.** -/
theorem stests_iff : (∀ t ∈ stests a, SAgree (.letS e t.2) (.letS e' t.2)) ↔
    (∀ {b : Ty} (t : STm [.shared a] b), SAgree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : STm [.code a] b), SAgree (.letN e t) (.letN e' t)) :=
  stested_tests.symm.trans sclients_iff

/-- To use a value once is to use the program itself: a client that is a consumer of step REP5, once it is marked. -/
theorem agree_once {b : Ty} (k : Client false a.mark b.mark) {t : STm [.shared a] b} {u u' : STm [] b}
    (ht : mark t = k.plug (.var .here)) (hu : mark u = k.plug (mark e)) (hu' : mark u' = k.plug (mark e')) :
    SAgree (.letS e t) (.letS e' t) ↔ SAgree u u' := by
  rw [agree_mark, agree_mark, hu, hu', ← agree_shared k (mark e) (mark e')]
  show Agree (.letS (mark e) (mark t)) (.letS (mark e') (mark t)) ↔ _
  rw [ht]

end Clients

/-! ## Pairs: the outer constructor -/

section Pairs

variable {a b : Ty} {e e' : STm [] (.pair a b)}

theorem leaf_outer {l : Pos (.pair a b)} : l.leaf = outer a b ↔ l = .con := by
  constructor
  · intro h
    rw [← l.of_leaf, h]
    rfl
  · rintro rfl; rfl

/-- The sequence without the outer constructor. -/
def inside (g : List (Pos (.pair a b))) : List (Pos (.pair a b)) := g.filter fun l => decide (l ≠ .con)

theorem fields_map : ∀ g : List (Pos (.pair a b)), fields (g.map Pos.leaf) = (inside g).map Pos.leaf
  | [] => rfl
  | l :: g => by
    show fields (l.leaf :: g.map Pos.leaf) = _
    by_cases h : l = .con
    · subst h
      refine (fields_outer _).trans ((fields_map g).trans ?_)
      rfl
    · rw [fields_other (fun h' => h (leaf_outer.mp h')), fields_map g]
      exact (congrArg (List.map Pos.leaf) (List.filter_cons_of_pos (p := fun l => decide (l ≠ .con))
        (decide_eq_true h))).symm

/-- **The outer constructor can be deleted from a sequence that demands something else too**, wherever it stands. What
the client without it sees determines what the client with it sees. -/
theorem asked_known (e : STm [] (.pair a b)) {l m : Pos (.pair a b)} {ls ms : List (Pos (.pair a b))}
    (h : inside (l :: ls) = m :: ms) (ks : List Bool) :
    asked e l ls ks = mapOut (fill ((l :: ls).map Pos.leaf)) (asked e m ms ks) := by
  have hf : fields ((l :: ls).map Pos.leaf) = (m :: ms).map Pos.leaf := by rw [fields_map, h]
  refine asked_of_demands e _ ?_
  rw [demands_fields (root_marked e) _ (by rw [hf]; exact List.cons_ne_nil _ _), hf]

/-- **For a pair type**: the constructor alone, and the sequences of positions inside it. -/
theorem pair_tests_iff : STested e e' ↔ SAgree (.seen e) (.seen e') ∧
    ∀ (l : Pos (.pair a b)) (ls : List (Pos (.pair a b))), (l :: ls).Nodup → .con ∉ l :: ls →
      SAgree (.letS e (stup l ls)) (.letS e' (stup l ls)) := by
  have hs : SAgree (.letS e (stup .con [])) (.letS e' (stup .con [])) ↔ SAgree (.seen e) (.seen e') :=
    agree_once (.fst .hole) rfl rfl rfl
  constructor
  · exact fun h => ⟨hs.mp (h .con [] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)), fun l ls hn _ => h l ls hn⟩
  · rintro ⟨h₀, h⟩ l ls hn
    cases hi : inside (l :: ls) with
    | nil =>
      have all : ∀ m ∈ l :: ls, m = .con := fun m hm => Decidable.byContradiction fun hc => by
        have : m ∈ inside (l :: ls) := List.mem_filter.mpr ⟨hm, decide_eq_true hc⟩
        rw [hi] at this
        cases this
      cases all l List.mem_cons_self
      cases ls with
      | nil => exact hs.mpr h₀
      | cons m ls =>
        cases all m (List.mem_cons_of_mem _ List.mem_cons_self)
        exact absurd List.mem_cons_self (List.nodup_cons.mp hn).1
    | cons m ms =>
      refine agree_asked.mpr fun ks => ?_
      rw [asked_known e hi, asked_known e' hi]
      refine congrArg _ (agree_asked.mp (h m ms ?_ ?_) ks)
      · rw [← hi]; exact hn.filter _
      · rw [← hi]
        exact fun hc => (of_decide_eq_true (List.mem_filter.mp hc).2) rfl

end Pairs

/-! ## A pair of bits -/

section Bits

abbrev Two : Ty := .pair .bit .bit
/-- The shared pair. -/
abbrev the : STm [.shared Two] Two := .var .here
/-- Both bits, the second one first. -/
def sbackward : STm [.shared Two] Two := .pair (.snd the) (.fst the)

/-- The bits of a marked pair of bits. -/
def three : Val Two.mark → List Bool
  | (c, v, w) => [c, v, w]

theorem three_inj {v w : Val Two.mark} (h : three v = three w) : v = w := by
  obtain ⟨c, v₁, v₂⟩ := v
  obtain ⟨d, w₁, w₂⟩ := w
  cases h
  rfl

/-- The whole of a value with one bit in front of two: the three demands in their order. -/
theorem whole_three {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} {x y : L (.pair .bit Two)}
    (h : SimVal N I (.pair .bit Two) x y) {D E : DecisionMap} (hI : I D E) (ks : List Bool) :
    (whole (.pair .bit Two) x D ks).bind (fun v D ks => .ok (three v) D ks) =
      demands [.fst .bit, .snd (.fst .bit), .snd (.snd .bit)] x D ks := by
  let p := sndL 0 (show Pair.L Bool.L (L Two) from x)
  have hp : SimVal N I Two p (sndL 0 (show Pair.L Bool.L (L Two) from y)) := h.snd 0
  rw [whole_pair x D ks (bind_not_bad (h (.fst .bit) D E hI ks).left)]
  rw [show whole .bit (fst.L 0 (show Pair.L (L .bit) (L Two) from x)) D ks = demand (.fst .bit) x D ks from
    demand_fst .bit 0 x D ks (h (.fst .bit) D E hI ks).left]
  show _ = (demand (.fst .bit) x D ks).bind _
  have h₀ := h (.fst .bit) D E hI ks
  revert h₀
  cases demand (.fst .bit) x D ks <;> cases demand (.fst .bit) y E ks <;> intro h₀ <;>
    first | exact h₀.elim | rfl | skip
  rename_i c D₁ ks₁ c' E₁ ks₁'
  have hI₁ := h₀.2.2
  show (((whole Two p D₁ ks₁).bind _).bind _) = ((demand (.snd (.fst .bit)) x D₁ ks₁).bind _).bind _
  have h₁ := hp (.fst .bit) D₁ E₁ hI₁ ks₁
  rw [whole_pair p D₁ ks₁ (bind_not_bad h₁.left)]
  rw [show whole .bit (fst.L 0 (show Pair.L (L .bit) (L .bit) from p)) D₁ ks₁ = demand (.fst .bit) p D₁ ks₁ from
    demand_fst .bit 0 p D₁ ks₁ h₁.left]
  rw [show demand (.fst .bit) p D₁ ks₁ = demand (.snd (.fst .bit)) x D₁ ks₁ from
    demand_snd (.fst .bit) 0 x D₁ ks₁ (h _ D₁ E₁ hI₁ ks₁).left] at h₁ ⊢
  revert h₁
  cases demand (.snd (.fst .bit)) x D₁ ks₁ <;>
    cases demand (.fst .bit) (sndL 0 (show Pair.L Bool.L (L Two) from y)) E₁ ks₁ <;> intro h₁ <;>
    first | exact h₁.elim | rfl | skip
  rename_i v D₂ ks₂ v' E₂ ks₂'
  have hI₂ := h₁.2.2
  have h₂ := hp (.snd .bit) D₂ E₂ hI₂ ks₂
  show (((whole .bit (sndL 0 (show Pair.L (L .bit) (L .bit) from p)) D₂ ks₂).bind _).bind _).bind _ =
    (((demand (.snd (.snd .bit)) x D₂ ks₂).bind _).bind _).bind _
  rw [show whole .bit (sndL 0 (show Pair.L (L .bit) (L .bit) from p)) D₂ ks₂ = demand (.snd .bit) p D₂ ks₂ from
    demand_snd .bit 0 p D₂ ks₂ h₂.left]
  rw [show demand (.snd .bit) p D₂ ks₂ = demand (.snd (.snd .bit)) x D₂ ks₂ from
    demand_snd (.snd .bit) 0 x D₂ ks₂ (h _ D₂ E₂ hI₂ ks₂).left]
  cases demand (.snd (.snd .bit)) x D₂ ks₂ <;> rfl

/-- The whole value: the constructor, the first bit, the second bit. -/
theorem whole_two (e : STm [] Two) (ks : List Bool) : mapWalk three (whole Two.mark (root (mark e)) [] ks) =
    demands ([.con, .fst .bit, .snd .bit].map Pos.leaf) (root (mark e)) [] ks :=
  whole_three (root_sim (mark e)) (beside_nil _) ks

/-- To ask for the whole pair is to ask for the first bit and then for the second. -/
theorem agree_whole {e e' : STm [] Two} :
    SAgree e e' ↔ SAgree (.letS e (stup (.fst .bit) [.snd .bit])) (.letS e' (stup (.fst .bit) [.snd .bit])) := by
  have h₃ : SAgree e e' ↔ ∀ ks, asked e .con [.fst .bit, .snd .bit] ks = asked e' .con [.fst .bit, .snd .bit] ks := by
    refine agree_mark.trans (forall_congr' fun ks => ?_)
    rw [asked_iff]
    show _ ↔ LikeLog _ _ (demands ([.con, .fst .bit, .snd .bit].map Pos.leaf) _ [] ks)
      (demands ([.con, .fst .bit, .snd .bit].map Pos.leaf) _ [] ks)
    rw [← whole_two, ← whole_two, ← outcome_iff (same_map three (run_log (mark e) 0 ks))
      (same_map three (run_log (mark e') 0 ks)), outcome_map, outcome_map]
    exact ⟨congrArg _, mapOut_inj three_inj⟩
  rw [h₃, agree_asked]
  refine forall_congr' fun ks => ?_
  have h : ∀ e : STm [] Two, asked e .con [.fst .bit, .snd .bit] ks =
      mapOut (false :: ·) (asked e (.fst .bit) [.snd .bit] ks) := fun e =>
    asked_of_demands e _ (demands_outer_first (root_marked e) _ _ [] ks)
  rw [h, h]
  exact ⟨mapOut_inj fun h => (List.cons.inj h).2, congrArg _⟩

/-- **Five tests for a pair of bits.** Two closed programs agree under every client that can demand the constructor of
the pair, its fields, or any sequence of them, with the pair shared or run at each use, if and only if they agree as
whole pairs, in each projection, in a demand of the constructor alone, and when a client that shares the pair asks for
the second bit before the first. -/
theorem five_iff {e e' : STm [] Two} :
    (SAgree e e' ∧ SAgree (.fst e) (.fst e') ∧ SAgree (.snd e) (.snd e') ∧ SAgree (.seen e) (.seen e') ∧
      SAgree (.letS e sbackward) (.letS e' sbackward)) ↔
    (∀ {b : Ty} (t : STm [.shared Two] b), SAgree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : STm [.code Two] b), SAgree (.letN e t) (.letN e' t)) := by
  have h₁ : SAgree (.letS e (stup (.fst .bit) [])) (.letS e' (stup (.fst .bit) [])) ↔ SAgree (.fst e) (.fst e') :=
    agree_once (.fst (.snd .hole)) rfl rfl rfl
  have h₂ : SAgree (.letS e (stup (.snd .bit) [])) (.letS e' (stup (.snd .bit) [])) ↔ SAgree (.snd e) (.snd e') :=
    agree_once (.snd (.snd .hole)) rfl rfl rfl
  rw [← sclients_iff, pair_tests_iff, agree_whole, ← h₁, ← h₂]
  constructor
  · rintro ⟨h₁₂, h₁, h₂, h₀, h₂₁⟩
    refine ⟨h₀, fun l ls hn hc => ?_⟩
    have one : ∀ m ∈ l :: ls, m = .fst .bit ∨ m = .snd .bit := fun
      | .con, hm => (hc hm).elim
      | .fst .bit, _ => .inl rfl
      | .snd .bit, _ => .inr rfl
    match l, ls, hn, one with
    | l, [], _, one =>
      rcases one l List.mem_cons_self with rfl | rfl
      · exact h₁
      · exact h₂
    | l, [m], hn, one =>
      have hm := one m (List.mem_cons_of_mem _ List.mem_cons_self)
      have hne : l ≠ m := fun h => (List.nodup_cons.mp hn).1 (h ▸ List.mem_cons_self)
      rcases one l List.mem_cons_self with rfl | rfl <;> rcases hm with rfl | rfl
      · exact (hne rfl).elim
      · exact h₁₂
      · exact h₂₁
      · exact (hne rfl).elim
    | l, m :: k :: ls, hn, one =>
      have hm := one m (List.mem_cons_of_mem _ List.mem_cons_self)
      have hk := one k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨hl, hn⟩ := List.nodup_cons.mp hn
      have hlm : l ≠ m := fun h => hl (h ▸ List.mem_cons_self)
      have hlk : l ≠ k := fun h => hl (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hmk : m ≠ k := fun h => (List.nodup_cons.mp hn).1 (h ▸ List.mem_cons_self)
      rcases one l List.mem_cons_self with rfl | rfl <;> rcases hm with rfl | rfl <;> rcases hk with rfl | rfl <;>
        first | exact (hlm rfl).elim | exact (hlk rfl).elim | exact (hmk rfl).elim
  · rintro ⟨h₀, h⟩
    exact ⟨h (.fst .bit) [.snd .bit] (by decide) (by decide), h (.fst .bit) [] (by decide) (by decide),
      h (.snd .bit) [] (by decide) (by decide), h₀, h (.snd .bit) [.fst .bit] (by decide) (by decide)⟩

end Bits

end Cleap.Trace.Seen
