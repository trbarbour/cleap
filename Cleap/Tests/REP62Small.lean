import Cleap.Bridge.REP62Search

/-!
# Cleap.Tests.REP62Small: the tables for three, four and five letters, and controls (step REP62)

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP62.md. The letters are `0`, `1`, `2` and so on.

* **`three`**: the only normalized tight table for three letters is the empty word, the three increasing pairs and the
  decreasing triple.
* **`found_four`, `found_five`**: the search finds 3 tables for four letters and 21 for five, no two the same. By
  `search_exact` these are all of them.
* Controls. `lost`: a certificate with any entry left out never gives fewer tables. It fails, or gives the same. `served`,
  `early`: a demand that is served and a table with an open demand are refused. `repeated`: a table with a further word
  isn't tight. `collision`: nor is one with as many words of each length as a tight table, and two words that are the same
  without a letter. `reversed`: the assumption about the pairs is needed.
-/

namespace Cleap.Tests.REP62Small

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Search

/-! ## What is checked about the states that come out -/

/-- Whether the table of a state has a word. -/
def has (S : Setup) (s : Nat) (w : List Nat) : Bool := s.testBit (S.size + S.code w)

/-- Whether two states have different tables. -/
def differ (S : Setup) (s t : Nat) : Bool := S.words.any fun w => has S s w != has S t w

/-- Whether each two of them have. -/
def allDiffer (S : Setup) : List Nat → Bool
  | [] => true
  | s :: ss => ss.all (differ S s) && allDiffer S ss

/-- The search ends with `n` different tables, and each passes the test `p`. -/
def finds (S : Setup) (d n : Nat) (p : Nat → Bool) (cert : List Nat) : Bool :=
  match search S d cert with
  | none => false
  | some sols => Nat.beq sols.length n && sols.all p && allDiffer S sols

theorem finds_iff {S : Setup} {d n : Nat} {p : Nat → Bool} {cert : List Nat} (h : finds S d n p cert = true) :
    ∃ sols, search S d cert = some sols ∧ sols.length = n ∧ (∀ s ∈ sols, p s = true) ∧ allDiffer S sols = true := by
  unfold finds at h
  cases e : search S d cert with
  | none => rw [e] at h; cases h
  | some sols =>
    rw [e] at h
    obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨sols, rfl, Nat.eq_of_beq_eq_true h₁, List.all_eq_true.mp h₂, h₃⟩

/-! ## Three letters -/

/-- The setup. -/
def S₃ : Setup := setup 3 [5, 2, 1] 16

theorem good₃ : S₃.Good := setup_good (by decide) (by decide +kernel)

/-- The table. -/
def table₃ : List (List Nat) := [[], [0, 1], [0, 2], [1, 2], [2, 1, 0]]

theorem found_three : finds S₃ 5 1 (fun s => S₃.words.all fun w => has S₃ s w == table₃.contains w)
    (read [
  0x100600a000]) = true := by decide +kernel

/-- **The only table for three letters.** -/
theorem three (F : List Nat → Prop) : (Tight (List.range 3) F ∧ Normal (List.range 3) F) ↔ ∀ w, F w ↔ w ∈ table₃ := by
  obtain ⟨sols, h, len, hp, _⟩ := finds_iff found_three
  have key : ∀ s ∈ sols, ∀ w, (w ∈ S₃.words ∧ Holds S₃ s w) ↔ w ∈ table₃ := fun s hs w => by
    have hw : w ∈ table₃ → w ∈ S₃.words := (by decide +kernel : ∀ w ∈ table₃, w ∈ S₃.words) w
    have he : w ∈ S₃.words → (Holds S₃ s w ↔ w ∈ table₃) := fun hw => by
      have := eq_of_beq (List.all_eq_true.mp (hp s hs) w hw)
      unfold has at this
      unfold Holds
      rw [this, List.contains_iff_mem]
    exact ⟨fun h => (he h.1).mp h.2, fun h => ⟨hw h, (he (hw h)).mpr h⟩⟩
  refine (search_exact good₃ (nodup_range 3) h F).trans ⟨fun ⟨s, hs, e⟩ w => (e w).trans (key s hs w), fun e => ?_⟩
  match sols, len with
  | s :: _, _ => exact ⟨s, List.mem_cons_self, fun w => (e w).trans (key s List.mem_cons_self w).symm⟩

/-! ## Four and five -/

/-- The setup for four letters. -/
def S₄ : Setup := setup 4 [16, 5, 2, 1] 65

theorem good₄ : S₄.Good := setup_good (by decide) (by decide +kernel)

/-- The certificate for four letters, from `scripts/rep62/certificate.rs`. -/
def cert₄ : List Nat := read [
  0x101101801d02d02f00e01e02e03603b00002b006009019000014000]

/-- **Three tables for four letters.** By `search_exact` there is no other. -/
theorem found_four : finds S₄ 7 3 (fun _ => true) cert₄ = true := by decide +kernel

/-- The setup for five letters. -/
def S₅ : Setup := setup 5 [65, 16, 5, 2, 1] 326

theorem good₅ : S₅.Good := setup_good (by decide) (by decide +kernel)

/-- The certificate for five letters. -/
def cert₅ : List Nat := read [
  0x10420540640740a50aa0b50ba0f60fb1000240650a60cc0dc0cd02609c06f0e10d100605f0a00901140700b00b20310e90ea01b0b00f1,
  0x10d300f0bd0fe12413403100c01c0210ea12b00713b02a03a1400050970d81190e80a70b70990000870c81090ed0ac0bc0890000cf110,
  0x10170250350050970d80e81290890ac1450bc1390000870c80ed12e0990a71430b713e00002702c11512513502a0ac0c11020fd00505d,
  0x10df01c0cf00c0ca0ed0000460870c80150ef0ea0da0000d40e40f407d03a06d02a0fa13b0c10ef0bc12b10b0170890ac09700007c076,
  0x101f0f302f0610cf02112513508e02509d0050970d80e81290890ac1450bc1390000870c80ed12e0990a71430b713e00005b0a80e9070,
  0x10f90601340210fe0310560ea12b0ee0d806613b00711b07810902a03a06c0ad03f09e0000dd0b60e203f13200b0560e90f71291320d9,
  0x10f911906c12402a00b0670d90060570980a71340fe0ee01a0e40f702c0660d80b600701105d0910580e80621040f21140930f902f072,
  0x10ff0fa0000700fd10200008c1220f713412905d12a0160b60800c113903702b1140260160e90f71291340260160ee1220f70ef005129,
  0x106b09b0090760f10200970e10bc07c0bd0a111912905110e11d0980b61190780d911a12b0510450350150a20990770e10ea10d05f0b6,
  0x109801c0780ee0fe0600a10ef0070620a302c0b107004b0a70a802e01405512911003a09101a08c09c00c0c302500004510e12b015087,
  0x103c0930be0ac02700a0000dd02e06701c0b105f0a00160660ee0fe02f0780900c102a11508d0a30df08013e02504b08c0c31040cf110,
  0x105013000c1290000b20ed0b30b20f313412902e04c0191240e30150cf04b08705f0b61280c80660a804f0dd06011e07811310e0700e4,
  0x10370210c30f41020000c10f210400007c03b0b80f90770e10750a00f30611140bc13201007800e05d0a303c0971300ed0070d40c30ff,
  0x109c0f20460580911290a70e802511002e0cf11309d00007c0bd0fe03b0b80f91241341140a11320510f71221121230fa0750a0052037,
  0x10b710b0d40f200e0d81300e403c0140550050460c814302c0ed0cd0ea00003b0341140c803b0b80f90360770f70780140451140bc132,
  0x111200f1220fd0340750b60bd0fe1240da0cf10d11d1330e81340df0050970d800c04d0ca05d0ef0ea1040000870c80150560ed0720e4,
  0x10d40f40000b80781320b6133]

/-- **Twenty-one tables for five letters.** -/
theorem found_five : finds S₅ 9 21 (fun _ => true) cert₅ = true := by decide +kernel

/-! ## Controls -/

/-- **A lost branch**: a certificate without any one of its entries fails, or gives all three tables. -/
theorem lost : ∀ i < 18, (search S₄ 7 (cert₄.eraseIdx i) = none ∨ finds S₄ 7 3 (fun _ => true) (cert₄.eraseIdx i) = true) := by
  decide +kernel

/-- It does fail if the last table is left out, or everything after the first. -/
theorem lost_end : cert₄.length = 18 ∧ search S₄ 7 cert₄.dropLast = none ∧
    ∀ i < 18, search S₄ 7 (cert₄.take i) = none := by decide +kernel

/-- The state with the pairs, for four letters. -/
def pairs₄ : Nat := (begin S₄ (pairs S₄.xs) 0).getD 0

/-- **A demand that is served** already (`1` without `0`, by the pair `[0, 1]`) is refused, and so is a state with open
demands as a table. -/
theorem served : step S₄ (2 ^ 65 - 2) pairs₄ [] [] (some [0, 1]) = none := by decide +kernel
theorem early : step S₄ (2 ^ 65 - 2) pairs₄ [] [] (some []) = none := by decide +kernel

/-- One of the three tables. -/
def table₄ : List (List Nat) := [[], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [2, 1, 0], [3, 1, 0], [3, 2, 0],
  [3, 2, 1], [0, 2, 3, 1], [1, 0, 3, 2], [1, 2, 3, 0], [2, 0, 1, 3], [3, 0, 1, 2]]

theorem range₄ : (List.range 4).Nodup ∧ 2 ≤ (List.range 4).length := ⟨nodup_range 4, by decide⟩

theorem tight₄ : Tight (List.range 4) (· ∈ table₄) :=
  tight_of_least range₄.1 range₄.2 (quick_passes (by decide +kernel) fun _ ht => (List.mem_filter.mp ht).1)
    (by decide +kernel)

/-- **A repeated deletion**: no word can be added to a tight table. Without `m` it is the same as another. -/
theorem repeated {xs : List Nat} {F : List Nat → Prop} (h : Tight xs F) {w : List Nat} (hw : ¬ F w) (hx : xs ≠ []) :
    ¬ Tight xs fun v => F v ∨ v = w := fun h' => by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hx
  obtain ⟨hn, hin⟩ := h'.word w (.inr rfl)
  obtain ⟨v, hv, e⟩ := h.some m hm (without m w) (hn.sublist List.filter_sublist) fun x hx =>
    ⟨hin x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  exact hw (h'.one m hm v w (.inl hv) (.inr rfl) e ▸ hv)

/-- The table with `[0, 1, 2]` in the place of `[2, 1, 0]`. -/
def clash₄ : List (List Nat) := table₄.map fun w => if w = [2, 1, 0] then [0, 1, 2] else w

/-- **The right numbers and a collision**: `clash₄` has as many words of each length as the tight table, all different,
and all pairs in order. Without `0` two of its words are `[1, 2]`. -/
theorem collision : ((List.range 5).map fun n => clash₄.countP fun w => w.length == n) =
      ((List.range 5).map fun n => table₄.countP fun w => w.length == n) ∧
    clash₄.Nodup ∧ (∀ w ∈ pairs (List.range 4), w ∈ clash₄) ∧ ¬ Tight (List.range 4) (· ∈ clash₄) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h =>
    absurd (h.one 0 (by decide) [0, 1, 2] [1, 2] (by decide +kernel) (by decide +kernel) (by decide)) (by decide)⟩

/-- **The order of the pairs is an assumption**: with the letters renamed the other way round the table for three letters
is still tight, and isn't normalized. -/
theorem reversed : Tight (List.range 3) (· ∈ ([[], [1, 0], [2, 0], [2, 1], [0, 1, 2]] : List (List Nat))) ∧
    ¬ Normal (List.range 3) (· ∈ ([[], [1, 0], [2, 0], [2, 1], [0, 1, 2]] : List (List Nat))) :=
  ⟨tight_of_least (nodup_range 3) (by decide) (quick_passes (by decide +kernel) fun _ ht => (List.mem_filter.mp ht).1)
    (by decide +kernel), fun h => absurd (of_pairs h [0, 1] (by decide)) (by decide)⟩

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP62Small.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three
/-- info: 'Cleap.Tests.REP62Small.found_five' depends on axioms: [propext] -/
#guard_msgs in #print axioms found_five
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Search.search_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms search_exact

end Cleap.Tests.REP62Small
