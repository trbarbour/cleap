import Cleap.Bridge.REP158Names
import Cleap.Tests.REP111Empty

/-!
# Cleap.Tests.REP158Common: the words of three letters, if two absent lists have three common fields (step REP158)

doc/TASK-LEAN-AFTER-1379.md; doc/NOTE-LEAN-1379-FACES.md. The extra lists of a table for seven fields are the empty one and two absent
lists that both have the fields `0`, `1` and `2`. Without one of these fields the tails that aren't empty are a bijective table for six
fields. So each of these three faces has one of the 90 arrangements of step REP111, and they agree where they meet.

* `joint`: twelve sets of words. **`joint_all`** (finite): three arrangements that agree are together one of these.
* **`arranged`**: so each such table has all words of one of them. They say which letter is in the middle, for each three letters but
  `0 1 2`.
* `words`: twenty digits for such an arrangement of six letters, as the searches of steps REP160 and REP161 take it.
* Controls. `joint_each`: none of the twelve can be left out. `joint_size`: each has 68 words, two for each of 34 sets of three letters.
-/

namespace Cleap.Tests.REP158

set_option maxRecDepth 100000

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Bij Reuse Cleap.Tests.REP111Empty Cleap.Tests.REP111Six
open Absent (Word)
open Rest (With₀)

/-! ## One face -/

/-- **A bijective table on the letters without `x` has one of the 90 arrangements** (step REP111). -/
theorem some_side {x : Nat} {F : Word → Prop} (h : Fam (without x (List.range 7)) fun w => F w ∧ x ∉ w)
    (no : ∀ s ∈ side x, ¬ True' F id x s) : False := by
  have lt {i : Nat} (hi : i ∈ List.range 6) : i < 6 := List.mem_range.mp hi
  have T := h.onto (σ := skip x) (ys := List.range 6) (fun i _ j _ e => skip_inj e)
    fun i hi => mem_without.mpr ⟨List.mem_range.mpr (skip_lt (lt hi)), skip_ne⟩
  refine has_real T fun τ hτ back hr => ?_
  -- The direction doesn't matter.
  have hr : ∀ w ∈ real, (∀ y ∈ w.map τ, y ∈ List.range 6) ∧ F ((w.map τ).map (skip x)) ∧ x ∉ (w.map τ).map (skip x) := fun w hw => by
    cases back with
    | false => exact hr w hw
    | true =>
      have := hr _ (real_back w hw)
      rwa [named, Bool.cond_true, List.map_reverse, List.reverse_reverse] at this
  -- The names as a list.
  have hn : (List.range 6).map τ ∈ names := by
    refine List.mem_filter.mpr ⟨mem_seqs_of (nodup_map (nodup_range 6) hτ.inj) (fun y hy => ?_) (Nat.le_of_eq (List.length_map _)), rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact hτ.sub i hi
  have he : REP111Empty.under ((List.range 6).map τ) = real.map (List.map τ) := by
    refine List.map_congr_left fun w hw => List.map_congr_left fun i hi => ?_
    have := lt ((real_small w hw).2 i hi)
    match i, this with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hk : marks (real.map (List.map τ)) ∈ kinds := he ▸ mem_once (.inl (List.mem_map_of_mem hn))
  refine no _ (List.mem_map_of_mem hk) ⟨_, rfl, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  obtain ⟨hv, hb⟩ := List.mem_filter.mp hv
  have small := triples_small v hv
  have six : ∀ y ∈ v, y < 6 := fun y hy => List.mem_range.mp (of_mem_seqs (List.mem_filter.mp hv).1 y hy)
  have hv := marks_word (fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact ⟨(List.length_map _).trans (real_small u hu).1, fun y hy => Nat.lt_succ_of_lt (lt ((hr u hu).1 y hy))⟩) small hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  refine ⟨⟨(List.length_map _).trans small.1, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact skip_lt (six i hi)
  · rw [List.map_id]
    exact (hr u hu).2

/-- **What is true of two faces of one table never clashes.** -/
theorem agree {F : Word → Prop} {x y : Nat} (h : Fam (without y (List.range 7)) fun w => F w ∧ y ∉ w) {s t : Nat × Nat}
    (hs : True' F id x s) (ht : True' F id y t) : clash s t = false := by
  obtain ⟨vs, rfl, hv⟩ := hs
  obtain ⟨ws, rfl, hw⟩ := ht
  cases e : clash (marks vs, marks (vs.flatMap others)) (marks ws, marks (ws.flatMap others)) with
  | false => rfl
  | true =>
    refine Bool.noConfusion (e.symm.trans (?_ : _ = false))
    refine congrArg not (land_zero.mpr fun b h₁ h₂ => ?_)
    obtain ⟨v, mv, ev⟩ := marks_bit.mp h₁
    obtain ⟨u, mu, eu⟩ := marks_bit.mp h₂
    obtain ⟨w, mw, hu⟩ := List.mem_flatMap.mp mu
    obtain ⟨sw, fw, nw⟩ := hw w mw
    obtain rfl := code_eq (hv v mv).1 (others_small sw hu) (ev.trans eu.symm)
    have fv := (hv v mv).2.1
    rw [List.map_id] at fw nw fv
    exact h.middle ⟨fw, nw⟩ ⟨fv, fun h => nw ((others_map (σ := id) hu).2 y h)⟩ hu

/-! ## Three faces -/

/-- **The twelve arrangements**, each a set of words. -/
def joint : List Nat := [
  0x8182850a00008142448901c380c0000000000380c183013262c1800000a951a140000058b0e0c00000,
  0xa103060c00009102850a0000000f830600e1f000000000b160c980000068d0a5400000387062c00000,
  0xe1d80000008000140c183080000c0a14280e0000060c180b870c18000006c58a14000003a3460c00000,
  0x200181830603800f400000002000c122448001c000a142823168c180000128d4a1400000987260c00000,
  0x300083060c0000001e850a00240081830600f40380000000b062d18000006851a94000003830e4c00000,
  0x3b060c0c000042850a0a00004183060601c3800000003162e180000028d1b14000001870e8c00000,
  0xea038000004009000c18301c00000a1428400300060c1813860e1800000ac50b14000005a3068c00000,
  0x301c38000003800000c18302240000a1428214000060c1823070e18000012858b1400000983468c00000,
  0x10a00183060380901c000000038001224480103000a142823260d18000012950a940000098b064c00000,
  0xe000183060c000e1c00000a040001224486040000a142803868d18000002c54a94000001a3264c00000,
  0x302002850a00000e02448901e4000e000000142000c183013068c9800000a854a5400000583262c00000,
  0x1c02850a0c00100244890a03800e000006001000c183003270c98000002958a540000018b462c00000]

/-- **Three arrangements that agree are together one of the twelve.** -/
theorem joint_all : (side 0).all (fun s => (side 1).all fun t => clash s t || (side 2).all fun u => clash s u || (clash t u ||
    joint.any (Nat.beq (Nat.lor s.1 (Nat.lor t.1 u.1))))) = true := by decide +kernel

/-- **Each such table has all words of one of the twelve arrangements.** There is a double negation, as in `has_real`. -/
theorem arranged {ws : List Word} {p q : Word} (T : With₀ ws (List.range 7) p q) (common : ∀ x < 3, x ∈ p ∧ x ∈ q)
    (no : ∀ J ∈ joint, ¬ ∀ w, Small w → J.testBit (code w) = true → w ∈ ws) : False := by
  have fam {x : Nat} (hx : x < 3) : Fam (without x (List.range 7)) fun w => (w ∈ ws ∧ w ≠ []) ∧ x ∉ w :=
    T.fam (nodup_range 7) (common x hx).1 (common x hx).2 ((by decide : ∀ x ∈ List.range 3, without x (List.range 7) ≠ []) x
      (List.mem_range.mpr hx))
  have F₀ := fam (x := 0) (by decide)
  have F₁ := fam (x := 1) (by decide)
  have F₂ := fam (x := 2) (by decide)
  refine some_side F₀ fun s hs ts => some_side F₁ fun t ht tt => some_side F₂ fun u hu tu => ?_
  have a := of_or (List.all_eq_true.mp (List.all_eq_true.mp joint_all s hs) t ht) (agree F₁ ts tt)
  have a := of_or (of_or (List.all_eq_true.mp a u hu) (agree F₂ ts tu)) (agree F₂ tt tu)
  obtain ⟨J, hJ, e⟩ := List.any_eq_true.mp a
  obtain rfl := Nat.eq_of_beq_eq_true e
  have word {x : Nat} {s : Nat × Nat} (h : True' (fun w => w ∈ ws ∧ w ≠ []) id x s) {w : Word} (hw : Small w)
      (b : s.1.testBit (code w) = true) : w ∈ ws := by
    have := (word_of h hw b).1
    rwa [List.map_id] at this
  refine no _ hJ fun w hw b => ?_
  rcases lor_bit.mp b with b | b
  · exact word ts hw b
  · exact (lor_bit.mp b).elim (word tt hw) (word tu hw)

/-! ## Six of the seven fields -/

/-- The sets of three letters of `0` to `5`, in the order of the note. -/
def triples₆ : List Word := (List.range 6).flatMap fun a => ((List.range 6).filter (Nat.blt a)).flatMap fun b =>
  ((List.range 6).filter (Nat.blt b)).map fun c => [a, b, c]

/-- The words of three letters with `m` in the middle. For the digit 6 these are the four other than `a b c` and `c b a`. -/
def middle (m : Nat) : Word → List Word
  | [a, b, c] => bif Nat.beq m a then [[b, a, c], [c, a, b]] else bif Nat.beq m b then [[a, b, c], [c, b, a]] else
    bif Nat.beq m c then [[a, c, b], [b, c, a]] else [[a, c, b], [b, a, c], [b, c, a], [c, a, b]]
  | _ => []

/-- **The words for twenty digits**, one digit for each set. -/
def words (digits : List Nat) : List Word := (triples₆.zip digits).flatMap fun t => middle t.2 t.1

/-! ## Controls -/

/-- **None of the twelve can be left out**: each comes from three arrangements that agree. -/
theorem joint_each : joint.all (fun J => (side 0).any fun s => Nat.beq (Nat.land s.1 J) s.1 && (side 1).any fun t =>
    Nat.beq (Nat.land t.1 J) t.1 && (side 2).any fun u => Nat.beq (Nat.lor s.1 (Nat.lor t.1 u.1)) J && !(clash s t || (clash s u ||
      clash t u))) = true := by decide +kernel

/-- **Each has 68 words**, two for each of the 34 sets of three letters other than `0 1 2`. -/
theorem joint_size : joint.all (fun J => Nat.beq ((((seqs (List.range 7) 3).filter fun w => Nat.beq w.length 3).filter fun w =>
    J.testBit (code w)).length) 68 && (REP158.joint.filter (Nat.beq J)).length.beq 1) = true := by decide +kernel

theorem triples₆_count : triples₆.length = 20 := by decide +kernel

end Cleap.Tests.REP158
