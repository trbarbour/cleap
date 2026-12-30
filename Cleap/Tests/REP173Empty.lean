import Cleap.Tests.REP111Empty

/-!
# Cleap.Tests.REP173Empty: four faces without the empty tail (step REP173)

doc/TASK-LEAN-AFTER-1440.md (#1508), "REP173". Step REP111 found the 90 tables for six fields without the empty tail,
and that four such faces of seven fields never agree. There a face came from a table for seven fields with an absent
list. Here the same finite check is used for any set of tails whose faces are such tables.

* **`not_four`**: no set of tails has four such faces. The kernel's check is step REP111's `no_four`, not a new one.
-/

namespace Cleap.Tests.REP173

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Bij Reuse Cleap.Tests.REP111Six Cleap.Tests.REP111Empty

variable {α : Type} [DecidableEq α] {xs : List α} {F : List α → Prop} {σ : Nat → α}

/-- **What is true of one table never clashes.** -/
theorem agree {x y : Nat} (h : Fam (without (σ y) xs) fun w => F w ∧ σ y ∉ w) {s t : Nat × Nat} (hs : True' F σ x s)
    (ht : True' F σ y t) : clash s t = false := by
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
    obtain ⟨hm, hin⟩ := others_map (σ := σ) hu
    refine h.middle ⟨fw, nw⟩ ⟨(hv v mv).2.1, fun h => nw ?_⟩ hm
    obtain ⟨z, hz, e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨z, hin z hz, e⟩

/-- **On such a face one of the 90 arrangements is true of the table.** -/
theorem some_side (hσ : Seven σ xs) {x : Nat} (h₇ : x < 7) (h : Fam (without (σ x) xs) fun w => F w ∧ σ x ∉ w)
    (no : ∀ s ∈ side x, ¬ True' F σ x s) : False := by
  have lt {i : Nat} (hi : i ∈ List.range 6) : i < 6 := List.mem_range.mp hi
  have T := h.onto (σ := fun i => σ (skip x i)) (ys := List.range 6)
    (fun i hi j hj e => skip_inj (hσ.inj _ (skip_lt (lt hi)) _ (skip_lt (lt hj)) e))
    fun i hi => mem_without.mpr ⟨hσ.sub _ (skip_lt (lt hi)), fun e => skip_ne (hσ.inj _ (skip_lt (lt hi)) _ h₇ e)⟩
  refine has_real T fun τ hτ back hr => ?_
  -- The direction doesn't matter.
  have hr : ∀ w ∈ real, (∀ y ∈ w.map τ, y ∈ List.range 6) ∧ F ((w.map τ).map fun i => σ (skip x i)) ∧
      σ x ∉ (w.map τ).map fun i => σ (skip x i) := fun w hw => by
    cases back with
    | false => exact hr w hw
    | true =>
      have := hr _ (real_back w hw)
      rwa [named, Bool.cond_true, List.map_reverse, List.reverse_reverse] at this
  -- The names as a list.
  have hn : (List.range 6).map τ ∈ names := by
    have hd := nodup_map (nodup_range 6) hτ.inj
    refine List.mem_filter.mpr ⟨mem_seqs_of hd (fun y hy => ?_) (Nat.le_of_eq (List.length_map _)), rfl⟩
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
    refine ⟨(List.length_map _).trans (real_small u hu).1, fun y hy => ?_⟩
    exact Nat.lt_succ_of_lt (lt ((hr u hu).1 y hy))) small hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  refine ⟨⟨(List.length_map _).trans small.1, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact skip_lt (six i hi)
  · have := (hr u hu).2
    rw [show ((u.map τ).map (skip x)).map σ = (u.map τ).map fun i => σ (skip x i) by rw [List.map_map]; rfl]
    exact this

/-- **Four faces without the empty tail are too many.** -/
theorem not_four (hσ : Seven σ xs) (h : ∀ i, i < 4 → Fam (without (σ i) xs) fun w => F w ∧ σ i ∉ w) : False := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  refine some_side hσ (x := 0) (by decide) h₀ fun s hs ts => ?_
  refine some_side hσ (x := 1) (by decide) h₁ fun t ht tt => ?_
  refine some_side hσ (x := 2) (by decide) h₂ fun u hu tu => ?_
  refine some_side hσ (x := 3) (by decide) h₃ fun v hv tv => ?_
  have a := of_or (List.all_eq_true.mp (List.all_eq_true.mp no_four s hs) t ht) (agree h₁ ts tt)
  have a := of_or (List.all_eq_true.mp a u hu) (agree h₂ ts tu)
  have a := of_or a (agree h₂ tt tu)
  have a := of_or (List.all_eq_true.mp a v hv) (agree h₃ ts tv)
  have a := of_or a (agree h₃ tt tv)
  exact Bool.noConfusion (a.symm.trans (agree h₃ tu tv))

end Cleap.Tests.REP173
