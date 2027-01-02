import Cleap.Tests.REP150Six
import Cleap.Tests.REP205Search

/-!
# Cleap.Tests.REP205Five: a field that two absent lists lack, with four fields and five, three of them common (step REP205)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP205"; results in doc/reports/REPORT-REP205.md. A table for six fields lacks just `p` and `q`. They have
four fields and five, and three in common.

* **`three_common`**: then `q` is one of eight lists in the names that `p` gives. The searches of `REP205Search` refute the others.
* **`possible`**: each of the eight has a table, so **`sharp`**: no more can be excluded.
* **`seven`**: the same for a field that just two of the absent lists of a table for seven fields lack. **`together_`**: the two fields that `q` has
  alone are neighbours in `q`.
* Controls: `counted`, `classes`, `without_one`: how many lists there are, and each search is needed. `backwards`: the eight are four pairs.
  `swapped`: two neighbours exchanged. `wrong_step`, `wrong_list`, `wrong_lesson`: what the kernel refuses.
-/

namespace Cleap.Tests.REP205

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Reuse Open Two
open Absent (Word)
open REP150 (words lacksAll lacksAll_iff)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Which lists fit -/

/-- The lists that are left, in the names that `p` gives. -/
def survivors : List Word := [[0, 2, 3, 4, 5], [4, 5, 0, 1, 3], [0, 4, 5, 1, 2], [1, 2, 4, 5, 3], [0, 4, 5, 2, 1], [2, 1, 4, 5, 3], [2, 1, 0, 4, 5],
  [4, 5, 3, 2, 1]]

/-- **Two absent lists with four fields and five, three of them common**: the second one is one of eight. -/
theorem three_common : Only 4 5 3 survivors := only_of (by decide) (by decide +kernel) searched_none

/-! ## Each of them is there -/

/-- A table for every second one of them, as the bits of its words. -/
def models : List (Word × Nat) := [
  ([0, 2, 3, 4, 5], 0x50245020001002a11004400008012a108800100804009508840025003000318a044000a00820000814204020094014a144401100002004a842200040201002542210009400c000c628110002802080002008a05280a0011015000029405000880a8001400120012844400122010a500a5020080408042008004022814a02800440540000a5014002202a0100a1010001042a0004880429402940802010201080200110012a002a202a2020000500151015101004010404100410a802008201000608540100410080008014200544054405280040002202a202940020008a0090429000100045004484a80008002440214a114a05),
  ([0, 4, 5, 1, 2], 0x10950095001400010214046000a00000010a010a800a00000085008541084000104281094184418090850821080508000008501180028000000428042a002800000214021504210000010a44254405440240041101510140001400a880a880a0000a00a000a010a0000500500052212000025100a1005280528500104405440500005002a202a2028000220c000c00844000010600060508800009440284014a014a140041101510140001400a880a880a00008830003002110000100500050085400005100a1005280528500004108c004c00888224084410841044a008000808440800500400040215020028020002010a82109),
  ([0, 4, 5, 2, 1], 0x4202a202a102a112000050005080508000001080a84014400000084048804a20000004203040304224425002a020a00804000140014201420000004202a1005100000021012201288000001080c100c108800011095101510090214884a880a880490000000220a2201480000000a501100a400000005280528100004425440528024088a212a20294012a0000000250025002000000029404402c000000014a014a04000110951014a0090222884a880a5004a800000009400940140000000108c4a01000000005280528100004425280528024118a212940294012a0000000250025002800000004231280140000000211820a9),
  ([2, 1, 0, 4, 5], 0x88280200000001102942010000000088863102310000010a4318811880888085218c408c400100001094001400000010a4a50804000000022218c408c4000004290c62046202220214863102310004000042502050000000428042002800000021402310631000020054118831890051002a08c418c4004000010148814800000011084000a40000000884202a202000000288048184850884c42c0240c24085000004052205200000004421000290000000221080a8808000000a010551054008c00210090309021400001010a810a00110000200200850008800010012a0120028000004154415400b0000020aa20aa005c00a9)]

theorem models_good : (models.all fun m => lacksAll m.2 6 [[0, 1, 2, 3], m.1]) = true := by decide +kernel

/-- **Each of the eight has a table.** The other four are the first ones read backwards. -/
theorem possible : ∀ u ∈ survivors, ∃ ws, Lacks ws [[0, 1, 2, 3], u] (List.range 6) := by
  have go : ∀ u ∈ models.map (·.1), ∃ ws, Lacks ws [[0, 1, 2, 3], u] (List.range 6) := fun _ h => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨_, lacksAll_iff (List.all_eq_true.mp models_good m hm)⟩
  intro u hu
  rcases (by decide : ∀ u ∈ survivors, u ∈ models.map (·.1) ∨ turn 3 u ∈ models.map (·.1)) u hu with h | h
  · exact go u h
  · obtain ⟨ws, S⟩ := go _ h
    have := lacks_turn (t := 3) (by decide) S
    rw [turn_turn (by decide)] at this
    exact ⟨_, this⟩

/-- **Nothing more can be excluded**: whatever lists fit, these eight are among them. -/
theorem sharp {qs : List Word} (h : Only 4 5 3 qs) : ∀ u ∈ survivors, u ∈ qs := fun u hu => by
  obtain ⟨ws, S⟩ := possible u hu
  have ⟨n, o, l, c, e⟩ := (by decide : ∀ u ∈ survivors, u.Nodup ∧ (∀ x ∈ u, x ∈ List.range 6) ∧ u.length = 5 ∧
    common [0, 1, 2, 3] u = 3 ∧ label [0, 1, 2, 3] u = u) u hu
  have := h Nat ws (List.range 6) [0, 1, 2, 3] u (Absent.range_nodup 6) rfl (by decide) n (by decide) o S rfl l c
  rwa [e] at this

/-! ## Seven fields -/

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs p q : List α}

/-- **A field that just two of the absent lists lack**, in a table for seven fields: if these have four fields and five, and three in common, the
second is one of the eight. -/
theorem seven (E : Rest.Lists.Extras ws xs rs) (hn : xs.Nodup) (h₇ : xs.length = 7) (ne : ∀ r ∈ rs, r ≠ []) {x : α}
    (hx : x ∈ xs) (h : Rest.left x rs = [p, q]) (lp : p.length = 4) (lq : q.length = 5) (c : common p q = 3) : label p q ∈ survivors := by
  have mp : p ∈ Rest.left x rs := h ▸ .head _
  have mq : q ∈ Rest.left x rs := h ▸ .tail _ (.head _)
  have over {r : List α} (h : r ∈ Rest.left x rs) : ∀ y ∈ r, y ∈ without x xs := fun y hy =>
    mem_without.mpr ⟨(E.clean r (Rest.mem_left.mp h).1).2 y hy, fun e => (Rest.mem_left.mp h).2 (e ▸ hy)⟩
  exact three_common α _ (without x xs) p q (hn.sublist List.filter_sublist) (Nat.succ.inj ((without_length hn hx).trans h₇))
    (E.clean p (Rest.mem_left.mp mp).1).1 (E.clean q (Rest.mem_left.mp mq).1).1 (over mp) (over mq) (face E hn ne h) lp lq c

end

/-- **The two fields that `q` has alone are neighbours in `q`**, in each of the eight. -/
theorem together_ : ∀ u ∈ survivors, Nat.succ (Absent.pos 4 u) = Absent.pos 5 u := by decide

/-! ## Controls -/

/-- **240 lists.** Reading backwards leaves 120 classes, and the searches are for 116 of them. -/
theorem counted : (cases 4 5 3).length = 240 ∧ searched.length = 116 ∧
    ((cases 4 5 3).filter fun u => (Two.turns 4 u).any fun v => searched.any (Absent.same v)).length = 232 := by decide +kernel

/-- **Each search is needed**: its list isn't one of the eight, and none of the other searches is for it or for it read backwards. -/
theorem without_one : (searched.all fun u => !survivors.any (Absent.same u) && !(Two.turns 4 u).any fun v => (searched.erase u).any (Absent.same v)) =
    true := by decide +kernel

/-- **The eight aren't covered.** Each turns into another one of them if it is read backwards. -/
theorem backwards : covered 4 5 3 [] searched = false ∧ (survivors.all fun u => (turn 3 u ∈ survivors) && !Absent.same (turn 3 u) u) = true := by decide +kernel

/-- **The order matters**: with two neighbours of a possible list exchanged there is no table, though the fields are the same. -/
theorem swapped : ¬ ∃ ws, Lacks ws [[0, 1, 2, 3], [0, 3, 2, 4, 5]] (List.range 6) := fun ⟨ws, S⟩ =>
  absurd (three_common Nat ws (List.range 6) [0, 1, 2, 3] [0, 3, 2, 4, 5] (Absent.range_nodup 6) rfl (by decide) (by decide) (by decide) (by decide)
    S rfl rfl rfl) (by decide)

/-- A lesson alone: six words, two lists and four steps. It is one of `REP205Lessons`. -/
def few : List Nat := [51, 328, 572, 719, 726, 870]
def its : List Nat := [854, 862]
def four : List Nat := [418, 158, 3494, 3582]

/-- The kernel's check of a lesson by itself, with the lists as one number. -/
noncomputable def alone (ws qs steps : List Nat) : Bool :=
  (course (fun _ => (ws ++ 0 :: qs ++ [0]).foldr (fun d n => n * 2048 + d) 1) fun _ => Shared.together qs).teach 0 1 steps

/-- **A certificate without one of its steps is refused**, and so is one without the words of the lesson. -/
theorem wrong_step : alone few its four = true ∧ ((List.range 4).all fun i => !alone few its (four.eraseIdx i)) = true ∧
    alone [] its four = false := by decide +kernel

/-- **Nor does it take in a list with which the words can stand**, here one of the eight. The other seven could be added, since the six words
rule them out as well. -/
theorem wrong_list : alone few (code REP150.S₆ [2, 1, 0, 4, 5] :: its) four = false := by decide +kernel

/-- **A lesson can't use itself.** An odd number is the use of a lesson, here of the first one. -/
theorem wrong_lesson : alone few its [1] = false := by decide +kernel

end Cleap.Tests.REP205
