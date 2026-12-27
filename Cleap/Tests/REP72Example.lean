import Cleap.Bridge.REP72Search

/-!
# Cleap.Tests.REP72Example: a table with bijective deletions and without the empty tail for six fields (step REP72)

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP72.md. So six fields don't have the obstruction of seven.

* **`example_real`**: 326 words of six letters, found by the review of this step, are such a table.
* **`example_surplus`**: with the empty word they are 327 words whose one surplus word is the empty one.
* **`example_covers`**: so these 327 tails meet the condition of step REP46. The least number is 326.
* Controls. `one_less`: without any one word it is no such table. `turned`: nor is it with one word read backwards.
-/

namespace Cleap.Tests.REP72Example

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Bij Reuse

/-- The setup: all words of six letters. -/
def S₆ : Setup := setup 6 6 [326, 65, 16, 5, 2, 1] 1957

theorem good₆ : S₆.Good := setup_good (by decide +kernel)

/-- The words, from the review's search. -/
def example₆ : List (List Nat) := wordsOf [
  0x1102030405060132013401520154016301650214021602310234025102540,
  0x1264031503250326034503460361036504120416043104320451045204620,
  0x1513052305260543054605610563061206140623062506430645012350123,
  0x1601243012450125601356014260143501436014560162402153024530246,
  0x1102463024650253602613026150263503142031620316403241035210354,
  0x1103542035620356403624041530421304215042350423604256045360461,
  0x1304615046350514205162051640524105312053140531605324056240615,
  0x1306321063410634206351064210652106532065340654106542012634012,
  0x1654013254013265013452013465013642014253014632014652015234015,
  0x1263015362015364015432015463015642016253016352016354016453021,
  0x1346021546021643021645023154023165023451023561023641023654024,
  0x1135024316024356024516025134025163025431025634025641026531031,
  0x1246032145032156032546032614032645034125034156034216034526034,
  0x1612034625035124035126035146036152036154036251036451041326041,
  0x1526041623041625042631042651042653043152043165043251043561043,
  0x1621043652045132045163045231045621045632046531051246052136052,
  0x1143052346052614052643053261053421053461053642054123054136054,
  0x1216054326054612054623056132056134056231056431061324061423061,
  0x1425061524062135062314062345062413062415062514062543063125063,
  0x1145063524064135064312064325064512064523065123065143012364501,
  0x1246530125346012564301324560135426013652401423560143625014532,
  0x1601456230152436015632401624350163425016542302135640214635021,
  0x1653402314560234615023541602415360243651024563102514360253614,
  0x1025461302613450261543026351402643150264513031426503152640315,
  0x1462031625403164520324165032516403265410342561034516203465210,
  0x1352461035621403564120361245036421503651420412635041356204165,
  0x1320421365042156304253160431256043261504352160451236045261304,
  0x1536120461325046152304623150462513046351205132640513462051426,
  0x1305162340516432052316405241630526341053214605341260536241054,
  0x1236105431620546321056124305631420564213061235406143520615342,
  0x1062145306253410632154063245106341520635421064125306423510645,
  0x132106521340652431065312406541320]

/-- **They are a table.** -/
theorem example_real : Bijective example₆ (List.range 6) :=
  whole_real (d := 11) good₆ (Nat.le_refl _) (by decide +kernel)

theorem example_empty : [] ∉ example₆ := by decide +kernel

theorem example_length : example₆.length = 326 := by decide +kernel

/-- **With the empty word it is a table with this one surplus word.** -/
theorem example_surplus : Surplus [] ([] :: example₆) (List.range 6) :=
  (surplus_iff (nodup_range 6) (by decide)).mpr example_real

/-- **And it meets the condition** of step REP46, for all tails over the six fields. -/
theorem example_covers : Passes ([] :: example₆) (wanted (List.range 6)) (List.range 6) :=
  example_real.covers (by decide) (nodup_range 6)

theorem least_six : low 6 = 326 := by decide +kernel

/-! ## Controls -/

/-- Without any one word it isn't a table. -/
theorem one_less (w : List Nat) (hw : w ∈ example₆) : ¬ Bijective (example₆.erase w) (List.range 6) := fun h => by
  have e := h.length (nodup_range 6) (by decide)
  have := (perm_front hw).length_eq
  rw [List.length_cons, e, example_length] at this
  exact absurd this (by decide)

/-- The first word of five letters read backwards, the others as before. -/
def turned : List (List Nat) := example₆.map fun w => if w = [0, 1, 5, 2, 3] then w.reverse else w

theorem turned_not : whole S₆ 11 turned = false ∧ turned ≠ example₆ ∧ turned.length = 326 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP72Example.example_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms example_covers

end Cleap.Tests.REP72Example
