import Cleap.Bridge.REP95Reduce
import Cleap.Tests.REP95First
import Cleap.Tests.REP95Last
import Cleap.Tests.REP74Absent

/-!
# Cleap.Tests.REP95Three: no table for six fields or more lacks a tail of three fields (step REP95)

doc/TASK-LEAN-AFTER-976.md; results in doc/reports/REPORT-REP95.md.

* **`not_three`**: a table for six fields or more, in which each demand has one tail but those of an absent tail have two,
  never lacks a tail of three fields. **`at_least_four`**, `fields_four`: so the absent tail has four fields or more.
* **`exactly`**: with six fields each tail of four fields or more is the one that some table lacks (`four`, `five`, `six`).
* **`missing_four`**: the same for one tail more than the least number, in the sense of step REP71.
* Controls. `present_three`: a surplus tail of three fields that is there. `five_cyclic`, `five_forward`: with five fields a
  tail of three can be absent. `lost`, `left_out`, `open_demand`, `third`, `second`: a certificate without one of
  its steps, a start without a certificate, a start with an open demand, a third and a second word for a demand are refused.
-/

namespace Cleap.Tests.REP95

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Missing Reuse Extra

/-! ## No tail of three fields -/

theorem last_closed : Closed (List.range 6) gone last :=
  closed_of (Z := S₆) (k := 11) good₆ (by decide) (by decide) (by decide) (by decide +kernel) first_half fun _ S h => by
    obtain ⟨_, h, _⟩ := walk_sound good₆ S (by decide) second_half h
    cases h

/-- **No table in the form of the search.** -/
theorem all_closed : ∀ C ∈ starts, Closed (List.range 6) gone C := by
  have e : starts = starts.dropLast ++ [last] := by decide +kernel
  intro C hC
  rw [e] at hC
  rcases List.mem_append.mp hC with h | h
  · exact closed_sound (Z := S₆) good₆ (by decide) (by decide) (by decide) easy_closed C h
  · exact List.mem_singleton.mp h ▸ last_closed

theorem no_normal (ws : List (List Nat)) : ¬ Normal ws := fun N => by
  obtain ⟨C, hC, P⟩ := contexts_sound N.table (by decide) (by decide) (no := [gone, [2, 0, 1]]) (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact N.table.absent
      · exact List.mem_singleton.mp hv ▸ N.turn)
    (ms := List.range 6) (fun _ h => h) (Gs := [[[], [3, 4], [3, 5], [4, 5]]])
    ⟨_, List.mem_cons_self, by decide, fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact N.table.empty
      rcases List.mem_cons.mp hv with rfl | hv
      · exact N.low
      rcases List.mem_cons.mp hv with rfl | hv
      · exact N.mid
      · exact List.mem_singleton.mp hv ▸ N.high⟩
  exact all_closed C hC ws N.table P

/-- **With six numbers or more as fields no table lacks a tail of three.** Nothing is assumed about the pairs. -/
theorem not_three {xs : List Nat} (hx : xs.Nodup) (hl : 6 ≤ xs.length) {ws : List (List Nat)} {w : List Nat} (hw : w.Nodup)
    (ho : ∀ x ∈ w, x ∈ xs) (S : Surplus ws w xs) : w.length ≠ 3 := fun h₃ => by
  obtain ⟨ys, hy, hl, hwy, hs⟩ := six_of hx hl hw ho h₃
  obtain ⟨ws', N⟩ := normal_of hy hl hw hwy h₃ (S.within hs)
  exact no_normal ws' N

/-- **The absent tail has four fields or more**, for six fields or more. -/
theorem at_least_four {xs : List Nat} (hx : xs.Nodup) (hl : 6 ≤ xs.length) {ws : List (List Nat)} {w : List Nat}
    (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) (S : Surplus ws w xs) : 4 ≤ w.length :=
  Nat.lt_of_le_of_ne (S.three hw ho fun e => S.absent (e ▸ S.empty)) (not_three hx hl hw ho S).symm

section
variable {c : Ty} (hl : 6 ≤ (Leaf.all c).length) {ws : List (List (Leaf c))}
include hl

/-- The same for C6's fields. With seven it is a case of step REP74, here without its premise. -/
theorem fields_four {w : List (Leaf c)} (hw : w.Nodup) (S : Surplus ws w (Leaf.all c)) : 4 ≤ w.length := by
  have hf : ∀ x y, Absent.pos x (Leaf.all c) = Absent.pos y (Leaf.all c) → x = y := fun x y =>
    Absent.pos_inj x.mem_all y.mem_all
  have := at_least_four (nodup_map (nodup_all c) fun x _ y _ => hf x y) (by rw [List.length_map]; exact hl)
    (nodup_map hw fun x _ y _ => hf x y) (fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact List.mem_map_of_mem x.mem_all) (S.map hf)
  rwa [List.length_map] at this

/-- **One tail more than the least number**, with the empty one, and an extra tail that isn't there: it has four fields or
more. For six fields these are 327 tails. -/
theorem missing_four (O : OneMore ws (Leaf.all c)) (he : [] ∈ ws) (ha : extra ws (Leaf.all c) ∉ ws) :
    4 ≤ (extra ws (Leaf.all c)).length :=
  have h₄ : 4 ≤ (Leaf.all c).length := Nat.le_trans (by decide) hl
  fields_four hl (O.extra_without (nodup_all c) h₄).2.1 (O.surplus (nodup_all c) h₄ he ha)

end

/-! ## Four, five and six fields -/

/-- The digits of a number after the first, as a tail. -/
def tail : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, n, acc => bif Nat.ble n 1 then acc else tail f (n / 10) (n % 10 :: acc)

/-- A table without `0, 1, 2, 3`. -/
def four : List (List Nat) := [
  1, 110, 120, 121, 130, 131, 132, 140, 141, 142, 143, 150, 151, 152, 153, 154, 1012, 1013, 1014, 1015, 1023, 1024,
  1025, 1034, 1035, 1045, 1123, 1124, 1125, 1134, 1135, 1145, 1234, 1235, 1245, 1345, 10321, 11023, 11042, 11043,
  11052, 11053, 11054, 11320, 12013, 12041, 12043, 12051, 12053, 12054, 12140, 12143, 12150, 12153, 12154, 12310,
  13012, 13041, 13042, 13051, 13052, 13054, 13140, 13142, 13150, 13152, 13154, 13240, 13241, 13250, 13251, 13254,
  14021, 14031, 14032, 14051, 14052, 14053, 14120, 14130, 14132, 14150, 14152, 14153, 14230, 14231, 14250, 14251,
  14253, 14350, 14351, 14352, 15021, 15031, 15032, 15041, 15042, 15043, 15120, 15130, 15132, 15140, 15142, 15143,
  15230, 15231, 15240, 15241, 15243, 15340, 15341, 15342, 101243, 101253, 101342, 101352, 101542, 101543, 102341,
  102351, 102541, 102543, 103541, 103542, 104213, 104215, 104312, 104315, 104325, 104512, 104513, 104523, 105213,
  105214, 105312, 105314, 105324, 110245, 110324, 110325, 110345, 112340, 112350, 112540, 112543, 113540, 113542,
  114203, 114205, 114302, 114305, 114325, 114502, 114503, 114523, 115203, 115204, 115302, 115304, 115324, 120145,
  120314, 120315, 120345, 121304, 121305, 121345, 123540, 123541, 124103, 124105, 124301, 124305, 124315, 124501,
  124503, 124513, 125103, 125104, 125301, 125304, 125314, 130145, 130214, 130215, 130245, 131204, 131205, 131245,
  134102, 134105, 134201, 134205, 134215, 134501, 134502, 134512, 135102, 135104, 135201, 135204, 135214, 140123,
  140125, 140135, 140235, 141235, 143210, 145210, 145310, 145320, 145321, 150123, 150124, 150134, 150234, 151234,
  153210, 154102, 154103, 154201, 154203, 154213, 154301, 154302, 154312, 1013245, 1014235, 1014532, 1015234,
  1023145, 1024135, 1024531, 1025134, 1032154, 1034125, 1034521, 1035124, 1054123, 1054321, 1102354, 1104253,
  1104352, 1105243, 1105342, 1123045, 1124035, 1124530, 1125034, 1132054, 1134025, 1134520, 1135024, 1154023,
  1154320, 1201354, 1204153, 1204351, 1205143, 1205341, 1214053, 1214350, 1215043, 1215340, 1231054, 1234015,
  1234510, 1235014, 1254013, 1254310, 1301254, 1304152, 1304251, 1305142, 1305241, 1314052, 1314250, 1315042,
  1315240, 1321045, 1324051, 1324150, 1325041, 1325140, 1354012, 1354210, 1402153, 1403152, 1403251, 1405132,
  1405231, 1412053, 1413052, 1413250, 1415032, 1415230, 1421035, 1423051, 1423150, 1425031, 1425130, 1431025,
  1432015, 1435021, 1435120, 1451023, 1452013, 1453012, 1502143, 1503142, 1503241, 1504132, 1504231, 1512043,
  1513042, 1513240, 1514032, 1514230, 1521034, 1523041, 1523140, 1524031, 1524130, 1531024, 1532014, 1534021,
  1534120].map (tail 7 · [])

/-- A table without `0, 1, 2, 3, 4`. -/
def five : List (List Nat) := [
  1, 101, 102, 112, 130, 131, 132, 134, 140, 141, 142, 150, 151, 152, 153, 154, 1035, 1043, 1045, 1103, 1104, 1105,
  1135, 1143, 1145, 1203, 1204, 1205, 1210, 1213, 1214, 1215, 1235, 1243, 1245, 1435, 10123, 10134, 10142, 10152,
  10153, 10154, 10234, 10241, 10251, 10253, 10254, 10321, 11234, 11240, 11250, 11253, 11254, 11302, 12301, 13041,
  13042, 13051, 13052, 13054, 13120, 13140, 13142, 13150, 13152, 13154, 13240, 13241, 13250, 13251, 13254, 13450,
  13451, 13452, 14031, 14032, 14051, 14052, 14053, 14102, 14130, 14132, 14150, 14152, 14153, 14201, 14230, 14231,
  14250, 14251, 14253, 15031, 15032, 15034, 15041, 15042, 15102, 15130, 15132, 15134, 15140, 15142, 15201, 15230,
  15231, 15234, 15240, 15241, 15430, 15431, 15432, 101243, 101245, 101324, 101325, 101435, 102314, 102315, 102435,
  103412, 103415, 103425, 103512, 103514, 103524, 104213, 104215, 104531, 104532, 105213, 105214, 105412, 105413,
  105423, 110432, 110452, 110532, 110534, 112304, 112305, 113405, 113420, 113425, 113504, 113520, 113524, 114023,
  114025, 114530, 114532, 115023, 115024, 115403, 115420, 115423, 120431, 120451, 120531, 120534, 121034, 121035,
  121054, 121430, 121435, 121450, 121530, 121534, 123405, 123410, 123415, 123504, 123510, 123514, 124013, 124015,
  124530, 124531, 125013, 125014, 125403, 125410, 125413, 131024, 131025, 131045, 131245, 132014, 132015, 132045,
  134021, 135021, 135401, 135402, 135421, 141035, 141203, 141205, 141235, 142035, 143012, 143015, 143025, 143210,
  143215, 143510, 143512, 143520, 145012, 145013, 145023, 145210, 145213, 151043, 151203, 151204, 151243, 152043,
  153012, 153014, 153024, 153210, 153214, 153410, 153412, 153420, 154021, 1012354, 1013452, 1014253, 1015234,
  1015432, 1023451, 1024153, 1025134, 1025431, 1032154, 1043125, 1043521, 1045123, 1053124, 1053421, 1103245,
  1103542, 1104235, 1105243, 1120453, 1123450, 1124035, 1125034, 1125430, 1130254, 1143205, 1143502, 1145203,
  1153204, 1153402, 1203145, 1203541, 1204135, 1205143, 1213045, 1213540, 1214053, 1215043, 1230154, 1243105,
  1243501, 1245103, 1253104, 1253401, 1302145, 1304152, 1304251, 1305142, 1305241, 1312054, 1314052, 1314250,
  1315042, 1315240, 1324051, 1324150, 1325041, 1325140, 1340125, 1342105, 1345102, 1345201, 1350124, 1352104,
  1354120, 1402135, 1403152, 1403251, 1405132, 1405231, 1410253, 1413052, 1413250, 1415032, 1415230, 1420153,
  1423051, 1423150, 1425031, 1425130, 1453021, 1453120, 1502143, 1503142, 1503241, 1504132, 1504231, 1510234,
  1513042, 1513240, 1514032, 1514230, 1520134, 1523041, 1523140, 1524031, 1524130, 1540123, 1542103, 1543102,
  1543201].map (tail 7 · [])

/-- A table without `0, 1, 2, 3, 4, 5`. -/
def six : List (List Nat) := [
  1, 101, 102, 103, 104, 105, 112, 113, 114, 115, 123, 124, 125, 134, 135, 145, 1210, 1310, 1320, 1321, 1410, 1420,
  1421, 1430, 1431, 1432, 1510, 1520, 1521, 1530, 1531, 1532, 1540, 1541, 1542, 1543, 10213, 10214, 10215, 10312,
  10314, 10315, 10324, 10325, 10412, 10413, 10415, 10423, 10425, 10435, 10512, 10513, 10514, 10523, 10524, 10534,
  11203, 11204, 11205, 11302, 11304, 11305, 11324, 11325, 11402, 11403, 11405, 11423, 11425, 11435, 11502, 11503,
  11504, 11523, 11524, 11534, 12301, 12304, 12305, 12314, 12315, 12401, 12403, 12405, 12413, 12415, 12435, 12501,
  12503, 12504, 12513, 12514, 12534, 13401, 13402, 13405, 13412, 13415, 13425, 13501, 13502, 13504, 13512, 13514,
  13524, 14501, 14502, 14503, 14512, 14513, 14523, 101234, 101235, 101245, 101345, 101542, 101543, 102345, 102431,
  102531, 102543, 103421, 103521, 103542, 104521, 104531, 110254, 110354, 110432, 110532, 112345, 112430, 112530,
  112543, 113420, 113520, 113542, 114520, 114530, 120143, 120153, 120453, 120541, 121034, 121035, 121045, 121453,
  121540, 123410, 123510, 123540, 123541, 124510, 130142, 130152, 130452, 130541, 131024, 131025, 131045, 131452,
  131540, 132041, 132051, 132054, 132140, 132150, 132154, 132450, 132451, 134510, 140132, 140251, 140351, 140532,
  141023, 141052, 141053, 141250, 141350, 141532, 142015, 142031, 142035, 142130, 142135, 142530, 142531, 143015,
  143021, 143025, 143120, 143125, 143520, 143521, 150132, 150241, 150341, 150432, 151023, 151042, 151043, 151240,
  151340, 151432, 152014, 152031, 152034, 152130, 152134, 152430, 152431, 153014, 153021, 153024, 153120, 153124,
  153420, 153421, 154012, 154013, 154023, 154123, 154210, 154310, 1012354, 1013245, 1014532, 1021435, 1021534,
  1024513, 1031425, 1031524, 1032541, 1034512, 1041253, 1041352, 1042351, 1043215, 1051243, 1051342, 1052341,
  1053214, 1054213, 1054312, 1102345, 1104523, 1120435, 1120534, 1124503, 1130425, 1130524, 1132540, 1134502,
  1140253, 1140352, 1142350, 1143205, 1150243, 1150342, 1152340, 1153204, 1154203, 1154302, 1203415, 1203514,
  1210543, 1213405, 1213504, 1230154, 1230451, 1231450, 1240135, 1240531, 1241530, 1243105, 1243501, 1250134,
  1250431, 1251430, 1253104, 1253401, 1254103, 1302415, 1302514, 1310542, 1312405, 1312504, 1320145, 1340125,
  1340521, 1341520, 1342105, 1342501, 1350124, 1350421, 1351420, 1352104, 1352401, 1354102, 1401523, 1402315,
  1410325, 1412305, 1420513, 1421503, 1430512, 1431502, 1432510, 1450213, 1450312, 1451203, 1451302, 1452310,
  1453201, 1501423, 1502314, 1510324, 1512304, 1520413, 1521403, 1530412, 1531402, 1532410, 1540321, 1541320,
  1542301].map (tail 7 · [])

/-- What is checked about them, for the letters below `n`: they have one tail too many, and it is `w`, which isn't there. -/
def lacks (n : Nat) (ws : List (List Nat)) (w : List Nat) : Bool :=
  quick ws (List.range n) && decide (ws.length = low n + 1) && (ws.all fun v => decide v.Nodup && v.all (Nat.blt · n)) &&
    enough (List.range n) w ws && !ws.any (Absent.same w)

theorem lacks_iff {n : Nat} (h₄ : 4 ≤ n) {ws : List (List Nat)} {w : List Nat} (h : lacks n ws w = true) :
    Surplus ws w (List.range n) := by
  obtain ⟨h, h₅⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, e⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have h₃ := fun v hv => Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₃ v hv)
  have O : OneMore ws (List.range n) := ⟨quick_passes h₁ fun _ ht => (List.mem_filter.mp ht).1,
    List.length_range ▸ of_decide_eq_true h₂, fun v hv => of_decide_eq_true (h₃ v hv).1,
    fun v hv x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp (h₃ v hv).2 x hx))⟩
  have e := O.extra_eq (w := w) (Absent.range_nodup n) (List.length_range ▸ h₄) fun m hm => by
    have := Nat.le_of_ble_eq_true (List.all_eq_true.mp e m hm)
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    refine Nat.le_trans this (Nat.le_of_eq (congrArg _ (List.filter_congr fun v _ => ?_)))
    rw [Bool.eq_iff_iff, meets_iff]
    exact beq_iff_eq.symm
  refine e ▸ O.surplus (Absent.range_nodup n) (List.length_range ▸ h₄) O.passes.1 fun hw => ?_
  rw [List.any_eq_true.mpr ⟨_, hw, Absent.same_iff.mpr e⟩] at h₅
  cases h₅

theorem four_ok : lacks 6 four [0, 1, 2, 3] = true := by decide +kernel
theorem five_ok : lacks 6 five [0, 1, 2, 3, 4] = true := by decide +kernel
theorem six_ok : lacks 6 six [0, 1, 2, 3, 4, 5] = true := by decide +kernel

/-- **With six fields a tail can be the absent one exactly if it has four fields or more.** -/
theorem exactly {w : List Nat} (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ List.range 6) :
    (∃ ws, Surplus ws w (List.range 6)) ↔ 4 ≤ w.length := by
  constructor
  · exact fun ⟨_, S⟩ => at_least_four (Absent.range_nodup 6) (by decide) hw ho S
  · intro h
    -- the letters of `w` and then the others are new names for `0` to `5`
    have hr : ((List.range 6).filter fun x => decide (x ∉ w)).Nodup := (Absent.range_nodup 6).sublist List.filter_sublist
    have hq : (w ++ (List.range 6).filter fun x => decide (x ∉ w)).Nodup := List.nodup_append.mpr
      ⟨hw, hr, fun x hx y hy e => of_decide_eq_true (List.mem_filter.mp hy).2 (e ▸ hx)⟩
    have P : (List.range 6).Perm (w ++ (List.range 6).filter fun x => decide (x ∉ w)) :=
      Absent.perm_of (Absent.range_nodup 6) hq fun x => by
        rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
        by_cases e : x ∈ w
        · exact ⟨fun _ => .inl e, fun _ => ho x e⟩
        · exact ⟨fun h => .inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩
    generalize (List.range 6).filter (fun x => decide (x ∉ w)) = r at P hq
    have inj := move_inj P hq
    have m := move_list P.length_eq (Absent.range_nodup 6)
    have hm : ∀ x, x ∈ (List.range 6).map (move (List.range 6) (w ++ r)) ↔ x ∈ List.range 6 := fun x => by
      rw [m]; exact P.mem_iff.symm
    have key {ws : List (List Nat)} {k : Nat} (hk : w.length = k) (e : List.range 6 = List.range k ++ List.range' k (6 - k))
        (S : Surplus ws (List.range k) (List.range 6)) : ∃ ws, Surplus ws w (List.range 6) := by
      have S := (S.map inj).congr hm
      rw [e, List.map_append] at m
      rw [e] at S
      obtain ⟨m, _⟩ := List.append_inj m (by rw [List.length_map, List.length_range, hk])
      rw [m] at S
      exact ⟨_, e ▸ S⟩
    have h₆ : w.length ≤ 6 := length_le_of_nodup hw ho
    rcases (by omega : w.length = 4 ∨ w.length = 5 ∨ w.length = 6) with h | h | h
    · exact key h (by decide) (lacks_iff (by decide) four_ok)
    · exact key h (by decide) (lacks_iff (by decide) five_ok)
    · exact key h (by decide) (lacks_iff (by decide) six_ok)

/-! ## Controls -/

/-- **A surplus tail of three fields that is there**: any tight table and `0, 1, 2`. -/
theorem present_three : ∀ t ∈ REP74.six, OneMore (gone :: REP74.tails t) (List.range 6) ∧
    extra (gone :: REP74.tails t) (List.range 6) = gone := fun t ht =>
  tight_extra (REP74.six_tight t ht).1 (Absent.range_nodup 6) (by decide) (by decide) (by decide)

/-- With five fields, `0, 1, 2` can be absent, with the pairs `0, 1`, `1, 2`, `2, 0`. -/
def five_cyclic : List (List Nat) := [
  1, 101, 103, 104, 112, 113, 114, 120, 123, 124, 134, 1021, 1102, 1302, 1310, 1321, 1402, 1410, 1421, 1430, 1431,
  1432, 10123, 10124, 10243, 10312, 10314, 10342, 10412, 11043, 11320, 11324, 11340, 11420, 11423, 12103, 12104,
  12301, 12304, 12314, 12401, 12413, 13041, 13240, 13412, 14013, 14203, 101432, 103241, 104213, 110234, 112403,
  113042, 120134, 120431, 121430, 123410, 130214, 131204, 131402, 134201, 140231, 141032, 141230, 143012, 143210].map (tail 7 · [])

/-- And with the pairs `0, 1`, `0, 2`, `1, 2`. -/
def five_forward : List (List Nat) := [
  1, 101, 102, 103, 104, 112, 113, 114, 123, 124, 134, 1021, 1120, 1310, 1320, 1321, 1410, 1420, 1421, 1430, 1431,
  1432, 10123, 10124, 10312, 10314, 10324, 10412, 10413, 10423, 11302, 11304, 11324, 11402, 11403, 11423, 12103,
  12104, 12301, 12304, 12314, 12401, 12403, 12413, 13401, 13402, 13412, 101342, 102143, 102341, 110432, 112034,
  112430, 120431, 121340, 130421, 131024, 131420, 132014, 132410, 140321, 141023, 141320, 142013, 142310, 143012].map (tail 7 · [])

theorem not_for_five : lacks 5 five_cyclic gone = true ∧ lacks 5 five_forward gone = true ∧
    [2, 0] ∈ five_cyclic ∧ [0, 2] ∈ five_forward := by decide +kernel

/-- Some starts, and their certificates. -/
def few : List (List (List Nat)) := (starts.drop 1).take 4
def fewCerts : List (List Nat) := ((cut easy []).drop 1).take 4

/-- **A lost step**: a certificate of 28 steps is refused without any one of them, except step 15, which it doesn't need. -/
theorem lost : closed S₆ 11 gone few fewCerts = true ∧ (fewCerts.map List.length = [3, 28, 3, 3]) ∧ ∀ i < 28,
    closed S₆ 11 gone ((few.drop 1).take 1) ((fewCerts.drop 1).map (·.eraseIdx i)) = decide (i = 15) := by decide +kernel

/-- A start without a certificate is refused, and so is a start that leaves a demand of the absent tail open. -/
theorem left_out : closed S₆ 11 gone few (fewCerts.take 3) = false := by decide +kernel
theorem open_demand : ∀ C ∈ few, enough (List.range 6) gone (C.erase [3, 0, 1, 2]) = false := by decide +kernel

/-- **A false quota**: a third word for a demand of the absent tail, and a second one for another demand. -/
theorem third : put (List.range 6) gone [1, 2, 0] [[1, 2], [1, 0, 2]] = none ∧
    (put (List.range 6) gone [1, 0, 2] [[1, 2]]).isSome = true := by decide +kernel
theorem second : put (List.range 6) gone [4, 3] [[3, 4]] = none := by decide +kernel

/-- Without the choice of a direction there are 81 starts instead of 54. -/
theorem both_ways : (contexts (List.range 6) [gone] gone (List.range 6) [[[], [3, 4], [3, 5], [4, 5]]]).length = 81 ∧
    starts.length = 54 := by decide +kernel

end Cleap.Tests.REP95

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.meets_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.meets_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.Part.meet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.Part.meet
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.goes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.goes_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.put_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.put_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.mem_twos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.mem_twos
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.grow_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.grow_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.contexts_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.contexts_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.start_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.start_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.shared
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.in_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.in_words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.asks_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.asks_all
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.fits_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.fits_start
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.Fits.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.Fits.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.fits_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.fits_push
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.start_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.start_look
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.closed_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.closed_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.closed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.closed_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Extra.OneMore.surplus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Extra.OneMore.surplus
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Extra.OneMore.extra_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Extra.OneMore.extra_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Surplus.within
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Surplus.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Surplus.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.pos_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.pos_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.label_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.label_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.label_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.label_list
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.six_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.six_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.named
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.turned_turned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.turned_turned
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Missing.normal_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Missing.normal_of
/-- info: 'Cleap.Tests.REP95.good₆' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.good₆
/-- info: 'Cleap.Tests.REP95.easy_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.easy_closed
/-- info: 'Cleap.Tests.REP95.first_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.first_half
/-- info: 'Cleap.Tests.REP95.second_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.second_half
/-- info: 'Cleap.Tests.REP95.last_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.last_closed
/-- info: 'Cleap.Tests.REP95.all_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.all_closed
/-- info: 'Cleap.Tests.REP95.no_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.no_normal
/-- info: 'Cleap.Tests.REP95.not_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.not_three
/-- info: 'Cleap.Tests.REP95.at_least_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.at_least_four
/-- info: 'Cleap.Tests.REP95.fields_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.fields_four
/-- info: 'Cleap.Tests.REP95.missing_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.missing_four
/-- info: 'Cleap.Tests.REP95.lacks_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.lacks_iff
/-- info: 'Cleap.Tests.REP95.four_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.four_ok
/-- info: 'Cleap.Tests.REP95.five_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.five_ok
/-- info: 'Cleap.Tests.REP95.six_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.six_ok
/-- info: 'Cleap.Tests.REP95.exactly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.exactly
/-- info: 'Cleap.Tests.REP95.present_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.present_three
/-- info: 'Cleap.Tests.REP95.not_for_five' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.not_for_five
/-- info: 'Cleap.Tests.REP95.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.lost
/-- info: 'Cleap.Tests.REP95.left_out' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.left_out
/-- info: 'Cleap.Tests.REP95.open_demand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.open_demand
/-- info: 'Cleap.Tests.REP95.third' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.third
/-- info: 'Cleap.Tests.REP95.second' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.second
/-- info: 'Cleap.Tests.REP95.both_ways' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP95.both_ways
