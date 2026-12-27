import Cleap.Tests.REP109Seven
import Cleap.Tests.REP120Data
import Cleap.Tests.REP120Kinds

/-!
# Cleap.Tests.REP120Three: two surplus lists with three common fields (step REP120)

doc/TASK-LEAN-AFTER-1147.md; results in doc/reports/REPORT-REP120.md. A table for seven fields has at most two surplus lists.
Each has four fields or more, and all have the same three fields. By step REP118 the table is in one order, and by step REP94
each of the three fields gives a six-field face that is one of six tables. That is a kind, as in `Cleap.Tests.REP120Kinds`.

* `good`, **`fits`**: which two faces agree. The others clash, by `hints`. So there are 110 kinds (`kinds`, **`sizes`**), and
  8 are the same backwards.
* **`no_cert`**: the weights exclude 35 kinds. **`no_back`**: and 28 more are one of these backwards.
* **`left_kinds`**: so the table has one of the 47 kinds in `left`. Nothing is known about these.
* `seven` (an importing client): the same for 1,959 tails that are enough for seven fields.
* Controls: `wrong_set`, `three_lists`, `left_light`: what the weights don't show.
-/

namespace Cleap.Tests.REP120

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Pack
open Cleap.Trace.Obs.FieldsEnv.Absent (Word Kind Upto upto has has_iff nth and_iff)
open Cleap.Tests.REP94 (words)

/-! ## The kinds -/

/-- The faces that agree: a missing field with the number of a table, twice. -/
def good : List ((Nat × Nat) × (Nat × Nat)) := [
  ((0, 0), (1, 0)), ((0, 0), (1, 4)), ((0, 0), (1, 5)), ((0, 1), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (1, 2)),
  ((0, 2), (1, 3)), ((0, 2), (2, 2)), ((0, 2), (2, 3)), ((0, 3), (1, 2)), ((0, 3), (1, 3)), ((0, 3), (2, 2)),
  ((0, 3), (2, 3)), ((0, 4), (1, 0)), ((0, 4), (1, 4)), ((0, 4), (1, 5)), ((0, 4), (2, 0)), ((0, 4), (2, 4)),
  ((0, 4), (2, 5)), ((0, 5), (1, 0)), ((0, 5), (1, 4)), ((0, 5), (1, 5)), ((0, 5), (2, 0)), ((0, 5), (2, 4)),
  ((0, 5), (2, 5)), ((1, 0), (2, 0)), ((1, 1), (2, 1)), ((1, 2), (2, 2)), ((1, 2), (2, 3)), ((1, 2), (3, 0)),
  ((1, 2), (4, 0)), ((1, 3), (2, 2)), ((1, 3), (2, 3)), ((1, 4), (2, 4)), ((1, 4), (2, 5)), ((1, 5), (2, 4)),
  ((1, 5), (2, 5)), ((2, 0), (3, 0)), ((2, 0), (3, 3)), ((2, 0), (3, 4)), ((2, 0), (3, 5)), ((2, 0), (4, 0)),
  ((2, 0), (4, 3)), ((2, 0), (4, 4)), ((2, 0), (4, 5)), ((2, 0), (5, 1)), ((2, 1), (3, 1)), ((2, 1), (4, 1)),
  ((2, 2), (3, 2)), ((2, 2), (4, 2)), ((2, 3), (3, 0)), ((2, 3), (3, 3)), ((2, 3), (3, 4)), ((2, 3), (3, 5)),
  ((2, 3), (4, 0)), ((2, 3), (4, 3)), ((2, 3), (4, 4)), ((2, 3), (4, 5)), ((2, 4), (3, 0)), ((2, 4), (3, 3)),
  ((2, 4), (3, 4)), ((2, 4), (3, 5)), ((2, 4), (4, 0)), ((2, 4), (4, 3)), ((2, 4), (4, 4)), ((2, 4), (4, 5)),
  ((2, 5), (3, 0)), ((2, 5), (3, 3)), ((2, 5), (3, 4)), ((2, 5), (3, 5)), ((2, 5), (4, 0)), ((2, 5), (4, 3)),
  ((2, 5), (4, 4)), ((2, 5), (4, 5)), ((3, 0), (4, 0)), ((3, 0), (4, 3)), ((3, 0), (4, 4)), ((3, 0), (4, 5)),
  ((3, 0), (5, 1)), ((3, 1), (4, 1)), ((3, 2), (4, 2)), ((3, 3), (4, 0)), ((3, 3), (4, 3)), ((3, 3), (4, 4)),
  ((3, 3), (4, 5)), ((3, 4), (4, 0)), ((3, 4), (4, 3)), ((3, 4), (4, 4)), ((3, 4), (4, 5)), ((3, 5), (4, 0)),
  ((3, 5), (4, 3)), ((3, 5), (4, 4)), ((3, 5), (4, 5)), ((4, 0), (5, 0)), ((4, 0), (6, 3)), ((4, 0), (6, 4)),
  ((4, 1), (5, 1)), ((4, 1), (5, 5)), ((4, 1), (6, 1)), ((4, 1), (6, 5)), ((4, 2), (5, 2)), ((4, 2), (6, 2)),
  ((4, 3), (5, 3)), ((4, 3), (5, 4)), ((4, 3), (6, 3)), ((4, 3), (6, 4)), ((4, 4), (5, 3)), ((4, 4), (5, 4)),
  ((4, 4), (6, 3)), ((4, 4), (6, 4)), ((4, 5), (5, 1)), ((4, 5), (5, 5)), ((4, 5), (6, 1)), ((4, 5), (6, 5)),
  ((5, 0), (6, 0)), ((5, 0), (6, 3)), ((5, 0), (6, 4)), ((5, 1), (6, 1)), ((5, 1), (6, 5)), ((5, 2), (6, 2)),
  ((5, 3), (6, 0)), ((5, 3), (6, 3)), ((5, 3), (6, 4)), ((5, 4), (6, 0)), ((5, 4), (6, 3)), ((5, 4), (6, 4)),
  ((5, 5), (6, 1)), ((5, 5), (6, 5))]

/-- All faces. -/
def faces : List (Nat × Nat) := (Upto 6).flatMap fun m => (List.range 6).map (m, ·)

/-- All pairs of faces, the one with the smaller missing field first. -/
def pairs : List ((Nat × Nat) × (Nat × Nat)) := faces.flatMap fun a =>
  (faces.filter fun b => Nat.blt a.1 b.1).map (a, ·)

/-- For each pair that clashes the two words, and the field without which they are the same. `0` says nothing. -/
def hints : List Nat := [
  0, 813, 58230, 68010, 0, 0, 42854, 33726, 58230, 68010, 26880, 16448, 1, 1, 58193, 67973, 1, 1, 3, 3, 58194, 67974, 3, 3,
  1313, 6544, 58200, 67980, 105633, 1639, 31871, 3183, 58290, 68070, 9377, 2205, 656, 0, 58239, 68019, 7828, 656, 1305, 0,
  58239, 68019, 105625, 1631, 1307, 6543, 58186, 67966, 105627, 1633, 31973, 6545, 58223, 68003, 13065, 5241, 83756, 88972,
  58197, 67977, 80822, 33878, 83756, 88972, 58279, 68059, 80822, 33878, 48457, 105507, 0, 0, 17813, 11619, 48457, 105507, 0,
  0, 17813, 11619, 31814, 3126, 58225, 68005, 9320, 2148, 31625, 2937, 58297, 68077, 9131, 1959, 31630, 2942, 58303, 68083,
  9136, 1964, 38826, 19266, 58277, 68057, 9486, 2314, 67689, 26613, 0, 0, 12269, 4771, 67689, 26613, 0, 0, 12269, 4771, 1,
  1, 58177, 67957, 1, 1, 31790, 3102, 58267, 68047, 9296, 2124, 31633, 2945, 58306, 68086, 9139, 1967, 31652, 2964, 58200,
  67980, 9158, 1986, 0, 654, 58071, 67851, 0, 0, 0, 653, 58071, 67851, 0, 0, 5105, 6084, 58246, 68026, 12603, 5105, 27, 27,
  58217, 67997, 27, 27, 31625, 2937, 58193, 67973, 9131, 1959, 31635, 2947, 58270, 68050, 9141, 1969, 0, 5881, 58050, 67830,
  0, 0, 0, 653, 58050, 67830, 0, 0, 5083, 6062, 58224, 68004, 12581, 5083, 4, 4, 58204, 67984, 4, 4, 83755, 88971, 58249,
  68029, 80821, 33877, 83755, 88971, 58261, 68041, 80821, 33877, 0, 105446, 58230, 68010, 17752, 11558, 63897, 327, 58193,
  67973, 327, 327, 63899, 329, 58194, 67974, 329, 329, 63905, 26430, 58200, 67980, 335, 335, 67083, 1879, 58290, 68070,
  8399, 1227, 63897, 0, 58239, 68019, 327, 327, 63899, 26429, 58186, 67966, 329, 329, 50663, 26431, 58223, 68003, 12087,
  4589, 96470, 92558, 58197, 67977, 86690, 92558, 96470, 92558, 58279, 68059, 86690, 92558, 48457, 105507, 0, 0, 17813,
  11619, 0, 1822, 58225, 68005, 8342, 1170, 0, 1633, 58297, 68077, 8153, 981, 49622, 1638, 58303, 68083, 8158, 986, 50664,
  3292, 58277, 68057, 19266, 60994, 67689, 26613, 0, 0, 12269, 4771, 63897, 327, 58177, 67957, 327, 327, 67000, 1798, 58267,
  68047, 8318, 1146, 66849, 1641, 58306, 68086, 8161, 989, 66863, 1660, 58200, 67980, 8180, 1008, 63897, 327, 58071, 67851,
  0, 0, 67045, 26622, 58246, 68026, 24339, 48463, 63923, 353, 58217, 67997, 353, 353, 66835, 1633, 58193, 67973, 8153, 981,
  66845, 1643, 58270, 68050, 8163, 991, 63897, 327, 58050, 67830, 0, 0, 67023, 26600, 58224, 68004, 24317, 48441, 63900,
  330, 58204, 67984, 330, 330, 96469, 92557, 58249, 68029, 86689, 92557, 96469, 92557, 58261, 68041, 86689, 92557, 0, 979,
  67483, 0, 0, 0, 0, 981, 67485, 0, 0, 0, 335, 0, 67491, 335, 104981, 105633, 19490, 2857, 80775, 45244, 74910, 67738, 329,
  0, 67485, 329, 104975, 105627, 6545, 0, 106083, 5893, 70441, 63269, 93210, 95166, 84408, 64848, 95492, 94840, 93210,
  95166, 84408, 64848, 95492, 94840, 17797, 2800, 0, 43225, 73217, 66045, 17614, 2611, 0, 43042, 73034, 65862, 17615, 2616,
  65270, 43043, 73035, 65863, 17636, 3618, 106084, 43064, 73056, 65884, 0, 979, 67483, 0, 0, 0, 0, 2776, 80692, 0, 0, 0,
  19338, 2619, 80541, 45092, 74758, 67586, 19408, 2638, 80555, 45162, 74828, 67656, 0, 30207, 80737, 0, 0, 0, 0, 1005,
  67509, 0, 0, 0, 16796, 2611, 80527, 40268, 75476, 68304, 16872, 2621, 80537, 40344, 75552, 68380, 0, 30185, 80715, 0, 0,
  0, 0, 982, 67486, 0, 0, 0, 93209, 95165, 84407, 64847, 95491, 94839, 93209, 95165, 84407, 64847, 95491, 94839, 0, 78243,
  11739, 0, 0, 0, 987, 0, 11745, 105633, 8811, 1313, 28292, 78163, 5143, 79474, 49156, 33182, 7197, 0, 44143, 55771, 13717,
  50881, 86364, 85712, 95166, 60610, 84734, 79518, 86364, 85712, 95166, 60610, 84734, 79518, 25764, 77917, 0, 59342, 47932,
  51192, 25765, 77922, 44732, 59343, 47933, 51193, 25786, 78924, 44144, 59364, 47954, 51214, 0, 78082, 5060, 0, 0, 0, 28140,
  77925, 4909, 79322, 49004, 33030, 28210, 77944, 4923, 79392, 49074, 33100, 0, 78267, 11763, 0, 0, 0, 23968, 77917, 4895,
  84930, 51352, 43528, 24044, 77927, 4905, 85006, 51428, 43604, 0, 78244, 11740, 0, 0, 0, 86363, 85711, 95165, 60609, 84733,
  79517, 86363, 85711, 95165, 60609, 84733, 79517, 0, 98077, 20221, 41085, 60319, 97751, 4161, 98077, 5469, 0, 0, 97751,
  90602, 0, 97774, 25076, 6168, 0, 90602, 0, 97774, 25076, 6168, 0, 3920, 98099, 0, 24135, 5553, 97773, 4596, 98099, 0,
  24156, 5574, 97773, 3923, 97876, 5235, 0, 0, 97550, 3942, 97876, 5249, 0, 0, 97550, 3915, 97818, 5221, 0, 0, 97492, 3925,
  97818, 5231, 0, 0, 97492, 90601, 0, 97773, 25075, 6167, 0, 90601, 0, 97773, 25075, 6167, 0, 0, 98077, 12641, 0, 0, 97751,
  90602, 0, 97774, 25076, 6168, 0, 105656, 98099, 0, 24482, 7530, 97773, 0, 97876, 12421, 0, 0, 97550, 0, 97818, 12403, 0,
  0, 97492, 90601, 0, 97773, 25075, 6167, 0]

/-- The pairs whose hint is wrong or missing. -/
def sift : List ((Nat × Nat) × (Nat × Nat)) → List Nat → List ((Nat × Nat) × (Nat × Nat))
  | [], _ => []
  | ps, [] => ps
  | p :: ps, h :: hs => bif clash p.1 p.2 (h % 326) (h / 326 % 326) (h / 326 / 326) then sift ps hs else p :: sift ps hs

/-- A pair that never clashes is among them. -/
theorem sift_iff {p : (Nat × Nat) × (Nat × Nat)} (no : ∀ i j c, clash p.1 p.2 i j c = false) :
    ∀ {ps : List ((Nat × Nat) × (Nat × Nat))} {hs : List Nat}, p ∈ ps → p ∈ sift ps hs
  | _ :: _, [], h => h
  | q :: ps, n :: hs, h => by
    unfold sift
    rcases List.mem_cons.mp h with rfl | h
    · rw [no]; exact List.mem_cons_self
    · cases clash q.1 q.2 (n % 326) (n / 326 % 326) (n / 326 / 326) with
      | true => exact sift_iff no h
      | false => exact List.mem_cons_of_mem _ (sift_iff no h)

/-- Whether a pair is in a list. -/
def listed (l : List ((Nat × Nat) × (Nat × Nat))) (a b : Nat × Nat) : Bool :=
  l.any fun c => Nat.beq c.1.1 a.1 && Nat.beq c.1.2 a.2 && Nat.beq c.2.1 b.1 && Nat.beq c.2.2 b.2

theorem listed_iff {l : List ((Nat × Nat) × (Nat × Nat))} {a b : Nat × Nat} : listed l a b = true ↔ (a, b) ∈ l := by
  unfold listed
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨_, _⟩, _, _⟩, h, e⟩
    obtain ⟨e, e₄⟩ := and_iff.mp e
    obtain ⟨e, e₃⟩ := and_iff.mp e
    obtain ⟨e₁, e₂⟩ := and_iff.mp e
    cases Absent.beq_iff.mp e₁; cases Absent.beq_iff.mp e₂; cases Absent.beq_iff.mp e₃; cases Absent.beq_iff.mp e₄
    exact h
  · exact fun h => ⟨_, h, by simp only [Nat.beq_refl, Bool.and_self]⟩

/-- **Each two faces that aren't in `good` clash.** -/
theorem fits : ((sift pairs hints).all fun p => listed good p.1 p.2) = true := by decide +kernel

/-- What can come after a face. -/
def after (a : Nat × Nat) : List (Nat × Nat) := (good.filter fun p => Nat.beq p.1.1 a.1 && Nat.beq p.1.2 a.2).map (·.2)

theorem mem_after {a b : Nat × Nat} : b ∈ after a ↔ (a, b) ∈ good := by
  unfold after
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a', b'⟩, h, rfl⟩
    obtain ⟨h, e⟩ := List.mem_filter.mp h
    obtain ⟨e₁, e₂⟩ := and_iff.mp e
    exact Prod.ext (Absent.beq_iff.mp e₁) (Absent.beq_iff.mp e₂) ▸ h
  · exact fun h => ⟨_, List.mem_filter.mpr ⟨h, by simp only [Nat.beq_refl, Bool.and_self]⟩, rfl⟩

/-- Three faces that agree. -/
def kinds : List Kind := good.flatMap fun p => ((after p.2).filter (listed good p.1)).map fun c => [p.1, p.2, c]

/-- Which kinds each set of weights excludes. -/
def certs : List (Nat × List Kind) := [
  (0, [[(2, 3), (3, 3), (4, 3)], [(2, 3), (3, 3), (4, 4)], [(2, 3), (3, 3), (4, 5)]]),
  (1, [[(2, 4), (3, 4), (4, 4)]]),
  (2, [[(2, 0), (3, 4), (4, 4)], [(2, 0), (3, 5), (4, 4)]]),
  (3, [[(2, 3), (3, 4), (4, 5)], [(2, 4), (3, 3), (4, 5)], [(2, 4), (3, 4), (4, 5)], [(2, 5), (3, 3), (4, 5)],
    [(2, 5), (3, 4), (4, 5)]]),
  (4, [[(2, 0), (3, 0), (4, 3)], [(2, 0), (3, 5), (4, 3)]]),
  (5, [[(2, 4), (3, 0), (4, 4)], [(2, 4), (3, 0), (4, 5)], [(2, 5), (3, 0), (4, 4)], [(2, 5), (3, 0), (4, 5)]]),
  (6, [[(2, 4), (3, 3), (4, 3)], [(2, 4), (3, 3), (4, 4)], [(2, 5), (3, 3), (4, 3)], [(2, 5), (3, 3), (4, 4)]]),
  (7, [[(2, 4), (3, 4), (4, 3)], [(2, 5), (3, 0), (4, 3)], [(2, 5), (3, 4), (4, 3)]]),
  (8, [[(2, 0), (3, 4), (4, 0)], [(2, 0), (3, 5), (4, 0)]]),
  (9, [[(2, 0), (3, 3), (4, 5)], [(2, 0), (3, 4), (4, 5)], [(2, 0), (3, 5), (4, 5)]]),
  (10, [[(2, 0), (3, 3), (4, 3)], [(2, 0), (3, 4), (4, 3)]]),
  (11, [[(2, 0), (3, 3), (4, 4)]]),
  (12, [[(2, 3), (3, 0), (4, 5)]]),
  (13, [[(2, 0), (3, 0), (4, 5)]]),
  (14, [[(4, 5), (5, 1), (6, 5)]])]

/-- The kinds that no weights exclude. -/
def left : List Kind := [
  [(0, 1), (1, 1), (2, 1)], [(0, 2), (1, 2), (2, 2)], [(0, 2), (1, 2), (2, 3)], [(0, 2), (1, 3), (2, 2)],
  [(0, 2), (1, 3), (2, 3)], [(0, 3), (1, 2), (2, 2)], [(0, 3), (1, 3), (2, 2)], [(0, 3), (1, 3), (2, 3)],
  [(0, 4), (1, 0), (2, 0)], [(0, 4), (1, 4), (2, 4)], [(0, 4), (1, 4), (2, 5)], [(0, 4), (1, 5), (2, 4)],
  [(0, 4), (1, 5), (2, 5)], [(0, 5), (1, 0), (2, 0)], [(0, 5), (1, 4), (2, 4)], [(0, 5), (1, 4), (2, 5)],
  [(0, 5), (1, 5), (2, 4)], [(0, 5), (1, 5), (2, 5)], [(1, 2), (2, 3), (3, 0)], [(1, 2), (2, 3), (4, 0)],
  [(1, 2), (3, 0), (4, 0)], [(2, 0), (3, 0), (4, 0)], [(2, 0), (3, 0), (4, 4)], [(2, 0), (3, 0), (5, 1)],
  [(2, 0), (4, 5), (5, 1)], [(2, 1), (3, 1), (4, 1)], [(2, 2), (3, 2), (4, 2)], [(2, 4), (3, 0), (4, 0)],
  [(3, 0), (4, 5), (5, 1)], [(4, 0), (5, 0), (6, 3)], [(4, 0), (5, 0), (6, 4)], [(4, 1), (5, 1), (6, 1)],
  [(4, 1), (5, 1), (6, 5)], [(4, 1), (5, 5), (6, 1)], [(4, 1), (5, 5), (6, 5)], [(4, 2), (5, 2), (6, 2)],
  [(4, 3), (5, 3), (6, 3)], [(4, 3), (5, 3), (6, 4)], [(4, 3), (5, 4), (6, 3)], [(4, 3), (5, 4), (6, 4)],
  [(4, 4), (5, 3), (6, 3)], [(4, 4), (5, 3), (6, 4)], [(4, 4), (5, 4), (6, 3)], [(4, 4), (5, 4), (6, 4)],
  [(4, 5), (5, 1), (6, 1)], [(4, 5), (5, 5), (6, 1)], [(4, 5), (5, 5), (6, 5)]]

/-- Whether two kinds are the same. -/
def same : Kind → Kind → Bool
  | [], [] => true
  | a :: k, b :: l => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && same k l
  | _, _ => false

theorem same_iff : ∀ {k l : Kind}, same k l = true ↔ k = l
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨nofun, nofun⟩
  | _ :: _, [] => ⟨nofun, nofun⟩
  | (a, b) :: k, (c, d) :: l => by
    unfold same
    rw [Bool.and_eq_true, Bool.and_eq_true, same_iff, Absent.beq_iff, Absent.beq_iff, List.cons.injEq, Prod.mk.injEq]

/-- **There is nothing else**: each kind is excluded, or excluded backwards, or left. -/
theorem all_kinds : (kinds.all fun k => (certs.any fun c => c.2.any fun l => same l k || same l (turn k)) ||
    left.any (same k)) = true := by decide +kernel

/-- **How many there are**: 128 pairs of faces, 110 kinds, 35 excluded by weights, 47 left, and 8 the same backwards. Of the
excluded ones 61 lack the fields `2`, `3` and `4`. -/
theorem sizes : good.length = 128 ∧ kinds.length = 110 ∧ (certs.flatMap (·.2)).length = 35 ∧ left.length = 47 ∧
    (kinds.filter fun k => same k (turn k)).length = 8 ∧
    (kinds.filter fun k => !left.any (same k) && same (k.map fun b => (b.1, 0)) [(2, 0), (3, 0), (4, 0)]).length = 61 := by
  decide +kernel

/-! ## The weights exclude their kinds -/

/-- What the words of a kind weigh together, one face after the other. -/
noncomputable def heft : List Nat → Kind → Nat
  | _, [] => 0
  | seen, (m, b) :: k => Nat.add (sum (look demands tails full)
      (((List.range 326).map (Kind.word REP74.six 6 m b)).filter fun v => seen.all (has · v))) (heft (m :: seen) k)

theorem heft_eq : ∀ (seen : List Nat) (k : Kind), heft seen k = sum (look demands tails full) (words seen k)
  | _, [] => rfl
  | _, (_, _) :: k => (congrArg _ (heft_eq _ k)).trans sum_append.symm

/-- Whether the demands weigh more than the words of a kind and `n` surplus lists. -/
noncomputable def heavy (n j : Nat) (k : Kind) : Bool :=
  Nat.blt (dig j (heft [] k) + 448888832 + n * nth 0 bound j) (dig j all + 229376 * (words [] k).length) &&
    Nat.ble (words [] k).length 9000

/-- The fields that are missing, for each set. -/
def common (j : Nat) : Word := bif Nat.beq j 14 then [4, 5, 6] else [2, 3, 4]

theorem certs_ok : (certs.all fun c => Nat.blt c.1 15 && c.2.all fun k => heavy 2 c.1 k) = true := by decide +kernel

theorem certs_fields : ∀ c ∈ certs, ∀ k ∈ c.2, k.map (·.1) = common c.1 := by decide +kernel

theorem low_common : ∀ j < 15, Low j (common j) := fun j hj => by
  by_cases e : j = 14
  · subst e; exact low_high.2
  · unfold common
    rw [Bool.eq_false_iff.mpr fun h => e (Absent.beq_iff.mp h)]
    exact low_high.1 j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) e)

variable {ws rs : List Word} {k : Kind}

/-- **No table has a kind of a certificate.** -/
theorem no_cert {c : Nat × List Kind} (hc : c ∈ certs) (hk : k ∈ c.2) (N : Normal ws rs (k.map (·.1))) : ¬ Has ws k := fun h => by
  obtain ⟨hj, hw⟩ := and_iff.mp (List.all_eq_true.mp certs_ok c hc)
  have hj : c.1 < 15 := Nat.le_of_ble_eq_true hj
  obtain ⟨h₁, h₂⟩ := and_iff.mp (List.all_eq_true.mp hw k hk)
  have h₁ := Nat.le_of_ble_eq_true h₁
  rw [heft_eq] at h₁
  have inside : ∀ v ∈ words [] k, v ∈ ws := fun v hv =>
    (List.mem_filter.mp ((N.known_perm [] (fun b hb => List.mem_map_of_mem hb) h).mem_iff.mpr hv)).1
  refine N.no_kind h (s := nth 0 bound c.1) (certs_fields c hc k hk ▸ low_common c.1 hj) (books.heavy hj
    (fun v hv => ⟨N.surplus.nodup v (inside v hv), N.surplus.over v (inside v hv)⟩) (Nat.le_of_ble_eq_true h₂) ?_)
  exact h₁

theorem turn_fields (k : Kind) : (turn k).map (·.1) = ((k.map (·.1)).map (6 - ·)).reverse := by
  unfold turn
  rw [List.map_reverse, List.map_map, List.map_map]; rfl

/-- **Nor one that is such a kind backwards.** -/
theorem no_back {c : Nat × List Kind} (hc : c ∈ certs) (hk : turn k ∈ c.2) (N : Normal ws rs (k.map (·.1))) : ¬ Has ws k :=
  fun h => no_cert hc hk (turn_fields k ▸ N.back) (back_has h)

/-- **A normal table has one of the kinds that are left.** -/
theorem normal_left {ms : List Nat} (N : Normal ws rs ms) (h₃ : ms.length = 3) (hl : ms.Pairwise (· < ·)) :
    ∃ k ∈ left, k.map (·.1) = ms ∧ Has ws k := by
  obtain ⟨k, rfl, h⟩ := N.has_kind
  match k, h₃ with
  | [a, b, c], _ =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    have hb := (List.pairwise_cons.mp hl).1 c.1 List.mem_cons_self
    have face {x : Nat × Nat} (hx : x ∈ [a, b, c]) : x ∈ faces := List.mem_flatMap.mpr ⟨x.1, upto.mpr (h x hx).1,
      List.mem_map.mpr ⟨x.2, List.mem_range.mpr (h x hx).2.1, rfl⟩⟩
    have pair {x y : Nat × Nat} (hx : x ∈ [a, b, c]) (hy : y ∈ [a, b, c]) (l : x.1 < y.1) : (x, y) ∈ good := by
      have hp : (x, y) ∈ pairs := List.mem_flatMap.mpr ⟨x, face hx, List.mem_map.mpr
        ⟨y, List.mem_filter.mpr ⟨face hy, Nat.ble_eq_true_of_le l⟩, rfl⟩⟩
      refine listed_iff.mp (List.all_eq_true.mp fits _ (sift_iff (fun i j c => ?_) hp))
      exact N.fits h hx hy (List.mem_map_of_mem hy) i j c
    have a₀ : a ∈ [a, b, c] := List.mem_cons_self
    have b₀ : b ∈ [a, b, c] := List.mem_cons_of_mem _ List.mem_cons_self
    have c₀ : c ∈ [a, b, c] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hk : [a, b, c] ∈ kinds := List.mem_flatMap.mpr ⟨(a, b), pair a₀ b₀ (ha b.1 List.mem_cons_self), List.mem_map.mpr
      ⟨c, List.mem_filter.mpr ⟨mem_after.mpr (pair b₀ c₀ hb),
        listed_iff.mpr (pair a₀ c₀ (ha c.1 (List.mem_cons_of_mem _ List.mem_cons_self)))⟩, rfl⟩⟩
    have hk := List.all_eq_true.mp all_kinds _ hk
    rcases Bool.or_eq_true_iff.mp hk with hk | hk
    · obtain ⟨d, hd, hk⟩ := List.any_eq_true.mp hk
      obtain ⟨l, hl, hk⟩ := List.any_eq_true.mp hk
      rcases Bool.or_eq_true_iff.mp hk with e | e
      · exact (no_cert hd (same_iff.mp e ▸ hl) N h).elim
      · exact (no_back hd (same_iff.mp e ▸ hl) N h).elim
    · obtain ⟨l, hl, e⟩ := List.any_eq_true.mp hk
      exact ⟨_, same_iff.mp e ▸ hl, rfl, h⟩

/-! ## Any seven fields -/

/-- The field with a number. -/
theorem nth_place {α : Type} [DecidableEq α] (d : α) : ∀ {l : List α} {x : α}, x ∈ l → nth d l (Absent.pos x l) = x
  | y :: l, x, h => by
    unfold Absent.pos
    by_cases e : x = y
    · rw [ite_eq_left e]; exact e.symm
    · rw [ite_eq_right e]; exact nth_place d ((List.mem_cons.mp h).resolve_left e)

/-- **Two long surplus lists with three common fields leave 47 kinds.** `g` lists the seven fields so that all pairs run
forwards. The missing fields of the kind are the three common ones, and the words of its faces are in the table. The surplus
may also have one list only, or none. -/
theorem left_kinds {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ms : List α} (S : Rest.Surplus ws xs rs)
    (hn : xs.Nodup) (h₇ : xs.length = 7) (ho : [] ∈ ws) (hr : ∀ r ∈ rs, ∀ x ∈ r, x ∈ xs)
    (long : ∀ r ∈ rs, r.Nodup ∧ 4 ≤ r.length) (few : rs.length ≤ 2) (hd : ms.Nodup) (h₃ : ms.length = 3)
    (hs : ∀ m ∈ ms, m ∈ xs) (hm : ∀ r ∈ rs, ∀ m ∈ ms, m ∈ r) :
    ∃ g : Nat → α, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ (∀ x ≤ 6, g x ∈ xs) ∧ (∀ x y, x < y → y ≤ 6 → [g x, g y] ∈ ws) ∧
      ∃ k ∈ left, (∀ x, x ∈ ms ↔ x ∈ k.map fun b => g b.1) ∧ ∀ b ∈ k, ∀ v ∈ face b.1 b.2, v.map g ∈ ws := by
  obtain ⟨ys, p, R, _⟩ := common_order S hn ho long
  have hy : ys.Nodup := p.nodup_iff.mpr hn
  have len : ys.length = 7 := p.length_eq.trans h₇
  obtain ⟨d, _⟩ : ∃ d, d ∈ ys := match ys, len with
    | d :: _, _ => ⟨d, List.mem_cons_self⟩
  -- the names as numbers, and back
  obtain ⟨f, g, list, back⟩ : ∃ (f : α → Nat) (g : Nat → α), ys.map f = Upto 6 ∧ ∀ x ∈ ys, g (f x) = x :=
    ⟨fun x => 0 + Absent.pos x ys, nth d ys, by rw [Absent.pos_list hy, len]; rfl, fun x hx => by
      show nth d ys (0 + Absent.pos x ys) = x
      rw [Nat.zero_add]; exact nth_place d hx⟩
  have inj : ∀ x ∈ ys, ∀ y ∈ ys, f x = f y → x = y := fun x hx y hy e => by rw [← back x hx, ← back y hy, e]
  have there : ∀ i ≤ 6, ∃ x ∈ ys, f x = i := fun i hi => List.mem_map.mp (list ▸ upto.mpr hi)
  have again {v : List α} (hv : ∀ x ∈ v, x ∈ ys) : (v.map f).map g = v := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => back x (hv x hx)).trans (List.map_id v)
  have hr' : ∀ r ∈ rs, ∀ x ∈ r, x ∈ ys := fun r h x hx => p.mem_iff.mpr (hr r h x hx)
  have S' := (S.relist hn p.symm).map hy hr' inj
  rw [list] at S'
  have over : ∀ v ∈ ws, ∀ x ∈ v, x ∈ ys := fun v hv x hx => p.mem_iff.mpr (S.over v hv x hx)
  have mem {v : Word} (h : v ∈ ws.map (List.map f)) : v.map g ∈ ws := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    rw [again (over u hu)]; exact hu
  have R' : Runs (ws.map (List.map f)) (Upto 6) := by
    have : Runs (ws.map (List.map f)) (ys.map f) := List.pairwise_map.mpr (R.imp fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
    rwa [list] at this
  -- the common fields in order
  let ns := (Upto 6).filter fun i => decide (i ∈ ms.map f)
  have hns : ∀ i, i ∈ ns ↔ i ∈ ms.map f := fun i => by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      exact list ▸ List.mem_map_of_mem (p.mem_iff.mpr (hs m hm)), h⟩⟩
  have hd' : (ms.map f).Nodup := nodup_names inj hd fun m h => p.mem_iff.mpr (hs m h)
  have hns₃ : ns.length = 3 := by
    rw [(Extra.same_perm hd' ((Absent.range_nodup 7).sublist List.filter_sublist) hns).length_eq, List.length_map, h₃]
  have N : Normal (ws.map (List.map f)) (rs.map (List.map f)) ns := by
    refine ⟨S', List.mem_map.mpr ⟨[], ho, rfl⟩, R', fun r₀ h₀ => ?_, fun r₀ h₀ x hx => ?_, by rw [List.length_map]; exact few,
      fun m h => upto.mp (List.mem_filter.mp h).1, fun r₀ h₀ m h => ?_⟩
    · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
      exact nodup_names inj (long r h).1 (hr' r h)
    · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact list ▸ List.mem_map_of_mem (hr' r h y hy)
    · obtain ⟨r, h', rfl⟩ := List.mem_map.mp h₀
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp ((hns _).mp h)
      exact List.mem_map_of_mem (hm r h' m hm')
  obtain ⟨k, hk, e, h⟩ := normal_left N hns₃ ((by decide : (Upto 6).Pairwise (· < ·)).sublist List.filter_sublist)
  refine ⟨g, fun x hx y hy e => ?_, fun x hx => ?_, fun x y l h₆ => ?_, k, hk, fun x => ?_,
    fun b hb v hv => mem ((h b hb).2.2 v hv)⟩
  · obtain ⟨a, ha, rfl⟩ := there x hx
    obtain ⟨b, hb, rfl⟩ := there y hy
    rw [back a ha, back b hb] at e
    rw [e]
  · obtain ⟨a, ha, rfl⟩ := there x hx
    rw [back a ha]; exact p.mem_iff.mp ha
  · exact mem (of_order (by decide) R' x (upto.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le l h₆))) y (upto.mpr h₆) l)
  · rw [show (k.map fun b => g b.1) = (k.map (·.1)).map g by rw [List.map_map]; rfl, e, List.mem_map]
    constructor
    · exact fun hx => ⟨f x, (hns _).mpr (List.mem_map_of_mem hx), back x (p.mem_iff.mpr (hs x hx))⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ((hns i).mp hi)
      rw [back m (p.mem_iff.mpr (hs m hm))]; exact hm

/-- **1,959 tails for seven fields** whose two extra lists are long and have three common fields. -/
theorem seven {ws : List (List (Fin 7))} {p q : List (Fin 7)} (h : Residue ws (digits 7) p q) (hp : 4 ≤ p.length)
    (hq : 4 ≤ q.length) (h₃ : (Rest.common p q).length = 3) :
    ∃ g : Nat → Fin 7, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ (∀ x y, x < y → y ≤ 6 → [g x, g y] ∈ ws) ∧
      ∃ k ∈ left, (∀ x, x ∈ Rest.common p q ↔ x ∈ k.map fun b => g b.1) ∧ ∀ b ∈ k, ∀ v ∈ face b.1 b.2, v.map g ∈ ws := by
  have both {P : List (Fin 7) → Prop} (a : P p) (b : P q) : ∀ r ∈ [p, q], P r := fun r hr =>
    (List.mem_cons.mp hr).elim (· ▸ a) fun hr => List.mem_singleton.mp hr ▸ b
  obtain ⟨g, h₁, _, h₂, h⟩ := left_kinds h.surplus (List.nodup_finRange 7) (List.length_finRange ..) h.empty
    (both h.hp.2 h.hq.2) (both ⟨h.hp.1, hp⟩ ⟨h.hq.1, hq⟩) (Nat.le_refl 2) (h.hp.1.sublist List.filter_sublist) h₃
    (fun m hm => h.hp.2 m (mem_common.mp hm).1)
    (both (fun m hm => (mem_common.mp hm).1) fun m hm => (mem_common.mp hm).2)
  exact ⟨g, h₁, h₂, h⟩

/-! ## Controls -/

/-- **The weights of another set don't do**: the kind of the set `1` with the sets `0` and `2`, and the kind of the set `14`
turned round with the set `13`. -/
theorem wrong_set : heavy 2 1 [(2, 4), (3, 4), (4, 4)] = true ∧ heavy 2 0 [(2, 4), (3, 4), (4, 4)] = false ∧
    heavy 2 2 [(2, 4), (3, 4), (4, 4)] = false ∧ turn [(4, 5), (5, 1), (6, 5)] = [(0, 3), (1, 2), (2, 3)] ∧
    heavy 2 13 (turn [(4, 5), (5, 1), (6, 5)]) = false := by decide +kernel

/-- **Three surplus lists** could balance each of these sets: the rule says nothing then. -/
theorem three_lists : (certs.all fun c => c.2.all fun k => !heavy 3 c.1 k) = true := by decide +kernel

/-- **None of the weights excludes a kind that is left** with the same three missing fields. -/
theorem left_light : (left.all fun k => (List.range 15).all fun j =>
    !same (k.map fun b => (b.1, 0)) ((common j).map (·, 0)) || !heavy 2 j k) = true := by decide +kernel

end Cleap.Tests.REP120

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_zero
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_succ
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_sum
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_int
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.base_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.base_pow
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.bit_dig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.bit_dig
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.dig_small
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_more' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_more
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_next' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_next
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_nil
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.sub_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.sub_nil
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Trie.find_sub
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.force_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.force_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.mem_level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.mem_level
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_less' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_less
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.lists_level' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.lists_level
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_append
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_congr
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.find_level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.find_level
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.tally_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.tally_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.small_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.small_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pay_dig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pay_dig
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pay_weigh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pay_weigh
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pay_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pay_small
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.packed_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.packed_sum
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.seqs_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.seqs_filter
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.lists_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.lists_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.every_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.every_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.total_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.total_flat
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.every_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.every_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.burden_load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.burden_load
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_in
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_out' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_out
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.St.at_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.St.at_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pop_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.pop_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sync_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sync_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.era_append
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.after_pay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.after_pay
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.part_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.part_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.high_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.high_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.inside_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.inside_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.bounds_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.bounds_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.each
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.block_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.block_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_flat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.sum_flat
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.books_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.books_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.looks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.looks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.bound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.heavy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Books.heavy
/-- info: 'Cleap.Tests.REP120.block₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.block₀
/-- info: 'Cleap.Tests.REP120.block₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.block₁
/-- info: 'Cleap.Tests.REP120.block₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.block₂
/-- info: 'Cleap.Tests.REP120.block₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.block₃
/-- info: 'Cleap.Tests.REP120.block₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.block₄
/-- info: 'Cleap.Tests.REP120.block₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.block₅
/-- info: 'Cleap.Tests.REP120.block₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.block₆
/-- info: 'Cleap.Tests.REP120.part₀' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.part₀
/-- info: 'Cleap.Tests.REP120.part₁' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.part₁
/-- info: 'Cleap.Tests.REP120.part₂' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.part₂
/-- info: 'Cleap.Tests.REP120.part₃' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.part₃
/-- info: 'Cleap.Tests.REP120.part₄' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.part₄
/-- info: 'Cleap.Tests.REP120.part₅' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.part₅
/-- info: 'Cleap.Tests.REP120.part₆' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.part₆
/-- info: 'Cleap.Tests.REP120.first₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.first₀
/-- info: 'Cleap.Tests.REP120.first₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.first₁
/-- info: 'Cleap.Tests.REP120.first₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.first₂
/-- info: 'Cleap.Tests.REP120.first₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.first₃
/-- info: 'Cleap.Tests.REP120.first₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.first₄
/-- info: 'Cleap.Tests.REP120.first₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.first₅
/-- info: 'Cleap.Tests.REP120.first₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.first₆
/-- info: 'Cleap.Tests.REP120.last₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.last₀
/-- info: 'Cleap.Tests.REP120.last₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.last₁
/-- info: 'Cleap.Tests.REP120.last₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.last₂
/-- info: 'Cleap.Tests.REP120.last₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.last₃
/-- info: 'Cleap.Tests.REP120.last₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.last₄
/-- info: 'Cleap.Tests.REP120.last₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.last₅
/-- info: 'Cleap.Tests.REP120.last₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.last₆
/-- info: 'Cleap.Tests.REP120.books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.books
/-- info: 'Cleap.Tests.REP120.low_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.low_high
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.relist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.relist
/-- info: 'Cleap.Tests.REP120.of_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.of_order
/-- info: 'Cleap.Tests.REP120.face_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.face_eq
/-- info: 'Cleap.Tests.REP120.face_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.face_tight
/-- info: 'Cleap.Tests.REP120.tight_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.tight_all
/-- info: 'Cleap.Tests.REP120.Normal.tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.tight
/-- info: 'Cleap.Tests.REP120.Normal.has_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.has_face
/-- info: 'Cleap.Tests.REP120.Normal.has_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.has_kind
/-- info: 'Cleap.Tests.REP120.Normal.in_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.in_face
/-- info: 'Cleap.Tests.REP120.Normal.face_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.face_only
/-- info: 'Cleap.Tests.REP120.Normal.once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.once
/-- info: 'Cleap.Tests.REP120.Normal.known_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.known_perm
/-- info: 'Cleap.Tests.REP120.Normal.fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.fits
/-- info: 'Cleap.Tests.REP120.Normal.no_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.no_kind
/-- info: 'Cleap.Tests.REP120.turns₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turns₀
/-- info: 'Cleap.Tests.REP120.turns₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turns₁
/-- info: 'Cleap.Tests.REP120.turns₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turns₂
/-- info: 'Cleap.Tests.REP120.turns₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turns₃
/-- info: 'Cleap.Tests.REP120.turns₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turns₄
/-- info: 'Cleap.Tests.REP120.turns₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turns₅
/-- info: 'Cleap.Tests.REP120.turns₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turns₆
/-- info: 'Cleap.Tests.REP120.faces_turned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.faces_turned
/-- info: 'Cleap.Tests.REP120.flip_names' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.flip_names
/-- info: 'Cleap.Tests.REP120.Normal.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.Normal.back
/-- info: 'Cleap.Tests.REP120.back_has' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.back_has
/-- info: 'Cleap.Tests.REP120.sift_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.sift_iff
/-- info: 'Cleap.Tests.REP120.listed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.listed_iff
/-- info: 'Cleap.Tests.REP120.fits' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.fits
/-- info: 'Cleap.Tests.REP120.mem_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.mem_after
/-- info: 'Cleap.Tests.REP120.same_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.same_iff
/-- info: 'Cleap.Tests.REP120.all_kinds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.all_kinds
/-- info: 'Cleap.Tests.REP120.sizes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.sizes
/-- info: 'Cleap.Tests.REP120.heft_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.heft_eq
/-- info: 'Cleap.Tests.REP120.certs_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.certs_ok
/-- info: 'Cleap.Tests.REP120.certs_fields' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.certs_fields
/-- info: 'Cleap.Tests.REP120.low_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.low_common
/-- info: 'Cleap.Tests.REP120.no_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.no_cert
/-- info: 'Cleap.Tests.REP120.turn_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.turn_fields
/-- info: 'Cleap.Tests.REP120.no_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.no_back
/-- info: 'Cleap.Tests.REP120.normal_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.normal_left
/-- info: 'Cleap.Tests.REP120.nth_place' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.nth_place
/-- info: 'Cleap.Tests.REP120.left_kinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.left_kinds
/-- info: 'Cleap.Tests.REP120.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.seven
/-- info: 'Cleap.Tests.REP120.wrong_set' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.wrong_set
/-- info: 'Cleap.Tests.REP120.three_lists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.three_lists
/-- info: 'Cleap.Tests.REP120.left_light' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP120.left_light
