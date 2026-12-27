import Cleap.Bridge.REP117Final
import Cleap.Bridge.REP121Near
import Cleap.Tests.REP61Six
import Cleap.Tests.REP95Three
import Cleap.Tests.REP121One
import Cleap.Tests.REP121Two
import Cleap.Tests.REP121Three

/-!
# Cleap.Tests.REP121Single: where the only absent list can be (step REP121)

doc/TASK-LEAN-AFTER-1147.md; results in doc/reports/REPORT-REP121.md. A table has the empty tail, `q` is its only extra
list, and `q` is absent. The pairs of the table put the fields in an order.

* **`four_near`**: with six fields or more and four fields in `q`, these are neighbours in this order, and `q` has them
  backwards. Nothing else is assumed. `exactly`: with six fields each of the three places is possible.
* **`others`**: tables for two lists of four fields and seven of five. With their mirror images these are 3 and 14 lists.
* **`face_near`**, `seven_near`: what this says about two extra lists `p` and `q`, where `q` has four fields. For the tables
  of step REP117 it is `final_near`.
* Controls. `needs_absent`: a list of four fields that is a tail needn't be backwards. `five_apart`: with five fields in the
  table the four needn't be neighbours. `lost`, `other_list`: a certificate without its last step, and one for another list, are
  refused.
-/

namespace Cleap.Tests.REP121

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Single
open Absent (Word pos)
open Rest (only)
open REP110 (S₆ good₆ cut)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Six fields, four in the list -/

/-- The three lists that are possible, by places. -/
def possible : List Word := [[3, 2, 1, 0], [4, 3, 2, 1], [5, 4, 3, 2]]

/-- The lists that the search refutes. -/
def lists : List (List Word) := [
  lists0, lists1, lists2, lists3, lists4, lists5, lists6, lists7, lists8, lists9, lists10, lists11, lists12, lists13,
  lists14, lists15, lists16, lists17, lists18, lists19, lists20, lists21, lists22, lists23, lists24, lists25, lists26, lists27]

theorem no_list : ∀ l ∈ lists, ∀ q ∈ l, ∀ ws, ¬ Ranked ws q := by
  have no {l : List Word} {css : List (List (List Nat))} (a : l.all fields = true)
      (h : refuted S₆ (S₆.masks 11) (S₆.rows 11) l css = true) : ∀ q ∈ l, ∀ ws, ¬ Ranked ws q :=
    refuted_sound good₆ (by decide) rfl a h
  exact List.forall_mem_cons.mpr ⟨no (by decide) closed0, List.forall_mem_cons.mpr ⟨no (by decide) closed1, List.forall_mem_cons.mpr ⟨no (by decide) closed2, List.forall_mem_cons.mpr ⟨no (by decide) closed3, List.forall_mem_cons.mpr ⟨no (by decide) closed4, List.forall_mem_cons.mpr ⟨no (by decide) closed5, List.forall_mem_cons.mpr ⟨no (by decide) closed6, List.forall_mem_cons.mpr ⟨no (by decide) closed7, List.forall_mem_cons.mpr ⟨no (by decide) closed8, List.forall_mem_cons.mpr ⟨no (by decide) closed9, List.forall_mem_cons.mpr ⟨no (by decide) closed10, List.forall_mem_cons.mpr ⟨no (by decide) closed11, List.forall_mem_cons.mpr ⟨no (by decide) closed12, List.forall_mem_cons.mpr ⟨no (by decide) closed13, List.forall_mem_cons.mpr ⟨no (by decide) closed14, List.forall_mem_cons.mpr ⟨no (by decide) closed15, List.forall_mem_cons.mpr ⟨no (by decide) closed16, List.forall_mem_cons.mpr ⟨no (by decide) closed17, List.forall_mem_cons.mpr ⟨no (by decide) closed18, List.forall_mem_cons.mpr ⟨no (by decide) closed19, List.forall_mem_cons.mpr ⟨no (by decide) closed20, List.forall_mem_cons.mpr ⟨no (by decide) closed21, List.forall_mem_cons.mpr ⟨no (by decide) closed22, List.forall_mem_cons.mpr ⟨no (by decide) closed23, List.forall_mem_cons.mpr ⟨no (by decide) closed24, List.forall_mem_cons.mpr ⟨no (by decide) closed25, List.forall_mem_cons.mpr ⟨no (by decide) closed26, List.forall_mem_cons.mpr ⟨no (by decide) closed27, nofun⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **None is forgotten**: each list of four fields is possible, or refuted, or refuted when it is read backwards. -/
theorem all_lists : ((seqs (List.range 6) 4).all fun q => !Nat.beq q.length 4 || possible.any (Absent.same q) ||
    lists.any (·.any (Absent.same q)) || lists.any (·.any (Absent.same (back q)))) = true := by decide +kernel

theorem ranked_four {ws : List Word} {q : Word} (P : Ranked ws q) (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ List.range 6)
    (h₄ : q.length = 4) : q ∈ possible := by
  have mem {l : List Word} {q : Word} (h : l.any (Absent.same q) = true) : q ∈ l := by
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
    exact Absent.same_iff.mp e ▸ hx
  have h := List.all_eq_true.mp all_lists q (mem_seqs_of hq oq (Nat.le_of_eq h₄))
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [h₄] at h; cases h
      · exact mem h
    · obtain ⟨l, hl, h⟩ := List.any_eq_true.mp h
      exact (no_list l hl q (mem h) ws P).elim
  · obtain ⟨l, hl, h⟩ := List.any_eq_true.mp h
    exact (no_list l hl _ (mem h) _ P.mirror).elim

theorem possible_near : ∀ q ∈ possible, near q = true := by decide

/-! ## Any fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **With six fields or more, a single absent list of four fields has four neighbours backwards.** -/
theorem four_near (S : Rest.Surplus ws xs [q]) (hx : xs.Nodup) (h₆ : 6 ≤ xs.length) (ho : [] ∈ ws) (hq : q.Nodup)
    (oq : ∀ x ∈ q, x ∈ xs) (h₄ : q.length = 4) (absent : q ∉ ws) : Near ws xs q := by
  have six {z : α} (hz : z ∈ xs) (no : z ∉ q) : ∃ ys, z ∈ ys ∧ Near ws ys q := by
    obtain ⟨ys, hy, len, hqy, hzy, sub⟩ := six_with hx h₆ hq h₄ hz no
    have sub : ∀ y ∈ ys, y ∈ xs := fun y h => (sub y h).elim (oq y) id
    have T := S.keep hx hy sub
    rw [show keep ys [q] = [q] by rw [Rest.keep_cons, ite_eq_left hqy]; rfl] at T
    have o : [] ∈ keep ys ws := mem_keep.mpr ⟨ho, nofun⟩
    have a : q ∉ keep ys ws := fun h => absent (mem_keep.mp h).1
    obtain ⟨us, pu, R, vs, P⟩ := ranked_of T hy len o (T.distinct hy (len ▸ by decide) o a) hq hqy (Nat.le_of_eq h₄.symm) a
    have ou : ∀ x ∈ q, x ∈ us := fun x h => pu.mem_iff.mpr (hqy x h)
    have lu := pu.length_eq.trans len
    refine ⟨us, pu.mem_iff.mpr hzy, (near_of R lu ou (possible_near _ (ranked_four P ?_ ?_ ((List.length_map _).trans h₄)))).of_keep⟩
    · exact nodup_map hq fun x hx y hy => Absent.pos_inj (ou x hx) (ou y hy)
    · intro k hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact List.mem_range.mpr (lu ▸ pos_lt (ou x hx))
  have out : ∀ z ∈ xs, z ∉ q → (∀ x ∈ q, [x, z] ∈ ws) ∨ ∀ x ∈ q, [z, x] ∈ ws := fun z hz no => by
    obtain ⟨_, h, N⟩ := six hz no
    exact N.out z h no
  refine ⟨?_, out⟩
  have : ¬ ∀ y ∈ xs, y ∈ q := fun h => by have := length_le_of_nodup hx h; omega
  match e : xs.filter fun y => !q.elem y with
  | [] =>
    refine (this fun y hy => Decidable.byContradiction fun c => ?_).elim
    have : y ∈ xs.filter fun y => !q.elem y := List.mem_filter.mpr ⟨hy, by
      cases c' : q.elem y with
      | false => rfl
      | true => exact (c (List.elem_iff.mp c')).elim⟩
    rw [e] at this; cases this
  | y :: _ =>
    obtain ⟨hy, c⟩ := List.mem_filter.mp (e ▸ List.mem_cons_self : y ∈ xs.filter fun y => !q.elem y)
    obtain ⟨_, _, N⟩ := six hy fun h => by rw [List.elem_iff.mpr h] at c; cases c
    exact N.back

/-- **Two extra lists, and seven fields or more.** `q` has four fields and is absent, and `a` is a field that only `p` has.
Then the fields of `q` are neighbours, but for `a`, and `q` has them backwards. -/
theorem face_near (S : Rest.Surplus ws xs [p, q]) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (ho : [] ∈ ws) (hq : q.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (h₄ : q.length = 4) (absent : q ∉ ws) {a : α} (ha : a ∈ only p q) :
    Near ws (without a xs) q := by
  obtain ⟨h₁, h₂⟩ := Rest.mem_only.mp ha
  refine (four_near (one_face S hx op oq h₁ h₂) (hx.sublist List.filter_sublist) ?_ (mem_keep.mpr ⟨ho, nofun⟩) hq
    (fun x h => mem_without.mpr ⟨oq x h, fun e => h₂ (e ▸ h)⟩) h₄ fun h => absent (mem_keep.mp h).1).of_keep
  have := without_length hx (op a h₁)
  omega

/-- If `p` has two fields that `q` hasn't, the fields of `q` are neighbours without exception. -/
theorem seven_near (S : Rest.Surplus ws xs [p, q]) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (ho : [] ∈ ws) (hq : q.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (h₄ : q.length = 4) (absent : q ∉ ws) {a b : α} (ha : a ∈ only p q)
    (hb : b ∈ only p q) (ne : a ≠ b) : Near ws xs q := by
  have A := face_near S hx h₇ ho hq op oq h₄ absent ha
  have B := face_near S hx h₇ ho hq op oq h₄ absent hb
  refine ⟨A.back, fun z hz no => ?_⟩
  by_cases e : z = a
  · exact B.out z (mem_without.mpr ⟨hz, fun e' => ne (e.symm.trans e')⟩) no
  · exact A.out z (mem_without.mpr ⟨hz, e⟩) no

/-- **The tables of step REP117** with a list of four fields: six of its seven sizes. -/
theorem final_near (h : Rest.Final ws xs p q) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (h₄ : q.length = 4) :
    ∀ a ∈ only p q, Near ws (without a xs) q := fun _ ha =>
  face_near h.surplus hx h₇ h.empty h.hq.1 h.hp.2 h.hq.2 h₄ h.absent.2 ha

end

/-! ## Tables -/

/-- The words of a table for `k` fields, from the numbers of their places in alphabetic order, as bits. -/
def words (k n : Nat) : List Word :=
  let all := seqs (List.range k) k
  ((all.zip (List.range all.length)).filter fun w => n.testBit w.2).map (·.1)

/-- An absent list of four or five fields, and a table without it. Of a list and its mirror image one is here. -/
def models : List (Word × Nat) := [
  ([3, 2, 1, 0], 0x84208420442042a5080042102210211284000020110810894200001010100844a100000808080840000444044424442154200108408840844a10000080442042250800004040402112840000202020210000005100528052850000288029402942c0002800200aa005a000140004201002d0000a000210021400000144014a014a140000a200a500a50aa001000052805281800050001080400b4000280008400850000005100528052850000288029402942a800400014a014a05400200000808a5030000a000210021400000144014a014a140000a200a500a50aa0010000528052815000800002022940a80040000101010a5),
  ([4, 3, 2, 1], 0x1040220022202a20a4000100111015105014011404000c10a80a008a00000208540100410080008010108004800620063150000480442054224810042010082452240802100020022910040021020002002042001200188018c5108008800c402942a04010804020914890200840008008a4401000840800080081000440014a014a1440022100a202212a20008000510110950000500051005105200008000880104004001100052805285100088402880884a88002000144044255420004001100318a8000200022004100021006100424043154000a2002120218aa0010000109010c5108021002280884288401080114001085),
  ([0, 1, 4, 3, 5], 0x2a002a202a20a8000500151015105104004400210820a882002201000010544100110080008010108001080228023160001400544054414110041010013002a0880208002008015044010400100011004200042008a008c50842021004500462844010404004c00a8220082000802005411004100040004404000100014a014a1540002000a500a50aa00100005280528540001080120050052000084009001080100004000528052855000080029402942a800400014a014a144a0010000200318a04002500200100104000100014a014a1540002000a500a50aa0010000528052851280040000800c62a8400200014001485),
  ([0, 2, 1, 3, 4], 0x842a202a002a0120000510150015009004010402000c10a8020082020802085401004100801080041080060004a0063140001440540054024010041008003042a00802080820082150040104020042001042001800128018c550800c0009400c62804010402000c10a8020082020802085401004100801080040002440214a014a0540022010a500a502a00000005280528180001000128051052001000102010210000091008528052815000880429402940a800000014a014a050008000810088a4280040004080408400002440214a014a0540022010a500a502a00000005280528180001000128028c2c0000800094028825),
  ([0, 2, 4, 5, 3], 0x42204220842082a2080021104210415104004400210820a8420102010000085421008100800100104000280014a014a148200084410841054410011000842082a1080408040000215084020402000400410000a000528052850800500029402942844010404004c00a9020042000801005481002100040008404000280014a014a1420014000a500a50a4001000052805285408010800200401500402840200010801000050005280528540002800294029428800400014a014a14400200014202212a0100a101000042004000140014a014a150000a000a500a50a20010000528052855000800012800c62a8000000094009405),
  ([3, 2, 5, 0, 1], 0x4202a202a102a1120000510150015009000010402800a80480002001208120844000100090408a00002100610042404314000144054005402400010008a002a01200008004820482110000400241022800000011008528052855080288029402942904000002200a20aa000000004a004a8500000000250088040000440214a014a154200a200a500a50aa00000005280528180000000128012a14000000009402201000005100528052855080288029402942a800000014a014a05400000001008a502a0000000080408280000144014a014a154200a200a500a50aa0000000528052815000000004022940c0000000094009505),
  ([3, 4, 0, 1, 2], 0x5224523001300220000821180098015000228004004c002800114001024102040008a000812100101000440014a014a1400020846002600540000a0010013002a0000500050805081000028002840400500010111018c018855080288029402942a80000020210820894000001048104804a0000008240808400000144014a014a154200a200a500a503000000005280528550000000128012812800000009400230000005100528052855080288029402940c000000014a014a16000000091000a40b00000004880088280000144014a014a154200a200a500a50300000000528052858000000244002902a8000000094009405),
  ([3, 4, 5, 0, 1], 0x4202a102a202a20a0000508151015105000044004004c00a80000a0014201420400011000a1010010000011084024102960001400544054415100000000842082a28000000128012814400000009400210000004421009040a508e2229080482052c40000000210820a8a00000004a004a0510000000250008400000100014a014a154200a200a500a50aa10000005280528550800000028002912840000001401080000010000528052855080288029402942a840000014a014a16080000001000318b040000000800a2080000100014a014a154200a200a500a50aa1000000528052858200000004000c62a8400000014001485),
  ([4, 3, 2, 1, 0], 0x10012a00aa20aa202000050055105510100004400400ac0048000220014202002400005000a100a10000001108102840256000140154415440510000000082a08428800000012800421140000000940094000000442040a100950c4222902050804ac4000000020a8210a200000004a00108450000000250025000000100014a014a154200a200a500a50aa10000005280528550800000028021012840000001400148000004000528052855080288029402942a840000014a014a16080000001000318aa1000000050005200000400014a014a154200a200a500a50aa1000000528052858200000004000c62c1000000020028825)]

/-- What is checked about them. -/
def good (m : Word × Nat) : Bool :=
  let ws := words 6 m.2
  REP95.lacks 6 ws m.1 && sure.all fun v => ws.any (Absent.same v)

theorem models_good : (models.all good) = true := by decide +kernel

/-- **These nine lists, and their mirror images, are possible.** -/
theorem others : ∀ m ∈ models, (∃ ws, Ranked ws m.1) ∧ ∃ ws, Ranked ws (back m.1) := fun m hm => by
  have h := List.all_eq_true.mp models_good m hm
  unfold good at h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have P : Ranked (words 6 m.2) m.1 := ⟨Lacks.single.mpr (REP95.lacks_iff (by decide) h₁), fun v hv => by
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h₂ v hv)
    exact Absent.same_iff.mp e ▸ hx⟩
  exact ⟨⟨_, P⟩, _, P.mirror⟩

/-- **With six fields the single absent list can be exactly at these three places**, if it has four fields. -/
theorem exactly {q : Word} (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ List.range 6) (h₄ : q.length = 4) :
    (∃ ws, Ranked ws q) ↔ q ∈ possible := by
  refine ⟨fun ⟨_, P⟩ => ranked_four P hq oq h₄, fun h => ?_⟩
  have a : ∀ q ∈ possible, ∃ m ∈ models, m.1 = q ∨ back m.1 = q := by
    intro q hq
    simp only [possible, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, .inl rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .inl rfl⟩
    · exact ⟨_, List.mem_cons_self, .inr rfl⟩
  obtain ⟨m, hm, e⟩ := a q h
  rcases e with rfl | rfl
  · exact (others m hm).1
  · exact (others m hm).2

/-! ## Controls -/

/-- **The list has to be absent.** A least table for six fields with `0, 1, 2, 3` once more has it as its only extra list,
and the list doesn't have its fields backwards. -/
theorem needs_absent : let q : List (Fin 6) := [0, 1, 2, 3]
    Rest.Surplus (q :: REP53Six.six) (digits 6) [q] ∧ [] ∈ q :: REP53Six.six ∧ ¬ Near (q :: REP53Six.six) (digits 6) q := by
  refine ⟨?_, by decide +kernel, fun N => ?_⟩
  · exact (((Rest.tight_iff_none (List.nodup_finRange 6) (by decide)).mp REP61Six.six_tight).1.cons (by decide)
      fun x _ => List.mem_finRange x)
  · exact absurd N.back (by decide +kernel)

/-- **Six fields are needed.** With five there is a table without `0, 1, 3, 4`. These four aren't neighbours, and the list
has them forwards. -/
theorem five_apart : REP95.lacks 5 (words 5
    0x21088108840a0851040240844204a2088201120121024414410089008840895008404084442051025)
    [0, 1, 3, 4] = true := by decide +kernel

/-- A certificate without its last step is refused. -/
theorem lost : Pairs.closed S₆ (S₆.masks 11) (S₆.rows 11) [[0, 1, 2, 3]] (starts [0, 1, 2, 3])
    ((((split (cut certs0 []) []).getD 0 []).take 71) ++ [(((split (cut certs0 []) []).getD 0 []).getD 71 []).dropLast]) = false := by
  decide +kernel

/-- The certificates of one list don't refute another one, here a list that is possible. -/
theorem other_list : Pairs.closed S₆ (S₆.masks 11) (S₆.rows 11) [[3, 2, 1, 0]] (starts [3, 2, 1, 0])
    ((split (cut certs0 []) []).getD 0 []) = false := by decide +kernel

end Cleap.Tests.REP121

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.of_sure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.of_sure
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.turn_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.turn_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.back_sure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.back_sure
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.back_back_sure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.back_back_sure
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.Ranked.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.Ranked.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.closed_not_ranked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.closed_not_ranked
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.refuted_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.ranked_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.ranked_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.distinct
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.pos_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.pos_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.runs_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.runs_pos
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.near_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.near_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.Near.of_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.Near.of_keep
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.six_with' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.six_with
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Single.one_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Single.one_face
/-- info: 'Cleap.Tests.REP121.closed0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed0
/-- info: 'Cleap.Tests.REP121.closed1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed1
/-- info: 'Cleap.Tests.REP121.closed2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed2
/-- info: 'Cleap.Tests.REP121.closed3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed3
/-- info: 'Cleap.Tests.REP121.closed4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed4
/-- info: 'Cleap.Tests.REP121.closed5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed5
/-- info: 'Cleap.Tests.REP121.closed6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed6
/-- info: 'Cleap.Tests.REP121.closed7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed7
/-- info: 'Cleap.Tests.REP121.closed8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed8
/-- info: 'Cleap.Tests.REP121.closed9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed9
/-- info: 'Cleap.Tests.REP121.closed10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed10
/-- info: 'Cleap.Tests.REP121.closed11' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed11
/-- info: 'Cleap.Tests.REP121.closed12' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed12
/-- info: 'Cleap.Tests.REP121.closed13' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed13
/-- info: 'Cleap.Tests.REP121.closed14' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed14
/-- info: 'Cleap.Tests.REP121.closed15' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed15
/-- info: 'Cleap.Tests.REP121.closed16' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed16
/-- info: 'Cleap.Tests.REP121.closed17' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed17
/-- info: 'Cleap.Tests.REP121.closed18' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed18
/-- info: 'Cleap.Tests.REP121.closed19' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed19
/-- info: 'Cleap.Tests.REP121.closed20' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed20
/-- info: 'Cleap.Tests.REP121.closed21' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed21
/-- info: 'Cleap.Tests.REP121.closed22' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed22
/-- info: 'Cleap.Tests.REP121.closed23' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed23
/-- info: 'Cleap.Tests.REP121.closed24' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed24
/-- info: 'Cleap.Tests.REP121.closed25' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed25
/-- info: 'Cleap.Tests.REP121.closed26' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed26
/-- info: 'Cleap.Tests.REP121.closed27' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.closed27
/-- info: 'Cleap.Tests.REP121.no_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.no_list
/-- info: 'Cleap.Tests.REP121.all_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.all_lists
/-- info: 'Cleap.Tests.REP121.ranked_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.ranked_four
/-- info: 'Cleap.Tests.REP121.possible_near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.possible_near
/-- info: 'Cleap.Tests.REP121.four_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.four_near
/-- info: 'Cleap.Tests.REP121.face_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.face_near
/-- info: 'Cleap.Tests.REP121.seven_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.seven_near
/-- info: 'Cleap.Tests.REP121.final_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.final_near
/-- info: 'Cleap.Tests.REP121.models_good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.models_good
/-- info: 'Cleap.Tests.REP121.others' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.others
/-- info: 'Cleap.Tests.REP121.exactly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.exactly
/-- info: 'Cleap.Tests.REP121.needs_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.needs_absent
/-- info: 'Cleap.Tests.REP121.five_apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.five_apart
/-- info: 'Cleap.Tests.REP121.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.lost
/-- info: 'Cleap.Tests.REP121.other_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP121.other_list
