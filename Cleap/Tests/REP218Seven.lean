import Cleap.Bridge.REP218Whole
import Cleap.Tests.REP150Six
import Cleap.Tests.REP151BSearch

/-!
# Cleap.Tests.REP218Seven: a union of proper faces that no tails complete (step REP218)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP218"; results in doc/reports/REPORT-REP218.md. Class `G` for seven fields: four lists are
absent, one with three fields, two with these three and two others each, and one with these four others. The brief proposes 16
unions of six-field tables for it. They are `union 0` to `union 15`: one union, in other names and read backwards.

* **`unions_proper`**: each of them is a proper part. All its demands with at most five fields have their exact number of tails.
* **`no_completion`**: no tails with seven fields complete any of them. The certificate `steps` has two demands, and it uses
  seven tails that are there (`there`) and two that aren't (`missing`).
* **`core`**: so no table of this class has these seven tails without these two, whatever its other tails are.
* **`class_g`**: if the proper part of each table of class `G` is one of the 16, there is none. This premise isn't proved here.
* Controls. `six_completes`: a table for six fields, completed. `one_left_out`: if the demands of one tail aren't checked, the
  check misses that this tail isn't there. `twice_refused`: a tail chosen twice is refused. `each_needed`: the certificate needs all
  of its nine tails.
-/

namespace Cleap.Tests.REP218

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Whole Reuse
open Absent (Word)
open REP150 (tally tally_bits words lacksAll)
open REP151B (S₇ good₇)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The union -/

/-- The tails of the union, 22 to a number: each has 24 bits, a one and then three bits for each field. From
`scripts/rep218/unions.py`. -/
def packed : List Nat := [
  0x00007400007300006e00006c00006b00006300005600005500005400005300004e00004d00004c00004b00004a000046000045000044000043000042000041000001,
  0x0003290003280003110003100003080002f50002f20002f10002f00002ea0002e90002e80002e60002e50002e20002e10002e00002d10002d00002c8000250000211,
  0x0010d40010ce0010cd0010cc0010560010550010540010530003aa0003a90003a800039100039000038800035100035000034800033500033200033100033000032a,
  0x00118c00118b00115600115400115300114e00114c00114b00113300112e00112b00111600111500111300110e00110d00110b0010f40010ee0010ec0010d60010d5,
  0x0013060013050013030012f40012ee0012ec0012d60012d50012d40012c60012c50012c400123200122a00122200121a0011ac0011ab00119500119400119300118d,
  0x0014210014190013ac0013ab00139500139400139300138500138400138300135600135400135300134600134400134300133300132e00132b001316001315001313,
  0x00152b00150e00150d00150b0015060015050015030014f40014ee0014ec0014ce0014cd0014cc0014c60014c50014c4001470001468001460001458001431001429,
  0x0018c50018c20018c100180a00177400160a0015ac0015ab00158d00158c00158b00158500158400158300154e00154c00154b00154600154400154300153300152e,
  0x001b03001b02001b01001ae6001ad6001ad4001ace001acc001aca001ac6001ac4001ac2001ac1001a0a0019730018f50018d60018d50018ce0018cd0018ca0018c6,
  0x001ccc001cca001cc5001cc4001cc2001cc1001c0a001b94001b93001b8c001b8b001b8a001b84001b83001b82001b81001b16001b13001b0e001b0b001b0a001b06,
  0x00837300837200836300836200835a00831a0082b500829c001d63001d15001d13001d0d001d0b001d0a001d05001d03001d02001d01001ce5001cd5001cd4001ccd,
  0x00873500870a0085a30085a100859900857400857300857100856300856100855900851900846e00846600846500846300845e00845d0083a30083a200839a008374,
  0x008d4a008d2a008d29008cea008ce9008ce2008ce1008ba3008b32008b31008af2008af1008ae2008ae100898a00894a0088f20088f10088ea0088e900878a00874a,
  0x0097350097020095a30095a000959800957400957300957000956300956000955800951800942e00942600942500942300941e00941d0091350090f50090e60090e5,
  0x009d42009d2a009d28009cea009ce8009ce2009ce0009ba3009b32009b30009af2009af0009ae2009ae00099820099420098f20098f00098ea0098e8009782009742,
  0x00a8f100a8f000a8e900a8e800a78100a74100a73500a70100a33500a2f500a2e600a2e500a23500a23400a23300a22c00a22b00a21c00a13500a0f500a0e600a0e5,
  0x00b0b500b0a600b0a500b07500b06600b06500ad4100ad2900ad2800ace900ace800ace100ace000aba300ab3100ab3000aaf100aaf000aae100aae000a98100a941,
  0x00b40e00b40d00b40c00b3a500b39000b36600b35000b31000b2b500b2a600b2a500b23400b22e00b22c00b21600b21500b21400b1a500b19100b16600b15100b111,
  0x00b8b000b8a900b8a800b87200b87000b86a00b86800b83200b83100b82a00b82900b5a500b58800b56600b54800b50800b47400b46e00b46c00b43400b42e00b42c,
  0x00bc2900bc2200bc2100bab100bab000baa100baa000ba7200ba7000ba6200ba6000ba3200ba3100ba2200ba2100b99500b98d00b98500b95600b94e00b94600b8b1,
  0x00c19100c15e00c15100c0d100c0b500c09e00c09d00c07500c05e00c05d00bd5400bd4c00bd4400bca900bca800bca100bca000bc6a00bc6800bc6200bc6000bc2a,
  0x00c46b00c43300c42e00c42b00c40e00c40d00c40b00c39d00c39000c35e00c35000c2d000c2b500c29e00c29d00c23300c22e00c22b00c21600c21500c21300c19d,
  0x00cab100cab000ca9900ca9800ca7200ca7000ca5a00ca5800ca3200ca3100ca1a00ca1900c77200c77100c77000c59d00c58800c55e00c54800c4c800c47300c46e,
  0x00d0d100d0a600d09e00d09c00d06600d05e00d05c00cd5300cd4b00cd4300cca900cca800cc9900cc9800cc6a00cc6800cc5a00cc5800cc2a00cc2900cc1a00cc19,
  0x00d42300d40e00d40c00d40b00d39c00d39000d31e00d31000d2d000d2a600d29e00d29c00d23400d23300d22300d21600d21400d21300d19c00d19100d11e00d111,
  0x00dcd100dcd000dcc800d99a00d99900d99800d8d100d8d000d8c800d7a200d7a100d7a000d59c00d58800d51e00d50800d4c800d47400d47300d46300d43400d433,
  0x00e29d00e29c00e22c00e22b00e22300e21500e21400e21300e15c00e15100e11d00e11100e0d100e0a500e09d00e09c00e06500e05d00e05c00dd1100dd1000dd08,
  0x00e76100e76000e55c00e54800e51d00e50800e4c800e46c00e46b00e46300e42c00e42b00e42300e40d00e40c00e40b00e35c00e35000e31d00e31000e2d000e2a5,
  0x04151e04151d0414ee00eaa100eaa000ea9900ea9800ea6200ea6000ea5a00ea5800ea2200ea2100ea1a00ea1900e95a00e95900e95800e8d100e8d000e8c800e762,
  0x04332e043316043315042ce5042ae60429a90428f50427a90427310427290423ac0423ab04239c04235c041ce5041ae60419aa0418f50417aa04173204172a04152e,
  0x043d15043d11043d0d043b94043b91043b8c043b16043b11043b0e0435ac04358d04358c04354e04354c04352e04350e04350d0433ac043395043394043356043354,
  0x044b93044b91044b8b044ad6044ad1044ace0445ab04458d04458b04454e04454b0444ee0444ce0444cd0443ab0443950443930443560443530442ee0442d60442d5,
  0x0462ec0462d50462d404558c04558b04553304550e04550b0454f40454ce0454cc0453940453930453330453160453130452f40452d60452d4044cd5044cd1044ccd,
  0x04852b0484f40484ec046b13046b11046b0b046ad4046ad1046acc04654c04654b04652b04650d04650b0464ec0464cd0464cc04635404635304632b046315046313,
  0x04aae604a9a804a8f504a7a804a73004a72804a1ac04a1ab04a19c04a15c048d1d048d1a048ba2048b9c048b9a048b1e048b1a0485a504859d04856604855e048533,
  0x04bb9004bb8404bb1604bb1004bb0604b5ac04b58504b58404b54604b54404b52e04b50604b50504b1ac04b19504b19404b15604b15404b12e04b11604b11504ace5,
  0x04cad004cac604c5ab04c58504c58304c54604c54304c4ee04c4c604c4c504c1ab04c19504c19304c15604c15304c0ee04c0d604c0d504bd1504bd1004bd0504bb94,
  0x04d58304d53304d50604d50304d4f404d4c604d4c404d19404d19304d13304d11604d11304d0f404d0d604d0d404ccd504ccd004ccc504cb9304cb9004cb8304cad6,
  0x04eb1004eb0304ead404ead004eac404e54404e54304e52b04e50504e50304e4ec04e4c504e4c404e15404e15304e12b04e11504e11304e0ec04e0d504e0d404d584,
  0x051b1e051b1805112e05111e05111d0510ee050d1d050d19050ba1050b9c050b99050b1e050b190503a505039d05036605035e05033305032b0502f40502ec04eb13,
  0x053b060533ac05338505338405334605334405332e0533060533050531ac05318d05318c05314e05314c05312e05310e05310d051d1d051d18051ba0051b9c051b98,
  0x0543830543460543430542ee0542c60542c50541ab05418d05418b05414e05414b0540ee0540ce0540cd053d0d053d08053d05053b8c053b88053b84053b0e053b08,
  0x0552f40552c60552c405518c05518b05513305510e05510b0550f40550ce0550cc054ccd054cc8054cc5054b8b054b88054b83054ace054ac8054ac60543ab054385,
  0x056ac405634405634305632b0563050563030562ec0562c50562c405614c05614b05612b05610d05610b0560ec0560cd0560cc055384055383055333055306055303,
  0x059b82059b020599aa0599a80591aa05913205912a058d0a058ba2058ba1058b8a058b0a0589aa0589a90582b40582ae0582ac056b0b056b08056b03056acc056ac8,
  0x05c28505c23505c0ae05c08e05c08d05c06e05ad0105aba105aba005ab8105ab0105a9a905a9a805a3a805a33005a32805a1a905a13105a129059d02059ba2059ba0,
  0x05d98805d46605d42605d2b405d28605d28405d22605d0b405d08e05d08c05d07405cc8805cc0a05cb8a05cb8205cb8105ca8805ca0a05c47505c43505c2ae05c286,
  0x0602ae0602ab05eb0a05eb0205eb0105ea8805ea0a05e95105e95005e94805e46505e42505e2ac05e28505e28405e22505e0ac05e08d05e08c05e06c05d99105d990,
  0x0622e80621a90620f10620e9061cc2061b9a061b98061b82061ac20617aa0617a80611aa0610f20610ea060cca060b9a060b99060b8a060aca0607aa0607a90602b3,
  0x0633850633560633460632b00632a806319506318d06315606314e0630b10630a906307206306a062cc1062b99062b98062b81062ac10627a90627a80623a80622f0,
  0x06578806545e06541e0652b306528606528306521e0650b306508e06508b065073063c81063c42063a81063a4206358d06358506354e063546063446063445063395,
  0x0682b30682a3066aca066ac2066ac1066a88066a0a06675106675006674806645d06641d0662ab06628506628306621d0660ab06608d06608b06606b065791065790,
  0x06a2e006a13106a0f106a0e1069d1a069d18069d02069cc20698c20697320697300691320690f20690e2068d1a068d19068d0a068cca0688ca0687320687310682b4,
  0x06b38406b31606b30606b2b006b2a006b19406b18c06b11606b10e06b0b106b0a106b07206b06206ad1906ad1806ad0106acc106a8c106a73106a73006a33006a2f0,
  0x06c2c606c2b006c29806c19306c18b06c0d606c0ce06c0b106c09906c07206c05a06bc8106bc4206b88106b84206b58c06b58406b50e06b50606b44606b44406b394,
  0x06e11306e10b06e0d406e0cc06e0a106e09906e06206e05a06cc8106cc4206c78a06c78206c78106c58b06c58306c4ce06c4c606c44606c44306c39306c38306c2d6,
  0x070aca0708ca07072a0707290702ac0702ab0702a306e70a06e70206e70106e50b06e50306e4cc06e4c406e44406e44306e31306e30306e2d406e2c406e2a006e298,
  0x0728c10727290727280723280722e80722e00721290720e90720e1071b1a071b18071b02071ac20718c207172a07172807112a0710ea0710e2070b1a070b19070b0a,
  0x07350d0735050734450734440733540733440733150733050732a80732a007315407314c07311507310d0730a90730a107306a073062072b19072b18072b01072ac1,
  0x0744450744430743530743430742d50742c50742a807429807415307414b0740d50740cd0740a907409907406a07405a073a81073a4207388107384207354c073544,
  0x07571107571007570807545c07541c0752a307528407528307521c0750a307508c07508b075063074a81074a4207474a07474207474107454b0745430744cd0744c5]

/-- The fields of a tail, with the last one first in the number. -/
noncomputable def fields (fuel : Nat) : Nat → Word → Word :=
  Nat.rec (fun _ w => w) (fun _ go n w => bif Nat.ble n 1 then w else go (Nat.div n 8) (Nat.mod n 8 :: w)) fuel

noncomputable def open' (fuel : Nat) : Nat → List Word → List Word :=
  Nat.rec (fun _ l => l) (fun _ go n l => bif Nat.beq n 0 then l else fields 7 (Nat.mod n 16777216) [] :: go (Nat.div n 16777216) l) fuel

/-- Its tails. -/
noncomputable def base : List Word := packed.foldr (fun n l => open' 22 n l) []

/-- The lists that it lacks. -/
def baseGone : List Word := [[0, 1, 2], [3, 4, 6, 5], [0, 1, 2, 4, 3], [0, 1, 2, 5, 6]]

/-- The changes of names that keep the list `0, 1, 2` and the pairs `3, 4` and `5, 6`, each without and with reading backwards. -/
def turns : List (Word × Bool) :=
  [[3, 4, 5, 6], [3, 4, 6, 5], [4, 3, 5, 6], [4, 3, 6, 5], [5, 6, 3, 4], [5, 6, 4, 3], [6, 5, 3, 4], [6, 5, 4, 3]].flatMap fun r =>
    [([0, 1, 2] ++ r, false), ([2, 1, 0] ++ r, true)]

/-- The new name of a field. -/
def name (t : Word × Bool) (x : Nat) : Nat := t.1.getD x x

/-- A tail in other names, read backwards if the flag is set. -/
def turn (t : Word × Bool) (w : Word) : Word :=
  bif t.2 then (w.map (name t)).reverse else w.map (name t)

noncomputable def union (t : Word × Bool) : List Word := base.map (turn t)
def gone (t : Word × Bool) : List Word := baseGone.map (turn t)

/-- How many tails there are of each length, and that the 16 unions lack 16 different lists of lists. -/
theorem sizes : (List.range 8).map (fun k => (base.filter fun w => Nat.beq w.length k).length) = [1, 0, 21, 36, 176, 401, 707, 0] ∧
    turns.length = 16 ∧ (turns.map gone).Nodup ∧ turns.all (fun t => (gone t).contains [0, 1, 2]) = true := by decide +kernel

/-! ## It is a proper part -/

/-- What the tails are: words with at most six of the fields, no two the same. The absent lists have at most five fields, and
none of them is a tail. -/
noncomputable def shaped (P gone : List Word) : Bool :=
  P.contains [] && P.all (fun v => decide v.Nodup && v.all (Nat.blt · 7) && Nat.blt v.length 7) &&
  gone.all (fun g => decide g.Nodup && g.all (Nat.blt · 7) && Nat.blt g.length 6 && !P.contains g) &&
  Nat.beq (tally S₇.code P).2.1 0

/-- The demands for a field `m`: each word without `m` comes from one tail, or from two if it also comes from an absent list, but never
from three. Just words with at most five fields need to come from a tail. -/
noncomputable def demands (P gone : List Word) (m : Nat) : Bool :=
  match tally (fun w => S₇.code (without m w)) P, tally (fun w => S₇.code (without m w)) gone with
  | (a, b, c), (a', b', _) => decide (c = 0 ∧ b = a' ∧ b' = 0) &&
    (seqs (List.range 7) 5).all fun u => u.contains m || a.testBit (S₇.code u)

theorem in_words {v : Word} (hn : v.Nodup) (hs : ∀ x ∈ v, x ∈ List.range 7) : v ∈ S₇.words :=
  good₇.all v hn hs (length_le_of_nodup hn hs)

theorem count_code {l : List Word} {f : Word → Word} {u : Word} (hu : u ∈ S₇.words) (hl : ∀ v ∈ l, f v ∈ S₇.words) :
    (l.map fun w => S₇.code (f w)).count (S₇.code u) = (l.map f).count u := by
  rw [List.count, List.count, List.countP_map, List.countP_map]
  refine List.countP_congr fun v hv => ?_
  show (S₇.code (f v) == S₇.code u) = true ↔ (f v == u) = true
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨code_inj good₇ (hl v hv) hu, congrArg _⟩

theorem proper_sound {P gone : List Word} (h : shaped P gone = true) (hd : ∀ m ∈ List.range 7, demands P gone m = true) :
    Proper P gone (List.range 7) ∧ Low gone (List.range 7) := by
  unfold shaped at h
  obtain ⟨h, h₄⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have good {v} (hv : v ∈ P) : v.Nodup ∧ (∀ x ∈ v, x ∈ List.range 7) ∧ v.length < 7 := by
    obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₂ v hv)
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
    exact ⟨of_decide_eq_true a, fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp b x hx)), Nat.blt_eq.mp c⟩
  have away {g} (hg : g ∈ gone) : g.Nodup ∧ (∀ x ∈ g, x ∈ List.range 7) ∧ g.length < 6 ∧ g ∉ P := by
    obtain ⟨a, d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₃ g hg)
    obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
    refine ⟨of_decide_eq_true a, fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp b x hx)), Nat.blt_eq.mp c, fun e => ?_⟩
    rw [List.contains_iff_mem.mpr e] at d
    cases d
  have cut {m : Nat} {v : Word} (hn : v.Nodup) (hs : ∀ x ∈ v, x ∈ List.range 7) : without m v ∈ S₇.words :=
    in_words (without_nodup hn) fun x hx => hs x (mem_without.mp hx).1
  refine ⟨⟨List.contains_iff_mem.mp h₁, List.nodup_iff_count.mpr fun v => Nat.le_of_not_lt fun hc => ?_, fun v hv => (good hv).1,
    fun v hv => (good hv).2.1, fun g hg => (away hg).2.2.2, fun v hv => (good hv).2.2, fun m hm u hu hs hl => ?_⟩,
    fun g hg => Nat.succ_lt_succ (away hg).2.2.1⟩
  · have hv := List.count_pos_iff.mp (Nat.lt_of_succ_lt hc)
    have e := count_code (l := P) (f := id) (in_words (good hv).1 (good hv).2.1) fun w hw => in_words (good hw).1 (good hw).2.1
    rw [List.map_id] at e
    have := (tally_bits (f := S₇.code) (i := S₇.code v) (l := P)).2.1.mpr (Nat.le_trans hc (Nat.le_of_eq e.symm))
    rw [Nat.eq_of_beq_eq_true h₄, Nat.zero_testBit] at this
    cases this
  · have mu := in_words hu fun x hx => (hs x hx).1
    obtain ⟨t₁, t₂⟩ := Bool.and_eq_true_iff.mp (hd m hm)
    obtain ⟨c₀, b₀, b₁⟩ := of_decide_eq_true t₁
    have t₂ := List.all_eq_true.mp t₂ u (mem_seqs_of hu (fun x hx => (hs x hx).1) (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hl)))
    have no : u.contains m = false := by
      cases c : u.contains m with
      | false => rfl
      | true => exact ((hs m (List.contains_iff_mem.mp c)).2 rfl).elim
    rw [no] at t₂
    have A := tally_bits (f := fun w => S₇.code (without m w)) (i := S₇.code u) (l := P)
    have B := tally_bits (f := fun w => S₇.code (without m w)) (i := S₇.code u) (l := gone)
    rw [count_code mu fun v hv => cut (good hv).1 (good hv).2.1, ← Lacks.serving_count] at A
    rw [count_code mu fun g hg => cut (away hg).1 (away hg).2.1, ← Lacks.serving_count] at B
    have a₁ := A.1.mp t₂
    have a₂ := A.2.1
    have a₃ := A.2.2
    have b₂ := B.2.1
    rw [b₀, B.1] at a₂
    rw [c₀, Nat.zero_testBit] at a₃
    rw [b₁, Nat.zero_testBit] at b₂
    have h₃ : ¬ 3 ≤ _ := fun h => Bool.false_ne_true (a₃.mpr h)
    have g₂ : ¬ 2 ≤ _ := fun h => Bool.false_ne_true (b₂.mpr h)
    by_cases c : 1 ≤ serving m u gone
    · have := a₂.mp c
      clear a₂ A B a₃ b₂
      omega
    · have : ¬ 2 ≤ serving m u P := fun h => c (a₂.mpr h)
      clear a₂ A B a₃ b₂
      omega

theorem shape : shaped base baseGone = true := by decide +kernel
theorem demands₀ : ([0, 1].all (demands base baseGone)) = true := by decide +kernel
theorem demands₁ : ([2, 3].all (demands base baseGone)) = true := by decide +kernel
theorem demands₂ : ([4, 5, 6].all (demands base baseGone)) = true := by decide +kernel

theorem base_proper : Proper base baseGone (List.range 7) ∧ Low baseGone (List.range 7) := proper_sound shape fun m hm => by
  have : m ∈ [0, 1] ++ ([2, 3] ++ [4, 5, 6]) := hm
  rcases List.mem_append.mp this with h | h
  · exact List.all_eq_true.mp demands₀ m h
  rcases List.mem_append.mp h with h | h
  · exact List.all_eq_true.mp demands₁ m h
  · exact List.all_eq_true.mp demands₂ m h

/-- The names of `t`, undone. -/
def back (t : Word × Bool) (y : Nat) : Nat := ((List.range 7).map fun y => t.1.idxOf y).getD y y

theorem names_right : ∀ t ∈ turns, t.1.length = 7 ∧ (List.range 7).map (name t) = t.1 ∧ t.1.isPerm (List.range 7) = true ∧
    ∀ x ∈ List.range 7, name t x < 7 ∧ back t (name t x) = x := by decide +kernel

theorem default {l : Word} {x : Nat} (h : l.length ≤ x) : l.getD x x = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem name_inj {t : Word × Bool} (ht : t ∈ turns) (x y : Nat) (e : name t x = name t y) : x = y := by
  have R := names_right t ht
  have undo (x : Nat) : back t (name t x) = x := by
    by_cases h : x < 7
    · exact (R.2.2.2 x (List.mem_range.mpr h)).2
    · have h := Nat.le_of_not_lt h
      have a : name t x = x := default (R.1 ▸ h)
      rw [a]
      exact default h
  rw [← undo x, e, undo]

theorem turn_inj {t : Word × Bool} (ht : t ∈ turns) {v w : Word} (e : turn t v = turn t w) : v = w := by
  have inj {a b : Word} (e : a.map (name t) = b.map (name t)) : a = b := List.map_inj_right (name_inj ht) |>.mp e
  unfold turn at e
  cases h : t.2 <;> rw [h] at e
  · exact inj e
  · exact inj (List.reverse_inj.mp e)

theorem turn_length {t : Word × Bool} {v : Word} : (turn t v).length = v.length := by
  unfold turn
  cases t.2
  · exact List.length_map _
  · exact List.length_reverse.trans (List.length_map _)

/-- **Each of the 16 unions is a proper part** for the lists that it lacks. So no demand with six fields has a surplus. -/
theorem unions_proper : ∀ t ∈ turns, Proper (union t) (gone t) (List.range 7) := fun t ht => by
  have R := names_right t ht
  have h := (base_proper.1.map (name_inj ht)).congr (ys := List.range 7) (by
    rw [R.2.1]
    exact (Cleap.Bridge.Regions.isPerm_sound R.2.2.1))
  unfold union gone turn
  cases t.2
  · exact h
  · have h := h.mirror
    rw [List.map_map, List.map_map] at h
    exact h

theorem unions_low : ∀ t ∈ turns, Low (gone t) (List.range 7) := fun t _ g hg => by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
  rw [turn_length]
  exact base_proper.2 v hv

theorem no_surplus {t : Word × Bool} (ht : t ∈ turns) {m : Nat} {u : Word} (hm : m ∉ u) (hl : u.length = 6) : serving m u (union t) ≤ 1 :=
  never_two (unions_proper t ht) hm (by rw [hl]; rfl)

/-! ## Nothing completes it -/

/-- Seven tails that are there. -/
def there : List Word := [[5, 3, 4, 1, 0, 2], [5, 4, 3, 6, 0, 2], [4, 1, 6, 3, 0, 2], [5, 4, 1, 6, 0, 3], [2, 4, 1, 6, 0, 5],
  [3, 4, 2, 1, 6, 5], [3, 4, 1, 2, 0, 5]]

/-- Two that aren't. -/
def missing : List Word := [[5, 4, 1, 6, 0, 2], [3, 4, 1, 6, 0, 5]]

/-- **The certificate.** Without field 3, `541602` can only come from `3541602`. Then nothing is left for `341605` without field 2. -/
def steps : List (Nat × Word) := [(3, [5, 4, 1, 6, 0, 2]), (2, [3, 4, 1, 6, 0, 5])]

theorem forced : open_ (List.range 7) there 3 [5, 4, 1, 6, 0, 2] = [[3, 5, 4, 1, 6, 0, 2]] ∧
    open_ (List.range 7) ([3, 5, 4, 1, 6, 0, 2] :: there) 2 [3, 4, 1, 6, 0, 5] = [] := by decide +kernel

def turned (t : Word × Bool) : List (Nat × Word) := steps.map fun s => (name t s.1, turn t s.2)

theorem refuted : ∀ t ∈ turns, refutes (List.range 7) (missing.map (turn t)) (there.map (turn t)) (turned t) = true := by decide +kernel

/-- **The nine tails are enough**: no table that lacks these four lists has the seven tails and lacks the two others. -/
theorem core {t : Word × Bool} (ht : t ∈ turns) {ws : List Word} (S : Lacks ws (gone t) (List.range 7))
    (yes : ∀ v ∈ there, turn t v ∈ ws) (no : ∀ v ∈ missing, turn t v ∉ ws) : False := by
  refine refutes_sound (unions_low t ht) S (fun b hb => ?_) (fun k hk => ?_) (refuted t ht)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact no v hv
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hk
    exact yes v hv

theorem nine : (there.all fun v => base.contains v) = true ∧ (missing.all fun v => !base.contains v) = true := by decide +kernel

/-- A table whose tails with at most six fields are those of a union. -/
def Agrees (ws : List Word) (t : Word × Bool) : Prop := ∀ v : Word, v.length < 7 → (v ∈ ws ↔ v ∈ union t)

/-- **No table has one of the 16 unions as its proper part.** -/
theorem none_agrees {t : Word × Bool} (ht : t ∈ turns) {ws : List Word} (S : Lacks ws (gone t) (List.range 7)) : ¬ Agrees ws t := by
  intro A
  have six : ∀ v ∈ there ++ missing, v.length < 7 := by decide
  refine core ht S (fun v hv => (A _ ?_).mpr
    (List.mem_map_of_mem (List.contains_iff_mem.mp (List.all_eq_true.mp nine.1 v hv)))) fun v hv hw => ?_
  · rw [turn_length]; exact six v (List.mem_append_left _ hv)
  · obtain ⟨w, hw, e⟩ := List.mem_map.mp ((A _ (by rw [turn_length]; exact six v (List.mem_append_right _ hv))).mp hw)
    have a := List.all_eq_true.mp nine.2 v hv
    rw [← turn_inj ht e, List.contains_iff_mem.mpr hw] at a
    cases a

/-- **No tails with seven fields complete a union**, so there is no exact cover of what it leaves open. -/
theorem no_completion {t : Word × Bool} (ht : t ∈ turns) (F : List Word) : ¬ Covers (union t) F (List.range 7) := fun C => by
  have P := unions_proper t ht
  refine none_agrees ht ((complete_iff (by decide) (unions_low t ht) P C.all).mpr C) fun v hv => ?_
  rw [List.mem_append]
  exact ⟨fun h => h.resolve_right fun c => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_eq (C.all v c).symm) hv), .inl⟩

/-- **What is left for class `G`.** If the proper part of each table that lacks `0, 1, 2` and three lists as in class `G` is one of the 16
unions, there is no such table. The premise is open here. -/
theorem class_g (premise : ∀ ws a b c, a.Perm [0, 1, 2, 3, 4] → b.Perm [0, 1, 2, 5, 6] → c.Perm [3, 4, 5, 6] →
      Lacks ws [[0, 1, 2], a, b, c] (List.range 7) → ∃ t ∈ turns, Lacks ws (gone t) (List.range 7) ∧ Agrees ws t)
    {ws : List Word} {a b c : Word} (ha : a.Perm [0, 1, 2, 3, 4]) (hb : b.Perm [0, 1, 2, 5, 6]) (hc : c.Perm [3, 4, 5, 6]) :
    ¬ Lacks ws [[0, 1, 2], a, b, c] (List.range 7) := fun S => by
  obtain ⟨t, ht, S', A⟩ := premise ws a b c ha hb hc S
  exact none_agrees ht S' A

/-! ## Controls -/

/-- **A smaller table that is completed.** It has six fields and lacks `0, 1, 2` and `3, 4, 5`. -/
noncomputable def six : List Word := words (REP150.models.headD ([], 0)).2

theorem six_table : Lacks six [[0, 1, 2], [3, 4, 5]] (List.range 6) :=
  REP150.possible ([3, 4, 5], (REP150.models.headD ([], 0)).2) (.head _)

theorem six_low : Low [[0, 1, 2], [3, 4, 5]] (List.range 6) := by unfold Low; decide

theorem six_completes : Proper (low six (List.range 6)) [[0, 1, 2], [3, 4, 5]] (List.range 6) ∧
    Covers (low six (List.range 6)) (high six (List.range 6)) (List.range 6) := parts (by decide) six_low six_table

/-- Its first tail with six fields, and the others. -/
noncomputable def first : Word := (high six (List.range 6)).headD []
noncomputable def others : List Word := (high six (List.range 6)).tail

theorem split : high six (List.range 6) = first :: others ∧ (high six (List.range 6)).length = 101 := by decide +kernel

theorem six_split : Covers (low six (List.range 6)) (first :: others) (List.range 6) := split.1 ▸ six_completes.2

/-- **A demand left out of the check.** Without `first` all demands that it doesn't serve still have one tail. So a check without its six
demands accepts the other tails, although they aren't a table. -/
theorem one_left_out : (∀ m ∈ List.range 6, ∀ u : Word, u.Nodup → (∀ x ∈ u, x ∈ List.range 6 ∧ x ≠ m) → u.length + 1 = 6 →
      without m first ≠ u → (if u ∈ low six (List.range 6) then 1 else 0) + serving m u others = 1) ∧
    ¬ Covers (low six (List.range 6)) others (List.range 6) := by
  refine ⟨fun m hm u hu hs hl ne => (drop_one six_split hm hu hs hl).trans (ite_eq_right ne), fun C => ?_⟩
  have hf := six_split.nodup first (.head _)
  have ho := six_split.over first (.head _)
  have h0 : (0 : Nat) ∈ first := by decide +kernel
  have hs : ∀ x ∈ without 0 first, x ∈ List.range 6 ∧ x ≠ 0 := without_over ho
  have hl : (without 0 first).length + 1 = (List.range 6).length := (without_length hf h0).trans (six_split.all first (.head _))
  have a := drop_one six_split (by decide) (without_nodup hf) hs hl
  rw [ite_eq_left rfl, C.once 0 (by decide) _ (without_nodup hf) hs hl] at a
  cases a

/-- **A tail chosen twice** is refused. -/
theorem twice_refused : ¬ Covers (low six (List.range 6)) (first :: first :: others) (List.range 6) := fun C =>
  (List.nodup_cons.mp (C.distinct (by decide))).1 (.head _)

/-- **The certificate needs each of its nine tails.** -/
theorem each_needed : (there.all fun v => !refutes (List.range 7) missing (there.filter (· != v)) steps) = true ∧
    (missing.all fun v => !refutes (List.range 7) (missing.filter (· != v)) there steps) = true := by decide +kernel

/-- **The check refuses** a union without one of its tails, one with a tail twice, and one for another absent list. -/
theorem spoiled : demands (base.filter (· != [0, 1])) baseGone 0 = false ∧ shaped ([0, 1] :: base) baseGone = false ∧
    demands base ([0, 2, 1] :: baseGone.tail) 0 = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP218.unions_proper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unions_proper
/-- info: 'Cleap.Tests.REP218.no_completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_completion
/-- info: 'Cleap.Tests.REP218.core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms core
/-- info: 'Cleap.Tests.REP218.class_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms class_g
/-- info: 'Cleap.Tests.REP218.one_left_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_left_out
/-- info: 'Cleap.Tests.REP218.twice_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twice_refused
/-- info: 'Cleap.Tests.REP218.each_needed' depends on axioms: [propext] -/
#guard_msgs in #print axioms each_needed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Whole.of_faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Trace.Obs.FieldsEnv.Whole.of_faces
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Whole.complete_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Trace.Obs.FieldsEnv.Whole.complete_iff

end Cleap.Tests.REP218
