import Cleap.Tests.REP158Common

/-!
# Cleap.Tests.REP159Cover: each way to have two absent lists of five fields holds one of 106 arrangements (step REP159)

doc/TASK-LEAN-AFTER-1379.md; doc/NOTE-LEAN-1379-FACES.md. Two absent lists of five fields share the fields `0`, `1` and `2`. The first one
also has `3` and `4`, the second `5` and `6`. Without `5` or `6` only the first list is absent. So for each of the twelve arrangements of
step REP158, each middle letter of `0 1 2` and each order of the first list there are two tables for six fields, and each can be read in
both directions.

* `sets`: the words of three letters for the 36 pairs of an arrangement and a middle letter. `sets_all`: these are all.
* `firsts`: the 60 orders of the first list whose first letter is less than the last one. The others are these, read backwards.
* `codes`: the 106 arrangements of the note, which step REP161 excludes one by one.
* `encode`: the digits of an arrangement under given names. **`encode_words`**: they are right.
* **`covered`** (finite): for each set and each order, one of the four has its digits in `codes`.
* Controls. `needed`: the first way alone isn't enough. `lost`: without the first code one case isn't covered.
-/

namespace Cleap.Tests.REP159

set_option maxRecDepth 100000

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Tests.REP111Empty Cleap.Tests.REP158
open Reuse (Tree)
open Absent (Word)

/-! ## The data -/

/-- The words of three letters that such a table has, as sets. -/
def sets : List Nat := [
  0x8182850a00008142448901c380c0000000000380c183013262c1800008a951a140000858b0e0c00000,
  0x8182850a00008142448901c380c0000000000380c183013262c1800200a951a140000058b0e0c00200,
  0x8182850a00008142448901c380c0000000000380c183013262c1800000a951a140800058b0e0c08000,
  0xa103060c00009102850a0000000f830600e1f000000000b160c980000868d0a5400008387062c00000,
  0xa103060c00009102850a0000000f830600e1f000000000b160c980020068d0a5400000387062c00200,
  0xa103060c00009102850a0000000f830600e1f000000000b160c980000068d0a5408000387062c08000,
  0xe1d80000008000140c183080000c0a14280e0000060c180b870c18000086c58a14000083a3460c00000,
  0xe1d80000008000140c183080000c0a14280e0000060c180b870c18002006c58a14000003a3460c00200,
  0xe1d80000008000140c183080000c0a14280e0000060c180b870c18000006c58a14080003a3460c08000,
  0x200181830603800f400000002000c122448001c000a142823168c180000928d4a1400008987260c00000,
  0x200181830603800f400000002000c122448001c000a142823168c180020128d4a1400000987260c00200,
  0x200181830603800f400000002000c122448001c000a142823168c180000128d4a1408000987260c08000,
  0x300083060c0000001e850a00240081830600f40380000000b062d18000086851a94000083830e4c00000,
  0x300083060c0000001e850a00240081830600f40380000000b062d18002006851a94000003830e4c00200,
  0x300083060c0000001e850a00240081830600f40380000000b062d18000006851a94080003830e4c08000,
  0x3b060c0c000042850a0a00004183060601c3800000003162e180000828d1b14000081870e8c00000,
  0x3b060c0c000042850a0a00004183060601c3800000003162e180020028d1b14000001870e8c00200,
  0x3b060c0c000042850a0a00004183060601c3800000003162e180000028d1b14080001870e8c08000,
  0xea038000004009000c18301c00000a1428400300060c1813860e1800008ac50b14000085a3068c00000,
  0xea038000004009000c18301c00000a1428400300060c1813860e1800200ac50b14000005a3068c00200,
  0xea038000004009000c18301c00000a1428400300060c1813860e1800000ac50b14080005a3068c08000,
  0x301c38000003800000c18302240000a1428214000060c1823070e18000092858b1400008983468c00000,
  0x301c38000003800000c18302240000a1428214000060c1823070e18002012858b1400000983468c00200,
  0x301c38000003800000c18302240000a1428214000060c1823070e18000012858b1408000983468c08000,
  0x10a00183060380901c000000038001224480103000a142823260d18000092950a940000898b064c00000,
  0x10a00183060380901c000000038001224480103000a142823260d18002012950a940000098b064c00200,
  0x10a00183060380901c000000038001224480103000a142823260d18000012950a940800098b064c08000,
  0xe000183060c000e1c00000a040001224486040000a142803868d18000082c54a94000081a3264c00000,
  0xe000183060c000e1c00000a040001224486040000a142803868d18002002c54a94000001a3264c00200,
  0xe000183060c000e1c00000a040001224486040000a142803868d18000002c54a94080001a3264c08000,
  0x302002850a00000e02448901e4000e000000142000c183013068c9800008a854a5400008583262c00000,
  0x302002850a00000e02448901e4000e000000142000c183013068c9800200a854a5400000583262c00200,
  0x302002850a00000e02448901e4000e000000142000c183013068c9800000a854a5408000583262c08000,
  0x1c02850a0c00100244890a03800e000006001000c183003270c98000082958a540000818b462c00000,
  0x1c02850a0c00100244890a03800e000006001000c183003270c98002002958a540000018b462c00200,
  0x1c02850a0c00100244890a03800e000006001000c183003270c98000002958a540800018b462c08000]

/-- Orders of the first list. -/
def firsts : List Word := [
  [0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2], [0, 1, 4, 2, 3], [0, 1, 4, 3, 2], [0, 2, 1, 3, 4], [0, 2, 1, 4, 3],
  [0, 2, 3, 1, 4], [0, 2, 3, 4, 1], [0, 2, 4, 1, 3], [0, 2, 4, 3, 1], [0, 3, 1, 2, 4], [0, 3, 1, 4, 2], [0, 3, 2, 1, 4], [0, 3, 2, 4, 1],
  [0, 3, 4, 1, 2], [0, 3, 4, 2, 1], [0, 4, 1, 2, 3], [0, 4, 1, 3, 2], [0, 4, 2, 1, 3], [0, 4, 2, 3, 1], [0, 4, 3, 1, 2], [0, 4, 3, 2, 1],
  [1, 0, 2, 3, 4], [1, 0, 2, 4, 3], [1, 0, 3, 2, 4], [1, 0, 3, 4, 2], [1, 0, 4, 2, 3], [1, 0, 4, 3, 2], [1, 2, 0, 3, 4], [1, 2, 0, 4, 3],
  [1, 2, 3, 0, 4], [1, 2, 4, 0, 3], [1, 3, 0, 2, 4], [1, 3, 0, 4, 2], [1, 3, 2, 0, 4], [1, 3, 4, 0, 2], [1, 4, 0, 2, 3], [1, 4, 0, 3, 2],
  [1, 4, 2, 0, 3], [1, 4, 3, 0, 2], [2, 0, 1, 3, 4], [2, 0, 1, 4, 3], [2, 0, 3, 1, 4], [2, 0, 4, 1, 3], [2, 1, 0, 3, 4], [2, 1, 0, 4, 3],
  [2, 1, 3, 0, 4], [2, 1, 4, 0, 3], [2, 3, 0, 1, 4], [2, 3, 1, 0, 4], [2, 4, 0, 1, 3], [2, 4, 1, 0, 3], [3, 0, 1, 2, 4], [3, 0, 2, 1, 4],
  [3, 1, 0, 2, 4], [3, 1, 2, 0, 4], [3, 2, 0, 1, 4], [3, 2, 1, 0, 4]]

/-- **The 106 arrangements** of the note, in its order. -/
def codes : List (List Nat) := [
  [1, 1, 1, 5, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 3, 4, 3, 5, 5, 5],
  [1, 0, 1, 1, 3, 4, 5, 3, 5, 5, 2, 1, 1, 4, 3, 1, 3, 5, 5, 5],
  [1, 3, 1, 1, 3, 0, 5, 3, 0, 5, 3, 1, 1, 3, 5, 1, 3, 2, 5, 4],
  [1, 1, 0, 1, 0, 4, 5, 4, 5, 5, 1, 2, 1, 3, 1, 4, 4, 5, 5, 5],
  [2, 3, 4, 5, 2, 2, 5, 4, 5, 0, 2, 2, 5, 4, 5, 1, 2, 5, 4, 3],
  [2, 3, 4, 5, 2, 4, 2, 4, 5, 0, 2, 4, 2, 4, 5, 1, 4, 2, 5, 3],
  [0, 0, 0, 5, 0, 0, 2, 0, 5, 5, 2, 2, 1, 1, 5, 5, 2, 3, 4, 5],
  [1, 1, 1, 5, 0, 4, 5, 4, 5, 0, 1, 1, 5, 1, 5, 4, 4, 5, 2, 3],
  [1, 1, 1, 5, 3, 4, 5, 3, 0, 5, 1, 1, 5, 1, 3, 5, 3, 2, 5, 4],
  [1, 3, 1, 1, 3, 4, 5, 3, 0, 5, 3, 1, 1, 3, 5, 1, 3, 2, 5, 4],
  [1, 0, 1, 1, 3, 0, 5, 3, 5, 5, 2, 1, 1, 4, 3, 1, 3, 5, 5, 5],
  [1, 1, 1, 0, 0, 4, 5, 4, 5, 4, 1, 1, 2, 1, 3, 5, 4, 5, 4, 4],
  [1, 1, 1, 0, 0, 0, 2, 0, 3, 4, 1, 1, 5, 1, 5, 5, 2, 5, 5, 5],
  [1, 1, 0, 5, 0, 4, 5, 4, 5, 4, 1, 2, 5, 3, 5, 1, 4, 5, 4, 4],
  [2, 3, 4, 5, 2, 2, 0, 4, 5, 4, 2, 2, 1, 4, 5, 4, 2, 3, 5, 4],
  [1, 1, 1, 5, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 3, 4, 4, 5, 5, 5],
  [1, 1, 1, 0, 0, 0, 2, 0, 3, 4, 1, 1, 5, 1, 5, 5, 3, 5, 5, 5],
  [1, 1, 1, 0, 2, 2, 2, 0, 5, 5, 1, 1, 5, 1, 3, 4, 2, 2, 2, 5],
  [1, 1, 4, 1, 3, 4, 5, 4, 5, 0, 1, 4, 1, 4, 1, 5, 4, 5, 2, 3],
  [2, 0, 0, 0, 2, 2, 5, 0, 0, 0, 2, 2, 1, 3, 5, 5, 2, 3, 4, 5],
  [2, 3, 4, 5, 0, 2, 2, 3, 5, 5, 1, 2, 2, 3, 5, 5, 4, 3, 2, 5],
  [2, 3, 4, 5, 2, 2, 0, 3, 3, 5, 2, 2, 1, 3, 3, 5, 2, 5, 4, 3],
  [2, 3, 4, 5, 0, 2, 5, 3, 3, 5, 1, 2, 5, 3, 3, 5, 4, 2, 5, 3],
  [1, 1, 1, 5, 2, 2, 0, 0, 5, 5, 1, 1, 2, 1, 5, 5, 2, 3, 4, 5],
  [2, 1, 1, 1, 2, 2, 0, 4, 5, 5, 2, 2, 5, 1, 1, 1, 2, 3, 4, 5],
  [0, 1, 0, 0, 2, 0, 0, 4, 3, 0, 3, 1, 5, 3, 5, 5, 3, 5, 5, 5],
  [2, 0, 0, 1, 2, 2, 0, 0, 3, 4, 2, 2, 5, 3, 5, 5, 2, 5, 5, 5],
  [2, 1, 4, 5, 2, 4, 2, 4, 5, 0, 2, 4, 2, 4, 5, 1, 4, 2, 5, 3],
  [2, 1, 1, 0, 2, 2, 5, 4, 5, 5, 2, 2, 1, 1, 3, 4, 2, 5, 5, 5],
  [0, 3, 4, 5, 3, 4, 5, 3, 5, 0, 3, 4, 5, 3, 5, 1, 3, 5, 2, 4],
  [0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 2, 4, 5, 4, 5, 5, 4, 5, 5, 5],
  [1, 3, 1, 0, 3, 4, 5, 3, 5, 5, 3, 1, 2, 3, 1, 4, 3, 5, 5, 5],
  [0, 0, 0, 5, 0, 0, 5, 0, 3, 5, 3, 4, 5, 3, 1, 5, 3, 2, 5, 4],
  [1, 3, 1, 0, 3, 2, 5, 3, 5, 5, 3, 1, 2, 3, 1, 4, 3, 5, 5, 5],
  [2, 3, 0, 5, 3, 2, 0, 3, 5, 5, 3, 2, 1, 3, 5, 5, 3, 2, 4, 5],
  [2, 3, 0, 5, 0, 2, 2, 3, 5, 5, 1, 2, 2, 3, 5, 5, 4, 3, 2, 5],
  [0, 0, 0, 5, 0, 0, 5, 0, 3, 5, 3, 2, 5, 3, 1, 5, 3, 2, 5, 4],
  [0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 3, 4, 5, 3, 3, 5, 3, 3, 5, 3],
  [0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 1, 4, 5, 4, 5, 5, 4, 5, 5, 5],
  [0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 3, 2, 5, 3, 3, 5, 3, 3, 5, 3],
  [1, 1, 1, 5, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 3, 4, 2, 5, 5, 5],
  [0, 1, 0, 0, 2, 0, 0, 4, 3, 0, 3, 2, 5, 3, 5, 5, 3, 5, 5, 5],
  [2, 3, 4, 5, 2, 0, 5, 4, 5, 4, 2, 1, 5, 4, 5, 4, 3, 5, 2, 4],
  [1, 1, 0, 1, 3, 4, 5, 4, 5, 5, 1, 2, 1, 3, 1, 4, 4, 5, 5, 5],
  [1, 1, 4, 0, 3, 4, 5, 4, 5, 5, 1, 4, 2, 4, 3, 1, 4, 5, 5, 5],
  [1, 1, 0, 1, 2, 4, 5, 4, 5, 5, 1, 2, 1, 3, 1, 4, 4, 5, 5, 5],
  [1, 0, 0, 0, 3, 4, 2, 0, 0, 0, 2, 2, 5, 3, 5, 5, 2, 5, 5, 5],
  [1, 0, 1, 1, 3, 2, 5, 3, 5, 5, 2, 1, 1, 4, 3, 1, 3, 5, 5, 5],
  [0, 3, 0, 0, 3, 0, 0, 3, 5, 0, 3, 1, 5, 3, 1, 5, 3, 2, 5, 4],
  [2, 0, 4, 5, 2, 2, 0, 4, 5, 4, 2, 2, 1, 4, 5, 4, 2, 3, 5, 4],
  [2, 3, 0, 5, 0, 2, 5, 3, 3, 5, 1, 2, 5, 3, 3, 5, 4, 2, 5, 3],
  [2, 0, 0, 1, 2, 2, 0, 0, 3, 4, 2, 2, 5, 4, 5, 5, 2, 5, 5, 5],
  [2, 3, 4, 5, 2, 2, 5, 3, 0, 5, 2, 2, 5, 3, 1, 5, 2, 3, 5, 4],
  [0, 3, 0, 1, 3, 0, 2, 3, 0, 4, 3, 1, 5, 3, 5, 5, 3, 5, 5, 5],
  [2, 1, 4, 5, 2, 4, 0, 4, 5, 5, 2, 4, 1, 4, 5, 5, 4, 3, 2, 5],
  [2, 1, 1, 1, 2, 2, 0, 3, 5, 5, 2, 2, 5, 1, 1, 1, 2, 3, 4, 5],
  [0, 0, 0, 1, 0, 0, 2, 0, 3, 5, 2, 4, 5, 4, 5, 4, 4, 5, 4, 4],
  [1, 1, 1, 0, 2, 4, 5, 4, 5, 4, 1, 1, 2, 1, 3, 5, 4, 5, 4, 4],
  [0, 3, 0, 1, 3, 0, 2, 3, 0, 4, 3, 2, 5, 3, 5, 5, 3, 5, 5, 5],
  [2, 3, 4, 5, 2, 0, 2, 4, 5, 5, 2, 1, 2, 4, 5, 5, 3, 2, 4, 5],
  [1, 1, 1, 0, 3, 2, 5, 3, 3, 5, 1, 1, 2, 1, 5, 4, 3, 3, 5, 3],
  [0, 0, 1, 5, 0, 2, 5, 3, 5, 0, 1, 4, 5, 4, 5, 4, 4, 5, 4, 4],
  [0, 1, 1, 1, 2, 2, 5, 3, 5, 5, 3, 4, 2, 1, 1, 1, 2, 5, 5, 5],
  [0, 0, 0, 1, 0, 0, 5, 0, 5, 5, 1, 1, 2, 1, 3, 4, 3, 5, 5, 5],
  [2, 3, 4, 5, 3, 4, 5, 4, 3, 0, 3, 4, 5, 4, 3, 1, 4, 3, 2, 5],
  [2, 0, 4, 5, 2, 0, 2, 4, 5, 5, 2, 1, 2, 4, 5, 5, 3, 2, 4, 5],
  [0, 0, 0, 1, 0, 0, 2, 0, 3, 5, 3, 4, 5, 4, 5, 4, 4, 5, 4, 4],
  [1, 3, 4, 5, 3, 4, 5, 0, 5, 4, 3, 4, 5, 1, 5, 4, 2, 5, 4, 3],
  [2, 1, 1, 0, 2, 2, 5, 3, 5, 5, 2, 2, 1, 1, 3, 4, 2, 5, 5, 5],
  [1, 1, 0, 1, 0, 4, 5, 4, 5, 4, 1, 2, 1, 3, 1, 5, 4, 5, 4, 4],
  [0, 0, 0, 5, 0, 0, 5, 0, 5, 4, 2, 4, 5, 4, 5, 1, 4, 5, 2, 3],
  [1, 1, 1, 0, 2, 2, 2, 4, 5, 5, 1, 1, 5, 1, 3, 4, 2, 2, 2, 5],
  [1, 1, 1, 5, 2, 2, 0, 3, 5, 5, 1, 1, 2, 1, 5, 5, 2, 3, 4, 5],
  [2, 3, 1, 5, 0, 2, 2, 3, 5, 5, 1, 2, 2, 3, 5, 5, 4, 3, 2, 5],
  [0, 0, 0, 5, 0, 0, 2, 0, 5, 5, 2, 2, 1, 4, 5, 5, 2, 3, 4, 5],
  [0, 0, 4, 0, 0, 4, 0, 4, 0, 5, 3, 4, 5, 4, 5, 1, 4, 5, 2, 3],
  [0, 0, 0, 1, 0, 0, 5, 0, 5, 5, 1, 1, 2, 1, 3, 4, 4, 5, 5, 5],
  [1, 0, 0, 0, 3, 4, 2, 0, 0, 0, 2, 2, 5, 4, 5, 5, 2, 5, 5, 5],
  [2, 1, 4, 5, 2, 0, 2, 4, 5, 5, 2, 1, 2, 4, 5, 5, 3, 2, 4, 5],
  [1, 1, 1, 0, 2, 2, 2, 3, 5, 5, 1, 1, 5, 1, 3, 4, 2, 2, 2, 5],
  [1, 3, 4, 5, 3, 4, 5, 0, 3, 5, 3, 4, 5, 1, 3, 5, 2, 3, 5, 4],
  [2, 3, 4, 5, 3, 4, 5, 4, 0, 5, 3, 4, 5, 4, 1, 5, 4, 2, 5, 3],
  [0, 0, 0, 5, 0, 0, 5, 0, 5, 4, 1, 4, 5, 4, 5, 1, 4, 5, 2, 3],
  [0, 0, 0, 5, 0, 0, 2, 0, 3, 4, 1, 1, 1, 1, 1, 1, 4, 5, 5, 5],
  [1, 0, 1, 1, 3, 0, 5, 3, 3, 5, 2, 1, 1, 4, 5, 1, 3, 3, 5, 3],
  [2, 3, 4, 5, 3, 4, 5, 0, 5, 4, 3, 4, 5, 1, 5, 4, 2, 5, 4, 3],
  [0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 2, 4, 5, 4, 5, 4, 4, 5, 4, 4],
  [0, 0, 0, 1, 0, 0, 5, 0, 3, 4, 2, 2, 2, 4, 5, 5, 2, 2, 2, 5],
  [0, 0, 0, 5, 0, 0, 2, 0, 3, 4, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5],
  [0, 3, 4, 5, 3, 4, 5, 0, 5, 4, 3, 4, 5, 1, 5, 4, 2, 5, 4, 3],
  [0, 0, 4, 1, 0, 4, 2, 4, 3, 0, 1, 4, 5, 4, 5, 5, 4, 5, 5, 5],
  [2, 3, 4, 5, 3, 4, 5, 0, 3, 5, 3, 4, 5, 1, 3, 5, 2, 3, 5, 4],
  [2, 3, 4, 0, 0, 0, 5, 0, 5, 5, 1, 1, 1, 1, 1, 1, 4, 5, 5, 5],
  [2, 3, 4, 5, 0, 2, 2, 3, 3, 5, 1, 2, 2, 3, 3, 5, 4, 5, 2, 3],
  [2, 3, 0, 5, 0, 2, 2, 3, 3, 5, 1, 2, 2, 3, 3, 5, 4, 5, 2, 3],
  [2, 3, 4, 5, 2, 0, 2, 4, 5, 4, 2, 1, 2, 4, 5, 4, 3, 2, 5, 4],
  [1, 0, 0, 0, 3, 4, 5, 0, 0, 0, 2, 2, 2, 3, 5, 5, 2, 2, 2, 5],
  [2, 0, 4, 5, 2, 0, 2, 4, 5, 4, 2, 1, 2, 4, 5, 4, 3, 2, 5, 4],
  [0, 0, 1, 0, 0, 2, 0, 3, 0, 5, 1, 4, 5, 4, 5, 4, 4, 5, 4, 4],
  [1, 3, 4, 5, 3, 4, 5, 0, 3, 4, 3, 4, 5, 1, 3, 4, 2, 3, 4, 5],
  [0, 1, 0, 0, 2, 0, 0, 4, 5, 0, 3, 1, 5, 3, 3, 5, 3, 3, 5, 3],
  [2, 3, 1, 5, 0, 2, 2, 3, 3, 5, 1, 2, 2, 3, 3, 5, 4, 5, 2, 3],
  [2, 3, 4, 5, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 5, 5, 5],
  [0, 1, 0, 0, 2, 0, 0, 4, 5, 0, 3, 2, 5, 3, 3, 5, 3, 3, 5, 3],
  [0, 3, 4, 5, 3, 4, 5, 0, 3, 4, 3, 4, 5, 1, 3, 4, 2, 3, 4, 5],
  [1, 0, 1, 1, 3, 2, 5, 3, 3, 5, 2, 1, 1, 4, 5, 1, 3, 3, 5, 3]]

/-! ## Digits -/

/-- Whether a word is in a set. -/
def has (S x y z : Nat) : Bool := S.testBit (REP111Empty.code [x, y, z])

/-- Whether the words for one digit are there, under the names `ys`. One direction is enough. -/
def ok (S : Nat) (ys : List Nat) : Word → Nat → Bool
  | [a, b, c], m => bif Nat.beq m a then has S (ys.getD b 0) (ys.getD a 0) (ys.getD c 0) else
    bif Nat.beq m b then has S (ys.getD a 0) (ys.getD b 0) (ys.getD c 0) else
    bif Nat.beq m c then has S (ys.getD a 0) (ys.getD c 0) (ys.getD b 0) else false
  | _, _ => false

/-- The same for all digits. -/
def all (S : Nat) (ys : List Nat) : List Word → List Nat → Bool
  | [], _ => true
  | t :: ts, m :: ms => ok S ys t m && all S ys ts ms
  | _ :: _, [] => false

/-- The names for one of the four ways: the direction, and the field that stays of `5` and `6`. -/
def way (p : Word) (k : Nat) : List Nat :=
  (bif Nat.beq (Nat.land k 1) 0 then p else p.reverse) ++ [bif Nat.blt k 2 then 5 else 6]

/-- Whether the hint `h` is right: the way, and four times the number of the arrangement. -/
def right (cs : Tree (List Nat)) (S : Nat) (p : Word) (h : Nat) : Bool :=
  match cs.get (Nat.shiftRight h 2) with
  | some c => all S (way p (Nat.land h 3)) triples₆ c
  | none => false

/-- The hints for one set, nine bits for each order. -/
def rights (cs : Tree (List Nat)) (S : Nat) : List Word → Nat → Bool
  | [], _ => true
  | p :: ps, h => right cs S p (Nat.land h 511) && rights cs S ps (Nat.shiftRight h 9)

/-- The hints for all sets. -/
def covers (cs : Tree (List Nat)) : List Nat → List Nat → Bool
  | [], _ => true
  | S :: Ss, h :: hs => rights cs S firsts h && covers cs Ss hs
  | _ :: _, [] => false

/-- Where to find an arrangement for each case. -/
def hints : List Nat := [
  0xa4c669319b45a1aae958244201918d10d2d820bf640d542ba620b042244201918d12226990b6082fd2e170fa1c3e871a2d110a04428138b3511293a4c4e2cd444a4e931,
  0x8cd26d168a4c65d2d548ac0d2d820bf4201918d10b81c3e871a28110a059b293a4c4e2cd444a4e93144c8040d542ba4e1103e2c1089168040ba1918d12226990b6082fd,
  0xb45a233498cd24381c40a059b293a4c59b293a4c512e910354e0913e2c0d2d820bf5a0102e8646344902250ae910356207042244f8b0889a642d820bf5a0102e8646344,
  0xb4c62d318a452160916aba43210a20c5b0697e90620b04224640d542ba43210a20c642d8889a5fa4168b44428110a04b85c3e870fa1c444a4e2cd989d1112938b366274,
  0x8c5a69148b4c6122b074b55b0697e9043210a20c5a28110a04b81c3e87252cd989d1112938b36627438440f8b0422451320103550ae92e865a010a20c642d8889a5fa41,
  0xa452231698c5a502810e07252cd989d252cd989d0e0913e2c112e910355b0697e904ba19680428831881c108913e2c2408942ba440d590b6222697e904ba19680428831,
  0x4d9ed367b7b3d95cb633a9ddcaab755a74bba1439f4ae5f2da4e675fa9ddcaab755a4d3a7daee850e2d96c540e15038a653038d80e36474199537b9d991d06654dee766,
  0x3da6decf64d9ed6cae5399e74bba1439dcaab7558b60e15038a636038da0d37b9d991d06654dee76665be80cae5f2d91f271599d7ea7293b8b4aab755a4d3a7daee850e,
  0x7b3d8f69b3da6c1c0e1b0da0d37b9d9a0d37b9d9996b6032b91ea71599e74bba1438a4ee2d2aadd567d32d7cb6032ba4e8f5fa9c5667934e9f6bba1438a4ee2d2aadd56,
  0x4c9e532797a3d158b432a95d8a8b655270b9a0431f0ac5e2d24a655ea95d8a8b655249387cae6810c2c964500c14030a251028d00a34464119135b8d911904644d6e364,
  0x3ca65e8f44c9e568ac5299670b9a0431d8a8b6550b20c14030a234028d20935b8d911904644d6e36464be008ac5e2d11b25149957aa5283b0b0a8b655249387cae6810c,
  0x7a3d0f2993ca64180c1a0d20935b8d920935b8d9192b4022b11aa51499670b9a0430a0ec2c2a2d9547c32578b4022b24a8d5ea945265924e1f2b9a0430a0ec2c2a2d954,
  0x9638658e184c2582e424274701450c009a6c00d8678c178391b84878a74701450c01ba4d9e9b00361221104a2c128b0aa5504254109530b123b5d1ed34c2c48ed747b4d,
  0x70cb2130996385c8c14e9209a6c00d84701450c00882c128b0aa9504255895d1ed34c2c48ed747b4d8e4f012c178390c0dc12121e29d2a0e08a1450c01ba4d9e9b00361,
  0x84c25c32c70cb0582c4aa55895d1ed35895d1ed3638e404b04c09d121209a6c00d84a8382285143009e471e0e404b05b86078a7448486e9367a6c00d84a838228514300,
  0x9738e5ce385c2d86e62527c741651c089e6e01d8e7cc379399bc4a79a7c741651c09be4f9f9b80763231184e2e138b8ae570525c149731b1a3f5f1fd3cc6c68fd7c7f4f,
  0x71cba170b9738dccc34f9289e6e01d8c741651c088c2e138b8ae970525d8d5f1fd3cc6c68fd7c7f4f8f4f816c379398c4de13129e69f2b0e88e1651c09be4f9f9b80763,
  0x85c2dc72e71cb85c2e4ba5d8d5f1fd3d8d5f1fd3e3ce605b0cc49f131289e6e01d8cac3a2385947029f479e4e605b0dbc6279a7c4c4a6f93e7e6e01d8cac3a238594702,
  0x7b9e9ee7a4d268cea7572d954eeab5b9773a8750a4e675fa9df4ae5f2d954eeab5b9f6bb934ea1d422994c0e36038d8b65b15038540e654dd1d06b35cd95374741acd73,
  0x3d3dd349a7b9e94e675b2b9773a8750954eeab5b8a636038d8b60e1503a6f06b35cd95374741acd7347c9c56675fa9d96fa032b97cb62d2a8a4eeab5b9f6bb934ea1d42,
  0x4d268f4f73d3dc6c360703a6f06b35ce6f06b35cd1ea71599d96b6032b9773a87508b4aa293baad6e93a3d7ea71599df4cb5f2d80cae7daee4d3a87508b4aa293baad6e,
  0xc5d6b175ac562b279fc9e7efd7ecde6f0783c763b2f93d367f2f93d367efd7ecde6f2d83cb60f1d8ebbddea516a945aef77a945aa516bd61af586d168af586bd61b45a2,
  0xad62f158ac5d6b3f93cfe4f0783c763afd7ecde6eef16a945aef16a945b0d86d168af586bd61b45a2bde5ea793d367ef797a9e4f4d9fbb5faed7ecde6f2d83cb60f1d8e,
  0xc562ab58bad62e2d168b45b0d86d168b0d86d168af79fa9e4ef79fa9e4f0783c763aed7ebb5fb379bcbdef4d9fa9e4f2f7bd367ea793cb60f2d83c763aed7ebb5fb379b,
  0x7a9e1ea784c260caa5562d150ecaa5b17338865024a655ea95f0ac5e2d150ecaa5b1f2b9924e21940289440a34028d0b25914030500c644d51904b25c5913546412c971,
  0x3c3d530987a9e14a655a2b173388650150ecaa5b0a234028d0b20c140326b04b25c5913546412c97146c9452655ea9592f8022b178b42c2a0a0ecaa5b1f2b9924e21940,
  0x4c260f0f53c3d46834060326b04b25c66b04b25c51aa51499592b4022b1733886500b0a8283b2a96c92a357aa514995f0c95e2d008ac7cae6493886500b0a8283b2a96c,
  0xc4d631358c4623239dc8e76f97ccce670381c66332b91d26772b91d2676f97ccce672981ca607198cbadd6a114a8452eb75a8452a114bc612f184d0682f184bc61341a0,
  0xac6271188c4d633b91cee470381c6632f97ccce66eb14a8452eb14a84530984d0682f184bc61341a0bce56a391d2676f395a8e47499dba5f2e97ccce672981ca607198c,
  0xc4622b189ac62629148a4530984d06830984d0682f39da8e46f39da8e470381c6632e97cba5f33399cade7499da8e472b79d2676a391ca6072981c6632e97cba5f33399,
  0x8438210e096cb4909d60b90283880284d84db0805b84878a7678c1783902838802867a6c6e936c2012a9541095042548844128b04a2c8ed74c2c4a68f63b5d30b129a3d,
  0x704225b2d843813a4872304d84db0804283880284aa9504254882c128b2bac4a68f63b5d30b129a3d30370484878a76393c04b05e0e422850a838802867a6c6e936c201,
  0x96cb5c108704212a95160b2bac4a68f6bac4a68f4c09d1212238e404b04d84db08048a142a0e200a16e181e29d12122791c7839012c19e9b1ba4db08048a142a0e200a1,
  0x8538a14e297cbc949f61b982c3a8128cdc4fb180dbc4a79a7e7cc3793982c3a8128e7e6e6f93ec6032b95c14970525c8c46138b84e2e8fd7cc6c6a78fe3f5f31b1a9e3f,
  0x7142a5f2f853893e4a7330cdc4fb180c2c3a8128cae970525c8c2e138babec6a78fe3f5f31b1a9e3f313784c4a79a7e3d3e05b0de4e623858ac3a8128e7e6e6f93ec603,
  0x97cbdc50a714292e97170babec6a78febec6a78fcc49f1312a3ce605b0cdc4fb180c8e162b0ea04a36f189e69f1312a7d1e7939816c39f9b9be4fb180c8e162b0ea04a3]

/-- **Each case has one of the 106 arrangements.** -/
theorem covered : covers (Tree.build 7 codes) sets hints = true := by decide +kernel

/-! ## What the check says -/

theorem all_ok {S : Nat} {ys : List Nat} : ∀ {ts : List Word} {c : List Nat}, all S ys ts c = true → ∀ t ∈ ts.zip c, ok S ys t.1 t.2 = true
  | [], _, _, _, h => by rw [List.zip_nil_left] at h; cases h
  | _ :: _, [], _, _, h => by rw [List.zip_nil_right] at h; cases h
  | t :: ts, m :: ms, e, s, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (show (ok S ys t m && all S ys ts ms) = true from e)
    rw [List.zip_cons_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact a
    · exact all_ok b s h

/-- **The words for the digits are there**, under the names `ys`, perhaps read backwards. -/
theorem all_words {S : Nat} {ys c : List Nat} (h : all S ys triples₆ c = true) : ∀ w ∈ words c, w.length = 3 ∧
    (S.testBit (REP111Empty.code (w.map fun i => ys.getD i 0)) = true ∨
      S.testBit (REP111Empty.code (w.map fun i => ys.getD i 0).reverse) = true) := fun w hw => by
  obtain ⟨⟨t, m⟩, ht, hw⟩ := List.mem_flatMap.mp hw
  have o := all_ok h _ ht
  match t, o, hw with
  | [a, b, c], o, hw =>
    dsimp only [ok, middle] at o hw
    have two {u v : Word} (hu : u.length = 3) (e : v = u.reverse) (hb : S.testBit (REP111Empty.code (u.map fun i => ys.getD i 0)) = true)
        (hw : w ∈ [u, v]) : w.length = 3 ∧ (S.testBit (REP111Empty.code (w.map fun i => ys.getD i 0)) = true ∨
          S.testBit (REP111Empty.code (w.map fun i => ys.getD i 0).reverse) = true) := by
      subst e
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨hu, .inl hb⟩
      · obtain rfl := List.mem_singleton.mp hw
        exact ⟨List.length_reverse.trans hu, .inr (by rwa [List.map_reverse, List.reverse_reverse])⟩
    cases e₁ : Nat.beq m a with
    | true => rw [e₁] at o hw; exact two (u := [b, a, c]) (v := [c, a, b]) rfl rfl o hw
    | false =>
      cases e₂ : Nat.beq m b with
      | true => rw [e₁, e₂] at o hw; exact two (u := [a, b, c]) (v := [c, b, a]) rfl rfl o hw
      | false =>
        cases e₃ : Nat.beq m c with
        | true => rw [e₁, e₂, e₃] at o hw; exact two (u := [a, c, b]) (v := [b, c, a]) rfl rfl o hw
        | false => rw [e₁, e₂, e₃] at o; cases o

theorem rights_ok {cs : Tree (List Nat)} {S : Nat} : ∀ {ps : List Word} {h : Nat}, rights cs S ps h = true → ∀ p ∈ ps, ∃ h, right cs S p h = true
  | [], _, _, _, hp => nomatch hp
  | p :: ps, h, e, r, hr => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (show (right cs S p (Nat.land h 511) && rights cs S ps (Nat.shiftRight h 9)) = true from e)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, a⟩
    · exact rights_ok b r hr

theorem covers_ok {cs : Tree (List Nat)} : ∀ {Ss hs : List Nat}, covers cs Ss hs = true → ∀ S ∈ Ss, ∀ p ∈ firsts, ∃ h, right cs S p h = true
  | [], _, _, _, hS => nomatch hS
  | _ :: _, [], e, _, _ => nomatch e
  | S :: Ss, h :: hs, e, R, hR => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (show (rights cs S firsts h && covers cs Ss hs) = true from e)
    rcases List.mem_cons.mp hR with rfl | hR
    · exact rights_ok a
    · exact covers_ok b R hR

/-- **Each case in words**: the names are the first list or its reverse, and then `5` or `6`. -/
theorem case_of {S : Nat} (hS : S ∈ sets) {p : Word} (hp : p ∈ firsts) :
    ∃ c ∈ codes, ∃ r ∈ [5, 6], all S (p ++ [r]) triples₆ c = true ∨ all S (p.reverse ++ [r]) triples₆ c = true := by
  obtain ⟨h, e⟩ := covers_ok covered S hS p hp
  unfold right at e
  cases g : (Tree.build 7 codes).get (Nat.shiftRight h 2) with
  | none => rw [g] at e; cases e
  | some c =>
    rw [g] at e
    refine ⟨c, Tree.of_get g, bif Nat.blt (Nat.land h 3) 2 then 5 else 6, ?_, ?_⟩
    · cases Nat.blt (Nat.land h 3) 2 <;> decide
    · change all S ((bif Nat.beq (Nat.land (Nat.land h 3) 1) 0 then p else p.reverse) ++ [_]) triples₆ c = true at e
      cases x : Nat.beq (Nat.land (Nat.land h 3) 1) 0 with
      | true => rw [x] at e; exact .inl e
      | false => rw [x] at e; exact .inr e

/-! ## The sets and the orders are all -/

/-- **All 36 pairs of an arrangement and a middle letter.** -/
theorem sets_all : joint.all (fun J => [0, 1, 2].all fun m => sets.any (Nat.beq (Nat.lor J (marks (middle m [0, 1, 2]))))) = true := by
  decide +kernel

/-- **With each word there is the word read backwards.** -/
theorem sets_back : sets.all (fun S => (List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun c =>
    !has S a b c || has S c b a) = true := by decide +kernel

/-- All orders of the five letters. -/
def fives : List Word := (seqs (List.range 5) 5).filter fun w => Nat.beq w.length 5

theorem fives_all : fives.all (fun p => firsts.contains p || firsts.contains p.reverse) = true := by decide +kernel

/-! ## Controls -/

/-- **One arrangement for each case isn't enough**: with the hints of the first set for the second one the check fails. -/
theorem wrong : covers (Tree.build 7 codes) (sets.take 2) [hints.getD 0 0, hints.getD 0 0] = false := by decide +kernel

/-- **An arrangement with one digit changed is refused.** -/
theorem changed : covers (Tree.build 7 (codes.map fun c => c.set 3 (bif Nat.beq (c.getD 3 0) 0 then 4 else 0))) (sets.take 1) (hints.take 1) =
    false := by decide +kernel

theorem counts : (sets.length, firsts.length, codes.length, hints.length, fives.length) = (36, 60, 106, 36, 120) := by decide +kernel

end Cleap.Tests.REP159
