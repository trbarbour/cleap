import Cleap.Bridge.REP111Free
import Cleap.Bridge.REP111One
import Cleap.Tests.REP111First
import Cleap.Tests.REP111Others

/-!
# Cleap.Tests.REP111Six: one arrangement of six letters is left (step REP111)

doc/TASK-LEAN-AFTER-1033.md; results in doc/reports/REPORT-REP111.md. A table has bijective deletions and not the empty
word. Its words of three letters say which of the three is in the middle, for each triple.

* `bad`: four arrangements that no table has. **`real`**: the 40 words of one arrangement.
* `items`: sets of words of at most three letters, with certificates that a table that has them has `real` under some
  names (`scripts/rep111/certificate.rs`). **`right`**: the kernel accepts them.
* **`has_real`**: each table for six letters has `real`, under some names of the letters and in one of two directions.
-/

namespace Cleap.Tests.REP111Six

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Bij Reuse Cleap.Tests.REP72Six

/-- The words of at most three letters. -/
def T₆ : Setup := setup 6 3 [26, 5, 1] 157

theorem goodT₆ : T₆.Good := setup_good (by decide +kernel)

/-- The arrangement in one direction: the letters of each triple, the middle one between the others. -/
def half : List (List Nat) :=
  [[0, 1, 2], [0, 1, 3], [1, 0, 4], [1, 0, 5], [0, 3, 2], [0, 4, 2], [0, 5, 2], [0, 4, 3], [0, 3, 5], [4, 0, 5],
    [2, 1, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 5, 3], [1, 5, 4], [2, 4, 3], [2, 3, 5], [4, 2, 5], [3, 5, 4]]

/-- **The arrangement.** -/
def real : List (List Nat) := half ++ half.map List.reverse

/-- **The four arrangements** of `REP111First` and `REP111Others`. -/
def bad : List (Nat × List (List Nat)) :=
  [63].filterMap ((starts S₆ REP111First.first)[·]?) ++ [23, 2, 112].filterMap ((starts S₆ REP111Others.others)[·]?)

theorem bad_count : bad.length = 4 := by decide +kernel

/-- **No table has any of them.** -/
theorem bad_known : ∀ b ∈ bad, Known b := fun b hb => by
  rcases List.mem_append.mp hb with hb | hb <;> obtain ⟨i, _, h⟩ := List.mem_filterMap.mp hb
  · exact REP111First.known b (List.mem_of_getElem? h)
  · exact REP111Others.known b (List.mem_of_getElem? h)

/-- What the certificates may use: the twelve refuted sets of step REP72, four more, and one
direction of `real`. -/
def base : List (Nat × List (List Nat)) := hard₆ ++ (bad ++ [(6, half)])

theorem base_known : ∀ b ∈ base, KnownOff half 6 b := fun b hb => by
  have of {b : Nat × List (List Nat)} (h : Known b) (e : b.1 = 6) : KnownOff half 6 b := ⟨e, e ▸ h.off, e ▸ h.2⟩
  have six : ∀ b ∈ hard₆ ++ bad, b.1 = 6 := by decide +kernel
  rcases List.mem_append.mp hb with h | h
  · exact of (hard_known b h) (six b (List.mem_append_left _ h))
  · rcases List.mem_append.mp h with h | h
    · exact of (bad_known b h) (six b (List.mem_append_right _ h))
    · cases List.mem_singleton.mp h
      exact ⟨rfl, off_self half 6, by decide +kernel⟩

/-- The certificates. -/
def items : List Item := [
  { start := wordsOf [0x1125012601350136014501460156032103240325032604210425042604310,
    0x1435043605210531054101030],
    cert := read 12 [
    0x102f00004900006300000007d000078000073000],
    uses := [(1, [1, 0, 4, 5, 2, 3], false), (1, [2, 0, 4, 5, 1, 3], false), (1, [3, 0, 4, 5, 1, 2], false),
      (10, [1, 2, 3, 4, 0, 5], false), (2, [3, 0, 5, 4, 1, 2], false), (2, [2, 0, 5, 4, 1, 3], false),
      (2, [1, 0, 5, 4, 2, 3], false)] },
  { start := wordsOf [0x1124012501260134013501360145014603210324032503260421042504310,
    0x152105310541062106310103060],
    cert := read 12 [
    0x109402a00004300004400001500008802f00004900006300000007d00007800007300006e00005e00005d000059000],
    uses := [(2, [1, 0, 3, 5, 2, 4], false), (2, [2, 0, 3, 4, 1, 5], false), (2, [2, 0, 3, 5, 1, 4], false),
      (0, [0, 1, 2, 3, 4, 5], false), (1, [1, 0, 4, 5, 2, 3], false), (1, [2, 0, 4, 5, 1, 3], false),
      (1, [3, 0, 4, 5, 1, 2], false), (11, [1, 2, 3, 0, 4, 5], false), (1, [3, 0, 5, 4, 1, 2], false),
      (1, [2, 0, 5, 4, 1, 3], false), (1, [1, 0, 5, 4, 2, 3], false), (0, [0, 1, 2, 3, 5, 4], false),
      (3, [2, 0, 5, 3, 1, 4], false), (3, [2, 0, 4, 3, 1, 5], false), (3, [1, 0, 5, 3, 2, 4], false)] },
  { start := wordsOf [0x11450516061405060],
    cert := read 12 [
    0x108806309c00009700007d000],
    uses := [(4, [0, 5, 3, 4, 1, 2], false), (3, [0, 5, 3, 4, 1, 2], false), (2, [0, 5, 3, 4, 1, 2], false)] },
  { start := wordsOf [0x1124012501260134013501360145032103240325032604160423042504310,
    0x1524054101030405060],
    cert := read 12 [
    0x108702a00008c04300007704400009101509902f00008d04900009206309c00000007d00007800007300000006e02f00008d049000092,
    0x106300009700007d00007800007300005e00005d000059000],
    uses := [(3, [1, 0, 3, 5, 2, 4], false), (4, [2, 0, 3, 4, 1, 5], false), (3, [2, 0, 3, 5, 1, 4], false),
      (4, [1, 0, 4, 5, 2, 3], false), (4, [2, 0, 4, 5, 1, 3], false), (5, [4, 5, 3, 0, 1, 2], false),
      (3, [3, 4, 0, 5, 1, 2], false), (11, [1, 2, 0, 3, 5, 4], false), (5, [2, 0, 5, 4, 1, 3], false),
      (5, [1, 0, 5, 4, 2, 3], false), (0, [0, 1, 2, 3, 4, 5], false), (0, [1, 0, 2, 4, 5, 3], false),
      (0, [2, 0, 1, 4, 5, 3], false), (12, [1, 2, 0, 3, 5, 4], false), (0, [3, 1, 2, 0, 5, 4], false),
      (0, [5, 1, 2, 0, 3, 4], false), (0, [2, 0, 1, 5, 4, 3], false), (0, [1, 0, 2, 5, 4, 3], false),
      (0, [2, 1, 4, 5, 3, 0], false), (0, [2, 1, 5, 4, 3, 0], false), (0, [1, 0, 4, 5, 3, 2], false)] },
  { start := wordsOf [0x11450156016404610541010405060],
    cert := read 12 [
    0x109906309c00000007d000],
    uses := [(1, [4, 1, 2, 3, 0, 5], false), (1, [3, 1, 2, 5, 0, 4], false), (1, [5, 1, 2, 4, 0, 3], false)] },
  { start := wordsOf [0x1124012501260134013501360145032103240325032604210423043105210,
    0x153106210623063101030405060],
    cert := read 12 [
    0x107a02900007201000000005402a00008c01500008800006e000059000058000],
    uses := [(6, [1, 0, 3, 4, 2, 5], false), (3, [0, 1, 2, 3, 4, 5], false), (1, [0, 1, 2, 3, 4, 5], false),
      (2, [1, 0, 4, 3, 5, 2], false), (0, [0, 1, 2, 3, 4, 5], false), (1, [0, 1, 2, 5, 3, 4], false),
      (3, [0, 1, 2, 5, 3, 4], false), (2, [1, 0, 4, 5, 3, 2], false), (2, [1, 0, 5, 4, 3, 2], false)] },
  { start := wordsOf [0x1123012401250126013401350136032104210431052105310621010304050,
    0x160],
    cert := read 12 [
    0x108f02300005702400007102500008b00f00006d01000002900007202a00008c04300007704400009100005e00005d000059000058000,
    0x105400005300003f00003e00003d000],
    uses := [(7, [1, 0, 2, 3, 4, 5], false), (7, [1, 0, 2, 4, 3, 5], false), (7, [1, 0, 2, 5, 3, 4], false),
      (0, [0, 1, 2, 3, 4, 5], false), (0, [0, 1, 2, 3, 5, 4], false), (3, [1, 0, 5, 3, 4, 2], false),
      (3, [1, 0, 4, 3, 5, 2], false), (3, [2, 1, 5, 3, 4, 0], false), (3, [2, 1, 4, 3, 5, 0], false),
      (4, [3, 1, 2, 0, 4, 5], false), (3, [2, 1, 4, 5, 3, 0], false), (3, [2, 1, 5, 4, 3, 0], false),
      (3, [1, 0, 4, 5, 3, 2], false), (3, [1, 0, 5, 4, 3, 2], false), (0, [0, 1, 2, 5, 3, 4], false),
      (0, [0, 1, 2, 4, 3, 5], false), (3, [1, 3, 4, 5, 2, 0], false), (3, [1, 3, 5, 4, 2, 0], false),
      (3, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x1124012501260134013501460316032103240325032604210423042504260,
    0x1431043505210523052405260531053406130621062306240625010304050,
    0x160],
    cert := read 12 [
    0x109404409600009100005e01509904909b00000007806309c00009700007d00f07a00000000000006e04909b06300009700f000000000,
    0x107d000000078000],
    uses := [(4, [3, 1, 4, 2, 0, 5], false), (4, [2, 1, 4, 0, 5, 3], false), (4, [4, 1, 3, 2, 0, 5], false),
      (4, [2, 0, 1, 5, 3, 4], false), (4, [5, 0, 1, 4, 3, 2], false), (4, [5, 0, 1, 3, 4, 2], false),
      (4, [3, 1, 2, 5, 4, 0], false), (10, [1, 5, 3, 4, 2, 0], false), (4, [4, 1, 2, 5, 3, 0], false),
      (4, [0, 1, 3, 2, 4, 5], false), (4, [4, 0, 1, 2, 3, 5], false), (10, [1, 2, 0, 4, 3, 5], false),
      (4, [3, 1, 2, 0, 4, 5], false), (4, [3, 1, 2, 4, 0, 5], false), (4, [5, 0, 1, 4, 2, 3], false),
      (4, [2, 0, 1, 5, 3, 4], false), (4, [5, 1, 3, 0, 2, 4], false)] },
  { start := wordsOf [0x1123012401250126013401350316032104210431052105310621010304050,
    0x160],
    cert := read 12 [
    0x108602300005702400007102500008b02900007202a00008c02f00008d04300007701000000005401500000006e04409604909b063000,
    0x100007d00f00000005300009200007800009100005e00005d00007300005900005800003f00003e00003d000],
    uses := [(5, [1, 4, 5, 2, 3, 0], false), (5, [1, 3, 5, 2, 4, 0], false), (5, [1, 3, 4, 2, 5, 0], false),
      (5, [1, 0, 5, 3, 4, 2], false), (5, [1, 0, 4, 3, 5, 2], false), (5, [1, 0, 2, 4, 5, 3], false),
      (5, [2, 1, 5, 3, 4, 0], false), (0, [0, 1, 2, 3, 4, 5], false), (5, [0, 1, 4, 2, 3, 5], false),
      (0, [0, 1, 2, 4, 3, 5], false), (5, [0, 1, 3, 2, 4, 5], false), (5, [4, 0, 1, 2, 3, 5], false),
      (5, [3, 0, 1, 2, 4, 5], false), (15, [1, 2, 3, 0, 4, 5], false), (15, [1, 2, 0, 3, 4, 5], false),
      (15, [1, 2, 4, 0, 3, 5], false), (5, [2, 0, 1, 3, 5, 4], false), (5, [5, 1, 3, 0, 2, 4], false),
      (5, [2, 1, 4, 0, 5, 3], false), (5, [5, 1, 4, 0, 2, 3], false), (5, [2, 1, 5, 4, 3, 0], false),
      (5, [1, 0, 2, 5, 4, 3], false), (5, [1, 0, 4, 5, 3, 2], false), (5, [1, 0, 5, 4, 3, 2], false),
      (5, [1, 3, 4, 5, 2, 0], false), (5, [1, 3, 5, 4, 2, 0], false), (5, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x1123012401250126013401350321042104310521062101030405060],
    cert := read 12 [
    0x107500b00000003a02300005702400007102500008b02900007202a00008c02f00008d04300007704400000005e04900000007800005d,
    0x100007300005900005800003f00003e00003d000],
    uses := [(2, [0, 1, 2, 3, 4, 5], false), (0, [0, 1, 2, 3, 4, 5], false), (6, [1, 4, 5, 2, 3, 0], false),
      (6, [1, 3, 5, 2, 4, 0], false), (6, [1, 3, 4, 2, 5, 0], false), (6, [1, 0, 5, 3, 4, 2], false),
      (6, [1, 0, 4, 3, 5, 2], false), (6, [1, 0, 2, 4, 5, 3], false), (6, [2, 1, 5, 3, 4, 0], false),
      (0, [3, 1, 2, 0, 4, 5], false), (6, [2, 1, 4, 5, 0, 3], false), (0, [4, 1, 2, 0, 3, 5], false),
      (6, [2, 0, 1, 5, 3, 4], false), (2, [2, 1, 5, 0, 3, 4], false), (6, [2, 1, 5, 4, 3, 0], false),
      (6, [1, 0, 2, 5, 4, 3], false), (6, [1, 0, 4, 5, 3, 2], false), (6, [1, 0, 5, 4, 3, 2], false),
      (6, [1, 3, 4, 5, 2, 0], false), (6, [1, 3, 5, 4, 2, 0], false), (6, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x1123012401250126031503160321042105130521062101030405060],
    cert := read 12 [
    0x102300005702400007102500008b00003f00003e00003d000],
    uses := [(7, [1, 4, 5, 2, 3, 0], false), (7, [1, 3, 5, 2, 4, 0], false), (7, [1, 3, 4, 2, 5, 0], false),
      (0, [2, 1, 0, 4, 5, 3], false), (7, [1, 3, 4, 5, 2, 0], false), (7, [1, 3, 5, 4, 2, 0], false),
      (7, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x1123012401250126013403150321042104310521062101030405060],
    cert := read 12 [
    0x106c00b00000003a01000008701509900f02300005702400007102500008b02900007202a00008c02f00008d04307c00007700005d044,
    0x109604900009200007800000000007300005900005800003f00003e00003d00000005300000006e000054000],
    uses := [(1, [0, 1, 2, 3, 5, 4], false), (0, [0, 1, 2, 3, 4, 5], false), (6, [0, 1, 4, 2, 3, 5], false),
      (8, [1, 4, 5, 2, 3, 0], false), (8, [1, 3, 5, 2, 4, 0], false), (8, [1, 3, 4, 2, 5, 0], false),
      (8, [1, 0, 5, 3, 4, 2], false), (8, [1, 0, 4, 3, 5, 2], false), (8, [1, 0, 2, 4, 5, 3], false),
      (8, [3, 1, 5, 2, 0, 4], false), (8, [2, 1, 5, 0, 4, 3], false), (8, [4, 1, 3, 0, 2, 5], false),
      (15, [1, 5, 0, 2, 3, 4], false), (8, [5, 1, 3, 4, 0, 2], false), (8, [2, 1, 4, 5, 0, 3], false),
      (8, [5, 1, 4, 0, 3, 2], false), (8, [1, 0, 2, 5, 4, 3], false), (8, [1, 0, 4, 5, 3, 2], false),
      (8, [1, 0, 5, 4, 3, 2], false), (8, [1, 3, 4, 5, 2, 0], false), (8, [1, 3, 5, 4, 2, 0], false),
      (8, [1, 4, 5, 3, 2, 0], false), (8, [0, 1, 2, 4, 5, 3], false), (1, [0, 1, 4, 3, 5, 2], false),
      (8, [0, 1, 3, 5, 2, 4], false), (1, [0, 1, 5, 2, 4, 3], false), (1, [0, 1, 5, 2, 3, 4], false)] },
  { start := wordsOf [0x11230124012501260134032104210521062101030405060],
    cert := read 12 [
    0x105b00a00000003900f00006d000053000],
    uses := [(2, [0, 1, 2, 3, 4, 5], false), (0, [0, 1, 2, 3, 4, 5], false), (7, [0, 1, 5, 2, 3, 4], false),
      (0, [0, 1, 4, 2, 3, 5], false), (2, [0, 1, 4, 2, 3, 5], false)] },
  { start := wordsOf [0x112301240125012603210421052101030405060],
    cert := read 12 [
    0x108a00900005200a000000039000038000],
    uses := [(0, [0, 1, 2, 3, 4, 5], false), (0, [0, 1, 2, 4, 3, 5], false), (2, [0, 1, 2, 5, 3, 4], false),
      (0, [0, 1, 4, 2, 3, 5], false), (0, [0, 1, 3, 2, 4, 5], false)] },
  { start := wordsOf [0x11340136026304620631010204060],
    cert := read 12 [
    0x105b04400009100005e000],
    uses := [(11, [2, 1, 4, 3, 5, 0], false), (11, [5, 0, 4, 2, 3, 1], false), (11, [2, 1, 4, 5, 3, 0], false)] },
  { start := wordsOf [0x12630315052306310652020305060],
    cert := read 12 [
    0x1049000000078000],
    uses := [(12, [4, 0, 3, 1, 2, 5], false), (12, [2, 1, 3, 0, 4, 5], false), (12, [5, 0, 3, 4, 1, 2], false)] },
  { start := wordsOf [0x112301240125013601460216032104210521061206310102030405060],
    cert := read 12 [
    0x109401509902300005702400007102509000008b00003f02900007202a09500000005902f09a00000007300900005200a00006c00f000,
    0x106d04400000005e04900000007806300000007d04300000005d00005300003900003800005800003e00003d00000006e023000057024,
    0x100007102509000008b00003f02900007202a09500000005900900005202f09a00a07500f07a04900006300000007d00007800006d000,
    0x105300000003900000007300003800005800003e00003d000],
    uses := [(13, [1, 4, 5, 2, 3, 0], false), (13, [1, 3, 5, 2, 4, 0], false), (13, [2, 3, 4, 1, 0, 5], false),
      (13, [1, 3, 4, 0, 5, 2], false), (13, [1, 0, 5, 3, 4, 2], false), (13, [3, 2, 4, 1, 0, 5], false),
      (13, [1, 0, 4, 5, 2, 3], false), (13, [4, 2, 3, 1, 0, 5], false), (13, [1, 0, 2, 5, 3, 4], false),
      (1, [0, 1, 2, 3, 4, 5], false), (1, [0, 1, 2, 4, 3, 5], false), (13, [0, 1, 5, 3, 4, 2], false),
      (13, [3, 1, 4, 0, 2, 5], false), (13, [2, 1, 4, 0, 3, 5], false), (13, [4, 1, 3, 0, 2, 5], false),
      (13, [2, 1, 3, 0, 4, 5], false), (13, [4, 1, 2, 0, 3, 5], false), (13, [3, 1, 2, 0, 4, 5], false),
      (30, [2, 0, 4, 3, 5, 1], false), (30, [3, 0, 4, 2, 5, 1], false), (30, [2, 0, 3, 4, 5, 1], false),
      (13, [0, 1, 5, 4, 3, 2], false), (1, [0, 1, 4, 2, 3, 5], false), (1, [0, 1, 3, 2, 4, 5], false),
      (13, [1, 0, 5, 4, 3, 2], false), (13, [1, 3, 5, 4, 2, 0], false), (13, [1, 4, 5, 3, 2, 0], false),
      (13, [0, 2, 3, 1, 4, 5], false), (13, [1, 4, 5, 2, 3, 0], false), (13, [1, 3, 5, 2, 4, 0], false),
      (13, [2, 3, 4, 1, 0, 5], false), (13, [1, 3, 4, 0, 5, 2], false), (13, [1, 0, 5, 3, 4, 2], false),
      (13, [3, 2, 4, 1, 0, 5], false), (13, [1, 0, 4, 5, 2, 3], false), (1, [0, 1, 2, 3, 4, 5], false),
      (13, [2, 1, 3, 4, 5, 0], false), (13, [3, 1, 2, 4, 5, 0], false), (21, [1, 0, 4, 2, 3, 5], false),
      (13, [3, 1, 2, 5, 4, 0], false), (13, [2, 1, 3, 5, 4, 0], false), (13, [0, 1, 5, 2, 4, 3], false),
      (11, [0, 1, 2, 3, 5, 4], false), (0, [0, 1, 2, 3, 4, 5], false), (11, [0, 1, 3, 2, 5, 4], false),
      (13, [1, 0, 2, 5, 3, 4], false), (13, [5, 2, 3, 0, 1, 4], false), (1, [0, 1, 3, 2, 4, 5], false),
      (13, [1, 0, 5, 4, 3, 2], false), (13, [1, 3, 5, 4, 2, 0], false), (13, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x1123012401250136021603210421052106120102030405060],
    cert := read 12 [
    0x108f01000000005401500000006e02300005702400007102509000008b00003f02900007202a09500905b02f09a00a075043000077044,
    0x100009104900009200007800005e00005d00000003900008d00007300000003800000005900005800003e00003d000],
    uses := [(0, [0, 1, 2, 3, 4, 5], false), (14, [0, 2, 4, 1, 3, 5], false), (0, [0, 1, 2, 4, 3, 5], false),
      (14, [0, 2, 3, 1, 4, 5], false), (14, [1, 4, 5, 2, 3, 0], false), (14, [1, 3, 5, 2, 4, 0], false),
      (14, [2, 3, 4, 1, 0, 5], false), (14, [1, 3, 4, 0, 5, 2], false), (14, [1, 0, 5, 3, 4, 2], false),
      (14, [2, 1, 5, 3, 4, 0], false), (14, [2, 1, 4, 3, 5, 0], false), (14, [2, 0, 1, 4, 5, 3], false),
      (0, [5, 2, 0, 3, 4, 1], false), (14, [2, 0, 1, 5, 4, 3], false), (14, [2, 1, 4, 5, 3, 0], false),
      (14, [2, 1, 5, 4, 3, 0], false), (1, [0, 1, 2, 3, 4, 5], false), (12, [0, 1, 3, 2, 5, 4], false),
      (14, [1, 0, 2, 3, 5, 4], false), (14, [5, 2, 3, 0, 1, 4], false), (1, [0, 1, 2, 4, 3, 5], false),
      (12, [0, 1, 4, 2, 5, 3], false), (14, [1, 0, 4, 5, 2, 3], false), (14, [5, 2, 4, 0, 1, 3], false),
      (14, [1, 0, 5, 4, 3, 2], false), (14, [1, 3, 5, 4, 2, 0], false), (14, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x1123012401250134013501630164016502160236024602560364042104230,
    0x1425043104610463052305240642065201030405060],
    cert := read 12 [
    0x107504300007704900000006300000007d00f00000005300005d000],
    uses := [(15, [2, 1, 5, 3, 4, 0], false), (15, [4, 0, 3, 1, 2, 5], false), (15, [2, 0, 1, 5, 3, 4], false),
      (15, [4, 0, 2, 1, 3, 5], false), (15, [3, 0, 2, 1, 4, 5], false), (30, [0, 3, 1, 4, 5, 2], false),
      (30, [3, 0, 1, 4, 5, 2], false), (30, [0, 4, 1, 3, 5, 2], false), (15, [2, 1, 5, 4, 3, 0], false)] },
  { start := wordsOf [0x1123012401250134016301640165021602360246025603150324032503640,
    0x1425043104630523052406320642065201030405060],
    cert := read 12 [
    0x106c04900000007800f04307c00007700005d06300000000000005304306300000007d00007700005d000],
    uses := [(16, [4, 0, 3, 1, 2, 5], false), (16, [2, 0, 3, 1, 4, 5], false), (16, [3, 1, 5, 2, 0, 4], false),
      (16, [2, 1, 5, 0, 4, 3], false), (16, [4, 0, 1, 5, 2, 3], false), (16, [3, 0, 2, 1, 4, 5], false),
      (32, [0, 1, 2, 5, 4, 3], false), (16, [0, 1, 5, 2, 3, 4], false), (16, [4, 0, 2, 1, 3, 5], false),
      (16, [3, 0, 1, 5, 2, 4], false), (34, [0, 2, 1, 3, 5, 4], false), (16, [2, 1, 5, 0, 4, 3], false),
      (16, [4, 1, 5, 0, 2, 3], false)] },
  { start := wordsOf [0x1123012401250134016301640165021602360246025603210324032503610,
    0x14210423042504610523052406320642065201030405060],
    cert := read 12 [
    0x105b04400000005e00a00000003904900000007800f00006d000053000],
    uses := [(17, [3, 0, 4, 1, 2, 5], false), (17, [2, 0, 4, 1, 3, 5], false), (1, [0, 1, 2, 3, 4, 5], false),
      (0, [0, 1, 2, 3, 4, 5], false), (17, [4, 0, 3, 1, 2, 5], false), (17, [2, 0, 3, 1, 4, 5], false),
      (15, [0, 1, 5, 2, 3, 4], false), (0, [0, 1, 4, 2, 3, 5], false), (1, [0, 1, 4, 2, 3, 5], false)] },
  { start := wordsOf [0x11230124012502160321042105210102030405060],
    cert := read 12 [
    0x108500b00000003a01000000005401500000006e02300005702400007102509002900007202a09502f09a00900005200a000044000000,
    0x105e04900000007800003900003800008d00007300008c00005900005800008b00003f00003e00003d000],
    uses := [(3, [0, 1, 2, 3, 4, 5], false), (18, [0, 3, 4, 1, 2, 5], false), (3, [0, 1, 3, 2, 4, 5], false),
      (18, [0, 2, 4, 1, 3, 5], false), (3, [0, 1, 4, 2, 3, 5], false), (18, [0, 2, 3, 1, 4, 5], false),
      (18, [1, 4, 5, 2, 3, 0], false), (18, [1, 3, 5, 2, 4, 0], false), (18, [1, 0, 5, 3, 4, 2], false),
      (0, [0, 1, 2, 3, 4, 5], false), (0, [0, 1, 2, 4, 3, 5], false), (18, [3, 0, 4, 1, 2, 5], false),
      (18, [2, 0, 4, 1, 3, 5], false), (18, [4, 0, 3, 1, 2, 5], false), (18, [2, 0, 3, 1, 4, 5], false),
      (2, [2, 1, 0, 3, 4, 5], false), (0, [0, 1, 4, 2, 3, 5], false), (0, [0, 1, 3, 2, 4, 5], false),
      (18, [1, 0, 2, 3, 5, 4], false), (18, [5, 2, 3, 0, 1, 4], false), (18, [1, 0, 4, 2, 5, 3], false),
      (18, [5, 2, 4, 0, 1, 3], false), (18, [1, 0, 5, 4, 3, 2], false), (18, [1, 3, 4, 0, 5, 2], false),
      (18, [5, 3, 4, 0, 1, 2], false), (18, [1, 3, 5, 4, 2, 0], false), (18, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x112301240125026103160321042105210102030405060],
    cert := read 12 [
    0x108602300005702400007102500000000003e00003d000],
    uses := [(19, [1, 4, 5, 2, 3, 0], false), (19, [1, 3, 5, 2, 4, 0], false), (0, [2, 1, 0, 3, 4, 5], false),
      (19, [1, 3, 4, 5, 0, 2], false), (19, [5, 3, 4, 0, 2, 1], false), (19, [1, 3, 5, 4, 2, 0], false),
      (19, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x112301240125032104210102030405060],
    cert := read 12 [
    0x107000600000002000b00000003a01000000005401500008800006e000],
    uses := [(9, [0, 1, 2, 3, 4, 5], false), (1, [0, 1, 2, 3, 4, 5], false), (18, [0, 3, 4, 1, 2, 5], false),
      (0, [0, 1, 2, 3, 4, 5], false), (18, [0, 2, 4, 1, 3, 5], false), (0, [0, 1, 3, 2, 4, 5], false),
      (18, [0, 2, 3, 1, 4, 5], false), (1, [0, 5, 1, 2, 3, 4], false), (9, [0, 5, 1, 2, 3, 4], false)] },
  { start := wordsOf [0x1136014301450341051606310102030405060],
    cert := read 12 [
    0x107a010000087000054000],
    uses := [(0, [0, 3, 2, 4, 5, 1], false), (21, [0, 1, 2, 3, 4, 5], false), (19, [0, 1, 4, 2, 5, 3], false)] },
  { start := wordsOf [0x1123012401350136021502160321042105120516053106120102030405060],
    cert := read 12 [
    0x108f02300005702407600007100003e02509000008b00003f00905b00005202907b00000005800f07a02a09500000005901009402f09a,
    0x100004300000005d04400000005e04900006300000007d00007800000008700000006d00000003800f00000005300003d000],
    uses := [(22, [1, 4, 5, 2, 3, 0], false), (22, [2, 3, 5, 1, 0, 4], false), (22, [1, 3, 5, 0, 4, 2], false),
      (22, [2, 3, 4, 1, 0, 5], false), (22, [1, 3, 4, 0, 5, 2], false), (1, [0, 2, 3, 4, 5, 1], false),
      (9, [0, 1, 2, 5, 3, 4], false), (22, [1, 0, 5, 4, 2, 3], false), (9, [0, 1, 2, 4, 3, 5], false),
      (22, [1, 0, 4, 5, 2, 3], false), (10, [0, 1, 2, 5, 3, 4], false), (22, [3, 1, 5, 0, 2, 4], false),
      (22, [2, 1, 5, 0, 3, 4], false), (22, [3, 1, 4, 0, 2, 5], false), (22, [2, 1, 4, 0, 3, 5], false),
      (22, [2, 1, 3, 4, 5, 0], false), (22, [3, 1, 2, 4, 5, 0], false), (41, [2, 4, 3, 1, 5, 0], false),
      (22, [3, 1, 2, 5, 4, 0], false), (22, [2, 1, 3, 5, 4, 0], false), (10, [0, 1, 2, 4, 3, 5], false),
      (22, [0, 1, 2, 3, 4, 5], false), (22, [5, 2, 4, 0, 1, 3], false), (22, [0, 1, 5, 2, 4, 3], false),
      (22, [4, 2, 5, 0, 1, 3], false), (0, [0, 1, 2, 3, 4, 5], false), (22, [0, 2, 5, 1, 3, 4], false),
      (20, [0, 1, 5, 2, 4, 3], false), (22, [1, 4, 5, 3, 2, 0], false)] },
  { start := wordsOf [0x1123012401350215021603210421051206120102030405060],
    cert := read 12 [
    0x107501500008800b00008600002300005702407600007100003e02509002907b00f00000005300905b02f04300007704909b000092000,
    0x100005d00000007300000003800000005800008b00003f00003d00006e000],
    uses := [(23, [0, 2, 3, 4, 5, 1], false), (0, [0, 1, 2, 3, 4, 5], false), (23, [0, 1, 3, 2, 4, 5], false),
      (23, [1, 4, 5, 2, 3, 0], false), (23, [2, 3, 5, 1, 0, 4], false), (23, [1, 3, 5, 0, 4, 2], false),
      (23, [3, 2, 5, 1, 0, 4], false), (23, [0, 2, 5, 1, 3, 4], false), (23, [2, 1, 5, 3, 4, 0], false),
      (0, [2, 4, 1, 5, 0, 3], false), (23, [2, 0, 3, 4, 1, 5], false), (23, [4, 0, 3, 5, 2, 1], false),
      (23, [2, 1, 5, 4, 3, 0], false), (10, [0, 1, 5, 3, 4, 2], false), (21, [1, 0, 3, 2, 5, 4], false),
      (10, [0, 1, 2, 5, 3, 4], false), (21, [0, 1, 5, 2, 4, 3], false), (23, [1, 0, 5, 4, 2, 3], false),
      (0, [1, 0, 4, 5, 2, 3], false), (23, [1, 3, 4, 0, 5, 2], false), (23, [5, 3, 4, 0, 1, 2], false),
      (23, [1, 4, 5, 3, 2, 0], false), (23, [0, 2, 3, 5, 4, 1], false)] },
  { start := wordsOf [0x1124013401540164021502160235023602450246032103240351035403610,
    0x136405120516053205360542054606120615063206350642060],
    cert := read 12 [
    0x109702f000000073000],
    uses := [(38, [2, 4, 1, 5, 0, 3], false), (38, [1, 2, 0, 3, 4, 5], false), (38, [2, 5, 1, 4, 0, 3], false)] },
  { start := wordsOf [0x1124013401540164021502160235023602450246032103240351035403610,
    0x136405120516053205360542061206150632063506420205060],
    cert := read 12 [
    0x106300000007d000],
    uses := [(25, [3, 0, 2, 4, 5, 1], false), (0, [0, 1, 2, 3, 4, 5], false), (25, [3, 0, 2, 5, 4, 1], false)] },
  { start := wordsOf [0x11230124021502160321042105120102030405060],
    cert := read 12 [
    0x108500a00000003900b00000003a00f00000005301000000005401500008802300005702407602509002907b02a09504300000005d044,
    0x100000005e04900009200900000003806300009700007d00007800008c00005900007200005800008b00003f00007100003e00003d000,
    0x106e000],
    uses := [(2, [0, 1, 2, 3, 4, 5], false), (26, [0, 3, 5, 1, 2, 4], false), (2, [0, 1, 2, 3, 5, 4], false),
      (26, [0, 3, 4, 1, 2, 5], false), (2, [0, 1, 3, 2, 4, 5], false), (26, [0, 2, 5, 1, 3, 4], false),
      (2, [0, 1, 3, 2, 5, 4], false), (26, [0, 2, 4, 1, 3, 5], false), (26, [0, 2, 3, 4, 5, 1], false),
      (26, [1, 4, 5, 2, 3, 0], false), (26, [3, 0, 5, 1, 2, 4], false), (26, [2, 0, 5, 1, 3, 4], false),
      (26, [3, 0, 4, 1, 2, 5], false), (26, [2, 0, 4, 1, 3, 5], false), (26, [2, 0, 3, 4, 5, 1], false),
      (0, [0, 1, 2, 3, 4, 5], false), (0, [2, 1, 0, 3, 4, 5], false), (26, [3, 0, 2, 4, 5, 1], false),
      (1, [0, 1, 3, 2, 4, 5], false), (26, [3, 0, 2, 5, 4, 1], false), (26, [2, 0, 3, 5, 4, 1], false),
      (26, [1, 0, 4, 2, 5, 3], false), (26, [5, 2, 4, 0, 1, 3], false), (26, [1, 0, 5, 2, 4, 3], false),
      (26, [4, 2, 5, 0, 1, 3], false), (26, [1, 3, 4, 0, 5, 2], false), (26, [5, 3, 4, 0, 1, 2], false),
      (26, [1, 3, 5, 0, 4, 2], false), (26, [4, 3, 5, 0, 1, 2], false), (26, [1, 4, 5, 3, 2, 0], false),
      (26, [0, 2, 3, 5, 4, 1], false)] },
  { start := wordsOf [0x1123012401350145016202150261031603210421051205310613010203040,
    0x15060],
    cert := read 12 [
    0x107a01000008700900005201509902300005702407600007100003e02509002907b00000002a09502f00004300000005d04400000005e,
    0x104909b00009200007806300009700007d00007300008c00000000000003d00000006e000038000054000],
    uses := [(25, [0, 2, 4, 1, 3, 5], false), (27, [0, 1, 4, 2, 3, 5], false), (27, [1, 4, 5, 2, 3, 0], false),
      (27, [2, 3, 5, 1, 0, 4], false), (27, [1, 3, 5, 0, 4, 2], false), (27, [3, 2, 5, 1, 0, 4], false),
      (27, [1, 0, 5, 4, 2, 3], false), (27, [4, 2, 3, 0, 1, 5], false), (27, [3, 1, 5, 0, 2, 4], false),
      (27, [2, 1, 5, 0, 3, 4], false), (27, [3, 0, 4, 1, 2, 5], false), (27, [2, 0, 4, 1, 3, 5], false),
      (27, [4, 0, 3, 1, 5, 2], false), (27, [2, 0, 3, 4, 1, 5], false), (27, [4, 0, 1, 5, 2, 3], false),
      (27, [3, 0, 2, 4, 1, 5], false), (36, [0, 2, 3, 5, 4, 1], false), (27, [5, 2, 3, 4, 0, 1], false),
      (27, [1, 0, 4, 2, 5, 3], false), (27, [5, 2, 4, 0, 3, 1], false), (27, [1, 3, 4, 5, 0, 2], false),
      (27, [5, 3, 4, 0, 2, 1], false), (27, [1, 4, 5, 3, 2, 0], false), (27, [0, 1, 2, 3, 4, 5], false),
      (0, [0, 5, 1, 4, 2, 3], false), (27, [0, 1, 4, 3, 2, 5], false), (5, [0, 2, 3, 5, 1, 4], false)] },
  { start := wordsOf [0x1123012401350162021502610321042105120102030405060],
    cert := read 12 [
    0x107500b00008600f00000005302300005702407600007100003e02509002907b00901000000004400000005e000000038000000058000,
    0x100000003d00003a000],
    uses := [(26, [0, 3, 4, 1, 2, 5], false), (0, [0, 1, 2, 3, 4, 5], false), (28, [0, 2, 5, 1, 3, 4], false),
      (28, [1, 4, 5, 2, 3, 0], false), (28, [2, 3, 5, 1, 0, 4], false), (28, [1, 3, 5, 0, 4, 2], false),
      (26, [0, 2, 4, 1, 3, 5], false), (28, [0, 1, 4, 2, 3, 5], false), (0, [2, 1, 0, 3, 5, 4], false),
      (28, [2, 0, 4, 1, 3, 5], false), (28, [5, 1, 4, 0, 2, 3], false), (15, [0, 1, 2, 5, 3, 4], false),
      (26, [0, 1, 5, 2, 4, 3], false), (28, [1, 0, 5, 4, 2, 3], false), (28, [4, 2, 5, 0, 1, 3], false),
      (28, [1, 3, 4, 5, 0, 2], false), (28, [5, 3, 4, 0, 2, 1], false), (28, [1, 4, 5, 3, 2, 0], false),
      (6, [0, 3, 2, 5, 1, 4], false)] },
  { start := wordsOf [0x112301240215032104210102030405060],
    cert := read 12 [
    0x106b00600000002000a00000003900f00000005301500000006e00b08f00008601009400008700005400003a000],
    uses := [(8, [0, 1, 2, 3, 5, 4], false), (2, [0, 1, 2, 3, 4, 5], false), (0, [0, 1, 2, 3, 4, 5], false),
      (29, [0, 3, 5, 1, 2, 4], false), (0, [0, 1, 3, 2, 4, 5], false), (29, [0, 2, 5, 1, 3, 4], false),
      (8, [0, 4, 2, 3, 5, 1], false), (29, [0, 2, 3, 5, 1, 4], false), (27, [0, 1, 3, 2, 5, 4], false),
      (27, [0, 1, 2, 3, 5, 4], false), (2, [0, 5, 1, 4, 2, 3], false), (8, [0, 5, 1, 3, 4, 2], false),
      (8, [0, 5, 1, 2, 4, 3], false)] },
  { start := wordsOf [0x112401520251031504210102030405060],
    cert := read 12 [
    0x106c00f00006d000053000],
    uses := [(28, [0, 2, 5, 1, 3, 4], false), (0, [4, 0, 2, 3, 1, 5], false), (0, [0, 4, 1, 3, 2, 5], false)] },
  { start := wordsOf [0x1123012403210102030405060],
    cert := read 12 [
    0x105600500000001f00a00000003900f000000053000],
    uses := [(10, [0, 1, 2, 3, 4, 5], false), (1, [0, 1, 2, 3, 4, 5], false), (29, [0, 3, 5, 1, 2, 4], false),
      (0, [0, 1, 2, 3, 4, 5], false), (29, [0, 2, 5, 1, 3, 4], false), (0, [0, 1, 3, 2, 4, 5], false),
      (10, [0, 4, 1, 2, 3, 5], false)] },
  { start := wordsOf [0x112301520251026103210102030405060],
    cert := read 12 [
    0x102000a00006c00b00000003a000039000],
    uses := [(30, [0, 3, 5, 1, 2, 4], false), (30, [0, 3, 4, 1, 2, 5], false), (0, [2, 0, 4, 5, 1, 3], false),
      (0, [0, 5, 1, 2, 3, 4], false), (0, [0, 4, 1, 2, 3, 5], false)] },
  { start := wordsOf [0x1123021403210102030405060],
    cert := read 12 [
    0x105100500000001f006000000000],
    uses := [(1, [0, 1, 2, 4, 3, 5], false), (1, [1, 0, 3, 4, 2, 5], false), (1, [0, 1, 2, 5, 3, 4], false),
      (1, [1, 0, 3, 5, 2, 4], false), (0, [0, 1, 2, 3, 4, 5], false)] },
  { start := wordsOf [0x11230102030405060],
    cert := read 12 [
    0x103c00400000001e005000000000],
    uses := [(2, [0, 1, 2, 3, 4, 5], false), (0, [0, 1, 2, 3, 4, 5], false), (2, [0, 1, 2, 4, 3, 5], false),
      (0, [0, 1, 2, 4, 3, 5], false), (1, [0, 1, 2, 5, 3, 4], false)] },
  { start := wordsOf [0x1102030405060],
    cert := read 12 [
    0x100300000001d000],
    uses := [(0, [0, 1, 2, 3, 4, 5], false), (0, [1, 0, 2, 3, 4, 5], false), (0, [0, 2, 1, 3, 4, 5], false)] }]

/-- **The kernel accepts them.** -/
theorem right : checkAll T₆ 9 base items = true := by decide +kernel

/-- **Each table for six letters has the arrangement**, under some names. -/
theorem has_real {F : List Nat → Prop} (h : Fam (List.range 6) F) : ¬ Free real 6 F := fun hP => by
  have last : items[items.length - 1]? = some items[items.length - 1] := List.getElem?_eq_getElem _
  refine has_pattern goodT₆ rfl base_known right (List.mem_of_getElem? last) (by decide +kernel) h fun σ hσ back no =>
    hP σ hσ back fun w hw => ?_
  rcases List.mem_append.mp hw with hw | hw
  · exact no w hw
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hn := (h.word _ (no v hv)).1
    match v, (by decide +kernel : ∀ v ∈ half, v.length = 3) v hv with
    | [a, m, b], _ => cases back <;> exact h.turned (no _ hv)
/-! ## Controls -/

/-- **`real` and the four arrangements of `bad` are needed**: with any one of them spoiled the certificates fail. -/
theorem needed : ∀ i ∈ [12, 13, 14, 15, 16],
    checkAll T₆ 9 (base.take i ++ (6, [[0, 0]]) :: base.drop (i + 1)) items = false := by decide +kernel

/-- So is each of these items. -/
theorem lost : ∀ i ∈ [0, 20, 37], checkAll T₆ 9 base (items.take i ++ items.drop (i + 1)) = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.Names.comp' does not depend on any axioms -/
#guard_msgs in #print axioms Reuse.Names.comp
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.Free.names' depends on axioms: [propext] -/
#guard_msgs in #print axioms Reuse.Free.names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.fam_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.fam_names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.Off.names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.Off.names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.off_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.off_self
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.Known.off' does not depend on any axioms -/
#guard_msgs in #print axioms Reuse.Known.off
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.part_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.part_known
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.run_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.run_on
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.tables_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.tables_on
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.image_named' depends on axioms: [propext] -/
#guard_msgs in #print axioms Reuse.image_named
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.fit_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.fit_names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.known_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.known_off
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.check_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.check_off
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.all_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.all_off
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Reuse.has_pattern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reuse.has_pattern
/-- info: 'Cleap.Tests.REP111Six.goodT₆' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms goodT₆
/-- info: 'Cleap.Tests.REP111Six.bad_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms bad_count
/-- info: 'Cleap.Tests.REP111Six.bad_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bad_known
/-- info: 'Cleap.Tests.REP111Six.base_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms base_known
/-- info: 'Cleap.Tests.REP111Six.right' depends on axioms: [propext] -/
#guard_msgs in #print axioms right
/-- info: 'Cleap.Tests.REP111Six.has_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms has_real
/-- info: 'Cleap.Tests.REP111Six.needed' depends on axioms: [propext] -/
#guard_msgs in #print axioms needed
/-- info: 'Cleap.Tests.REP111Six.lost' depends on axioms: [propext] -/
#guard_msgs in #print axioms lost

end Cleap.Tests.REP111Six
