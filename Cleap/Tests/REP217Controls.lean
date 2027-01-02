import Cleap.Tests.REP217Seven

/-!
# Cleap.Tests.REP217Controls: what class F still allows without one of its parts (step REP217)

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md.

* **`possible`**: the face without field `6` has a table for four choices of `r` and `q`, with 329 tails each. So that face alone isn't enough.
* **`without_last`**: for the first of them, the faces without `6`, without `3` and without `4` have tables that agree on all common words. So
  the face with one absent list is needed.
* `two_ways`: two choices, and these read backwards, have no ending that covers all orders of `s`. They need two each.
* `other_lists`, `lost_step`, `no_words`, `lost_word`, `one_less`: what the kernel refuses.
* **`example_class`**: an importing example, with the names of the brief. `patterns`: the class has 24 patterns.
-/

namespace Cleap.Tests.REP217

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Absent (Word)
open REP150 (S₆ lacksAll_iff)
open REP192 (wordOf unpack)
open Open.Full.Known (finds none has)
open Three (bits turns)
open Rest.Lists (Extras pattern)
open Orders (orders turned rearranged arranged)

set_option maxRecDepth 100000

/-! ## Tables -/

/-- Whether the pair is in the list, for the kernel. -/
def among (t : Word × Word) (l : List (Word × Word)) : Bool := l.any fun k => Absent.same k.1 t.1 && Absent.same k.2 t.2

/-- **The four choices of `r` and `q` with a table**, as a number with a bit for each word. -/
def tables : List (Word × Word × Nat) := [
  ([0, 1, 2, 3, 4], [5, 2, 4, 3],
    0x5284020004000429508001000200021482310631200120044118811880050088208c408c40028000102100402040204041420404000800085008c408c480048011046204620014400882310231000a000040840100810081010821408040804080882310231200120044118811880051002208c408c400280001044010400100011114404820408000888a2020200040004448015001504152100400a800a820a800000100510080008014510120810200022228808080010001110a500440043001087002a002a082a0000004014402000200514404820408000888a2020200040004442940110010c0042194a00880086004655),
  ([2, 1, 0, 3, 4], [4, 3, 0, 5],
    0x10012a002a202a2020000500151015101004014404004c00a80200a201000200540100510080008014108001080228023140009004510454404110041010013002a0880208002008015044010400100011104200042008a008c58840120011400c62844010404004c00a8220082000802005411004100040004440002400214a014a0540022010a500a502a00000005280528140001000128028c22000080009400210800090008528052815000880429402940a800000014a014a06080800081009441280002000250008420002400214a014a0540022010a500a502a0000000528052818202000204025104c1010001020101485),
  ([3, 4, 1, 2, 0], [0, 3, 5, 4],
    0x100140408000804200c6002040004021086310231000101104318811880850088208c408c40010000509400080000004444a500080002000a4218c408c4000404410c62046202140220823102310004000142502020000001110441401040004080802310631000120044118831890051002208c408c400400005208088800000200a08a00440000010050450205020000042812812281210182140844804482108000882022200000080282280110000004014114081408000010a20128212810881002211201120842000228048404000a000020850202000500001042a042a0028000004620c62400a0000823106312005200a5),
  ([3, 4, 1, 2, 0], [0, 4, 3, 5],
    0x5280020000001111441401000000088882310631000120044118831890051002208c408c40040000509400102000201082002c080002000a4018c408c4000404410c620462021402208231023100040001425000408000804200c6001040004080886310231000101104318811880850088208c408c400100005094001400000010a08405040400010050420225000000802804215089500950040210884488048000825000500000004282101410100004014108089400000200a0a5081008050810820842211220120002010a010a000a0000220254024005000011012042800280000884a022204620000c4250111023101485)]

/-- **Each is a table with 329 tails that lacks just `p`, `r` and `q`.** -/
theorem possible : ∀ t ∈ tables, Lacks (REP150.words t.2.2) [[0, 1, 2], t.1, t.2.1] (List.range 6) ∧ (REP150.words t.2.2).length = 329 :=
  have h : (tables.all fun t => REP150.lacksAll t.2.2 6 [[0, 1, 2], t.1, t.2.1] && Nat.beq (REP150.words t.2.2).length 329) = true := by
    decide +kernel
  fun t ht =>
    have ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h t ht)
    ⟨lacksAll_iff a, Nat.eq_of_beq_eq_true b⟩

/-- These are the choices that need an ending, if reading backwards counts once. -/
theorem the_four : tables.all (fun t => endings.any fun e => decide (e.r = t.1 ∧ e.q = t.2.1)) = true ∧
    endings.all (fun e => tables.any fun t => decide (e.r = t.1 ∧ e.q = t.2.1) || among (e.r, e.q) (turns 3 (t.1, t.2.1))) = true := by
  decide +kernel

/-- Two tables for the same choice, with `s = 5 6 2 1 0`: for the face without field `3`, and for the face without field `4`. -/
def faces : List (Nat × Nat) := [
  (3, 0xa1000110001000080c6200080008000486310231000500004318811880850000218c408c404280441410a010a000a00004318800200020001218c408c4001400010c6204620214000086310231010a01104042a042800280000800802140014000002310631001100004118831890050000208c418c4802880111108814800100001002200a40008000090012a012001000040415441540150000020aa20aa00ac0040442205200040000400880290002000024004a8048004000104122212042800006082a882a802b00101108814800100001002200a40008000090012a012001000041048884810a0000188244424085004215),
  (4, 0xa1000110001000080c6200080008000486310231000500004318811880850000218c408c404280441410a010a000a00004318800200020001218c408c4001400010c6204620214000086310231010a01104042a042800280000800802140014000002310631001100004118831890050000208c418c4802880111108814800100001002200a40008000090012a012001000040415441540150000020aa20aa00ac0040442205200040000400880290002000024004a8048004000104122212042800006082a882a802b00101108814800100001002200a40008000090012a012001000041048884810a0000188244424085004215)]

/-- The old names of a word in the face without `c`. -/
def up (c : Nat) (w : Word) : Word := w.map fun x => bif Nat.blt x c then x else Nat.succ x

/-- The words in the old names, without the field `d`, as a number. -/
noncomputable def seen (c d n : Nat) : List Word := (((REP150.words n).map (up c)).filter fun w => !w.contains d)

/-- Whether both have the same words. -/
def agree (l m : List Word) : Bool := l.all (fun w => m.any (Absent.same w)) && m.all fun w => l.any (Absent.same w)

/-- **Without the last face, this choice stays**: three tables with 329, 328 and 328 tails that agree where they have the same fields. -/
theorem without_last : (∀ f ∈ faces, Lacks (REP150.words f.2) (lacking f.1 [0, 1, 2, 3, 4] [5, 2, 4, 3] [5, 6, 2, 1, 0]) (List.range 6)) ∧
    (tables.take 1).all (fun t => faces.all fun f => agree (seen 6 f.1 t.2.2) (seen f.1 6 f.2)) = true ∧
      agree (seen 3 4 (faces.map (·.2)).head!) (seen 4 3 (faces.map (·.2)).getLast!) = true :=
  have h : (faces.all fun f => REP150.lacksAll f.2 6 (lacking f.1 [0, 1, 2, 3, 4] [5, 2, 4, 3] [5, 6, 2, 1, 0])) = true := by decide +kernel
  ⟨fun f hf => lacksAll_iff (List.all_eq_true.mp h f hf), by decide +kernel, by decide +kernel⟩

/-! ## What is needed -/

/-- **Two endings are for two faces**: no ending of these choices covers all orders of `s`, and every other one does. -/
theorem two_ways : (endings.filter fun e => !fourth.all e.covers).map (fun e => (e.r, e.q, e.out)) =
    [([2, 0, 1, 3, 4], [3, 5, 4, 2], 4), ([2, 0, 1, 3, 4], [3, 5, 4, 2], 3), ([3, 4, 1, 2, 0], [0, 3, 5, 4], 3),
      ([3, 4, 1, 2, 0], [0, 3, 5, 4], 4)] := by decide +kernel

/-- **A certificate doesn't prove the words for other lists**, here with `q` read backwards. -/
theorem other_lists : ({ e8 with q := e8.q.reverse } : Ending).first = false := by decide +kernel

/-- **It needs all its steps.** -/
theorem lost_step : ({ e8 with found := e8.found.map fun n => n / 2048 } : Ending).first = false ∧
    e8.second [(lacking e8.out e8.r e8.q [0, 1, 2, 5, 6], e8c0)] = true ∧
    e8.second [(lacking e8.out e8.r e8.q [0, 1, 2, 5, 6], e8c0.map fun n => n / 2048)] = false := by decide +kernel

/-- **The other face needs the known words**: with the empty word alone the certificate fails. -/
theorem no_words : ({ e8 with need := [0] } : Ending).second [(lacking e8.out e8.r e8.q [0, 1, 2, 5, 6], e8c0)] = false := by decide +kernel

/-- **A word that the table doesn't have isn't proved**: `1 0` is no word of this table. -/
theorem lost_word : ((tables.getD 3 ([], [], 0)).2.2).testBit (S₆.code [1, 0]) = false ∧
    ({ e8 with need := S₆.code [1, 0] :: e8.need } : Ending).first = false := by decide +kernel

/-- **Each certificate is needed**: without the first one, its choice isn't refuted in any way. -/
theorem one_less : among (kinds.headD ([], [])) (kinds.tail.flatMap (turns 3)) = false ∧
    endings.any (fun e => decide ((e.r, e.q) = kinds.headD ([], []))) = false := by decide +kernel

/-! ## Use -/

/-- **With the names of the brief**: no table for the fields `0` to `6` lacks just four lists with the fields `456`, `23456`, `1236` and
`01456`, in any orders. -/
theorem example_class {ws rs : List Word} (E : Extras ws (List.range 7) rs) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) :
    pattern (List.range 7) rs ≠ REP195.of [[4, 5, 6], [2, 3, 4, 5, 6], [1, 2, 3, 6], [0, 1, 4, 5, 6]] := fun e =>
  no_table E (Absent.range_nodup 7) rfl h₄ ne (.refl _) (e ▸ (by decide +kernel))

/-- **The class has 24 patterns**, if the order of the fields doesn't count: one for each order of the lists. -/
theorem patterns : (((orders [0, 1, 2, 3]).map fun s => turned s pattern_).foldl (fun done ms =>
    bif done.any (rearranged ms) then done else ms :: done) []).length = 24 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.own
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.give_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.give_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.finds_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.finds_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.none_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.none_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.has_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.Known.has_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.leave
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.rearranged_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.rearranged_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.of_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.of_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.no_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.no_order
/-- info: 'Cleap.Tests.REP217.bits_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.bits_mem
/-- info: 'Cleap.Tests.REP217.small_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.small_mem
/-- info: 'Cleap.Tests.REP217.Ending.second_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.Ending.second_of
/-- info: 'Cleap.Tests.REP217.Ending.Right.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.Ending.Right.sound
/-- info: 'Cleap.Tests.REP217.names_ok₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.names_ok₁
/-- info: 'Cleap.Tests.REP217.names_ok₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.names_ok₂
/-- info: 'Cleap.Tests.REP217.names_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.names_ok
/-- info: 'Cleap.Tests.REP217.orders_are' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.orders_are
/-- info: 'Cleap.Tests.REP217.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.counted
/-- info: 'Cleap.Tests.REP217.kinds_good' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.kinds_good
/-- info: 'Cleap.Tests.REP217.each' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.each
/-- info: 'Cleap.Tests.REP217.none_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.none_named
/-- info: 'Cleap.Tests.REP217.placed_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.placed_both
/-- info: 'Cleap.Tests.REP217.none_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.none_orders
/-- info: 'Cleap.Tests.REP217.none_pattern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.none_pattern
/-- info: 'Cleap.Tests.REP217.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.no_table
/-- info: 'Cleap.Tests.REP217.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.possible
/-- info: 'Cleap.Tests.REP217.the_four' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.the_four
/-- info: 'Cleap.Tests.REP217.without_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.without_last
/-- info: 'Cleap.Tests.REP217.two_ways' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.two_ways
/-- info: 'Cleap.Tests.REP217.other_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.other_lists
/-- info: 'Cleap.Tests.REP217.lost_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.lost_step
/-- info: 'Cleap.Tests.REP217.no_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.no_words
/-- info: 'Cleap.Tests.REP217.lost_word' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.lost_word
/-- info: 'Cleap.Tests.REP217.one_less' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.one_less
/-- info: 'Cleap.Tests.REP217.example_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.example_class
/-- info: 'Cleap.Tests.REP217.patterns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP217.patterns

end Cleap.Tests.REP217
