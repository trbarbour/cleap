import Cleap.Tests.REP160Data

/-!
# Cleap.Tests.REP160Short: six fields without `0, 1, 2` and `2, 1, 0` (step REP160)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP160.md. The certificate is from `scripts/rep160/search.rs`. Nothing relies
on how it was found.

* **`short`**: let the extra words of a table be the empty one and the absent words `0, 1, 2` and `2, 1, 0`. Then it doesn't have all
  words of the signature `x3453453503453513524`.
* Controls. `real_table`, `real_open`: step REP72's table without absent words is counted exactly, and no certificate excludes its
  signature. `not_signed`: a list that isn't a signature is refused, whatever the certificate. `refused`: so is a certificate
  without its last step, or with one step too many or changed, or for other absent words, or for another signature.
-/

namespace Cleap.Tests.REP160

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Open Reuse
open Absent (Word)
open Cleap.Tests.REP72Example (example₆ example_real example_surplus example_empty)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The signature. -/
def code : List Nat := [6, 3, 4, 5, 3, 4, 5, 3, 5, 0, 3, 4, 5, 3, 5, 1, 3, 5, 2, 4]

/-- The two absent words. -/
def gone : List Word := [[0, 1, 2], [2, 1, 0]]

/-- The certificate. -/
def steps : List Nat := read 12 [
  0x100400900e04504a04f0860960c00c70d70f110110811813220623724727834c37d38d01e09010d12802908b1154ed08b0a60cc08e02e,
  0x103e12b0b94cf13828103101c03c0a90d44f55100f702e03103e0410d403c4dd01c03103e0412070481e626326427325401f01709110e,
  0x115d17b31d05807b0760971b01ac1f122216b05605b09c0661e22232a102a0cd0521b51ae0da04d5d40e20800780fd1230682282b302f,
  0x100504604b06a08709b0ab0c80dc0e80ed1e44c11a31b822a23500700f0500990a00ae4a100f0280500990a00bc11911d7894bd4bb04d,
  0x106f07f4651af0d403c0210b90b10a905c47b1e561c1f41f91a31a207206f07f0110ca0f80fc13d1b823534d53400700f0280500690d4,
  0x10cf0e408207d0620be0b30df0ea0eb0f404604b06a08709b0c80dc0e81e44c11a31b822a00700f0500990bc0b711911d12912d2b41af,
  0x12f516e1040fc0f43c700f0500990bc11911d1254fd1e561c1f41f91a31a207206f07f0110ca0f80fc1b823537c37e06205f00700f0e4,
  0x12f51c51b529832a2fe28628354d05604604b08c0870a705b00509c01501a02a06b06600a0250ab0ac0c81f44b11a508909101f01700f,
  0x103a03505005807607b0990b70bc0a106005f0a010910e11911d11e1290971b026b50205604604b08c0870a705b00509c01501a06b06a,
  0x10ab0ac1e41b50521c52762042984d62182de50751713924238952704d00c02705203f03701108006806f07f0ca0d20fc10b11311b123,
  0x113d1c834f05d33d07212508234d3ef06312107e08305307901245306207d08247b09010d12802908b0a60cc13b3f93de03e0b10c1138,
  0x10f714317704b1e11e21f11d202a02508c0c80cd15b16b31805606b06609915d1a519e07607b11e0581191291e72642a301f03a10e1e4,
  0x11b527620440f4d613e0805b950751724217d39729d54d39f07006804d0e20780111a31c82692b303f11334f00f05004805f0890a00b7,
  0x10bc0bf10911d01c08e0ea1a21e50ae0b32000b902103c0cf0d40411151c726c1401200be02006207d07206a00a0050360210b90ba200,
  0x120506207f06f09e09b06a3a105004805f0890a00b70bc10911d3461a820420534b20006207f07d4fd1c32041f91d51f416109e205266,
  0x128618628b25c1250821200be06207d07206a00a0050462c205805004800701700f0891f44b11b008708c05604600501501a05b09709b,
  0x106a09c0a70ab0ac0c80cd02a0250660d80dc0dd0e809915d1a519e07607b11e11926b50205805004800701700f03507607b06005f089,
  0x10a00a110911911d11e28643f42f04d1c529d54d02f0270700e207807f0800110370ca0d20fc0fd10b11b1231391f920928b01c6cc267,
  0x126626b50661a1401411001211310a453a02108e0cf0d40ea32b1d30e90ce22522a2833ca4341b55b908e01c4ac0cf0d41380f73e302e,
  0x11d40c10f20b902103c11008b0a60a90cc49c]

theorem short_done : check gone code steps = true := by decide +kernel

/-- **No table for six fields whose extra words are the empty one, `0, 1, 2` and `2, 1, 0` has the words of the signature.** -/
theorem short : ∀ ws : List (List Nat), Rest.With₀ ws (List.range 6) [0, 1, 2] [2, 1, 0] →
    ¬ ∀ w ∈ arranged [6, 3, 4, 5, 3, 4, 5, 3, 5, 0, 3, 4, 5, 3, 5, 1, 3, 5, 2, 4], w ∈ ws := fun ws h hw => by
  have hx := nodup_range 6
  refine excluded short_done (Exactly.counts_two h hx (by decide)) (fun h₀ => ?_) (by decide) (by decide) fun w hw' => ?_
  · exact Exactly.not_erased h.distinct h₀
  · exact Exactly.still_there (hw w hw') fun e => absurd (e ▸ hw' : [] ∈ arranged code) (by decide)

/-! ## Controls -/

/-- The signature of step REP72's table. -/
def real : List Nat := (triples.map fun t => (t.find? fun d => (around t d).all example₆.contains).getD 6)

/-- **An ordinary table for six fields**: no word is absent, and it has the words of its signature. -/
theorem real_table : Exactly.Counts [] (List.range 6) (· ∈ example₆) := by
  have e : ([] :: example₆).erase [] = example₆ := Exactly.erase_front
  have S := example_surplus
  exact e ▸ Exactly.counts_of (ws := [] :: example₆) (gs := []) ⟨S.nodup, S.over, S.counts⟩ (nodup_range 6) (by decide)
    (List.nodup_cons.mpr ⟨example_empty, example_real.distinct⟩) nofun

theorem real_words : signed real = true ∧ ∀ w ∈ arranged real, w ∈ example₆ := by decide +kernel

/-- **So no certificate excludes it.** -/
theorem real_open (cs : List Nat) : check [] real cs = false := by
  cases h : check [] real cs with
  | false => rfl
  | true => exact (excluded h real_table example_empty (by decide) nofun real_words.2).elim

/-- **A list that isn't a signature is refused**: `5` isn't a field of `0, 1, 2`, one digit is missing, or `6` is used elsewhere. -/
theorem not_signed (gs : List Word) (cs : List Nat) : check gs (code.set 0 5) cs = false ∧ check gs code.dropLast cs = false ∧
    check gs (code.set 1 6) cs = false :=
  ⟨rfl, rfl, rfl⟩

/-- **Other certificates are refused**: without the last step, without the first one, with one more, or with one changed. The right one
is refused for other absent words, and for the signature of another table. -/
theorem refused : check gone code steps.dropLast = false ∧ check gone code steps.tail = false ∧ check gone code (steps ++ [4]) = false ∧
    check gone code (steps.set 100 4) = false ∧ check [[0, 1, 2]] code steps = false ∧ check [] code steps = false ∧
    check gone real steps = false := by
  decide +kernel

/-- The length of the certificate, the numbers of triples and of given words, and the signature of the ordinary table. -/
theorem counts : steps.length = 696 ∧ triples.length = 20 ∧ (arranged code).length = 42 ∧
    real = [2, 0, 4, 0, 2, 0, 5, 4, 0, 5, 2, 1, 1, 4, 5, 1, 3, 3, 5, 3] := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.filter_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.filter_none
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.once_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.once_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.erase_front' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.erase_front
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.still_there' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.still_there
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.not_erased' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.not_erased
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.counts_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.counts_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.counts_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.counts_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.counts_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.counts_exact
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.letter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.letter
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.few' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Counts.few
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.parts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.ask_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.ask_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.word_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.word_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.in_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.in_words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Holds.free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Holds.free
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Holds.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.Holds.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.branch_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.branch_old
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.branch_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.branch_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.load_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.load_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.below_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.below_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.asked_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.asked_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.first
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.refuted_sound
/-- info: 'Cleap.Tests.REP160.excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.excluded
/-- info: 'Cleap.Tests.REP160.short_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.short_done
/-- info: 'Cleap.Tests.REP160.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.short
/-- info: 'Cleap.Tests.REP160.real_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.real_table
/-- info: 'Cleap.Tests.REP160.real_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.real_words
/-- info: 'Cleap.Tests.REP160.real_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.real_open
/-- info: 'Cleap.Tests.REP160.not_signed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.not_signed
/-- info: 'Cleap.Tests.REP160.refused' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.refused
/-- info: 'Cleap.Tests.REP160.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP160.counts

end Cleap.Tests.REP160
