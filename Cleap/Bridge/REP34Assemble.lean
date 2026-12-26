import Cleap.Bridge.REP26Five
library_module bridge

/-!
# Cleap.Bridge.REP34Assemble: a bundle of five from what a producer can write (step REP34)

doc/TASK-LEAN-AFTER-625.md, REP34; doc/DESIGN.md D24, Q22. `Five e n` (step REP26) asks for a table of places with a
proof that it is right, for a second table for the constructor test, and for the constructor test's equation. A producer
that has the term needs neither table: the term's own `placeOf e` is right for both, by theorems that hold for every
term. What is left for each family is five facts about its programs (`assemble`).

The table is read off the term, so it is as good as the term. That the term is the one of a text is another claim, and so
is that its places are those of the text's operators (`Block.candidate_place`, step REP30).
-/

namespace Cleap.Trace.Five

open KicsLean
open Cleap.Trace.Constructor (Tests)
open Cleap.Trace.See (Origins origins_placeOf TwoBits)
open Cleap.Trace.Obs (backward)

/-- **The bundle from five programs and one fact about each**, for all levels. The four queries follow their tests of `e`
(`#logic_follows_match` proves that), and the last is a function with the five equations, on the translation of `e`. -/
def assemble (e : Tm [] TwoBits) (whole : Program (Own.L TwoBits)) (first second : Program (Own.L .bit))
    (reverse : Program (Own.L TwoBits)) (seen : Program (Own.L .bit)) {arm : Nat → BitPair → _root_.Bool.L}
    (hw : ∀ n, Follows (Own.outputs TwoBits) (whole n Supply.root) e n)
    (hf : ∀ n, Follows (Own.outputs .bit) (first n Supply.root) (.fst e) n)
    (hs : ∀ n, Follows (Own.outputs .bit) (second n Supply.root) (.snd e) n)
    (hr : ∀ n, Follows (Own.outputs TwoBits) (reverse n Supply.root) (.letS e backward) n)
    (ha : ∀ n, Tests (arm n)) (hc : ∀ n, seen n Supply.root = arm n (program owners e n Supply.root)) (n : Nat) :
    Five e n where
  four := ⟨whole, first, second, reverse, hw n, hf n, hs n, hr n⟩
  places := placeOf e
  origins := origins_placeOf e
  fifth := .of_eq seen (ha n) (hc n) (placeOf e) (Constructor.covers_of_placed (origins_placeOf e))

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Five.assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms assemble

end Cleap.Trace.Five
