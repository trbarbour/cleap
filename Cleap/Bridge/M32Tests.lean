import Cleap.Bridge.M28Tests
import Cleap.Bridge.M32Cache

/-!
# Cleap.Bridge.M32Tests: hits, misses, limits and wrong keys (step M32)

doc/TASK-LEAN-AFTER-562.md M32; doc/reports/REPORT-M32.md. The requests are those of steps M23 and M28. The costs are measured by `scripts/m32`.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.LeastPoint (valueSystem)
open Cleap.Bridge.M23Client
open Cleap.Bridge.M23Round
open Cleap.Bridge.M23Tests (even named query Case)
open Cleap.Bridge.M28Reuse
open Cleap.Bridge.M28Tests (evens large)
open Cleap.Bridge.M32Cache

namespace Cleap.Bridge.M32Tests

local notation "odd!" => oddRest.negQuery.body

/-! ## The set with holes -/

/-- A search that knows two derivations for this request, and tries the even values first. It isn't trusted. -/
def two : Finder := fun K v => if v % 2 = 0 then (redo K.unknowns (K.rows v) evens).toOption else (redo K.unknowns (K.rows v) large).toOption

/-- The cache after the request for 0. -/
local notation "afterZero" => Prod.snd (serve two 64 (Cache.empty 4) Env.nil oddRest.negQuery.body 0)

theorem afterZero_entry : (afterZero).entries.map (fun E => (E.graph, E.set)) = [(evens, some ⟨2, [.all, .none]⟩)] := by decide +kernel

/-- **After 0 the values 2 and 100 are hits, and 1 isn't**, though it lies between two excluded values. It is a result, and the answer is open:
the search's derivation is refused. -/
theorem hole : [0, 2, 100, 1, 9].map (fun v => (afterZero).entries.any (Entry.answers (keyOf .nil odd!) v)) = [true, true, true, false, false] ∧
    (serve two 64 afterZero .nil odd! 1).1.isExcluded = false ∧ Derives .nil odd! (.ofNat 1) :=
  ⟨by decide +kernel, by decide +kernel, M28Tests.result [3, 0, 1] (by decide +kernel)⟩

/-- **Outside a set isn't an answer.** 9 is no hit, and it is excluded all the same, by the other derivation, which is then kept beside the first. -/
theorem outside : (serve two 64 afterZero .nil odd! 9).1.isExcluded = true ∧
    (serve two 64 afterZero .nil odd! 9).2.entries.map (·.set) = [some ⟨1, [.from_ 8]⟩, some ⟨2, [.all, .none]⟩] := by decide +kernel

/-- A search that finds nothing: a hit doesn't need it, and a miss is open. -/
theorem without_search : (serve (fun _ _ => none) 64 afterZero .nil odd! 100).1.isExcluded = true ∧
    (serve (fun _ _ => none) 64 afterZero .nil odd! 9).1.isExcluded = false := by decide +kernel

/-- **A wrong derivation is refused and not kept.** This one is about 0, and the request is for 2. -/
theorem wrong_search : (serve (fun _ _ => some even) 64 (.empty 4) .nil odd! 2).1.isExcluded = false ∧
    (serve (fun _ _ => some even) 64 (.empty 4) .nil odd! 2).2.entries.length = 0 := by decide +kernel

/-! ## Another request -/

/-- `w + 2u + 2v = k` with the result `w`, as rows. The first unknown is the result. -/
def sumIs (k : Int) : Tm [] .nat := query 3 [([1, 2, 2], -k), ([-1, -2, -2], k)]

def forSeven : Cache 4 := (serve two' 64 (.empty 4) .nil (sumIs 7) 0).2
where
  two' : Finder := fun K v => (redo K.unknowns (K.rows v) evens).toOption

/-- **One guard changed: no hit, and a hit would be wrong.** For 7 the value 2 is excluded, for 8 it is a result. -/
theorem changed_guard : forSeven.entries.map (·.covers 2) = [true] ∧
    forSeven.entries.any (Entry.answers (keyOf .nil (sumIs 7)) 2) = true ∧
    forSeven.entries.any (Entry.answers (keyOf .nil (sumIs 8)) 2) = false ∧ Derives .nil (sumIs 8) (.ofNat 2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  refine (M21Point.derives_iff_rows (by decide +kernel) (Total.ofNat 2)).mpr ⟨[2, 3, 0], by decide +kernel, fun g hg => ?_⟩
  exact List.all_eq_true.mp (show (valueSystem .nil (sumIs 8) (.ofNat 2)).2.all (·.holds [2, 3, 0]) = true by decide +kernel) g hg

/-- **Another order of the unknowns or of the guards, another number of unknowns, another result and another format are other keys.** Some of
these requests have the same results. They cost a new search, and no more. -/
theorem other_keys :
    let K := keyOf .nil (sumIs 7)
    [keyOf .nil (query 3 [([2, 1, 2], -7), ([-2, -1, -2], 7)]), keyOf .nil (query 3 [([-1, -2, -2], 7), ([1, 2, 2], -7)]),
      keyOf .nil (query 4 [([1, 2, 2], -7), ([-1, -2, -2], 7)]), { K with result := some ([0, 1, 0], 0) }, { K with format := 2 }].map
        (fun K' => (K' == K, forSeven.entries.any (Entry.answers K' 2))) = List.replicate 5 (false, false) := by decide +kernel

/-! ## The limit on the period -/

def far : Option Case := named[5]?

/-- **A:13958**: the product of the divisors is 600, and 20 is found after two divisions that failed. With a smaller limit there is no set. The
rules are kept all the same, and are worked out for each value: they still exclude 0, and nothing for 1. -/
theorem limits : far.all (fun c =>
    let g := graphOf c.derivation
    product g.rules == 600 && (reachWithin .nil c.term g 20).map (·.period) == some 20 && reachWithin .nil c.term g 19 == none &&
    (Entry.of .nil c.term g 19).set.isNone && (Entry.of .nil c.term g 19).covers 0 && !(Entry.of .nil c.term g 19).covers 1 &&
    (Entry.of .nil c.term g 20).covers 0 && !(Entry.of .nil c.term g 20).covers 1) = true ∧ far.isSome = true := by decide +kernel

/-- For all ten named requests the period that is found is the least one, as M28's search has it. -/
theorem named_periods : named.all (fun c => reachWithin .nil c.term (graphOf c.derivation) 600 == reachOf .nil c.term (graphOf c.derivation)) = true := by
  decide +kernel

/-- **A period can be as large as a coefficient**: `x + m · u = m + 1` with one division has the period `m`. -/
theorem large_period : [2, 5, 12].map (fun m : Nat =>
    (reachWithin .nil (query 2 [([1, (m : Int)], -(m + 1 : Int)), ([-1, -(m : Int)], (m + 1 : Int))])
      ⟨[.sum [(1, .row 3), (1, .row 0)], .div m (.line 0), .sum [(1, .row 2), (1, .row 1)], .div m (.line 2), .sum [(1, .line 1), (1, .line 3)]],
        .line 4⟩ 100).map fun R => (R.period, R.spans.idxOf .none)) = [some (2, 1), some (5, 1), some (12, 1)] := by decide +kernel

/-! ## The limit on the entries -/

/-- **With one place the second request drives the first out**, with two both stay, and with none nothing is kept. The answers are the same. -/
theorem places :
    let run (cap : Nat) := [(sumIs 7, 0), (sumIs 9, 0), (sumIs 7, 2)].foldl (fun (as, c) (e, v) =>
      let (a, c') := serve forSeven.two' 64 c .nil e v
      (as ++ [(a.isExcluded, c.entries.any (Entry.answers (keyOf .nil e) v))], c')) (([] : List (Bool × Bool)), Cache.empty cap)
    ((run 0).1, (run 1).1, (run 2).1) = ([(true, false), (true, false), (true, false)], [(true, false), (true, false), (true, false)],
      [(true, false), (true, false), (true, true)]) ∧
    ((run 2).2.entries.map fun E => decide (E.key = keyOf .nil (sumIs 7))) = [true, false] := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M32Cache.licensed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M32Cache.licensed
/-- info: 'Cleap.Bridge.M32Cache.answers_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M32Cache.answers_excl
/-- info: 'Cleap.Bridge.M32Cache.serve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M32Cache.serve
/-- info: 'Cleap.Bridge.M32Cache.serve_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M32Cache.serve_direct
/-- info: 'Cleap.Bridge.M32Cache.serve_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M32Cache.serve_hit
/-- info: 'Cleap.Bridge.M32Cache.shared_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M32Cache.shared_excl

end Cleap.Bridge.M32Tests
