import Cleap.Bridge.P11Alias

/-!
# Cleap.Bridge.P12Tests: matched pairs, keys and legality (step P12)

doc/TASK-P12.md T2, T3, T4 (with `Cleap.Bridge.P11Alias`), and the generated evidence at a pair
`match` site. Test module. T1 is in the owner (`Cleap.Std.ProdDemand.Contract`); T5 is step E5's
owner scan (`Cleap.Bridge.E5OwnerScan`), re-run with the owner's new instance (`LegalHole`).

* **T2, keys.** A generated program can't post two atoms under one key from two fields of a matched
  pair: every guard key is allocated from its own supply site (`Supply.site n s`, regions kept
  apart by `Disj.sites`), and a function reused at both fields gets one site per call (`t2Call`,
  `t2Local`, pinned below). So T2 is a raw term in the lift's shape: a pair hole narrowed, the
  continuation guarding both fields under one key with different atoms. Its key consistency is
  **false** (`t2_not_keyCons`), so no generator can prove it; the owner's rule for the opened pair
  (`Cleap.Std.ProdGen.mk_keys`) asks for disjoint regions of the two fields, which one shared key
  violates.
* **T3, legality.** A raw matched pair, in the lift's shape, whose continuation posts an atom on the
  predecessor of the left field: the parent (a number, `.arg 0 p0`) is undecided and isn't a sole
  constructor's, so the reference is neither in scope nor on a sole-constructor path. The walk that
  `@[logic]` emission runs (`cleap_legal` with the generator's lemmas) refuses, naming the dead
  field; the control, an atom on the field itself, is legal by the same walk. Both take the
  narrowing step by the owner's `Prod.L.narrow_lg` first (in a generated unit it is the hole case of
  the induction on the scrutinee), with the pair root's type code by `rfl`.
* **T4.** M6's coverage, diagonal and exclusion are rebuilt on the generated `m6.keyCons`,
  `m6.legal` (`Cleap.Bridge.P11Alias`); M7 and M8 get both generated too (pinned below).
-/

namespace Cleap.Bridge.P12Tests

open KicsLean Cleap.Tests
open Cleap.Bridge.P11Alias (p0)

/-! ## T2: one key on both fields of a matched pair -/

/-- A helper posting an atom on its argument. -/
@[logic] def post1 (x : N) : N := atom!(1 ≤ x) &> x

/-- The helper at both fields of a matched pair: two calls, two sites. -/
@[logic] def t2Call : N × N :=
  let p : N × N := free
  match p with
  | (a, b) => (post1 a, post1 b)

/-- A local function at both fields: one site per call too. -/
@[logic] def t2Local : N × N :=
  let p : N × N := free
  let f : N → N := fun x => atom!(1 ≤ x) &> x
  match p with
  | (a, b) => (f a, f b)

/-- info: t2Call: keys: t2Call.L.keys; key consistency: t2Call.keyCons -/
#guard_msgs in #logic_keys t2Call

/-- info: t2Local: keys: t2Local.L.keys; key consistency: t2Local.keyCons -/
#guard_msgs in #logic_keys t2Local

/-- The two calls of `t2Local` post under the sites 2 and 3 of the root supply: distinct keys. -/
theorem t2Local_sites (n : Nat) : t2Local.L n Supply.root = t2Local.M1.L n
    (fun a b => Prod.L.mk
      (ensure.L n (Bool.L.ofRef (linAtom (Cleap.Supply.site 1 (Cleap.Supply.site 2 Supply.root))
        .le [(-1, a.toRef)] 1)).toRef a)
      (ensure.L n (Bool.L.ofRef (linAtom (Cleap.Supply.site 1 (Cleap.Supply.site 3 Supply.root))
        .le [(-1, b.toRef)] 1)).toRef b))
    (NonDet.hole (Cleap.Supply.idAt 0 Supply.root)) := rfl

/-- The shared key. -/
def k : ID := .prog [7]
/-- `-a + 1 ≤ 0` on the left field. -/
def aL : LinAtom := ⟨[(.arg 0 p0, -1)], 1, .le⟩
/-- `-b + 2 ≤ 0` on the right field, under the same key. -/
def aR : LinAtom := ⟨[(.arg 1 p0, -1)], 2, .le⟩

/-- The continuation: both fields guarded under `k`, with different atoms. -/
def k2 : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L → Prod.L Cleap.Tests.N.L Cleap.Tests.N.L
  | .mk x y => .mk (.guard k (.atom aL) x) (.guard k (.atom aR) y)
  | _ => .fail

/-- **T2's term**: the pair root narrowed, then `k2`. -/
def t2 : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L := Prod.L.narrow p0 k2

/-- A valuation that opens the pair root. -/
def σ2 : Valuation := fun i => if i = p0 then .app 0 [.app 0 [], .app 0 []] else .app 0 []

#guard DemandBound.posts (β := N × N) σ2 t2 = [(k, aL), (k, aR)]

/-- **T2**: the term's key consistency is false, so key consistency for it can't be generated. -/
theorem t2_not_keyCons : ¬ ∀ σ, KeyCons (β := N × N) σ t2 := by
  intro h
  have e : DemandBound.posts (β := N × N) σ2 t2 = [(k, aL), (k, aR)] := by decide
  have := h σ2 k aL aR (by rw [e]; simp) (by rw [e]; simp)
  exact absurd this (by decide)

/-! ## T3: an atom on a field of an undecided parent that isn't a sole constructor's -/

/-- The continuation posting on `n`'s predecessor, for the left field `n`: a dead field. -/
def k3 (q : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L :=
  ensure.L 1 (Bool.L.ofRef (linAtom Supply.root .le [(1, NonDet.hole (.arg 0 (.arg 0 p0)))] 0)).toRef q

/-- The control: the same atom on the left field itself (in the scope the narrowing opens). -/
def k3c (q : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L :=
  ensure.L 1 (Bool.L.ofRef (linAtom Supply.root .le [(1, NonDet.hole (.arg 0 p0))] 0)).toRef q

/-- The opened pair, as the narrowing hands it to its continuation. -/
def opened : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L :=
  .mk (NonDet.hole (.arg 0 p0)) (NonDet.hole (.arg 1 p0))

-- **T3, the reason**: the reference `.arg 0 (.arg 0 p0)` is out of scope, and its parent, a
-- number, is not a sole constructor's, so it is a dead field; the field itself is in scope.
#guard (atomCheck Cleap.Bridge.P11Alias.m6.ctx [(p0, 2)] ⟨[(.arg 0 (.arg 0 p0), 1)], 0, .le⟩).map
  (·.2) == some (.arg 0 (.arg 0 p0))
#guard solePathB Cleap.Bridge.P11Alias.m6.ctx (.arg 0 (.arg 0 p0)) = false
#guard (atomCheck Cleap.Bridge.P11Alias.m6.ctx [(p0, 2)] ⟨[(.arg 0 p0, 1)], 0, .le⟩).isNone

theorem t3_dead : atomCheck Cleap.Bridge.P11Alias.m6.ctx [(p0, 2)]
    ⟨[(.arg 0 (.arg 0 p0), 1)], 0, .le⟩ = some (.deadField, .arg 0 (.arg 0 p0)) := rfl

-- **T3**: the walk refuses the continuation on the opened pair, in the scope the narrowing opens.
/--
error: cleap_legal: no congruence lemma closes the goal
  LegalS P11Alias.m6.ctx [(p0, 2)]
    (ensure.L 1 (Bool.L.ofRef (linAtom Supply.root LinRel.le [(1, NonDet.hole (ID.arg 0 (ID.arg 0 p0)))] 0)).toRef
      opened)
-/
#guard_msgs in
example : LegalS Cleap.Bridge.P11Alias.m6.ctx [(p0, 2)] (k3 opened) := by
  unfold k3
  cleap_legal [Prod.L.narrow_lg, Prod.L.mk_lg, Prod.L.hole_lg, ensure.L_lg, linAtom_lg,
    OpsLegal.nil, OpsLegal.cons, OpsLegal.proj, AtomLegal.of_check, LegalS.fail, LegalS.cut,
    Cleap.Tests.N.L.hole_lg, Cleap.Tests.N.L.toRef_lg, Cleap.Tests.N.L.ofRef_lg,
    _root_.Bool.L.toRef_lg, _root_.Bool.L.ofRef_lg]

/-- **T3, the control**: legal by the same walk. -/
theorem t3_control : LegalS Cleap.Bridge.P11Alias.m6.ctx [] (Prod.L.narrow p0 k3c) := by
  unfold k3c
  refine Prod.L.narrow_lg (show InScope [] p0 from trivial) rfl fun x hx => ?_
  cleap_legal [Prod.L.narrow_lg, Prod.L.mk_lg, Prod.L.hole_lg, ensure.L_lg, linAtom_lg,
    OpsLegal.nil, OpsLegal.cons, OpsLegal.proj, AtomLegal.of_check, LegalS.fail, LegalS.cut,
    Cleap.Tests.N.L.hole_lg, Cleap.Tests.N.L.toRef_lg, Cleap.Tests.N.L.ofRef_lg,
    _root_.Bool.L.toRef_lg, _root_.Bool.L.ofRef_lg]

/-! ## T4: M7 and M8 at the pair `match` site -/

open Cleap.Bridge.P11Alias

/-- info: m7: keys: m7.L.keys; key consistency: m7.keyCons -/
#guard_msgs in #logic_keys m7

/-- info: m7: legal: m7.legal -/
#guard_msgs in #logic_legal m7

/-- info: m8: keys: m8.L.keys; key consistency: m8.keyCons -/
#guard_msgs in #logic_keys m8

/-- info: m8: legal: m8.legal -/
#guard_msgs in #logic_legal m8

end Cleap.Bridge.P12Tests

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.P11Alias.m6.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P11Alias.m6.keyCons

/-- info: 'Cleap.Bridge.P11Alias.m6.legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P11Alias.m6.legal

/-- info: 'Prod.L.narrow_lg' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_lg

/-- info: 'Cleap.Std.ProdGen.narrow_keys' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.narrow_keys

/-- info: 'Cleap.Bridge.P12Tests.t2_not_keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P12Tests.t2_not_keyCons
