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

/-! ## Step P13: key consistency by its sufficient condition (doc/TASK-P13.md)

K1: at a fixed valuation, a pair is key-consistent exactly when each field is and keys common to
the two fields' selected post lists carry one atom (`Cleap.Std.ProdDemand.keyCons_mk_iff`). Two
known sources of the condition: independent calls under distinct sites (K2) and one guarded value
in both fields (K3). The lifter invariant ("never rejected") is not claimed (K4). -/

open Cleap.Std.ProdDemand (PostsAgree keyCons_mk keyCons_mk_self keyCons_mk_iff)

/-! ### L3 and T1: a shared guard -/

/-- **L3's query** (K3): a guarded computation bound once by `let` and used as both fields. The lift
inlines `g`, so both fields are one term under one supply site: `mk_keys` (disjoint regions)
doesn't apply; `Cleap.Std.ProdGen.mk_keys_self` does. -/
@[logic] def l3 : N × N :=
  let x : N := free
  let g : N := atom!(1 ≤ x) &> x
  (g, g)

/-- info: l3: keys: l3.L.keys; key consistency: l3.keyCons -/
#guard_msgs in #logic_keys l3

/-- L3: generated key consistency of the shared-guard query, at every fuel and valuation. -/
example : ∀ n σ, KeyCons (β := N × N) σ (l3.L n Supply.root) := l3.keyCons

/-- The guard's key and atom: `-x + 1 ≤ 0` under the root supply's site 1. -/
def g3 : ID := (Cleap.Supply.site 1 Supply.root).id
/-- The shared field, at fuel 1. -/
def f3 : Cleap.Tests.N.L :=
  ensure.L 1 (Bool.L.ofRef (linAtom (Cleap.Supply.site 1 Supply.root) .le
    [(-1, (NonDet.hole (Cleap.Supply.idAt 0 Supply.root) : Cleap.Tests.N.L).toRef)] 1)).toRef
    (NonDet.hole (Cleap.Supply.idAt 0 Supply.root))

theorem l3_eq : l3.L 1 Supply.root = Prod.L.mk f3 f3 := rfl

/-- A valuation with `x = 0`: the guard's atom is false, so the left field fails at its guard. -/
def σ3 : Valuation := fun _ => .app 0 []

-- At `σ3` the left field's σ-path ends at the false atom, so the left fails; the list still holds
-- the right field's post (the overestimate of `posts`), under the same key with the same atom.
#guard (DemandBound.posts (β := N × N) σ3 (l3.L 1 Supply.root)).length == 2
#guard (DemandBound.posts (β := N × N) σ3 (l3.L 1 Supply.root)).all (·.1 == g3)
#guard match DemandBound.posts (β := N × N) σ3 (l3.L 1 Supply.root) with
  | [e, e'] => e == e'
  | _ => false
-- The probe posts the left field's atom first, on the root branch: the right isn't reached.
#guard match BranchProbe.bprobe Branch.root (l3.L 1 Supply.root) with
  | .post g _ => g == g3
  | _ => false

/-- **T1**: when the left field fails before the right is probed, key consistency still holds, by
K1: the one field is key-consistent (its list has one post), and agrees with itself. -/
theorem t1_shared : KeyCons (β := N × N) σ3 (l3.L 1 Supply.root) := by
  rw [l3_eq]
  refine keyCons_mk_self fun g a a' ha ha' => ?_
  have e : DemandBound.posts (β := N) σ3 f3 =
      [(g3, ⟨[(Cleap.Supply.idAt 0 Supply.root, -1)], 1, .le⟩)] := by decide
  rw [e] at ha ha'
  simp at ha ha'
  rw [ha.2, ha'.2]

/-! ### T2: two independent calls (K2) -/

/-- **T2**: `post1` at both fields under the distinct sites 2 and 3: no common key (L2), so the
condition holds vacuously and the pair is key-consistent by K1, at every fuel, supply and valuation,
whatever holes the calls read. -/
theorem t2_sites (n : Nat) (s : Supply) (σ : Valuation) (i j : ID) :
    KeyCons (β := N × N) σ (Prod.L.mk (post1.L n (2 :: s) (NonDet.hole i))
      (post1.L n (3 :: s) (NonDet.hole j)) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) := by
  have hx := post1.L.keys n (2 :: s) (NonDet.hole i) σ (fun _ => none) KeyS.hole
  have hy := post1.L.keys n (3 :: s) (NonDet.hole j) σ (fun _ => none) KeyS.hole
  refine keyCons_mk (KeyS.keyCons (fun _ _ => rfl) hx) (KeyS.keyCons (fun _ _ => rfl) hy) ?_
  intro g a a' ha ha'
  exact (Cleap.Std.ProdGen.noCommonKey_sites (by decide) hx hy g a a' ha ha').elim

/-! ### T3: P12's raw term is still refused -/

/-- **T3**: the opened pair of `t2` posts `aL` and `aR` under one key: K1's condition fails, so
the pair isn't key-consistent (the converse of K1), as `t2_not_keyCons` states for the whole
term. -/
theorem t3_disagree : ¬ PostsAgree [(k, aL)] [(k, aR)] :=
  fun h => absurd (h k aL aR (by simp) (by simp)) (by decide)

example : ¬ ∀ σ, KeyCons (β := N × N) σ t2 := t2_not_keyCons

/-! ### Beyond K3: a guarded value passed into a call

Step P13 found that the keys walk kept a call's argument in the frame (`KeyS σ K Region.bot x`)
and never applied `KicsLean.KeyS.bind`, so a guarded value passed to a call got no generated key
consistency, and pinned both cases as "no keys". Step P14 gives the walk the rule (`KeyS.share`
at the binding, `Cleap.Meta.Keys.shareGoal`); the pins below now expect keys (P14 T1).
-/

/-- The guarded value passed into a call. -/
@[logic] def l3c : N :=
  let x : N := free
  let g : N := atom!(1 ≤ x) &> x
  post1 g

/-- The guarded value in one field, passed into a call in the other. -/
@[logic] def l3b : N × N :=
  let x : N := free
  let g : N := atom!(1 ≤ x) &> x
  (g, post1 g)

-- Pins (P14 T1): `l3c`, `l3b` and `l3` have generated keys.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, want) in [(``l3c.L, true), (``l3b.L, true), (``l3.L, true)] do
    let has := ((Cleap.Meta.keysExt.getState env).find? n).isSome
    unless has == want do throwError "P13 keys pin: {n} has keys = {has}, expected {want}"

/-! ## Step P14: keys for a guarded value passed into a call (doc/TASK-P14.md)

Y1: `KicsLean.KeyS.share` at the binding that introduces a guarded argument. The producer is
proved consistent once, in its own region; its posts extend the frame; the consumer is checked
under that frame, in a region for its own new work, disjoint from the producer's (Y2). The walk
names the origin by reading the term (`Cleap.Meta.Keys.origins`). -/

/-! ### F1 and T1: the two pins of step P13, positive -/

/-- info: l3c: keys: l3c.L.keys; key consistency: l3c.keyCons -/
#guard_msgs in #logic_keys l3c

/-- info: l3b: keys: l3b.L.keys; key consistency: l3b.keyCons -/
#guard_msgs in #logic_keys l3b

/-- **F1, scalar**: generated key consistency of a guarded value passed into a call. -/
example : ∀ n σ, KeyCons (β := N) σ (l3c.L n Supply.root) := l3c.keyCons

/-- **F1, pair**: the guarded value in one field, passed into a call in the other. -/
example : ∀ n σ, KeyCons (β := N × N) σ (l3b.L n Supply.root) := l3b.keyCons

/-! ### F2: Y1's rule on the raw term, without the tactic -/

/-- **F2**: the raw term of `l3c` (a producer allocated at site 1, passed to `post1` at site 2),
for any producer that is key-consistent in its own region: key-consistent below the supply, by
`KeyS.share` with `post1.L.keys` as the consumer under the extended frame, disjointness of the
producer's region and the callee's new sites from the site literals (Y2), and the inclusion of
both in the supply's region. No tactic. -/
theorem f2_share (n : Nat) (s : Supply) (σ : Valuation) (K : ID → Option LinAtom)
    (a : Cleap.Tests.N.L) (ha : KeyS σ K (Region.under (1 :: s)) a) :
    KeyS σ K (Region.under s) (post1.L n (2 :: s) a) :=
  KeyS.share a (fun K' _ h => post1.L.keys n (2 :: s) a σ K' h) ha (Disj.sites' rfl s)
    (Region.Sub.union_left (Region.under_site 1 s) (Region.under_site 2 s))

/-! ### T2: a callee that reads its one parameter twice -/

/-- A callee reading its parameter in two atoms and in its result. -/
@[logic] def post2 (y : N) : N := atom!(1 ≤ y) &> atom!(y ≤ 5) &> y

/-- **T2**: the guarded value passed to `post2`: one origin, read three times in the callee. -/
@[logic] def p14t2 : N :=
  let x : N := free
  let g : N := atom!(1 ≤ x) &> x
  post2 g

/-- **T2, pair**: the guarded value in one field and passed to `post2` in the other. -/
@[logic] def p14t2b : N × N :=
  let x : N := free
  let g : N := atom!(1 ≤ x) &> x
  (g, post2 g)

/-- info: p14t2: keys: p14t2.L.keys; key consistency: p14t2.keyCons -/
#guard_msgs in #logic_keys p14t2

/-- info: p14t2b: keys: p14t2b.L.keys; key consistency: p14t2b.keyCons -/
#guard_msgs in #logic_keys p14t2b

/-! ### T3: two independent evaluations of the producer -/

/-- **T3**: the producer's syntax evaluated twice, each passed to a call: two origins (Y3). -/
@[logic] def p14t3 : N × N :=
  let x : N := free
  (post1 (atom!(1 ≤ x) &> x), post1 (atom!(1 ≤ x) &> x))

/-- **T3, by a local function**: the producer as a function, applied twice. -/
@[logic] def p14t3f : N × N :=
  let x : N := free
  let mk : N → N := fun y => atom!(1 ≤ y) &> y
  (post1 (mk x), post1 (mk x))

/-- info: p14t3: keys: p14t3.L.keys; key consistency: p14t3.keyCons -/
#guard_msgs in #logic_keys p14t3

/-- info: p14t3f: keys: p14t3f.L.keys; key consistency: p14t3f.keyCons -/
#guard_msgs in #logic_keys p14t3f

/-- The two producers of `p14t3` allocate under the distinct sites 1 and 3 of the root supply (the
calls under 2 and 4): two terms, so two origins, with disjoint regions. -/
theorem p14t3_sites (n : Nat) : p14t3.L n Supply.root = Prod.L.mk
    (post1.L n (Cleap.Supply.site 2 Supply.root)
      (ensure.L n (Bool.L.ofRef (linAtom (Cleap.Supply.site 1 Supply.root) .le
        [(-1, (NonDet.hole (Cleap.Supply.idAt 0 Supply.root) : Cleap.Tests.N.L).toRef)] 1)).toRef
        (NonDet.hole (Cleap.Supply.idAt 0 Supply.root))))
    (post1.L n (Cleap.Supply.site 4 Supply.root)
      (ensure.L n (Bool.L.ofRef (linAtom (Cleap.Supply.site 3 Supply.root) .le
        [(-1, (NonDet.hole (Cleap.Supply.idAt 0 Supply.root) : Cleap.Tests.N.L).toRef)] 1)).toRef
        (NonDet.hole (Cleap.Supply.idAt 0 Supply.root)))) := rfl

/-! ### T4: one key, two payloads, still refused -/

/-- A producer under site 1 of the root (atom `-x + 1 ≤ 0`). -/
def a4 : Cleap.Tests.N.L :=
  ensure.L 1 (Bool.L.ofRef (linAtom (Cleap.Supply.site 1 Supply.root) .le
    [(-1, (NonDet.hole (Cleap.Supply.idAt 0 Supply.root) : Cleap.Tests.N.L).toRef)] 1)).toRef
    (NonDet.hole (Cleap.Supply.idAt 0 Supply.root))

/-- **T4's term**, in the sharing shape: `a4` passed into a call in the left field, and the right
field posting under the producer's key (site 1) with another atom (`-x + 2 ≤ 0`). -/
def t4 : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L :=
  Prod.L.mk (post1.L 1 (Cleap.Supply.site 2 Supply.root) a4)
    (ensure.L 1 (Bool.L.ofRef (linAtom (Cleap.Supply.site 1 Supply.root) .le
      [(-1, (NonDet.hole (Cleap.Supply.idAt 0 Supply.root) : Cleap.Tests.N.L).toRef)] 2)).toRef
      (NonDet.hole (Cleap.Supply.idAt 0 Supply.root)))

/-- A valuation with `x = 5`: both atoms hold. -/
def σ4 : Valuation := fun _ => .app 5 []

/-- **T4**: key consistency of the term is false (two payloads under the producer's key). -/
theorem t4_not_keyCons : ¬ KeyCons (β := N × N) σ4 t4 := by
  intro h
  have h1 : ((Cleap.Supply.site 1 Supply.root).id,
      (⟨[(Cleap.Supply.idAt 0 Supply.root, -1)], 1, .le⟩ : LinAtom)) ∈
      DemandBound.posts (β := N × N) σ4 t4 := by decide
  have h2 : ((Cleap.Supply.site 1 Supply.root).id,
      (⟨[(Cleap.Supply.idAt 0 Supply.root, -1)], 2, .le⟩ : LinAtom)) ∈
      DemandBound.posts (β := N × N) σ4 t4 := by decide
  exact absurd (h _ _ _ h1 h2) (by decide)

-- **T4, the walk**: the sharing step names `a4` as the origin, but the right field's fresh key is
-- the producer's (`Disj` fails), so the walk refuses; the error is the first attempt's.
/--
error: cleap_keys: no congruence lemma closes the goal
  KeyS σ (fun x => none) (Region.under Supply.root)
    (Prod.L.mk
      (post1.L 1 (Supply.site 2 Supply.root)
        (ensure.L 1
          (Bool.L.ofRef
              (linAtom (Supply.site 1 Supply.root) LinRel.le [(-1, (NonDet.hole (Supply.idAt 0 Supply.root)).toRef)]
                1)).toRef
          (NonDet.hole (Supply.idAt 0 Supply.root))))
      (ensure.L 1
        (Bool.L.ofRef
            (linAtom (Supply.site 1 Supply.root) LinRel.le [(-1, (NonDet.hole (Supply.idAt 0 Supply.root)).toRef)]
              2)).toRef
        (NonDet.hole (Supply.idAt 0 Supply.root))))
-/
#guard_msgs in
example (σ : Valuation) : KeyS σ (fun _ => none) (Region.under Supply.root) t4 := by
  unfold t4 a4
  cleap_keys_shared [post1.L.keys, KicsLean.ensure.L_keys, KicsLean.linAtom_keys,
    KicsLean.OpsKeys.nil, KicsLean.OpsKeys.cons, Cleap.Tests.N.L.toRef_keys,
    Cleap.Tests.N.L.hole_keys, Bool.L.ofRef_keys, Bool.L.toRef_keys,
    Cleap.Std.ProdGen.mk_keys, Cleap.Std.ProdGen.mk_keys_self]

/-- P12's raw term (one key, two payloads, no call) is still refused: unchanged. -/
example : ¬ ∀ σ, KeyCons (β := N × N) σ t2 := t2_not_keyCons

/-! ### T5: the left field fails before the right is probed -/

-- At `σ3` (`x = 0`) the guard's atom is false: `l3b`'s left field ends at its guard, and the probe
-- posts the left atom on the root branch without reaching the right (as `l3` in step P13).
#guard match BranchProbe.bprobe Branch.root (l3b.L 1 Supply.root) with
  | .post g _ => g == g3
  | _ => false

/-- **T5**: key consistency still holds there, now from the generated theorem. -/
example : KeyCons (β := N × N) σ3 (l3b.L 1 Supply.root) := l3b.keyCons 1 σ3

/-! ### T4: a literal continuation in the legality walk (K7) -/

/-- **T4, by the tactic**: a matched pair whose continuation is a literal lambda. The walk applies
`Prod.L.narrow_lg` (its continuation premise is the lambda applied, beta-reduced when the lemma's
metavariable is instantiated) and walks the body; it unfolds nothing. -/
theorem t4_tactic : LegalS Cleap.Bridge.P11Alias.m6.ctx [] (Prod.L.narrow p0
    fun (q : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) => ensure.L 1
      (Bool.L.ofRef (linAtom Supply.root .le [(1, NonDet.hole (.arg 0 p0))] 0)).toRef q) := by
  cleap_legal [Prod.L.narrow_lg, Prod.L.mk_lg, Prod.L.hole_lg, ensure.L_lg, linAtom_lg,
    OpsLegal.nil, OpsLegal.cons, OpsLegal.proj, AtomLegal.of_check, LegalS.fail, LegalS.cut,
    Cleap.Tests.N.L.hole_lg, Cleap.Tests.N.L.toRef_lg, Cleap.Tests.N.L.ofRef_lg,
    _root_.Bool.L.toRef_lg, _root_.Bool.L.ofRef_lg]

/-- **T4, by hand**: the same theorem with the narrowing step taken explicitly (as P12's
`t3_control`), so the theorem doesn't depend on the walk's handling of the continuation; the walk
only closes the body, without `Prod.L.narrow_lg` in its lemmas. -/
theorem t4_hand : LegalS Cleap.Bridge.P11Alias.m6.ctx [] (Prod.L.narrow p0
    fun (q : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) => ensure.L 1
      (Bool.L.ofRef (linAtom Supply.root .le [(1, NonDet.hole (.arg 0 p0))] 0)).toRef q) := by
  refine Prod.L.narrow_lg (show InScope [] p0 from trivial) rfl fun x hx => ?_
  cleap_legal [ensure.L_lg, linAtom_lg, OpsLegal.nil, OpsLegal.cons, OpsLegal.proj,
    AtomLegal.of_check, LegalS.fail, LegalS.cut, Cleap.Tests.N.L.hole_lg,
    Cleap.Tests.N.L.toRef_lg, Cleap.Tests.N.L.ofRef_lg, _root_.Bool.L.toRef_lg,
    _root_.Bool.L.ofRef_lg]

-- **T4, the bound**: a continuation that is a constant is not unfolded, so the walk refuses it.
/--
error: cleap_legal: no congruence lemma closes the goal
  LegalS m6.ctx [] (Prod.L.narrow p0 k3c)
-/
#guard_msgs in
example : LegalS Cleap.Bridge.P11Alias.m6.ctx [] (Prod.L.narrow p0 k3c) := by
  cleap_legal [Prod.L.narrow_lg, Prod.L.mk_lg, Prod.L.hole_lg, ensure.L_lg, linAtom_lg,
    OpsLegal.nil, OpsLegal.cons, OpsLegal.proj, AtomLegal.of_check, LegalS.fail, LegalS.cut,
    Cleap.Tests.N.L.hole_lg, Cleap.Tests.N.L.toRef_lg, Cleap.Tests.N.L.ofRef_lg,
    _root_.Bool.L.toRef_lg, _root_.Bool.L.ofRef_lg]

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

/-- info: 'Cleap.Bridge.P12Tests.l3.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P12Tests.l3.keyCons

/-- info: 'Cleap.Bridge.P12Tests.l3c.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P12Tests.l3c.keyCons

/-- info: 'Cleap.Bridge.P12Tests.l3b.keyCons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P12Tests.l3b.keyCons

/-- info: 'Cleap.Bridge.P12Tests.f2_share' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P12Tests.f2_share

/-- info: 'Cleap.Bridge.P12Tests.t2_sites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.P12Tests.t2_sites
