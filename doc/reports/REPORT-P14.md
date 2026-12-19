# Report: step P14 (keys for a guarded value passed into a call)

19 December 2026 · brief: `doc/TASK-P14.md` · design: `doc/DESIGN.md` Q24, L19 · code: `KicsLean/KeyShape.lean` (section "Sharing at a binding"), `Cleap/Meta/Keys.lean` (`origins`, `shareGoal`, `cleap_keys_shared`) · tests: `Cleap/Bridge/P12Tests.lean` (section "Step P14") · trace: `doc/TRACE.md` §118

**Status: P14.1 to P14.3 complete.**

> **The keys walk now shares a guarded value at its binding.** Where the plain walk fails, the generator names the goal's origins (closed guarded values passed into calls, not in the frame), proves each producer once in its own region, extends the frame by its posts and checks the consumer under that frame (`KeyS.share`). Both of step P13's "no keys" pins are now positive, for the scalar and the pair case.

No statement of P12 or P13 changed. Nothing renamed. `doc/DESIGN.md` not edited. The legality tactic (`Cleap/Meta/MonoTac.lean`) and the keys walker in it are unchanged: the rule is a step in front of `cleap_keys`, in `Cleap/Meta/Keys.lean`.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| Y1 (P14.1) | Done. `KeyS.share a hf ha hd hs`: producer `a` key-consistent in its region `Ua` (`ha`); consumer `t` key-consistent, in its own region `U`, under every frame `K'` that extends `K` and holds `a` (`hf`); `Disj Ua U` (`hd`); `Sub (union Ua U) R` (`hs`). From `KeyS.bind_ext` (`KeyS.bind` that also gives the consumer `K ⊆ K'`) and `KeyS.frame_mono` (a frame value stays in a larger frame) | `KicsLean.KeyS.share`, `KeyS.bind_ext`, `KeyS.frame_mono` |
| Y1 in the walk | `cleap_keys_shared` runs `cleap_keys`; only where that fails, `shareGoal` applies `KeyS.share` to the goal's first origin (outermost), recursively in the consumer and inside the producer, carries the context's frame values into `K'` by `frame_mono`, and leaves the rest to `cleap_keys`. The generator's three key-proof sites (`keysPlain`, a group's bodies, its fuel wrappers) use it. Proofs that passed before are produced by the same first attempt, unchanged | `Cleap/Meta/Keys.lean` |
| Y2 | Disjointness is `Disj Ua U`, the producer's region against the consumer's **new** region; the consumer's reads of `a` are frame posts and need no region. Closed by the walk's `Disj` rules from the site literals (`Disj.sites'`) | `KeyS.share`; `f2_share` uses `Disj.sites' rfl s` |
| Y3, Y4 | The doc comment of `shareGoal` states why the walk's origins are right (one value bound once is one inlined term with one set of supply sites, one payload at a fixed valuation; two evaluations of the producer syntax are two terms with different sites; the same guard syntax in two invocations with different environments is two terms) and where the origin comes from (the binding, as the inlined term; V13's identity when available) | `Cleap.Meta.shareGoal` |
| Y5 | K4 stays open; §2 F4 adds the cases | — |
| F1 | Done: `l3c.keyCons` (scalar) and `l3b.keyCons` (pair), generated | `#logic_keys l3c`, `#logic_keys l3b` pins |
| F2 | Done: `f2_share`, `l3c`'s raw term (a producer at site 1 passed to `post1` at site 2) for any producer key-consistent in `under (1 :: s)`, proved by a term: `KeyS.share` with `post1.L.keys`, `Disj.sites'`, `Sub.union_left`. No tactic | `P12Tests.f2_share` |
| T1 | Done: the `run_cmd` pin now expects keys for `l3c`, `l3b` (and `l3`) | `P12Tests`, "Pins (P14 T1)" |
| T2 | Done: `post2` reads its parameter in two atoms and its result; `p14t2` (scalar) and `p14t2b` (pair: the value in one field, passed to `post2` in the other) get generated keys | `#logic_keys p14t2`, `p14t2b` |
| T3 | Done: the producer's syntax evaluated twice, each into a call (`p14t3`), and the producer as a local function applied twice (`p14t3f`): two origins, shared separately; `p14t3_sites` pins the producers at sites 1 and 3 (calls at 2 and 4) | `#logic_keys p14t3`, `p14t3f`; `p14t3_sites` |
| T4 | Done: `t4`, a raw term in the sharing shape (producer `a4` under site 1 passed into a call; the other field posts under site 1 with another atom) is not key-consistent (`t4_not_keyCons`, at `x = 5`); `cleap_keys_shared` names `a4` as the origin and refuses (the producer's region meets the right field's fresh key: `Disj` fails), with the first attempt's error. P12's `t2_not_keyCons` unchanged | `t4_not_keyCons`, the `#guard_msgs` refusal |
| T5 | Done: at `σ3` (`x = 0`) `l3b`'s left field ends at its false guard and the probe posts the left atom on the root branch; key consistency there is now `l3b.keyCons 1 σ3` | the `#guard` and example in `P12Tests` |
| Acceptance 1 | No statement of P12 or P13 changed (the P13 pin's expectation flips, as T1 asks) | — |
| Acceptance 2 | `lake build --wfail` passes; `lake test`: no violations; `lake exe coverage` (after merging V13, V14): decl 2260/2260/2260, proof 7891/7891/7891, all met; `lake exe inventory` passes; owner scan: 63 instances on owned lifts, none outside its owner | the build |

## 2. Findings

**F1. The walk reads the origin from the term; it didn't need it as data.** After the generator's `simp only [f.L]` the lift's `have` bindings are inlined, so a value bound once is one closed subterm appearing at each read, with the same supply sites. `origins` collects the closed, non-local arguments of calls (to a function with keys, or to a local function) that may post (contain `&>`, `atom!` or a call with keys), skipping values already in the frame, outermost first. Syntactic identity is the right notion of one origin for the lift's output (Y3), and the kernel checks every use anyway: `KeyS.share` is a theorem for any term. The lift's definitions do keep the binding (`#print l3c.L` shows `have g := …; post1.L … g`), so a variant that reads the origin before inlining is possible, and V13's sharing identity would name it in the same place.

**F2. Eight earlier programs gain keys as a side effect.** `Cleap.Tests.Sharing`'s `y1`, `y2`, `y3`, `y4`, `y7l`, `y8l`, `y10` and `h` (choice sharing, no atoms: `coin` passed into `add`) had no key proof and now have one, by the same step: the producer is a call with keys, so it is an origin. Nothing pinned their absence. This moved generated-proof counts: five per-module audit summaries (`SumTo`, `SortedAnswers`, `AxiomsOpen`, `PairSourceNest`, `AtomPairedGen`) +19 proofs each, declarations unchanged.

**F3. A continuation's hypothesis isn't carried into the extended frame.** `KeyS.bind_ext` gives the consumer `K ⊆ K'`, so a value in the frame (`KeyS σ K ⊥ x`, a function's argument) is carried by `KeyS.frame_mono`. A continuation's hypothesis (`∀ as, … → KeyS σ K R' (k as)`) is stated at `K` and can't be carried: a body that needs one after a sharing step still gets no keys. Making it carry needs continuation hypotheses quantified over frames that extend `K`, a change to the generated statements (not made: out of this brief's files and the statements of P12/P13 must not change).

**F4. Generated programs that still have no keys** (whole build, from `noKeysExt`; K4 open): 54 walk failures, 9 "proof incomplete" (groups), 45 that call one of those, 56 with a type that has no key lemmas (nested pairs, function lists, pair-of-pair scrutinees) and 76 queries without a supply (no root region, so no `keyCons` by design). The walk failures are mostly tier-2 rigid functions (`Cleap.Tests.Rigid`, `RigidInstances`, `Precondition`), plus `AtomSurface.sharedAtom` (one Boolean condition `c` used twice by `&>`: not a call argument; treating `&>`'s condition as a read was tried and gained nothing, so it was not kept), `Sharing.y9` (a choice between functions), and the `ExtractRecTests`/`CheckedPaired`/`e1p` cases. None of them is a guarded value passed into a call, the case this step targets. No generated program has a false key-consistency theorem.

**F5. Changed pins.** `AuditAll`: +13 declarations, +119 proofs (new tests and F2): on the base before V13 and V14, 2214 → 2227 and 7646 → 7765; after merging them, 2247 → 2260 and 7772 → 7891. `E4Boundary`: +134 old, +147 new visited, +13 added (after the merge: old 12858, new 15664, added 3488). The five summaries of F2.

## 3. Proposals for the design

1. **L19:** record `KeyS.share` as the rule at a binding and F3's limit (continuation hypotheses at a fixed frame); a follow-up could quantify them over frames extending `K` if a program needs it.
2. **Q24 / K4:** list F4's categories as the known programs without keys; none is a rejection of a key-consistent term.
