# Report: step P16 (continuation hypotheses over future frames)

20 December 2026 · brief: `doc/TASK-P16.md` · design: `doc/DESIGN.md` Q24, L19 · code: `Cleap/Meta/Keys.lean` (`keysGroup`, `shareGoal`, `origins`, `cleap_keys_shared`, `fixedFrameCont?`, `emitKeys`, `keysGapLocal`), `KicsLean/KeyShape.lean` (section "Frames that grow (step P16)": `FrameExt`, `KeyS.ext_mono`; `KeyS.repost` in "Tier 2 rigid lifts") · tests: `Cleap/Bridge/P16Tests.lean`, `Cleap/Bridge/P15Tests.lean` (K2), `Cleap/Bridge/P15Inventory.lean` (T5) · trace: TRACE P16 (`doc/trace/P16.md`) · review during the step: Fable (`/mnt/project-files/p16/fable-ruling.md`, no escalation)

**Status: P16.1 to P16.4 complete.**

> **The law is the generator's.** A group's induction now states its continuations' key hypotheses over every frame that extends the starting one, and is itself at every such frame. `Cleap.Tests.Q16.rec1` gets generated keys with its recursive call discovered first or last. The same change gives keys to 20 more programs that had none on `main`. Where a group's continuation captures a function parameter whose hypothesis is at a fixed frame, the general statement can't be proved, and the generator falls back to the statement before P16, so no program lost keys.

No `u.L.keys`, `q.keyCons` or plain `f.L.keys` statement changed. `doc/DESIGN.md` not edited.

## 1. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| P16.1, Q1 | Done. Group statement `∀ common σ K₀ U, (hc : ∀ K', FrameExt K₀ K' → ∀ as, … → KeyS σ K' R' (k as)) → ∀ x K, FrameExt K₀ K → KeyS σ K ⊥ x → ⋀ units at K`, by induction on `x`, so the induction hypothesis holds at every extension. `shareGoal` composes `FrameExt K₀ K` with each sharing step's growth (`FrameExt.of_ext`); `FrameExt` is a structure, so the walk closes the side goal by that hypothesis | `keysGroup`, `shareGoal`; `rec1.G_keys_all` |
| Q2 | Done, with one deviation (§3). The projection `u.G.keys` is stated at its starting frame (`K := K₀`, `FrameExt.refl`) | `keysGroup` part 2 |
| Q3 | Done. The general hypothesis is proved, never inferred from the fixed one. `kQ_fixed`/`kQ_not_general`: a continuation with the fixed-frame property at the empty frame and not the general one | `P16Tests` T3 |
| Q4 | Done. A group's recursive calls are origins (`cleap_keys_shared [...] recursive_calls [...]`), shared first by default; both orders succeed | `origins`; T1 |
| Q5, P16.4, K3 | Done. `KeyS.repost`: a frame value made known, then a continuation: key-consistent wherever the continuations are. Its doc comment gives the scope (no fresh producer per copied guard; nothing about replay cost; no merging of independently allocated look-alikes) | `KicsLean/KeyShape.lean` |
| Q6, T4 | `twinOne`, `twinTwo`, `t4_not_keyCons`, `t2_not_keyCons` unchanged; `P15Tests` builds with them as before | `P15Tests` |
| Q7 | K4 stays open. The inventory says why proof generation stopped, nothing more | — |
| K1 | `rec1` (recursive call first) and `rec1Last` (last, `cleap.test.keysRecursiveLast`) both have generated keys stated with `FrameExt` | `P16Tests` T1 |
| K2 | `rec1_G_keys_ext` is derived from `rec1.G_keys_all` in one line. P15's hand proof is removed (the generator now does the same). `rec1_L_keys` unchanged | `P15Tests` |
| T2 | `two_ext`: `coin` shared, then `add coin coin`, then the recursive unit under the frame extended twice, its continuation used there through the generated induction. No tactic | `P16Tests` |
| T3 | `p16f` takes `f : N → N`, shares `y` and then `add y y`, and needs `f` under the extended frame. No keys, class *missing proof*, cause "a continuation hypothesis at a fixed frame", reason "key consistency: continuation hypothesis is stated at the fixed frame: `f` is used after a sharing step extended the frame" | `P16Tests`; `fixedFrameCont?`, `keysGapLocal` |
| T5 | §2 | `P15Inventory` |
| Retry (E9) | A failure injected into a group's general attempt (label `u.keysGeneral`) is rolled back, and the fallback proves the group with the statement before P16 (`e5aInj`: no `FrameExt` in its `G.keys`; `e5aGen`, the same without injection, has it) | `P16Tests` |
| Acceptance 1 | No client statement of P12 to P15 changed (`u.L.keys`, `q.keyCons`, plain `f.L.keys`, `rec1_G_keys_ext`, `rec1_L_keys`) | build |
| Acceptance 2 | Pins moved only by counts: `P15Inventory`, `E5Registration`'s inventory (§2). `AuditAll` pins verdicts only since I1 | build |
| Acceptance 3 | The option is declared in `Keys.lean` and set only in `P16Tests`. `scripts/test-checks.sh` §10 lists both (declaring module, fixture) | test-checks |

## 2. The inventory before and after (T5)

Computed over the audit job's imports (`Cleap.Bridge.AuditAll`, which now imports `P16Tests`) and `P15Tests`, on `main` at 6141f49 (after I1, U2, V17) plus this branch; the before column is `main`'s pin there. The pin keeps E10's label line for E10.3 to change.

| | before | after |
| --- | --- | --- |
| all | 215 | 195 |
| inapplicable | 87 | 87 |
| missing proof | 77 | 67 (with other evidence 19 → 9; none 58 → 58) |
| dependent | 51 | 41 |

Entries that moved (21 programs gained keys, 1 fixture added):

- **"A group's proof incomplete"**, all 9 groups and their 6 dependents (`V7Tests` 1+2, `V10Tests` 3+1, `ExtractRecTests` 1+1, `S10Surface` 1+1, `CapsuleCount` 1+1, `E5Registration` 1, `Capsule` 1). Cause: the projection `u.G.keys` bound a region `U` that neither its conclusion nor its hypotheses used (the unit has its own supply), so the fuel wrapper's proof left that region open. The projection now binds `U` only when it's used. This was latent before P16. It came to light because `rec1`'s wrapper hit it.
- **`V2Regressions`** (1+4) and **`Q16`** (`rec1`, 1): the walk now shares a recursive call, and uses the induction hypothesis at an extended frame.
- **Added**: `P16Tests.p16f`, under the new cause "a continuation hypothesis at a fixed frame" (1+0). No other program in the build has this cause.

`E5Registration`'s own inventory: 56 → 48 (missing 8 → 5, dependent 8 → 3; the rows for `V2Regressions`, `CapsuleCount`, `Capsule` are gone).

## 3. Findings

1. **What `Compat` had to say: nothing.** This disagrees with Q1's wording, and Fable accepted it. `KeyS σ K U t` already assumes the frame leaves `U` free, so it is monotone in the frame for a fixed region (`KeyS.ext_mono`). A frame that claims a key of the continuation's region makes the conclusion vacuous, not false. The general hypothesis is stronger than the fixed one only through its weaker premise (`KeyS σ K' ⊥ a`). `KeyS.frame_mono` is the `⊥` case, kept for the walk.
2. **The Q2 deviation: `u.G.keys` changed.** Its continuation hypotheses are now the general ones, also for groups that had keys on `main` (for example `E5Registration`'s `e5a`, `e5even`/`e5odd`, `e5pred`). The fixed form can't be derived once sharing comes before a continuation, which is Q3. No hand-written code applies a `u.G.keys`: they are used only by the generator's fuel wrappers and recorded by the registration fixtures. Fable accepted this.
3. **The general statement isn't always provable.** In a group whose continuation captures a function parameter (`k := fun x => u.L n c x`, `c` with a fixed-frame hypothesis, e.g. `P11Alias.m6`'s match unit), the general continuation hypothesis would need `c` at every extension. So `emitKeys` tries the general statement first. If that fails, it tries the statement before P16, unchanged, and records the fallback's reason when both fail. Generalising parameters' hypotheses too would change plain `f.L.keys`, which Q2 forbids. This finding sets the boundary of P16.
4. **Recursive calls were never origins.** `mayPost` didn't count a call of the group's own body, so a recursive call passed into a call could not be shared in either order. The walk now counts recursive calls. Following Fable, a call of a local function (a parameter) is still not an origin, because that would change discovery for every higher-order program.
5. **A syntax lesson.** A tactic option token `rec` breaks `| rec` patterns elsewhere. The keyword is `recursive_calls`.

## 4. Proposals for the design

1. **L19:** record that a group's continuation hypotheses range over frames extending the starting frame (`FrameExt`), with the induction at every such frame. Also record the fallback, and its boundary (finding 3).
2. **Q24 / K4:** add "a continuation hypothesis at a fixed frame" (a function parameter used after a sharing step) to the known classes of programs without keys.
3. **Follow-up, if a program needs it:** a parameter's hypothesis over future frames for group units only, leaving plain functions alone. This would remove finding 3's fallback for groups like `m6`'s.
