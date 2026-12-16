# Report: step C2 (capsules)

16 December 2026 · brief: `doc/TASK-C2.md` · design: `doc/DESIGN.md` D24, D33, Q22; `doc/REVIEW-D23-25.md` (accepted by Tim); `doc/REVIEW-39-53.md` §5 · code: `KicsLean/Capsule.lean` (C2a), `KicsLean/CapsuleCount.lean` (C2b) · tests: `Cleap/Tests/Capsule.lean`, `Cleap/Tests/CapsuleCount.lean` · PR 58 (C2a) and the next one (C2b) · design advice from Fable for both parts (no escalation)

Both parts are done. The headline results:

> **Every row of the table agrees.** REVIEW-39-53 §5 proposed the counts 1, 2, 1, 2, 4 for `zero`, `zero <|> zero`, `let x := coin; zero`, `let x := coin; (x,x)` and `(coin,coin)`. The counted capsules give exactly these (`row_zero` … `row_two`), and the extra cases agree as well: a shared choice with equal arms counts 2, an outer choice selects one family per arm without multiplying. So counts are not withheld, and nothing goes back to Tim under Q22.

> **Counts are gated by typing.** A `CountedBag` can only come from `capsuleCounted P h`, where `h : VarFree P` proves that every run of the inner program is built without holes or guards. C2a's capsule has no `count` to call. `zero1` (`let x := free; (x =:= zero) &> x`) is refused (`zero1_not_varFree`), though its target search reports one answer.

> **The bag is stable across fuel, counts included** (`capsuleCounted_stable`). Once decided at fuel `k`, the capsule is the same counted bag at every larger fuel with the same budget, for the actual schedule `rounds`. This is the stability REVIEW-39-53 §5 asked for, proved, not tested.

> **The fold law agrees with D33.** `fold` takes right-commutativity, `f (f b x) y = f (f b y) x`. A commutative, associative operation satisfies it (`rightComm_of`), so D33's law is a special case and `reduce` is its corollary.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Status

| Criterion | Status |
| --- | --- |
| Every check of `doc/CHECKS.md`; axioms pinned; audit re-pinned (584 declarations, 875 proofs) | Met |
| C2a: P1–P4, C1–C4 and their tests | Met (PR 58) |
| C2b: G1–G4, C5–C7, the five rows and the extra cases | Met |
| TRACE §25; this report | Met |

| Id | Theorem | Axioms |
| --- | --- | --- |
| C1 | `capsule_mem_iff` | pQ |
| C2 | `capsule_isEmpty_iff` | pQ |
| C3 | `capsule_decided_agree` | pQ |
| C4 | `capsule_undecided_of_not_exhaustive`, `capsule_undecided_of_rounds` | pQ |
| C5 | `CountedBag.count_pos_iff`, `CountedBag.size_eq_zero_iff` | propext |
| C5 | `forget_capsuleCounted` | none |
| C6 | `capsuleCounted_stable`, `capsule_stable`, `Refining.search_stable` | pQ |
| C7 | `perm_foldl`, `rightComm_of` | none |

## 2. Findings

### 2.1 What the target counts, for a program without variables

A counted capsule has one entry per answer of the exhaustive inner search. The search reports each decision path once (D23). Without variables, a decision path is a selection of an arm for each choice that the value demands, and a choice demanded twice is decided once. That is REVIEW-39-53's proposal ("distinct demanded source choice events and their selected arms, shared demands counted once per choice"), and the table confirms it on the target. An undemanded choice (`let x := coin; zero`) is never decided and adds nothing.

This is agreement on the fragment without variables, checked by tests. A source trace semantics that defines counts in general (D33, Q22) is still to come; it must agree with these rows.

### 2.2 Stability across fuel is exact for the actual schedule

`rounds k` and `rounds k'` (`k ≤ k'`) share their powers of two. Either `rounds k` is a prefix of `rounds k'`, or they differ in one round: `rounds k` ends with `k`, and `rounds k'` has a round `m ≥ k` in its place (`rounds_extend`). A run that is exhaustive stops there, so later rounds change nothing (`searchRounds_append`). Round `k` has no narrowing cut, so round `m` gives the same result (`Refining.searchAt_stable`), and the accumulated answers and flags are equal (`searchRounds_last`). Only the per-round statistics differ, and the capsule doesn't read them.

Not claimed: stability across budgets. A larger budget can turn an undecided capsule into a decided one; whether two decided capsules at different budgets have the same bag is tested only (C2a's `repeated_round`).

### 2.3 The gate is a proof per program

`VarFree` is a proposition, discharged by case analysis on the fuel for each test program. The generator does not emit it yet. A generator that proves `VarFree` for lifted definitions without `free`, or a checked syntactic certificate, would remove the manual step (follow-up). `VarFree` also does not yet imply that an exhaustive run is decided: proving that every answer of a hole-free program reads as ground needs a lemma about normal forms under probes, not done here. The tests show it on every row.

### 2.4 Compromises in the tests

- **Pairs are built by hand** over the runtime's `Pair.L N.L N.L` (rows 4, 5 and the shared extra). Generated products are not connected to the runtime (D28), so the generated `Prod.L` has no search. These rows test the counted capsule and the search, not the lifter's sharing, which D27 and its tests cover. The pair reader `GroundRead (Pair.L α β)` is new and proved sound.
- **A body that takes no supply gets no `Refining` bundle** (`@[logic] def zeroC : N := N.zero` has `zeroC.L : Nat → N.L`). Row 1 assembles the bundle from `zeroC.L` by hand.
- A choice captured from outside the capsule is out of scope (outer links, Q8).

## 3. Next

C2 closes the capsule unit as far as `doc/TASK-C2.md` scopes it. The remaining C units (C3 atoms inside search, C4 parallel search, C5 more theories) are next in the adoption plan. C3 changes the core constraint type and needs Tim's decision first.

## 4. Step C2c: capsules that can't reveal counts, and a count gate on the source

16 December 2026 · brief: `doc/TASK-C2c.md` · review: `doc/REVIEW-55-61.md` (#58–59) · code: `KicsLean/Capsule.lean`, `KicsLean/CapsuleCount.lean`, `Cleap/Meta/CountGate.lean` (new) · tests: `Cleap/Tests/Capsule.lean`, `Cleap/Tests/CapsuleCount.lean`, one pinned line in `Cleap/Tests/Audit.lean`

All three parts are done, the optional one included. The headline results:

> **The ordinary capsule is a set, and the kernel enforces it.** `capsule` now returns a `MemSet`: lists up to having the same members. `MemSet.ofList [0] = MemSet.ofList [0, 0]` is a theorem (`ofList_zero_dup`), so no function on the result, into any type, can tell them apart (`MemSet.observe_dup`). Astra's `visibleSize` no longer elaborates, and its error is pinned (R1), and the capsules of `zero1` and `zero2` are now the same value (R2, `zero_capsules_eq`). The permutation quotient (`Bag`) is kept only as the carrier of `CountedBag`.

> **The count gate reads the source.** A counted capsule needs a `CountGate P`. The command `count_gate q := h` declares one, as `q.countGate`, only when no `free` occurs in `q` or in any tier 1 definition it calls, transitively, used or not. `boolZero` (R3), a query with an unused `free` (R4) and a query whose callee has a `free` (R5) are refused with a message naming the definition. `zero1` is refused too.

> **The kernel can't check a property of the source, so the gate is sealed by an audit of mentions.** Two routes forge a gate without the command, both tested. The `constructor` tactic builds a structure whose constructor is private, from any module. And a gate is a proposition about the compiled program, so a gate of `unused` (`let _x := coin; zero`) type-checks as a gate of `unusedFree` (`let _x := free; zero`, refused by R4): their programs are definitionally equal (found by Fable's review). `#count_gate_audit` lists every declaration of the package that mentions `CountGate` at all and wasn't declared by `count_gate`. The tests pin its output, with one fixture for each route.

> **The provenance invariant works on the examples, but only with a context the generator produces.** On two hand-built programs, the invariant (every choice at a branch site of the sort context) holds for `zero <|> zero`, fails for the `boolZero` shape, and implies the old term-level condition. The same `boolZero` program satisfies it when the context calls its data root a branch site. The invariant is exactly as trustworthy as the link from the context to the source, which is what P1 must supply.

Every theorem depends on at most `propext` and `Quot.sound`; the axioms are pinned. The audit is re-pinned (593 generated declarations, 911 proofs), and `lake test` reports no violations.

### 4.1 Status

| Criterion | Status |
| --- | --- |
| Every check of `doc/CHECKS.md`; axioms pinned; the audit re-pinned | Met: `lake build --wfail`, `lake test`, the five scripts |
| C2c.0, C2c.1: Q1–Q4, R1, R2, R6, R7 | Met. R6 rows 4, 5 and the shared extra are checked on the ground answer list, not through a gate (4.3) |
| C2c.2: G1, R3–R5; the report shows the gate as checked by the generator | Met. The report is `#count_gate q`, not a row of `#logic_capabilities` (4.3) |
| C2c.3 (optional): G2 | Met on two hand-built programs, in the tests |
| `doc/TRACE.md` §31; this section | Met |

| Id | Statement | Where | Axioms |
| --- | --- | --- | --- |
| Q1 | `MemSet.ofList_zero_dup`, `MemSet.ofList_dup`, `MemSet.ofList_eq_iff` (equal iff same members), `MemSet.ext`, `MemSet.observe_dup` | `KicsLean/Capsule.lean` | pQ |
| Q2 | `capsule_mem_iff`, `capsule_isEmpty_iff`, `capsule_decided_agree`, `capsule_undecided_of_not_exhaustive`, `capsule_undecided_of_rounds` over `MemSet`; new: `capsule_decided_eq` (two decided capsules are equal, not just equal in members) | `KicsLean/Capsule.lean` | pQ |
| Q3 | `forget_capsuleCounted`: `(capsuleCounted P g k b).forget = capsule P k b` | `KicsLean/CapsuleCount.lean` | pQ |
| Q4 | `capsuleCounted_stable`, `capsule_stable`, `groundAnswers_stable`, `count_pos_iff`, `size_eq_zero_iff`, `capsuleCounted_count` | `KicsLean/CapsuleCount.lean` | pQ |
| G1 | `narrow_holeFree : N.L.NoVar (Bool.L.narrow i fun _ => N.L.zero)` | `KicsLean/CapsuleCount.lean` | none |
| G2 | `Prov.noVar`, `Provenance.holeFree`, `zeroOrZero_provenance`, `boolZeroShape_not_provenance`, `boolZeroShape_mislabelled` | `Cleap/Tests/CapsuleCount.lean` | at most propext |

| Test | Result |
| --- | --- |
| R1 | `visibleSize` as Astra wrote it is rejected (the argument is not a permutation quotient); with the quotient's own relation named, the kernel asks for `List.Perm` and gets `≈`. Both errors pinned |
| R2 | `zero_capsules_eq`: the set-level capsules of `zero1` and `zero2` are equal; `zero2` counts 2 (`row_zero2`); `zero1` is refused at the gate |
| R3–R5 | Refusals pinned, naming `boolZero`, `unusedFree`, and `pickFree` as the callee of `callsFree`; `boolZero_two` shows `boolZero` has two answers |
| R6 | 1, 2, 1 through gated counted capsules; 2 and 4 (and the shared extra, 2) on the ground answer list |
| R7 | `rows_parallel` unchanged, builds |

### 4.2 Design findings

**D24, M1: the eliminators a client needs.** Every use of the set-level result in the tests needs only membership (`member`, `Mem`) and emptiness. `any` and `all` are cheap to provide and cover what a client would write with a membership test over a known finite candidate list. The one thing a client cannot do is enumerate the members as a list: any `List`-valued eliminator would have to pick an order and a multiplicity, so it does not descend. If a client needs to iterate, the honest interface is a fold whose step is idempotent as well as right-commutative (`f (f b x) x = f b x`), which respects having the same members. Not built: no test needs it. Proposal: add it to D33 only when a client appears.

**D24, M1: equality got stronger.** Under C2a's bags, two decided capsules of one program agreed in members. Under `MemSet`, they are equal (`capsule_decided_eq`). A client may now rewrite with that equality.

**D33, M3–M5, L23 (for the next design round): a source property can't be a kernel-checked property of the compiled program.** `CountGate P` is indexed by the program `P`, and M3 is a property of the source. Two sources with definitionally equal programs share every gate: `transportFixture : CountGate unusedFree.R := unused.countGate` type-checks with no axioms, though `unusedFree` is refused. No count-harmful forgery was found (Fable could not move a gate onto `boolZero`, whose run differs from `zero2`'s at fuel 0), but nothing rules one out. So M3 is enforceable only by an elaborator plus an audit, or by an invariant whose context is tied to the source semantics (below). It changes what P1 must deliver; it blocks nothing here.

**M4: a private constructor doesn't seal a gate.** `structure CountGate … where private mk ::` stops `⟨h⟩`, `{ holeFree := h }` and the name `CountGate.mk` in other modules (tested), but not the `constructor` tactic. A Type-valued token or a gate keyed by a declaration name would not help: privacy is name mangling, not a kernel notion, and the kernel still sees only `P`. The seal is an audit over the compiled environment (`#count_gate_audit`): any declaration outside `KicsLean/CapsuleCount.lean` that mentions `CountGate` or one of its constants, in its type or value, and wasn't declared by `count_gate`. Wrapping the name is itself a mention, so aliases are caught. A gate can also be consumed at another program without naming `CountGate` at all (`capsuleCounted unusedFree.R unused.countGate 4`, found by Codex on PR 66), so the audit also checks every application of a gate-taking library constant: its gate must be one declared by `count_gate`, used at that gate's own program (recorded in `gateProgExt`). And `count_gate q` trusts a bundle named `q.R` only if the generator recorded it (also Codex). Pinned twice: in `Cleap/Tests/CapsuleCount.lean` and in `Cleap/Tests/Audit.lean`, which imports every test module, with fixtures `bypassFixture`, `transportFixture` and `consumeFixture`. The cost: a generic lemma that takes a gate as a hypothesis must live in `KicsLean/CapsuleCount.lean`. Follow-up: make it a rule of `lake exe audit` (`Audit/Main.lean`, outside this step's files) and list it in `doc/CHECKS.md`.

**M4: the count restriction is an interface discipline.** `groundAnswers` and `P.search` are public, and their answer lists have lengths. D33 restricts what the capsule interface shows its clients; it does not hide counts from Lean code that holds `P`.

**M4: where the check runs.** The brief puts the check in the generator. `Cleap/Meta/Lift.lean` was outside this step's files, so the check runs at the first request (`count_gate` or `#count_gate`) and is recorded in `countGateExt`. It reads only skeletons, which never change once declared, so the record is the one the generator would have made. Moving the call into the generator is a one-line change for a later step.

**M3: the walk.** The check enters the skeleton of the query, every constant under `LogicSkel` that it refers to (matchers included), and every constant declared tier 1, transitively. Any other constant it refers to, outside Lean itself, is searched for `Logic.free` through the definitions it uses: Fable's review found that `noncomputable def myFree := Logic.free` called from a logic definition passed otherwise. That query is now refused, naming `myFree` (tested); its generated code also fails the generated-code audit, which needs no `Classical.choice`, a second defence. A recursive call is entered once. A `free` in a matcher is reported as the definition that owns it.

**M5, L23: the provenance invariant once P1 lands.** The statement is easy and its proofs are case analyses, like `HoleFreeRuns` (G2). Two things P1 must provide. First, the sort context must come from the generator, with a theorem tying each root path to the source construct that allocated it (`free` gives `Site.data`, `<|>` gives `Site.branch`): `boolZeroShape_mislabelled` shows that a context written by hand can certify the counterexample. Second, the invariant has to be proved for generated programs by the generator, as `good` is today (E1.3), because a case analysis per query does not scale. With both, the invariant replaces the metaprogram check, the audit and the `count_gate` command. But unless `Γ` is defined by, or proved against, the source semantics (`Cleap/Source`), M5 moves the trust from "the metaprogram scans for `free`" to "the generator emits `Γ`" and does not remove it. The P1 brief should say which of the two it delivers. `∃ Γ, Provenance Γ P` must never be the gate.

**M6: `VarFree` renamed `HoleFreeRuns`.** Kept inside the gate as a field, so every gate still carries the kernel-checked term-level condition. Nothing uses it yet: no theorem about counts needs it. `HoleFree` is an open class, and the instance for the generated `N.L` is written in the tests, so an instance `⟨fun _ => True⟩` would make the condition vacuous. Acceptable while the gate rests on the source check; proposal: the generator derives the instance, with P1.

### 4.3 Choices this brief didn't fix

- **Deviation from R6's letter: programs built by hand have no gate.** Rows 4, 5 and the shared extra are runtime programs over `Pair.L N.L N.L` (generated products still have no bundle, D28). They have no source, so `count_gate` refuses them by construction, and there is no escape hatch. Their counts are checked on `groundAnswers`, the list `capsuleCounted` turns into its bag (`capsuleCounted_count` links the two). The expected values are unchanged.
- **A bundle assembled outside the generator** (`zeroR`, for a query whose lift takes no supply) is gated with `count_gate zeroC for zeroR := h`, accepted only when `zeroR.run` is definitionally the program of `zeroC` (`Cleap.Meta.programOf`). A mismatched bundle is rejected (pinned).
- **Queries with parameters** get one gate for every argument: `count_gate inner := h` declares `inner.countGate : ∀ b, CountGate (inner.R b)`. Sound because the parameters of `q.R` are plain Lean values, which add no logic variable.
- **The capability report is `#count_gate q`** (a deviation). `Cleap/Meta/Capability.lean` belongs to step S3. Trigger: once S3 lands, add a `count` row to `#logic_capabilities` with outcome *checked by the generator*, reading `countGateExt`. `#count_gate` also says when a query has no generated bundle (a failed `@[logic]` still records its skeleton).
- **The provenance invariant lives in the tests**, over the runtime's `N.L`, until P1 gives it a home in the library.
- `groundAnswers` is new and public: the ground answer list of an exhaustive run, from which both capsules are made. It is a list, so it reveals counts, but it is the search's own output (as `P.search` already is), not a capsule result.

Design review: Fable reviewed the step before the pull request (no escalation). Its findings are folded in above: the transport forgery and the audit of mentions, the walk into plain definitions, the report for failed definitions, and the wording on `groundAnswers` and P1.

### 4.4 Next

When P1 lands: the provenance invariant in the library, generated for each query, with its context tied to the source, replacing the source check, the audit and the command (M5). When generated products get a `Refining` bundle (D28): rewrite rows 4, 5 and the shared extra as `@[logic]` queries through `count_gate`. When S3 lands: the `count` row. Whenever the audit driver is next touched: the gate audit as a rule of `lake exe audit`. If the generator is touched: call the source check from it (M4).
