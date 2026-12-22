# Task brief — Lean module boundaries and rebuild dependencies

22 December 2026 · [L25 and L26](ARCHITECTURE.md#11-information-hiding) · [Baseline after #329](https://github.com/trbarbour/cleap/tree/3aea0b0ad02fdec9370bca990d2da30db55eabb8)

## Decision and first assignments

Adopt explicit Lean modules. Start the migration now, from the foundations upwards. Measurements guide the order and reveal toolchain limitations. The decision to hide implementation details stands even where a build still propagates too far.

Start **M1 and M2 together** in the first work stream below. **A1** can proceed independently. These labels are local to this brief. Keep any toolchain upgrade in its own PR. Retain the [existing checks](CHECKS.md), the constructivity policy, the source/runtime separation and the [integration procedure](../CLAUDE.md). This brief specifies future implementation work.

## What depends on what?

An arrow means **the box at its tail depends on the box at its head**. These are dependency roles, not a complete list of Lean imports.

```mermaid
flowchart TD
    Audit["Whole-project audit"] --> A["Program A"]
    Audit --> B["Program B"]
    Audit --> Inventory["Inventory and policy"]
    A --> Generator["Generator"]
    B --> Generator
    Generator --> Contract["Stable representations and laws"]
    Proofs["General proofs"] --> Contract
```

The programs execute the generator during elaboration. The generator need not know its clients. Editing A can cause the audit to run again. B should remain unaffected unless it consumes A, shares its compilation unit or observes a changed environment. Changing the generator can require both programs to be elaborated again. A stable type says little about what code a metaprogram emits.

The audit has two roles here. The global job consumes programs. The small checks called by the generator during elaboration must remain independent of that global job. Preserve this separation from [I9](reports/REPORT-I9.md).

## M. Make interfaces effective

### M1. Check the toolchain and teach the tooling about imports

The project pins Lean 4.25.0. [Lean's environment](https://github.com/leanprover/lean4/blob/v4.25.0/src/Lean/Environment.lean#L2004) rejects a module importing a legacy file. [Lake's import logic](https://github.com/leanprover/lean4/blob/v4.25.0/src/lake/Lake/Build/Module.lean#L281-L349) distinguishes ordinary, meta, unrestricted and legacy dependencies. A legacy client may still observe private changes. Converting just a single provider cannot demonstrate the intended barrier.

Reproduce [I6 F2](reports/REPORT-I6.md) and [the log §3.4](integration/merge-log.md) with a checked-in three-file experiment. B imports A, C imports B. Test an all-legacy chain, a fully converted chain, and a legacy consumer of a converted provider. Include private and re-exported imports. Record the actual headers, toolchain, options and cache mode. Use the same experiment on a candidate stable Lean release if the pin prevents the desired behaviour. Keep a runnable example of any unexplained result.

| Single edit in A | What to check |
| --- | --- |
| Private helper, hidden implementation or theorem proof, in separate trials | Preserve the public statement. Check whether ordinary B and C actually re-elaborate. |
| Public law changed incompatibly | A client relying on it must detect the change. Include a client that only uses a different law. |
| Exposed body changed | A reduction-dependent client must be rechecked. |
| Metaprogram changed with its type fixed | Change a generated result deliberately. The affected client must regenerate and expose the change. |
| Body inspected through privileged access | The inspection must see the new body or fail explicitly. |

Record hashes for each available `.olean`, `.olean.private`, `.olean.server` and `.ir` artifact. Separate modules considered, restored, elaborated, compiled to native code and linked. Compare incremental verdicts and generated outputs with a clean build. If B or C rebuilds unexpectedly, identify the changed input to its trace before attributing the result to Lean.

Update [rebuild-sets.py](../scripts/rebuild-sets.py) before trusting counts on converted files. Its present parser recognises plain import lines. Test the module header, comments, prelude, public and meta imports, combined modifiers and unrestricted imports supported by the pin. Check other import readers, category checks and generated import lists against Lean's interpretation. Never silently drop an unfamiliar edge. Report transitive reach as an estimate separately from observed rebuilds.

### M2. Convert one real dependency chain

Choose a small runtime or source-semantics foundation with no unconverted project prerequisites. Include a provider, an ordinary proof client and a downstream client. Keep the source semantics independent of the runtime. Preserve the lightweight marker used by I9 so introducing a module boundary does not pull the elaborator into the runtime.

1. List the names, equations, reduction behaviour, instances and registrations used by existing clients. Decide which are promised. Keep necessary reductions executable.
2. Convert in dependency order. Add a public client proving the promised law without implementation access. Add a negative test that cannot name a private helper or unfold the hidden body. Check that the failure occurs for the intended reason.
3. Make a private change and an observable change. Apply M1's controls on the real chain. Check the audit, inventory and generated evidence on the combined tree. Inspect compiled consumers as well as proof clients.
4. Record exceptions and migrate the next closed group. If a version change is needed, test the existing project on the new compiler first, including Q16 sharing, declaration inspection and audit fixtures. Review any changed verdict before proceeding.

Avoid a blanket `public import`, `@[expose]` or `import all` conversion. It can preserve precisely the dependencies the migration is intended to remove.

## A. Separate audit inputs from audit machinery

### A1. Remove incidental inventory dependencies

Across the eight implementation PRs #320–#327, seven changed both `Audit/InventoryExamples.lean` and `Cleap/Bridge/AuditAllImports.lean`. Four changed `Audit/Library.lean`. None edited `Audit/Main.lean`, `Cleap/Bridge/AuditAll.lean`, `Cleap/Meta/Audit.lean` or `Cleap/Meta/AuditChecks.lean`. The aggregate had 385 imports at the baseline. These are source edits and import counts. The unchanged checkers can still rebuild.

Reproduce I9's simple library addition. Its predicted set fell from 365 to 34 modules, including 27 test modules reached through `Audit.Registration`, `Audit.Types` and `Audit.Contract`. For each consumer, separate the operation on a supplied environment or policy from the construction of the complete project policy. Give isolated fixtures just the inputs they exercise. Keep the full generator census at the global check, including generators absent from fixture imports.

**Acceptance.** Add an unrelated library module, then a generated example. Check the affected lists, run the complete audit and show which unrelated tests stopped rebuilding. Omit a generator from the fixture imports and its required registration from the record. The global check must still detect the omission. Deliberately remove an inventory entry and require independent discovery to fail the check. Keep generated files reproducible through `lake exe inventory --write`.

### A2. Test loading changing subjects at execution time

[Audit.Main](../Audit/Main.lean) already loads modules with `importModules` but imports the inventory at compile time. Prototype supplying the subject list as data to a compiled checker. Compare with the existing aggregate on the same tree. Account for environment extensions, initialisation, declaration ownership, profiles, cross-module dependencies, fixture exclusions and import order. Keep proof-producing or elaboration-dependent checks in Lean wherever the proposed replacement cannot reproduce them.

Separate local findings from global completeness, consistency and ownership decisions. Before reusing any local result, demonstrate invalidation on a changed transitive assumption, changed policy, checker or toolchain, and a moved or deleted subject. A cache keyed only by a module name or its public signature is inadequate for a body audit. Keep the current whole-project verdict authoritative until the same positive and negative cases agree. A missing body, missing input or failed load must never produce a clean verdict.

## G. Reduce unnecessary generator dependencies

Use [P22](reports/REPORT-P22.md) as a baseline. Its estimated sets for `CaseTree`, `Lift` and `PairTarget` were 435, 433 and 183 modules respectively, with a union of 469 out of 668. They overlap. Use actual groups of edits as well as isolated edits when estimating the benefit of a split.

| Candidate | First change to investigate | Evidence of a useful boundary |
| --- | --- | --- |
| `CaseTree`, `Plan`, `Lift` | Separate stable occurrence, origin and supply data from recovery algorithms and mutable elaboration state. | An independent reader can import the data without the builder. A recovery edit leaves the reader's general proofs alone. |
| `Lift` and evidence generators | Classify mandatory checks and optional proof producers. Move an optional producer behind an explicit client import where safe. | A client that never invokes the producer avoids its implementation. Existing mandatory checks still reject faulty programs. |
| `Cleap.Meta.Audit` | Hide memo representation behind operations. | A changed memo layout leaves ordinary clients untouched. Shared and reference walks still agree on every root. |
| Umbrella imports, diagnostics and tests | Replace one broad internal import, move one shared fixture out of a test suite or isolate rendering from typed reasons. | Editing an unrelated test or renderer leaves the semantic proof untouched. Test actual messages separately. |

Start with the candidate that removes a real dependency on a frequent edit. Check generated names, sharing, supplies, rollback and audit coverage before moving generator code. Do not fuse the independent validator with the writer for the sake of a smaller build.

## Completion record

For each implementation PR, record the base and head, the changed contract, an edit expected to propagate, one expected to stop, observed modules and critical path, and any justified exception. Use the same runner class and cache conditions for timing comparisons. Report queue delay separately. Include the commands and negative cases in the step's trace under `doc/trace/`.

Turn demonstrated boundaries into small regression checks, for example an import prohibition from the generator to the inventory and a public client that cannot unfold a hidden implementation. Test each check by deliberately breaking the boundary once. Keep elapsed times as measurements rather than brittle pass thresholds. Report remaining legacy consumers and privileged imports so the next conversion can start from known prerequisites.
