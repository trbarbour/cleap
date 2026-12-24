# CA7 — Which Cubical interfaces can an executable CLeaP client use?

24 December 2026 UTC · Task for Claude Code · [Streams](STREAMS.md) · [Architecture §3](ARCHITECTURE.md#3-decide-what-equality-a-client-can-observe)

**Recommend a configuration for CA8.** Find out how much Cubical reasoning can accompany an operation through a public interface into a separate compiled Agda client. A precise failure, with the best working alternative, answers the question.

## Ownership and boundary

Claude Code owns this experiment under `agda/`, `doc/reports/REPORT-CA7.md` and `doc/trace/CA7.md`. Start from current main in a separate worktree. Record the base SHA, exact tested revision or code commit, tools and commands in the handoff. [CU0](TASK-CU0.md) may proceed concurrently. Neither task needs the other's result.

Read [CA1](reports/REPORT-CA1.md), [CA5](reports/REPORT-CA5.md), [CA6](reports/REPORT-CA6.md) and the [review](REVIEW-CA5-CA6.md). Retain the existing [pin](../agda/toolchain.nix) and [check](../agda/scripts/check.sh). CA1 already ran the same core with three flag settings. Its route copies remove the univalence clients before compilation. Repeating that check cannot answer the new question.

## One operation, three consumers

1. Define a small safe executable interface for a two-way choice, with two encodings and explicit conversions. Reuse the substance of `Univalence.Selection` or the labelled test in `Orders`. Give the two sides independent observations. Require the forward conversion to preserve the specified branch. Include a second, swapped equivalence that remains invertible but violates this law.
2. In full Cubical Agda relate the exact executable map to transport along the chosen equivalence, on a variable input. Prove the branch law separately. Use the library computation theorem where appropriate. Exhibit a closed reduction and an open equation. Identify which goals need a lemma. This small probe establishes feasibility of the interface. CA8 will test a substantive CLeaP proof.
3. Make a separate client import the interface, use the operation on an input supplied at runtime and use the exported theorem to discharge a further checked obligation where allowed. Try packaging the proof in an erased field and try the separate proof-module route. Distinguish a client that can only call the function from one that can also use the law. No copied operation or locally reproved substitute counts as importing it.

Keep I/O in a minimal external driver. Feed both tags to one binary in separate runs, plus a mixed sequence. Compare with an independent truth table. Record how the input reached the executable and which module provided the operation. Check the generated Haskell or the backend's dependency output for evidence of what survived erasure. State the limits of this inspection.

## Matrix to run

| Route | Question |
| --- | --- |
| Compatible core imported into full Cubical proofs | Can the executable and proof clients share the exact same definition? Which dependency in the reverse direction fails? |
| Erased Cubical with explicit erasure as required by the pin | Can a client consume the full theorem in an erased position while retaining the map as runtime data? Separate import restrictions, library compatibility and use restrictions. |
| Full Cubical as the executable entry point | What type-checks and reduces? Capture the pinned backend's exact verdict, including a control with no use of univalence. |
| Additional modes supported by a tested compiler | Inspect compiler help and versioned documentation. If available, distinguish a mode without Glue from the compatible core. Record unavailable flags once. |

Start with Agda 2.8.0.2, cubical 0.9 and GHC 9.12.4. Compare a newer stable toolchain in an isolated, reproducibly pinned environment if available, especially where the mode or import rules changed. Record any unavailable dependency and leave that cell untested. Keep experimental comparisons separate from the default CI pin. Match flags to each release. A newer manual alone establishes no result on the baseline.

For each cell record flags per module, import direction, safe checking, reduction by reflexivity, propositional agreement, code generation, linking and observed execution. Mark a later stage unreachable after an earlier refusal. Retain the first diagnostic and a short reproducer. Compare like stages across routes.

## Controls and completion

* Require the correct conversion to pass. Show that swapping still passes the inverse checks and fails the independent branch law. Run the swapped map on the same input to demonstrate the observable difference.
* In the erased route, attempt to use erased evidence to choose a runtime bit. Check the intended refusal alongside a working runtime choice using explicit maps. Separately test runtime use of transport along univalence. Avoid a false success caused by an import error or an unused definition.
* Include a negative client with the wrong theorem or wrong operation. Confirm that removing the required proof breaks the checked use even when the standalone operation still compiles.
* Use safe checking and warnings as errors for verified modules. No postulates there, unchecked termination, replacement implementations or assumed rewrite rules. List the driver, backend and compiler trust separately.
* Integrate reproducible pinned probes into `agda/scripts/check.sh` from a clean checkout. Keep mode-specific fixtures isolated from the bulk flag substitution. Preserve the independent source boundary, faulty generator, prior refusals and output checks. Keep inputs under `agda/` and use the [existing CI routing](CHECKS.md).

Supply the matrix, fixture paths, commands, actual outputs, check duration and remaining uncertainty in the report. Record alternatives and refusals in the trace. In the PR link the tested head and CI result. Recommend the simplest route that satisfies the client, describe any need to split proofs from executables, and state a concrete CA8 acceptance test. If all combined interfaces fail, specify exactly what the separate proof route still guarantees.

Leave production adoption, changes of pin, general compilation, performance benchmarking and upstream contact for separate decisions.
