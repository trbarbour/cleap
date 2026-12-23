# CA1 — Test Cubical Agda as a host for KiCS

23 December 2026 · Task for Claude Code · [Work streams and later milestones](STREAMS.md) · [CA0](TASK-CA0.md)

Investigate whether a small executable KiCS transformation can benefit from computational univalence. Use the Lean [design](DESIGN.md) and [principles](ARCHITECTURE.md) for semantics and counterexamples. Choose the simplest Agda design that meets them. Keep the pilot under `agda/`. Do not port the Lean codebase or build a common compiler.

## Compare two routes

* **Compatible core.** Write the executable fragment in safe, cubical-compatible Agda and import it into a full Cubical development. Record the precise flags accepted by the pinned compiler.
* **Full Cubical.** Attempt the same small fragment directly in full Cubical Agda. Check what can be type-checked, normalised and compiled on the chosen backend. Record any need for erased or restricted modes separately. Keep the original full Cubical test and its verdict.

Pin the compiler, library and backend versions. Verify safe checking from a clean environment. Keep postulates, assumed univalence, unchecked termination and replacement implementations out of the verified fragment. Identify any external test driver and its trust boundary. Treat an unsupported operation as a finding. Never silently change the question to whether ordinary Agda alone works.

## Smallest useful experiment

1. Reflect an ordinary declaration over naturals or a small two-constructor type. Recover its clauses and generate one lifted datatype and one function. Show the generated declarations in a readable form. Check that they pass positivity and termination checking. Include a structurally recursive example and a negative fixture for an unsupported input.
2. Inspect whether a shared binding survives elaboration. Compare one let-bound coin used twice with two fresh occurrences. Show where the transformation can determine identity and demand. If reflection has lost the distinction, preserve the smallest counterexample and identify an earlier capture point. Label hand-written runtime experiments separately from generated behaviour.
3. Execute a closed example with bounded search and compare it with an independently stated expectation. Record normalisation and actual compiled execution separately. Demonstrate that a fuel cut cannot be reported as proof of absence.
4. Construct an equivalence between two small representations, for example a binary choice tag and a two-element index. Use Cubical univalence to transport a client property such as correct selection of the left branch. Check the transported value on both tags and prove agreement with direct conversion. Compare proof effort and reduction behaviour with an explicit equivalence. State exactly what univalence contributed. Do not assume that equal answer sets imply equivalent derivation types.

## Behavioural contract for the study

Use a coin yielding 0 or 1. Compare multisets of successful derivations at sufficient budget, ignoring scheduling order and repeated visits due solely to fuel rounds. Addition demands both arguments. Observing a pair demands both fields.

| Example | Expected observations |
| --- | --- |
| `coin` | 0, 1 |
| `let x = coin in x + x` | 0, 2 |
| `coin + coin` | 0, 1, 1, 2 |
| `(λ _ → 1) coin` | 1 once |
| `(λ _ → 1) failure` | 1 once |
| `let x = coin in (x,x)` | (0,0), (1,1) |

CA1 probes the shared and fresh cases and at least one executable example. Record the status of every row as generated, handwritten, inspection only or outstanding. CA2–CA4 cover the complete matrix and its proof. Avoid expanding the pilot to finish those steps.

## Review point

Deliver reproducible sources, commands and tests plus `doc/reports/REPORT-CA1.md` and `doc/trace/CA1.md`. Compare each route on safe checking, reflection, preservation of sharing, compilation, execution and univalence. Separate observed results from hypotheses. Recommend a route, a narrower experiment or stopping. Record any benefit to Lean and the smallest decision needed from Tim before CA2.
