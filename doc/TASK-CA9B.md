# CA9B — Which store representations are interchangeable?

24 December 2026 UTC · Assigned to Claude Code · [Parallel work and common checks](STREAMS.md#five-parallel-agda-assignments)

**Find the smallest interface under which a redundant association list and a finite table can replace one another.** Give the client theorem, then break it with one extra observation. Compare a relation, normal forms and a quotient on exactly that interface.

Own `agda/clients/CA9B/`, `agda/test/refused/CA9B/` and `agda/ca9b/` for an isolated executable driver and check. Start from main with landed CA7. Read [the representation investigation](NOTE-REPRESENTATION.md), [the category note §10](NOTE-CATEGORY-THEORY.md) and the [Cubical formalisation of representation independence](https://agda.github.io/cubical/Cubical.Papers.RepresentationIndependence.html). No dependency on CA8 or another new investigation.

## 1. Fix the observable contract

Use a finite key type with decidable equality and a duplicate-free complete enumeration. Use values with at least two distinguishable inhabitants for tests. A small concrete key type with two distinct keys suffices. Specify empty, lookup returning an optional value and update that replaces the observed value at one key and preserves all others. Include repeated updates to one key.

Implement first-match lists with new bindings at the front and a table of optional values. Define both operations independently. Compare tables pointwise in the compatible core. No functional extensionality assumption is needed for the basic client theorem.

## 2. Three treatments of redundancy

| Route | Proof obligation |
| --- | --- |
| Relation | Relate a list and table by lookup at every key. Prove empty states related and each operation preserves observations and successor states. |
| Normal forms | Enumerate the present entries in the fixed key order. Prove lookup preservation, idempotence, uniqueness on the invariant and both round trips at their correct equality levels. |
| Set quotient | In a separate Cubical module identify lists by lookup agreement. Prove the relation and congruence laws, define the induced operations, and compare the quotient with extensional tables under explicit set hypotheses. |

For the quotient, give both comparison maps and inverse laws, or isolate the exact missing lemma with a reduced example. Explain which use of quotient elimination needs a set target. Use the finite enumeration to construct a representative when required. Identify which details of the normal form change under a different enumeration and which observations remain invariant. Avoid assuming arbitrary choice of representatives.

## 3. A client and four controls

Define a small language of finite clients. A lookup result must be able to influence a later update or query. Prove by induction that related starting states produce equal visible results and related final states for every such client. The grammar must prevent inspection of private representations. Instantiate the theorem with two distinct clients, including a read followed by a conditional write.

1. Permuting distinct bindings preserves lookup. Show why permuting duplicates is different.
2. A list holding just `(x,1)` and one with `(x,7)` hidden behind it agree on every lookup. Refute a raw inverse for decoding that forgets this difference.
3. Appending an update behind an existing binding leaves the old value visible. Supply a distinguishing client and a failed preservation law alongside the working update.
4. Extend the interface with raw length or popping the first binding. Give a pair of related inputs the extension distinguishes. Explain which extra information a sound abstraction would need.

## 4. Execution boundary

Compile the explicit lookup and update implementations and run the same client scripts on both, including the faulty update. Use a small independent table of expected outputs. Keep the verified functions in compatible modules. Put any external I/O in the isolated driver. Record generated dependencies, what can be executed without a quotient representative and which part is proof-only. Run the standalone check explicitly since the pilot script checks the client modules but does not run this driver.

## Evidence and decision

Follow the [common checks and handoff](STREAMS.md#five-parallel-agda-assignments) in a separate PR. Write `doc/reports/REPORT-CA9B.md` and `doc/trace/CA9B.md`. Link every verdict to a definition, proof, executable result or precise obstruction. Distinguish formal results from examples and proposed generalisations.

Compare the proof burden for a second client, extra invariants, executable costs and trust assumptions. Recommend the simplest adequate treatment. For a later constraint-store study identify what must be added to preserve joint models, aliasing and hidden variables. Lookup agreement alone cannot establish that result. Do not change the production store.
