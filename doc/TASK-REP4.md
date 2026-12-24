# REP4 — Representation independence for a store with shadowed bindings

24 December 2026 · Claude Code, Lean · Subsequent investigation, unassigned · [Common instructions and base](STREAMS.md#lean-work-after-rep1) · [Integration checks](CHECKS.md)

## Question and boundary

When can a client change the representation of its store without changing its behaviour? Give a constructive Lean answer for two small executable stores and exhibit the first operation that breaks it. This is the redundant-representation study in [the representation note](NOTE-REPRESENTATION.md#proposed-investigation) and [the Yoneda note](NOTE-YONEDA.md#a-store-with-shadowed-bindings). It is a later investigation, independent of REP5. Begin when assigned after the first round. Reuse its evidence where relevant.

Own new `Cleap/Bridge/REP4*.lean` and `Cleap/Tests/REP4*.lean`. Keep this model separate from the runtime. Do not replace `DecisionMap`, infer the semantics of aliasing or add a new typeclass. No Agda dependency. Coordinate only the examples with any later CA9 study.

## Part 1. Determine the map by observations

Use a key type K with decidable equality and an explicit complete duplicate-free list of keys, and values V. Use arbitrary keys for lookup and update proofs. Restrict enumeration assumptions to constructions that consume them. A small concrete instance with two keys suffices for executable tests.

- Store A is a finite list of key-value pairs. First match wins. Update puts a binding in front. Store B is a total table of optional values, with empty everywhere absent and update at one key. A function into `Option V` is adequate. Compare tables pointwise.
- Define R by agreement of lookup at every key. Prove the empty, lookup, same-key update and different-key update laws and closure of R under corresponding updates. Quantify over arbitrary related states including shadows.
- Construct the map A to B by lookup. Prove it is the only map preserving the named observations, pointwise. Expand a table using the supplied enumeration, omitting absent entries. Prove that looking up the expansion recovers every entry. The other round trip gives R on lists. Exhibit unequal lists with the same table and prove no map can invert the original conversion on every raw list for a concrete inhabited instance.
- Define normalisation by that round trip. Prove idempotence and equality of normal forms for equal lookups at a fixed enumeration. Compare two enumerations with opposite orders. State exactly which theorem depends on the order. A relation proof is enough for clients. Compare it with the normal-form route, or a quotient route with a proof that operations respect the relation. Do not select a representative by choice.

## Part 2. Prove a client theorem

Specify a typed finite client language with return, lookup with a continuation that can inspect the answer, and update followed by a client. Give two interpreters over the actual stores. Clients must have no access to raw representations. Prove by induction that on related initial states they return the same value and related final stores. If recording reads, prove agreement on their order as well. State what counts as a legal continuation.

Prove the converse for this observer family by admitting a single lookup client at every key. Thus agreement of the specified experiments characterises R. Avoid a circular definition of R by all clients. Demonstrate reuse on (i) a read-modify-read client that branches on presence and (ii) two updates followed by a read, including coincident keys. Give the same client statement through direct simulation and through the table or normal form, and explain where uniqueness saves a separate route proof.

## Controls and decision

| Control | Required distinction |
| --- | --- |
| Shadow | [(x,1)] and [(x,1),(x,7)] agree through the interface but have different lengths. |
| Wrong update | Appending a new binding behind a live binding fails read-after-write. Include an absent key where that bug would pass. |
| Pop | Removing the first binding exposes 7 on one side and absence on the other. Prove no operation on tables alone implements this pop for all representatives. Distinguish deleting every binding for a key. |
| Order | Reversing the enumeration can change the raw expansion. The two routes must still agree at every key. |
| Edge cases | Test empty, repeated equal writes, overwriting a key twice, an unrelated key and a missing query. |

Compare conversion and update costs on a short and a shadow-heavy input, separately from proof reuse. Return the exact interface, theorem and counterexample, assumptions needed only for expansion, and whether either proof organisation merits use in CLeaP. List the extra observations required before considering a real constraint store, including joint models and aliases. No production migration is part of REP4.
