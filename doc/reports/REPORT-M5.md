# Report: step M5 (the acceptance test: a sum of two private numbers, excluded by a cover of its fibre)

22 December 2026 · brief: `doc/TASK-M5.md` (PR 293) · design: `doc/DESIGN.md` D41 (not edited) · new library module: `Cleap/Bridge/M5Fibre.lean` · client: `Cleap/Bridge/M5Client.lean` · tests: `Cleap/Bridge/M5Tests.lean` · trace: `doc/trace/M5.md`

**Status: M5.1 to M5.5 complete. H1 to H4 hold (H1 and H4's witness generated); T1 to T6 pass.**
- **The two questions of the brief.** X1's type can state the fibre of a maximum, as a list of at most two fibres (section 3). The hardest reader to extend was the witness law (section 2).
- **Near the root:** nothing changed in `Keys`, `Connect`, `Lift` or `Capability`.
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M5Tests`.
- **Earlier clients (T5):** no status pin of M2 to M4 changed. Section 4 lists what else moved.

## 1. What the replies say (T1, `sum2` at `lo = 2`)

`sum2`: public `lo`, private `a`, `b`, `lo ≤ a`, `lo ≤ b`, returning `a + b`.

| Request | Status | Reason |
| --- | --- | --- |
| `any` | has a result: 4 (generated) | none |
| 0, 1 | excluded, one piece | every preimage fails guard 1 |
| 2, 3 | excluded, two pieces | see below for 3 |
| 4, 5 | unanswered by a rule: they are results (`coversAtRead`, with the witnesses `(2, 2)` and `(2, 3)`) | none |

The reply for 3:

```
reason: each of the 4 preimages fails a guard (v is the value):
  a from 0 to 1 and b from 3 to 2: guard 1, lo ≤ a, fails (a from 0 to lo - 1)
  a from 2 to 3 and b from 1 to 0: guard 2, lo ≤ b, fails (a from v - lo + 1 to v)
```

The certificate holds the symbolic ends, so it is the same for every `lo ≤ v < lo + lo` (`pieces_ok`). T3 is its instance at `lo = v = 10⁶`. It is proved from the symbolic statement, because the numeral `Val.ofNat (10 ^ 6)` is unary and deciding on it would cost its size.

## 2. Design findings

**F1. The four readers, and which was hardest.**

| Reader | Change | Difficulty |
| --- | --- | --- |
| Graph statement (`GraphGen`) | Two private names pass to the nested existential form of G9.1, stated on numbers | Small: the form existed, only a refusal stood in front of it |
| Value reader (`ValRule`) | A new rule, `fibreCover`; `img?` is untouched | Medium: new certificate, reader and text |
| Fibre reader (`M5Fibre`) | `fibre?`, over the recogniser `sumView?` | The bulk of the mathematics, but self-contained |
| Witness law (`WitnessLaw`) | `lawTwo` beside `lawOne` | **Hardest** |

The witness law was hardest because its completeness statement is about both binders at once. Each guard has to be moved under one binder, so the law must first show that no guard reads both, and then show that the two intervals can be chosen independently. The other readers only need a sound partial answer; this one promises that "nothing found" means "no result".

**F2. A cover exists exactly when the value is excluded (H3), for more than two lower bounds.** `cover?_iff` holds for any number of guards of the form lower bound, upper bound or equation, as long as each has coefficient -1, 0 or 1 along the fibre. The reason is that along a line each guard is a half-line. If no parameter passes them all, either one guard fails everywhere or two of them fail on overlapping halves. So **two pieces are always enough** (`cover?_size`), and the search looks for no more.

**F3. Representation and reconstruction are separate theorems (X2).** `fibre?_represents`: every true preimage is a member. `fibre?_reconstructs`: every member is a true preimage of the result term. Soundness of a cover uses only the first. Exactness (F2) uses the second. The witness uses neither: it comes from the selection law.

**F4. Pieces may overlap.** `sum2U` at 7 with `hi = 3` and `lo = 2` gives pieces 0 to 3 and 4 to 7, but in general a point may lie in both. The check asks that they cover, not that they partition.

**F5. The recogniser of a sum (X7).** `sumView?` returns the terms and the constant of a recognised addition. It has a soundness and a derivation theorem.
- The fibre reader and the two-unknown witness call it. The graph reader and the one-unknown readers keep their own domains.
- Agreement is proved for the witness (`agree_witness`) and the graph (`agree_det`, `agree_graph`), and tested for the one-unknown value reader (`agree_value`). `agree_domains` tabulates who reads what on seven terms. Nobody reads the mutant `Tm.addM`.

**F6. The endpoint theorem (X9).** `two2.exists_iff` now reads `k ≤ h ∧ l ≤ h`. With no lower bound the statement is `↔ True`, "a result exists at every input". `endpoint_mem` carries the membership, and `#logic_neg_table` cites both beside the executable witness.

**F7. Absence for two unknowns needs `freeN`, not `letFree` with `guardJoint`.** `sum2U` at `(3, 2)` has an empty interval. A table with `letFree` and `guardJoint` leaves "any" unanswered; a table with `freeN` certifies absence (`sum2A`). With four guards, adding `freeN` to a table used for value requests made the replies exceed the default recursion depth during elaboration, so the test keeps two tables. I didn't investigate that cost further.

## 3. The fibre of a maximum (X10)

The type states it (`max_fibre`, `max_fibres`, proved both ways):

- **`max y k = v`, `k` public.** At `v = k`, `t` from 0 to `v`. Above `k`, the single point `v`. Below, none. The ends are linear, but the choice between the cases depends on comparing `v` with `k`.
- **`max a b = v`, both private.** Two segments, `(t, v)` and `(v, t)`, each with `t` from 0 to `v`.

So one fibre isn't enough: the reader would return a **list** of fibres, and a cover would cover each. The certificate would need one list of pieces per segment. Nothing in the cover check itself would change.

## 4. T5: what changed in earlier tests

- **Statuses:** unchanged for M2 to M4.
- **Wording (X8, X9):** a reason shows the source's inequality with its values: `lo ≤ y (2 ≤ 0) is false` in place of `2 - 0 ≤ 0 (the sum is 2) is false`. "A result exists at every input" now says why in terms of the endpoint.
- **Axioms:** `negSound` of the M1 to M3 clients, and `outImage_excl`, now use `Quot.sound` beside `propext`: the value library they go through includes the new rule. Both axioms are allowed.
- **Data:** `AtomAt` has a new field `ops`, the operands by position. M4's `t1_reason` states it.
- **Queries that were refused only for having two private unknowns now have a graph.** U2's `twoPriv` and M1's mutant `mutZ` are repinned as positive cases (`mutZ` still shows the wrong graph, as its test wants). E10's and E11's tests used such queries as "outside the readable fragment"; they now return a choice instead, which is still outside, so what they test is unchanged.
- **Rule lists** in messages gained `fibreCover`.

## 5. Choices made, and one disagreement

- **The certificate carries its pieces** (`ValCert.fibreCover pieces`), and the checker recomputes the fibre from the term. The certificate can't therefore claim a wrong fibre.
- **Numbers only with a public input and no shared choice.** The nested form is stated on numbers (`v = a + b` with `v : Nat`) for a request with a public input whose private bindings are all unknowns. A graph with a shared choice, or of a closed request (step G11), keeps its form on values, because `#logic_graph_decide` reads that form.
- **The value's name in a message is `v`**, or `value` if a public input is called `v`.
- **Names come by position** from the graph's record, not by matching (X8).
- **Pieces are searched for as at most two** (F2 shows that is complete in scope). The checker accepts any number.
- **Disagreement:** T1 says "4 and 5 with witnesses". `any` generates one witness, 4. The witness for 5 is supplied by hand to `coversAtRead`; no rule proposes a witness for a requested value.

## 6. Proposals

| # | Proposal |
| --- | --- |
| P1 | A witness for a requested value: where no cover exists, F2's proof gives a parameter that passes every guard. The reply to 5 could then be "a result, with a = 2, b = 3" in place of "no rule applies". |
| P2 | The status line of a generated witness still says "the private unknown's interval" when there are two. Its text is shared with M2 to M4, which T5 fixes, so I left it. A plural needs the number of unknowns in the status. |
| P3 | A list of fibres in the reader, for `max` and for a result by choice, one cover per member (section 3). |
| P4 | Find out why `freeN` with four guards is costly in a value request (F7). |
