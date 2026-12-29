# Step CA34K: no question is paid twice in CA33R's client (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34K (PR 1439), and Tim's request of 29 December, 18:35 UTC. Base `792233c37b65f754441c27bf58c994f6867b4e09`. Report `doc/reports/REPORT-CA34K.md`. New files only, under `agda/clients/CA34K/`, `agda/test/refused/CA34K/` and `agda/ca34k/`, with their lines in `agda/caf3/inventory/CA34K.tsv`. CA31E, CA31R, CA33F, CA33R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Pair and triple questions up to permutation | `Key.key`, `key-is-alike` | refused `OtherMembers` |
| Not chargeable again through advancing the certificate | `Once.with-certificate`, for any way to advance | `at-once` |
| Nor through fallback | The same, for any certificate | `wrong-class` |
| Nor through splitting credit | `Once.parts-pay-the-same`, `charged-once` | `in-parts` |
| A wrong class | `Right.no-repeat` has no premise about classes | `wrong-class` |
| An already derived zero | `Right.answer-not-paid`, `zeros-not-paid` | `without-parallel`; refused `ZeroPaid` |
| A handoff from ordinary rounds | `Right.no-repeat` | `handed-over` |
| If the interface permits a repeat, the specialised theorem and the missing law | `Once.Law`, `Forgets`, `Right.the-law` | `pays-again`, `no-law`; refused `PaysOnce` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34K/{Key,Once,Right,Controls}` | Verified core | None |
| `test/refused/CA34K/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The law is a record beside CA31R's interface.** Rejected: a further argument of CA31R's or CA33R's modules, which would change landed code for one theorem.

**The key is a sorted list,** and its agreement with CA31E's six orders is a theorem. Rejected: a new notion of sameness without a tie to the old one, and a proof by 36 cases for two triples. What doesn't change when neighbours are swapped depends on the key only (`by-key₃`), and this is used for both.

**The theorem is about the list of paid questions, in the order of payment,** for any client. Rejected: only the client from the start, since a client after a refusal or in a later part is just another client.

**The test is asked, not the source of a question.** So rounds, tail and certificate need no separate proofs.

## Left open

That no triple is paid whose number follows from its pairs.
