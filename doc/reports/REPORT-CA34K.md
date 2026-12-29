# Report: step CA34K (no question is paid twice in CA33R's client)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34K in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33R](REPORT-CA33R.md), [CA33F](REPORT-CA33F.md) and [CA31E](REPORT-CA31E.md) · Trace [`doc/trace/CA34K.md`](../trace/CA34K.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34K/`](../../agda/clients/CA34K), [`agda/test/refused/CA34K/`](../../agda/test/refused/CA34K), [`agda/ca34k/`](../../agda/ca34k)

## 1. Answer

**CA33R's client pays for each question at most once, in whatever order its members are named** (`no-repeat`). This closes the gap that CA33R's report left open. It holds for all classes, right or wrong, for all rounds, checkpoints and parts, and from any client on.

**What was paid is never worth a solve again** (`not-chargeable`), whether a round, the tail or the certificate asks. An answer that is in the ledger without payment, such as a pair known to be empty, isn't paid either (`answer-not-paid`, `zeros-not-paid`).

**The generic interface does permit a repeat.** Nothing in it connects the test "is this worth a solve" with what a solve writes. A client with a ledger that forgets pays for one question again and again (`pays-again`). The missing law is short, and with it the theorem holds for every client of CA31R, with any certificate beside it.

Nothing in CA33R has to change.

## 2. The missing law

There is a sign in the ledger for a question that was solved, and:

1. After a solve its question has the sign.
2. Each later solve keeps the signs.
3. A question like one with the sign isn't worth a solve.

| Client | Sign | Alike |
| --- | --- | --- |
| CA33F's (`the-law`) | For a pair, that both cells are exact. For a triple, that it is stored | The same members |
| Any client with a certificate (`with-certificate`) | The same, the certificate isn't looked at | As before |

**That is why advancing or refusing a certificate can't lead to a repeat.** A certificate can propose questions, and it can stop the client. But each proposal passes the client's own test, and a certificate can only make this test stricter.

## 3. One key for a question

`key` is the sorted list of the members. A pair gives two and a triple three, also if a member is named twice, so they never have the same key. Two questions have the same key just when they are alike in CA31E's sense, which lists the two and the six orders (`key-is-alike`).

What the ledger says of a triple depends on its key only (`stored-by-key`).

## 4. What is proved

| Statement | Name |
| --- | --- |
| The same key just for the same members in some order | `key-is-alike` |
| **With the law no two paid questions are alike,** for every client of CA31R | `WithLaw.paid-once`, `charged-once` |
| What has the sign is never paid again, and isn't worth a solve | `never-paid`, `not-worth` |
| Parts pay together what one part with the same sum pays, with the credit that was left over | `parts-pay-the-same`, `charged-is` |
| Any certificate keeps the law | `with-certificate` |
| Without the law a client can pay again, and that client has no such law | `pays-again`, `no-law` |
| CA33F's client has the law | `the-law` |
| **CA33R's client never repeats a question** | `no-repeat`, `no-repeat-from`, `blocks-pay-once` |
| Pairs known to be empty aren't paid | `zeros-not-paid` |

## 5. Closed cases

The controls list the paid questions of whole runs, each by its members.

| Case | Paid | Name |
| --- | --- | --- |
| CA33D's six planes, 35 solves given | 15 pairs and 6 triples, each once | `at-once` |
| The same in six parts, one of them 0 | The same list | `in-parts` |
| **One plane in a wrong class** | The same list, though the certificate is refused | `wrong-class` |
| **The four pairs of parallel planes known to be empty,** named in any order | The 17 others | `without-parallel` |
| **CA33R's five blocks:** the rounds and the tail end after 13 solves, then the certificate asks | The 13, and one triple | `handed-over` |

**Refused:** one payment for two solves of the client that forgets (`PaysOnce`), the key of a pair for a triple with a repetition (`OtherMembers`), and 17 payments without the zeros (`ZeroPaid`). Each has a passing neighbour. Thirteen faults planted in `Key.agda`, `Once.agda` and `Right.agda` were each refused by a proof.

## 6. Limits

- **A pair and a triple that names a member twice are different questions** here, though they have the same answer. No round, tail or certificate names a member twice, but this isn't proved.
- **A triple whose number follows from the pairs** isn't covered as such. A round and the certificate turn it down by their test. For the tail this is a matter of which triples it lists.
- **Nothing runs here,** so there are no times.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34k/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 792233c3…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin.

## 8. Recommendation

1. **Give the law with each new ledger or test,** as `Law`. It is three short lemmas, and the rest follows.
2. **Use `with-certificate` for CA34S.** Its client with other choices of the tail needs only the law for its own test.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
