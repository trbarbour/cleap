# Report: step CA18A (which derivation each delivered answer is)

25 December 2026 · Claude for Timothy Barbour · Brief [CA18A](../TASK-AGDA-CA18.md#ca18a) · Trace [`doc/trace/CA18A.md`](../trace/CA18A.md) · Base `e246aad5c507151036597e348246ab60e8d795b5` · Sources [`agda/clients/CA18A/`](../../agda/clients/CA18A), [`agda/test/refused/CA18A/`](../../agda/test/refused/CA18A)

## 1. Answer

**Yes: each answer of the search by rounds is exactly the derivation that its certificate names.** Take any session that begins with `by-rounds first t`, and any requests. At place n of the answers, the certificate's own reader gives the derivation at place n of CA17A's sorted list. This is proved for every tree, first limit and list of requests, also when the search is cut.

**So a place has one derivation for good.** Asking in other portions, or asking for more later, never changes which derivation an answer at a given place is.

**Across two requests, the session alone isn't enough.** One must also keep which derivation of the whole tree each one is that is left in the session. The landed account gives this. Two different trees can leave the same session, and the next answer is then one branch deeper in one of them.

## 2. What is proved

`in-order first t` is CA17A's list: all derivations of `t`, sorted stably by the larger of `first` and the price. `xs ‼ n` is the element at place n, if there is one. Names are in `CA18A.Occurrences`.

| Statement, for every tree, first limit and list of requests | Name |
| --- | --- |
| The derivations that the certificate reads, in the order of the answers, are a beginning of `in-order` | `occurrences` |
| At each position m: `in-order ‼ place m ≡ just (v , read m)` | `named` |
| The same for `CA11J.RoundsCertified.reads`, with the linked source program | `certified` |
| By projection: the word of the branches, and the value | `certified-word`, `certified-value` |
| For the derivation in the source program, which is what `founded` gives a client | `certified-source` |
| Equal places in two sessions with different requests: the same derivation | `same-place` |
| When the state is `exhausted`: the whole list | `all-occurrences` |
| Two lists of requests, one after the other: the second page goes on where the first ends | `pages`, `named-on` |
| Reading the second page through what was left is the same as reading all in one | `as-one` |

The equality is of a value together with its derivation, so it is stronger than the equality of words that the brief asks for. Nothing is said about equality of the certificates themselves.

## 3. How it is proved

CA17A already has the order, also with every answer marked by its branches. That is as the planning digest says, and I checked it. What was missing is whose marks they are. So the order isn't proved again.

1. **Two runs side by side** (`Labels`). One is the search on the tree, with an observer that says something of each derivation behind the current state. The other is the same search on the marked tree. The relation `Follows` says that the second is the first with the observations as marks. Each transition keeps it, if the observer goes through CA14G's own account of that transition.
2. **Requests** (`Session`). The same for any requests from any state, and for `CA11J.Rounds.serve`. This gives the marks as the words of what the certificate reads.
3. **From words to derivations** (`Occurrences`). Two derivations with the same word are the same (CA17A's `word-once`), so the equality of marks is an equality of derivations.

## 4. What the interface hides

Two definitions behind the certificate are private, and the proof has to name both:

| Private name | What it does | Why it is needed |
| --- | --- | --- |
| `CA14G.Demand.∈-onto` | Says which position goes where when held answers are handed over | Needs its own induction, over any list that is held |
| `CA11J.RoundsCertified.pairs` | Requests as CA14G has them | Stands inside `accounted` |

The brief allowed a private refinement for such a case. That would prove the theorem of a copy, and not of the actual `reads`. Instead, a macro of about 30 lines (`CA18A.Hidden`) takes the two names out of the public definitions that use them. Agda checks what it returns against written types, and the equations by computation, so nothing is trusted beyond what other core modules already use. If a private name changes, this file fails with a message that says so. I tried that on a copy.

**Proposal for the owners of CA14G and CA11J:** make the two names public. Then the macro can go. CA17A asked the same for `pairs`.

## 5. What has to be kept between two requests

- **The first limit and the number of answers given so far.** They fix the list, and the place where the next page begins.
- **The reader of what is left** (`read-left`, the right side of `accounted`). It says of each derivation in the remaining session which one it is in the whole tree.

The session holds subtrees and the decided keys on their paths, but not the branches at keys that were met again. In `Controls`, `short` and `long` leave the same session (`one-session`), and the next answer has the word `true` in one and `true, true` in the other (`two-readings`).

## 6. Controls

All are closed and hold by computing the certificate itself.

| Case asked for | Name | What it shows |
| --- | --- | --- |
| No demand | `zero-demand` | An empty page, and the next one starts at the beginning |
| Tied prices below the first limit | `tied` | Prices 2, 2, 1: tree order with limit 2, the cheap one first with limit 1 |
| Equal answers split across pages | `one-each` | 7 and 7, with different words |
| An empty round between | `empty-round` | Prices 1 and 3: the round with limit 2 gives nothing |
| A cut | `stopped` | The quota ends inside a round, and the next page has the rest |

**Two equal answers exchanged.** On CA11J's program `draws`, the second and the fourth answer are both (2, 0). `exchanged` swaps them in the certificate. All four fields of CA10A's interface still hold, for any certificate and any such exchange, and the values are the same. The new statement fails (`refuted`).

**Three refused files, each with an accepted twin:** `Exchanged` (the exchanged certificate reads the honest derivation), `FromTheStart` (the second page counted from place 0, where the values agree) and `WrongTree` (a session read in the other tree).

## 7. Limits

- Finite trees, steps of one, and sessions that begin with `by-rounds`. `CA11J.Rounds` leaves its constructor public, and nothing is said of a session that a client makes up.
- A client that has only the `Answers` record can't see the place. It needs `certified-source`, which speaks about this search. I don't propose a new field: other searches have another order.
- `CA10A.Provider.Follows` can also tell an exchanged certificate, if one already trusts the provider's reader. This step is what justifies that reader.
- The statement is about proofs, not about running code. No answer carries its place or word at run time. A client that wants the word can search the marked tree.
- Nothing was measured, and there is no compiled program.

## 8. Recommendation

1. The documentation of the search by rounds may now promise a stable origin: the answer at a given place is one derivation, across pages, for a fixed first limit.
2. A page mark needs the first limit and the number of answers given.
3. Make the two private names public when their owners next change those files.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca18a/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base e246aad5c507151036597e348246ab60e8d795b5`
- `CLEAP_AGDA_BASE=e246aad5c507151036597e348246ab60e8d795b5 agda/scripts/check.sh`

The first two passed on this base. The third runs all eight parts, and CI runs the same parts on every head of the pull request.
