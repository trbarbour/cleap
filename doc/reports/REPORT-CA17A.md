# Report: step CA17A (the order in which the hybrid search gives its answers)

25 December 2026 · Claude for Timothy Barbour · Brief [CA17A](../TASK-AGDA-ROUNDS.md#ca17a) · Trace [`doc/trace/CA17A.md`](../trace/CA17A.md) · Started from `8aa4ec4`, submitted on `5d6c4c0` · Sources [`agda/clients/CA17A/`](../../agda/clients/CA17A), [`agda/test/refused/CA17A/`](../../agda/test/refused/CA17A), [`agda/ca17a/`](../../agda/ca17a)

## 1. Answer

**The review's conjecture is true, and proved.** With first limit b and steps of one, the hybrid search returns the depth-first answers sorted by max(b, price), and answers with the same key stay from left to right. This holds for every finite tree and any earlier decisions.

**It also holds for a client that stops partway through a round.** Whatever was asked for, the client has a beginning of that one sorted list. The brief asked only what such a proof would need.

**The order belongs to the first limit.** A client that has received answers must not continue with another first limit, since the first answer itself can differ. The smallest such tree has prices 2, 2, 1 from left to right: limit 1 starts with the third answer, limit 2 with the first.

## 2. The contract

The price of an answer is the number of open choices on its path. A choice whose key is already decided costs nothing. `successes δ t` lists all derivations from left to right, each with its value. `need δ t` is the fuel that is enough for the whole tree.

| Statement, for every δ and t | Name in `agda/clients/CA17A` |
| --- | --- |
| After m further rounds from limit b: the derivations of price at most b + m, sorted stably by max(b, price) | `Order.unit-order` |
| The same with all derivations, when `need δ t` ≤ b + m. This is the conjecture | `Order.whole-order` |
| From limit 0: cheapest first, and equal prices from left to right | `Order.cheapest-first` |
| From a limit of at least `need δ t`: the depth-first order | `Order.one-high-limit` |
| For any increasing limits: sorted by the first limit that reaches the price | `Order.order` |
| These derivations carry the values that `Keep`'s rounds return, and `Again`'s | `Order.returned-values`, `returned-values′` |
| After any list of requests (answers wanted, transitions allowed): what was given is a beginning of the sorted list | `Prefix.unit-prefix`; any growth of the limit: `Prefix.prefix` |
| It is the whole list when nothing is held or left | `Prefix.unit-complete` |
| With each answer marked by its branches: the machine gives the same values, and the marks are a beginning of the marks of the sorted derivations | `Words.unmarked`, `Words.marked-prefix` |
| The same for the search that clients name, `CA11J.Rounds`: what `serve` gave is a beginning of the sorted list, and all of it when the state is `exhausted` | `Served.served-prefix`, `served-complete` |
| Two derivations with the same branches are the same | `Words.word-once` |

"Sorted stably" is itself checked: `Sorting.sort-ordered`, `sort-class` (each key's elements in their old order) and `only-one` (these two properties leave one list).

## 3. Why equal answers can't hide an exchange

The landed theorems say that each round has the right bag of derivations. A bag says nothing about order, and two equal values could change places unseen. Two arguments close this gap.

- **The positions of a round are read in list order.** Each position has a derivation, by CA14G's own proof `band-prices`. `Order.band-reads` proves that the list of these derivations is the depth-first list with other prices left out.
- **The machine can't look at values.** `Words` marks each answer with its branches and proves that the machine makes the same transitions on the marked tree. So its real output, stopped anywhere, names every occurrence.

## 4. What a partial request needed

One invariant: the answers held, then those of the current round, then those of each later round. `Prefix.line` writes this list down. A transition doesn't change it, and opening a new round only uses one of the later rounds. So the list that begins at the root is always what was given, followed by what remains. No fact about the client's requests is needed.

## 5. Tests

**Enumeration.** `agda/ca17a/enumerate.py` is written from the rules in the review, without its code, and compares words. It reproduces the review's figures.

| Quantity | Count |
| --- | ---: |
| Runs (885 trees, nine starting decisions, first limits 0 to 2) | 23,895 |
| Successful positions | 24,246 |
| Runs in another order than depth first | 256 |
| Runs against the rule | 0 |
| Runs with work left after the last success | 2,412 |
| Pauses at which the client had no beginning of the list | 0 |

Another 20,000 drawn trees of height up to 7, also with larger steps, gave 10,692 orders other than depth first, and none against the rule at any pause.

**Two wrong machines in the enumeration.** Opening the waiting choices in reverse is noticed in 256 runs by the words and in only 176 by the values. Exchanging the two sides of a choice: 1,888 and 960.

**Closed cases in `Controls`, by `refl`:** the tree of prices 2, 2, 1 at limits 0, 1 and 2; a larger step that puts two prices in one round; a decided root at price 0; a decided choice above an open one; equal values of different prices; equal values of equal price; failures; a client stopped inside a round; and a client that has every answer while the search still has a choice waiting.

**A wrong machine in Agda.** `Controls.Reversed` opens a round in reverse. On two equal answers its values pass (`right-values`) and its words fail (`wrong-words`).

**Four refused files, each with an accepted twin:**

| File | What Agda refuses |
| --- | --- |
| `DepthFirst` | That a run from limit 1 starts like depth first |
| `Exchanged` | That the reversed machine gives the same words |
| `LowLimit` | The depth-first order from a limit that isn't enough |
| `NotOver` | That a client has everything while a choice waits |

## 6. Limits

- Finite trees, and limits that only rise. Nothing is said of infinite searches or of time and memory.
- `Served` speaks of sessions that begin with `by-rounds`. `CA11J.Rounds` leaves its constructor public, and nothing is said of a session that a client makes up.
- Having every answer isn't the same as knowing that there are no more. In 2,412 of the runs work was left after the last answer, so a client needs the status.
- `unit-prefix` doesn't say how long the beginning is. CA14G's `ask-is` and `in-reach` do.

## 7. Recommendation

1. **State the order in the documentation of the search by rounds:** sorted by max(first limit, price), ties from left to right, for partial results too.
2. **Fix the first limit when a session begins.** Going on within a session is safe. Starting again with another first limit isn't a continuation.
3. **Keep this search apart from the engines that promise the depth-first order.** The two orders agree in general only if the first limit is enough for the whole tree.
4. No change to shared code follows from this study.

## 8. Reproducing this

- `python3 agda/ca17a/enumerate.py`, and `python3 agda/ca17a/enumerate.py deeper`. Seconds each.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca17a/roots.txt)`.
- The inventory: `python3 agda/caf3/gate.py inventory --base 5d6c4c0`.
- The study's whole check: `CLEAP_AGDA_BASE=8aa4ec432e3293efcbafcf96b9b49d281f0ff539 agda/scripts/check.sh`. All eight parts passed on this base, each run by itself. `Served` was added on `5d6c4c0`, after `CA11J.Rounds` had landed. CI runs the whole check there.
