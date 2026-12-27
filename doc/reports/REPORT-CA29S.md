# Report: step CA29S (when a repeated key does no harm)

27 December 2026 · Claude for Timothy Barbour · Brief [CA29S](../TASK-AGDA-CA29.md) (PR 1148) · Builds on [CA28O](REPORT-CA28O.md) and [CA27B](REPORT-CA27B.md) · Trace [`doc/trace/CA29S.md`](../trace/CA29S.md) · Base `49c4b2cd` · Sources [`agda/clients/CA29S/`](../../agda/clients/CA29S), [`agda/test/refused/CA29S/`](../../agda/test/refused/CA29S), [`agda/ca29s/`](../../agda/ca29s)

## 1. Answer

**A key may be repeated, as long as one path meets every key of the evidence.** CA28O tells an unknown status as "cut" if its user shows a path. CA27B's condition on that path forbids an open key on any side that the path doesn't take, and so it refuses each number that is computed from an earlier draw. The new condition, the witness, asks for less: every open key of the evidence is met by the path somewhere in the sum.

- **`weighed` is covered** for all bounds and targets, at every budget and fuel, and after any decisions. One search gives the whole outcome of the ordinary one. CA28O left all of its unknown replies unknown, and now none is.
- **CA28O's paths are all accepted.**
- **Conflicting choices are refused.** A path has one bit for each key, so it can't need a key to be both.
- **A key hidden by a decision is refused,** unless the path meets it in another number.
- **Little is lost.** If a search is cut with fuel for all keys but one, then a path that asks for all of them exists, and the proof gives it.

The gain is coverage, not time. Handing over the witness costs nothing. Testing a path when the program runs is quadratic in the keys, and for long queries it takes longer than a second search (§5).

I propose no adoption. If the client by name that CA28O and CA29Q recommend is offered, this condition can replace CA27B's in it.

## 2. The theorems

A path is an assignment `e` of bits to keys. `Meets e γ us i` says that the path comes to a choice with key `i` in the sum: in its first number, or behind a value of that number in the rest. `Witness δ e P` says this for each key of the evidence that `δ` leaves open.

| Statement | Supposes | Name |
| --- | --- | --- |
| The guard's tree asks for what the path meets | nothing | `Meet.meets-asks` |
| It asks for nothing else, except keys of the answer behind the guard | nothing | `Meet.asks-meets` |
| **A search that ends has paid for all open keys** | a witness that agrees with the decisions | `Meet.witness-paid` |
| CA27B's condition gives a witness | nothing | `Meet.through-witness` |
| A test decides whether a path is a witness | nothing | `Meet.witness?` |
| **One search gives the ordinary outcome:** answers, order, repetitions, status | a witness for the query that is left after the decisions | `Right.ask-right` |
| With any path, what is told is right | nothing | `Right.ask-tried-right` |
| **A cut search with fuel for all listed keys but one gives a path that asks for them all** | the tree has no other keys | `Exact.cut-path`, `guard-path` |
| **The whole outcome for `weighed`** | nothing | `Weighed.weighed-right` |

The proof for `weighed` has two parts. For any number `x`, the generated `weigh x (x + 1)` has only keys of `x`, and its path meets each key that the path of `x` meets. And taking decisions first gives the same number as computing from `x` with the decisions taken.

## 3. Where it is refused

In `Controls`, checked by Agda:

| Case | Keys to pay | A search ends with | Witness |
| --- | --- | --- | --- |
| `weighed`, x up to 2 | 2 | 2 | The path that always goes on |
| `crossed`: y draws if x is 0, z if it isn't | 3 | **2** | **None, for any path** |
| The same, x decided | 1 | 1 | Yes |
| `bundle`, x up to 2: y goes up to x | 4 | 3 | None, for any path |
| `kept-only`: x is w or nothing, and nothing was chosen. The sum reads x | 1 | **0** | **None that agrees with the decision** |
| `kept-and-read`: the same, and the sum reads w too | 1 | not asked | Yes, before the decision is taken |

For `crossed` and `kept-only` "cut" would be wrong at the fuel in the table. So the brief's words "occurs on a consistent path" need both parts: one path for all keys, and a path that agrees with the decisions. If the decisions are taken first, as the client does, the hidden key leaves the evidence and `kept-only` is accepted.

Three refused files claim a path for `crossed`, a path for the hidden key, and one that takes the other side than the decision. Each has an accepted neighbour.

## 4. What was checked

**166,881 replies of the compiled program** agree with an account in Python, 136,226 of them after decisions. Eleven malformed requests are refused. How often the evidence doesn't know the status, and what is told then with the path that always goes on:

| Query | Unknown | "Cut" here | "Cut" by CA28O | Unknown, and the search ends |
| --- | --- | --- | --- | --- |
| **`weighed`** | 135 | **135** | 0 | 0 |
| **After decisions** | 363 | **363** | 0 | 0 |
| `change`, with and without decisions | 1,245 | 1,245 | 1,245 | 0 |
| `bundle` | 169 | 21 | 21 | 54 |
| After decisions | 903 | 555 | 527 | 48 |
| `crossed` | 23 | 0 | 0 | 15 |
| After decisions | 96 | 65 | 65 | 12 |
| `kept-and-read` and `kept-only`, both | 674 | 674 | 674 | 0 |

**Is the witness more than enough?** For 1,603 queries with a key to pay, the script tries every path, and gives a search fuel for all keys but one. A path is a witness in 1,560 of them, and these are exactly the queries that are cut. In 114 of them it is another path than the one that always goes on, and the user has to name it.

## 5. Work and time

Median milliseconds of seven interleaved rounds after a warm-up, with 4.4 ms for the start of the program:

| Request | With the witness | Path tried | CA28O, stays unknown | Settled by a second search | Ordinary search |
| --- | --- | --- | --- | --- | --- |
| `weighed`, x up to 40, nothing pays, cut | 14.3 | 22.9 | 14.6 | 17.3 | 5.8 |
| x up to 40, one answer, cut on the way | 20.7 | 19.8 | 18.5 | 25.1 | 6.3 |
| **x up to 120, cut** | **182.9** | **571.0** | 177.2 | 193.8 | 27.4 |
| x up to 120, ends | 174.9 | 175.5 | 221.4 | 174.7 | 218.1 |
| `kept-and-read`, cut | | 5.8 | 5.3 | 5.6 | 5.6 |
| `change`, cut | | 5.1 | 5.0 | 5.8 | 7.5 |

- **The witness saves the second search,** which is 3,781 calls in the third line, and adds no work. Only about 11 ms of time are saved, within the spread.
- **Trying a path** walks it once for each key: 7,260 constructors in the third line, exactly as the account says. That took about 390 ms more. For a query like this one, prove the witness or search a second time.
- **The ordinary search is much faster for `weighed`** where it is cut. The 593 MB that all pruned ways allocate come before any search node: the solver looked at two constraints. I take it to be the keys, which `y` repeats at each of its places, but I didn't take that apart.

[`measured.txt`](../../agda/ca29s/measured.txt) has the ranges and allocations, [`recorded.txt`](../../agda/ca29s/recorded.txt) the counts and [`raw.csv`](../../agda/ca29s/raw.csv) every sample. No request was stopped by a limit. I didn't measure live memory: the witness is never looked at, and the test keeps nothing between two keys.

## 6. Limits

- **The witness is sufficient. The converse has a gap,** in `guard-path`: a path may ask for a key only behind the guard, in the answer. Whether a query then has no witness and is cut all the same is open. None of the 1,603 does.
- **The converse supposes that the tree has no other keys** than the evidence. A draw that only the answer reads breaks this.
- **A general rule is proved for the sum of a number and its `weigh`, not for every computed number.** The lemmas for one generated function that reads its number from the front are in `Weighed.Reads`. For any other query the test decides a path that the user names.
- **No path is looked for.** `cut-path` contains one, at the price of a search.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca29s/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29s/run.py check'`: about six minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes as long, and `run.py table agda/ca29s/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 49c4b2cda1e87a60350721feee195a0e01d9600d`: passed.
- `CLEAP_AGDA_BASE=49c4b2cda1e87a60350721feee195a0e01d9600d agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
