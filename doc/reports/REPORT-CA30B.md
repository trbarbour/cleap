# Report: step CA30B (is CA29S's witness necessary?)

27 December 2026 · Claude for Timothy Barbour · Brief [CA30B](../TASK-AGDA-CA30.md) (PR 1202) · Builds on [CA29S](REPORT-CA29S.md) · Trace [`doc/trace/CA30B.md`](../trace/CA30B.md) · Base `087b1f36` · Sources [`agda/clients/CA30B/`](../../agda/clients/CA30B), [`agda/test/refused/CA30B/`](../../agda/test/refused/CA30B), [`agda/ca30b/`](../../agda/ca30b)

## 1. Answer

**No, not under the premises of `guard-path`. But for the client it is.** A search can be cut with fuel for all keys but one although no path is a witness. The smallest case I found has three keys. In it the guard reads one of two draws, and the answer has both. A path that pays with one draw then asks for the other one, behind the guard.

- **The gap is exactly that.** The path which such a search gives is a witness, or it pays the target and the answer asks for a key that the guard didn't.
- **For the guard alone the converse holds,** without any premise about keys. A search of the guard without its answer is cut with fuel for all open keys but one if and only if there is a witness. So one search decides whether there is a witness.
- **The client never meets the gap.** Where its evidence doesn't know the status, and the search is cut with fuel for all keys but one, there is a witness. A path that pays is never left out by the solver. So it is walked, cut, and the status is known.

So the witness needs no change for the client. I propose none, and no adoption.

## 2. The theorems

`Passes` says that a path comes to a value in each number of the sum and pays the target exactly. `Behind` says that it does, and that the answer asks for the key. `Full` says that each open key of the evidence is met in the guard or asked for behind it. All statements but the last hold for all decisions before the search.

| Statement | Supposes | Name |
| --- | --- | --- |
| A guard's tree asks for a key if and only if the path meets it, or passes and the rest asks for it | nothing | `Behind.asks-split`; `passes-asks` with CA29S's `meets-asks` |
| **`Full` is enough:** a search that ends has paid for all open keys | nothing | `full-paid`, `full-cuts` |
| **`Full` is needed:** a search that is cut gives such a path | the premises of `guard-path` | `cut-full` |
| **It is a witness, or a key is asked for only behind the guard** | the same | `resolved` |
| It is a witness | also: a path that pays has met what the answer asks for | `cut-witness` |
| The premise about keys holds if the answer has no others | nothing | `guard-covered` |
| **Guard alone: cut if and only if there is a witness** | fuel for all open keys but one | `Guard.alone-witness`, `witness-alone` |
| Whether there is a witness is decided | nothing | `Guard.some-witness?` |
| **Client: a cut that its evidence doesn't know gives a witness** | the premises of `guard-path`, nothing decided | `Seen.unknown-witness` |

The client takes decisions into the query first, so "nothing decided" is what its search sees.

## 3. The cases of the brief

In `Controls`, checked by Agda. Both searches have fuel for all open keys but one:

| Case | Open keys | Search | Guard alone | Witness |
| --- | --- | --- | --- | --- |
| **`both-after`:** x says whether the guard reads u or v, the answer is u and v, 0 is due | 3 | **cut** | **ends** | **none, for any path** |
| The same, 9 is due, so nothing pays | 3 | ends | ends | none |
| `one-after`: the same guard, the answer has what it read | 3 | ends | ends | none |
| `both-after`, v without a key | 2 | cut | cut | yes |
| **`both-after`, x decided for u** | 2 | **cut** | **ends** | none that agrees with the decision |
| **`spare-after`:** the guard's draws exclude each other, and the answer has a draw of its own | 3 | cut | ends | none |

- The first line meets every premise of `guard-path`, and it is a generated query with its arguments, so the point is reachable. The key of x is the repeated key on incompatible branches.
- The last line is the key used only by the answer. It isn't in the evidence, so the premise about keys fails. The search is cut because of a key that isn't counted. The premise can't be dropped.
- CA29S's client says "cut" in the first line, from its evidence.

Two refused files take the first line for a witness, and the last line for covered. Each has an accepted neighbour.

## 4. What was checked

**35,047 replies of the compiled program** agree with an account in Python, 29,690 of them after decisions. Nine malformed requests are refused. For 3,525 queries with an open key the script also tries every path:

| | Queries | Search cut | Guard alone cut | A witness | `Full` for some path |
| --- | --- | --- | --- | --- | --- |
| `both-after` | 330 | yes | yes | yes | yes |
| **`both-after`, the gap** | **104** | **yes** | **no** | **no** | **yes** |
| `both-after` | 228 | no | no | no | no |
| `spare-after` | 144 | yes | yes | yes | yes |
| **`spare-after`, key not in the evidence** | **12** | **yes** | **no** | **no** | **no** |
| `spare-after` | 76 | no | no | no | no |
| The other seven | 1,697 | yes | yes | yes | yes |
| | 934 | no | no | no | no |

The account of the client has 3,724 cases, at four budgets, where it doesn't know the status and the search is cut with that fuel. A path is a witness in all of them. In 143 the answer has a key of its own, and there the theorem says nothing.

## 5. Work and time

Median milliseconds of seven interleaved rounds after a warm-up, with 4.2 ms for the start of the program. The calls of the search are those of the account:

| Query, fuel for all keys but one | Ordinary search, calls; ms | Guard alone, calls; ms | Is there a witness? ms |
| --- | --- | --- | --- |
| `both-after`, two draws up to 40, 0 is due | 1,919; 13.6 | 163; 4.4 | no; 5.0 |
| The same, nothing pays | 163; 4.3 | 163; 4.7 | no; 4.9 |
| `weighed` up to 40 | 1,639; 9.6 | 1,639; 7.5 | yes; 13.3 |
| `weighed` up to 80 | 6,479; 48.9 | 6,479; 45.0 | yes; 121.3 |
| `change`, two draws up to 40 | 38,457; 86.0 | 38,457; 78.6 | yes; 79.6 |

To decide whether there is a witness costs a search, as many calls as the second search that a witness should save. So this is a tool for studies, and not for the client. [`measured.txt`](../../agda/ca30b/measured.txt) has the ranges and allocations, [`recorded.txt`](../../agda/ca30b/recorded.txt) the counts and [`raw.csv`](../../agda/ca30b/raw.csv) every sample. No request was stopped by a limit, and I didn't measure live memory.

## 6. Limits

- **All this is about fuel for all keys but one.** With less fuel a search can be cut, and unknown to the client, without any witness: `crossed` with fuel for one key.
- **That no smaller query than three keys breaks the converse is not proved.**
- **The theorem about the client keeps the premise about keys.** Without it I have no counterexample for the client: the 143 cases all have a witness.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca30b/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30b/run.py check'`: about six minutes, nearly all of it for compiling. `run.py measure 7 <raw.csv>` takes as long, and `run.py table agda/ca30b/raw.csv` prints the recorded times. I recorded the files with the functions of `run.py` on two builds of these sources that I had kept.
- `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de`: passed.
- `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. Times: an Intel Xeon at 2.10 GHz, nothing else of mine running.
