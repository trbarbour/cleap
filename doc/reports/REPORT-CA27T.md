# Report: step CA27T (as few counted probes as there can be)

27 December 2026 · Claude for Timothy Barbour · Brief CA27T in `doc/TASK-AGDA-CA27.md` (PR 1016) · Trace [`doc/trace/CA27T.md`](../trace/CA27T.md) · Base `9e3eaad5a7ef53c7737cf9a1fcf0f4df122362ca` · Sources [`agda/clients/CA27T/`](../../agda/clients/CA27T), [`agda/ca27t/`](../../agda/ca27t), [`agda/test/refused/CA27T/`](../../agda/test/refused/CA27T)

## 1. Answer

A saved search gives its k-th answer at some transition e, or not within L transitions. A probe asks for k answers with a quota, and tells how many came. For 1 ≤ k ≤ L the exact numbers of probes in the worst case are:

| What is asked of the caller | Probes | At L = 7, k = 1 |
| --- | --- | --- |
| It finds e, or says that there is none | ⌈log₂(L − k + 2)⌉ | **3** |
| The same, and one probe is enough if there is none | 1 + ⌈log₂(L − k + 1)⌉ | **4** |

Both are proved from both sides: `Exact.enough` with `only-then`, and `absent-first-enough` with `absent-first-not-enough`. The callers are right on every session of either store. The searches that need the probes are real ones, in the same store.

CA26I's `locate` makes up to 1 + ⌈log₂ L⌉. For k = 1 `balanced` saves at most one probe of these, and for larger k more, since `locate` doesn't use that e is k or later. The price is paid when there is no answer: 3 probes at L = 7 where `locate` makes 1.

## 2. The callers

There are L − k + 2 cases: e is k, k + 1, … or L, or there is none. `balanced` treats "none" as the place L + 1 and halves with CA26I's `halve`. It never asks for more than L (`quotas-within`). `absent-first` asks for L first, and then L − k + 1 cases are left. With k = 0 neither makes a probe. With k > L `balanced` makes none, and `absent-first` still makes its first one.

## 3. The lower bound

- **The searches.** For c = 0, …, L − k there is one with k − 1 answers at once, c silent transitions and the k-th answer. For c = L − k + 1 that answer doesn't come. CA26J makes each a place of a real search, all with one stored number (`Family.candidate`, `same-number`).
- **One probe splits them at one point** (`Family.splits`): the searches with c below some number all reply alike, and so do the others.
- **So d probes tell at most 2^d apart** (`Needed.needed`). The caller may choose each probe by the replies before it.

**It holds for callers that see more.** The bound is proved for a caller that sees the answers themselves and the status, and that may change the number of answers it asks for. All it needs is that the search goes on for one transition after L.

## 4. What the bound depends on

| Change | Effect at small sizes |
| --- | --- |
| The search is over just at L, and the caller sees the status | One page tells three cases apart at L = 2, k = 1. Halving needs two (`Controls.status-tells`) |
| The same, but one more transition follows | The status is `cut` each time and tells nothing (`status-silent`) |
| The reply has its cost | One request, by CA26I (`by-cost`) |

So the bound is about replies without a cost, for searches that may go on after L.

## 5. Work

Probes and transitions are different measures, and fewer probes can be more work.

| | Transitions of all probes together, each from the kept session |
| --- | --- |
| `balanced`, found at e | At most probes × e (`work-found`) |
| `balanced`, none | At most probes × L (`work-absent`) |
| `absent-first`, none | At most L (`work-absent-first`) |

At L = 7, k = 1, by computing:

| e | 1 | 2 | 3 | 4 | 5 | 6 | 7 | none |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `balanced`: probes | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 |
| Transitions | 3 | 5 | 8 | 9 | 14 | 15 | 17 | 17 |
| `absent-first`: probes | 3 | 4 | 4 | 4 | 4 | 4 | 4 | 1 |
| Transitions | 3 | 7 | 9 | 15 | 17 | 20 | 21 | 7 |

A caller that has only the stored number N, and no session, replays N transitions for each probe on top. No theorem says which caller does the least work.

## 6. Checks

- By computing, on both stores: the table of section 5, k = 0 and k > L, the counted reply, and the two rows about the status.
- Refused files: two probes for the 8 cases at L = 7, and a page that claims that a search is over which goes on.
- `ca27t/check.py` is a model of its own. It tries every pattern of answers up to L = 12, 90,114 questions. Both callers are right, and their largest numbers of probes equal the two formulas for each k and L.

## 7. Limits

- The numbers are for the worst case. Nothing is said about an average.
- The proof gives "n probes are enough just if L − k + 2 ≤ 2^n". The logarithm is only the way to write the least such n.
- The one-probe bound asks for one probe on one search without the k-th answer. The bound for all is then a consequence.
- Nothing was compiled or timed.

## 8. Recommendation

1. Keep CA26I's advice: with a session kept, go on with it, and with costs, ask once. Neither needs a search by halves.
2. Without both, use `balanced` if probes are what costs, such as calls to another process, and an answer is likely.
3. Use `absent-first` if "none" is common. It is one probe more at worst, and L transitions where `balanced` may make about L for each probe.

## 9. Reproducing this

- `python3 agda/ca27t/check.py`
- `agda/caf2/run.sh roots $(cat agda/ca27t/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 9e3eaad5a7ef53c7737cf9a1fcf0f4df122362ca`
- `CLEAP_AGDA_BASE=9e3eaad5a7ef53c7737cf9a1fcf0f4df122362ca agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda. No proof depends on the Python model.
