# Report: step CA26C (the work of a quick verdict and settling)

26 December 2026 · Claude for Timothy Barbour · Brief [CA26C](https://github.com/trbarbour/cleap/pull/975) · Builds on [CA24M](REPORT-CA24M.md), [CA23Q](REPORT-CA23Q.md), [CA22L](REPORT-CA22L.md) and [CA15E](REPORT-CA15E.md) · Trace [`doc/trace/CA26C.md`](../trace/CA26C.md) · Base `aa683e36` · Sources [`agda/clients/CA26C/`](../../agda/clients/CA26C), [`agda/test/refused/CA26C/`](../../agda/test/refused/CA26C), [`agda/ca26c/`](../../agda/ca26c)

## 1. Answer

**From one report, the quick question and settling together never visit a node of the tree twice, and never more nodes than the ordinary search.** This is proved for any tree, hints, solver and evidence.

**They visit exactly the ordinary search's nodes if the verdict is unknown and the settled status is `exhausted`.** Then nothing has been saved, only put off.

**They can visit fewer nodes in three ways:** the walked part is cut, the evidence decides, or settling stops after a skipped subtree that is cut.

**A client that asks the landed functions one after the other makes the report twice**, and can visit more than the ordinary search. The bound holds for one shared report only.

It is a study in the verified core. No handle is built and CA19F isn't modified.

## 2. How visits are counted

A visit is the address of a node: the list of sides from the root. So "no node twice" and "the same nodes" are statements about lists, and not only about their lengths. `Visits.trace` is the pruned search with its addresses. Its nodes, skipped subtrees and walked status are those of the landed report (`Partition.trace-right`).

| Statement | Where |
| --- | --- |
| **The nodes of the pruned search and the ordinary visits of all skipped subtrees are the ordinary search's nodes, each once** | `Partition.partition` |
| The ordinary search visits no node twice, and as many as CA15E counts | `Partition.no-node-twice`, `as-counted` |
| Both questions visit no node twice, and at most as many | `Right.never-twice`, `at-most-once` |
| A known verdict needs no second search | `Right.known-needs-none` |
| **Unknown, then `exhausted`: exactly the ordinary search's nodes** | `Right.splits` |
| Made again, the report's nodes count twice | `Right.twice-asked` |

`Right` is about every offer of CA19F, for the clients of CA24M: CA19F itself, and CA20F with each kind of evidence. CA23Q tests the evidence once for all skipped subtrees and has the same second visits (`same-second`).

## 3. Why it can be less

All cases are CA20F's `carried`, and Agda computes them (`Controls`).

| Case | Verdict, then settled | First, second | Ordinary |
| --- | --- | ---: | ---: |
| Equality: no evidence | unknown, exhausted | 5, 2 | 7 |
| **Decided by evidence**: the same query with the sum's keys | exhausted | 5, 0 | 7 |
| **Cut at once** | cut | 2, 0 | 3 |
| **Settling stops early** | unknown, cut | 5, 1 | 9 |
| Everything skipped, no evidence | unknown, exhausted | 0, 3 | 3 |
| The equality case, with the report made again | unknown, exhausted | 5, 5 + 2 | 7 |

**Settling stops between skipped subtrees, and not within one.** The ordinary search of a subtree goes through both sides even if one is cut. If the last skipped subtree is the only one that is cut, all nodes are visited although the status is `cut`.

So equality needs its conditions. The refused file `AlwaysAll` claims it for the second row.

## 4. Against the compiled clients

`agda/ca26c/run.py` makes two comparisons. Both agree throughout.

**What GHC counts as entered.** 1,764 requests on small trees, one process each. The entries of `prune`, of CA22O's `walk` and of the reference `search` are the predicted ones.

| Way of asking | Requests | Nodes of the lists | Visited | Ordinary search | Requests above it |
| --- | ---: | ---: | ---: | ---: | ---: |
| One report | 504 | 7,110 | 7,110 | 10,648 | **0** |
| CA19F and CA20F, asked again | 504 | 7,110 | 9,879 | 10,648 | **155** |
| CA23Q, asked again (the same with both indexes) | 378 | 5,435 | 6,665 | 7,986 | **78** |

`prune` and `walk` are entered for a hint too, so the prediction is nodes plus hints. The theorems count nodes only.

**The lengths of the lists**, for 31,968 requests from CA24M's grid, against its account in Python. Here for CA20F without evidence:

| Case | Requests | All nodes visited | Both questions | Ordinary |
| --- | ---: | ---: | ---: | ---: |
| Nothing skipped | 3,787 | 3,787 | 41,175 | 41,175 |
| Known, cut | 1,324 | 0 | 8,203 | 16,385 |
| Unknown, settled as `exhausted` | 2,266 | 2,266 | 51,864 | 51,864 |
| Unknown, settled as `cut` | 615 | 473 | 5,569 | 5,875 |

**With the sum's keys the 2,266 become known, with 19,547 nodes instead of 51,864.** So in this grid the saving comes from the evidence and from known cuts, and hardly from settling that stops early.

## 5. Limits

- **Nodes only.** The solver's steps, the hints and the test of the evidence cost extra and aren't bounded here. Section 4 counts hints, but not the solver.
- That the compiled clients visit the nodes of the lists is a comparison on small trees, not a theorem. What Agda proves is about the trace, whose report equals the landed one.
- For `cut` after an unknown verdict there is only the upper bound.
- No time was measured.

## 6. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca26c/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26c/run.py check'`: about four minutes.
- `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
