# Report: step CA11D (store and scheduler changes commute)

24 December 2026 · Claude for Timothy Barbour · Brief [CA11D](../TASK-AGDA-AFTER-474.md#ca11d) · Trace [CA11D](../trace/CA11D.md) · Base `fed8504` · Sources [`agda/clients/CA11D/`](../../agda/clients/CA11D), [`agda/test/refused/CA11D/`](../../agda/test/refused/CA11D), [`agda/ca11d/`](../../agda/ca11d)

## 1. Answer

**Yes, they commute, and the proof is one line.** Take an answer of a cut left-first run. Give the run more fuel and then switch to the right-first order, or switch first and then add fuel. The answer ends at the same position of the same list. The same holds when the run uses the trie. It needs no finished run on either side.

- **What makes it true** is that the target's reader is injective: two positions with one source derivation are one position. Nothing else about the searches is used.
- **Nothing weaker would do.** If maps into a target are determined by what they read, its reader is injective (`no-less`).
- **That such maps exist is a separate matter**, and does need facts about the searches. With one changed label there can be no map at all.
- **The printed values can't show a wrong label.** With one label changed, both printed lists stay the same and the client gives position 4 in place of 3.

No shared file is changed, and there is nothing for Tim to decide.

## 2. The theorems

All are in the compatible core, for every program of CA8 and CA10F, at every number and fuel.

| Statement | Name |
| --- | --- |
| Two maps into one target with an injective reader are equal at each point if they are read alike | [`Unique.only-one`](../../agda/clients/CA11D/Unique.agda) |
| `a ⇒ b`: a map between the positions of two certified runs of one source that keeps the source derivation. Any two of them agree at each position, so every square of them commutes | [`Maps.one-map`, `square`](../../agda/clients/CA11D/Maps.agda) |
| More fuel then the other order is the other order then more fuel, for any tree and any earlier decisions, with no source program in sight | [`Square.tree-square`](../../agda/clients/CA11D/Square.agda) |
| The same for a source program, from either order | `schedules-commute`, `schedules-commute-back` |
| The certificate that `answers-by` carries to another store reads a position where the reference reads the reindexed one | [`Store.answers-by-reads`](../../agda/clients/CA11D/Store.agda) |
| A change of store, `join` and budget at once is such a map | `Store.change` |
| The square whose first corner is the search with the trie and the waiting `join` | [`Operational.trie-square`](../../agda/clients/CA11D/Operational.agda) |
| In a finished target, the client's own lookup is the route through the square | `Operational.trie-placed` |

**Two readers of the trie's run.** `answers-by` has an *induced* reader. It carries the position back to the reference search and reads it there, so by itself it says nothing about what the trie's search did. `Operational.walk` is an *operational* reader. It goes down the tree with the trie that the search had at each point, and its result is a type of paths that knows only tries. Its definition names neither the list of decisions, nor the runtime's search, nor the equality of outcomes. `walks` proves that the two agree at every position, also after a cut. So `answers-by` meets CA10A's separate law with the walk as the named reader (`induced-follows`). `trie-first` is the certificate whose reader is the walk. The compiled client uses it.

## 3. Which equalities of witnesses are needed

| Needed | Where |
| --- | --- |
| At each position, equality of two **source derivations** of one value: `founded b (move m) ≡ founded a m` | One for each side of a square |
| Equality of two **positions** from equality of their derivations: the target's `once` | Once, at the last corner |

A position holds a proof that the listed value is the wanted one. `once` settles that too.

| Not needed | Why |
| --- | --- |
| Equality of the two maps as functions | All statements are at a position. `refused/CA11D/OneFunction` claims more and is refused |
| Exhaustion, `all`, `agrees`, or the source's `once` | `one-map` doesn't mention them. The source's `once` gives another fact, that a map keeps occurrences apart (`apart`) |
| That proofs of `n ≤ m` are equal | Any two give one map (`any-bound`) |
| That identity proofs are unique in general | See below |

**One choice has to be consistent.** The certificate and the reindexing map have to use the same proof that the outcomes are equal. Here both use `one-outcome`. Any other proof gives the same map (`any-equation`), because values, and so outcomes, can be compared. That is proved for these types with CA8's `unique`, and the squares don't use it.

**Does any part need more than injectivity?** Uniqueness doesn't. Existence does. For more fuel it is CA10E's inclusion, for the other order CA10B's mirror, and for the store equality of outcomes. In a finished target, `all` and `agrees` give a map from anywhere. The reader equation for the walk needs a recursion of its own along the trie's search, about 90 lines, which is most of the work in this step.

## 4. One label changed

The source, the translation and the outcomes stay the same in what follows. Only the certificate's reader changes.

**Independent draws at n = 1 with fuel 2** give (1,0) and (0,0) and are cut. A finished run has two of each. `Draws.relabelled` says that the (1,0) found is the other one, which this run hasn't reached. One label is changed, and the result is still a valid `Answers`.

| Fact | Name |
| --- | --- |
| Into any target, a map that keeps the true labels and one that keeps the changed ones send (1,0) to different positions | `One-label.defeated`, `defeated-square` |
| The label of (0,0) is as before | `unchanged` |
| In general, two such maps meet at a position exactly if its two labels are equal | `Maps.same-label→meet`, `meet→same-label` |
| At the same fuel no map from the relabelled run to the right-first run exists, since that run hasn't found the other (1,0) either | `no-map-across` |

**For the pair of zeros one label can't be changed alone**, because the finished run lists both derivations, and `once` excludes giving one of them twice (`not-one-alone`). Exchanging both is possible, and defeats the square at both positions.

`Answers` accepts both changed certificates, as CA10A found. CA10A's separate law (`Follows`) with a named reader and translation is what excludes them. A client that receives certificates from a provider it doesn't control should ask for that law.

## 5. The compiled runs

[`Routes`](../../agda/clients/CA11D/Routes.agda) gives CA10A's `Consumer`, unchanged, the pairs of runs below, and prints both ways round the square. 765 runs printed what was expected.

| Request | First run | Second run | Places |
| --- | --- | --- | --- |
| `o i 1 2 1` | trie, cut: (1,0) (0,0) | right-first, finished: (0,0) (0,0) (0,1) (1,0) (1,0) (1,1) | 3 0 |
| `b i 1 2 1` | right-first, cut: (0,0) (1,0) | trie, finished: (1,1) (1,0) (1,0) (0,1) (0,0) (0,0) | 5 2 |
| `o z 0 1 0` | trie, finished: (0,0) (0,0) | right-first, finished: (0,0) (0,0) | 1 0 |
| `q u 3 1 1` | trie, cut: 3 | right-first, cut: 2 3 | 1 by one way, 1 by the other |
| `y i`, true labels | cut: (1,0) (0,0) | finished, as in the first row | 3 0 |
| **`x i`, one label changed** | the same | the same | **4** 0 |

- 15 requests are written by hand. The other 750 are 150 cases on five routes: 36 cases place a cut run in a finished one, and 46 a cut run in a cut one. They cover `upTo` to 4, `triangle` to 3, independent draws to 2, and the zeros.
- The expected output comes from CA10F's Python account, which numbers each occurrence by its place in the full list and shares no code with Agda. Equal answers are told apart in it.
- The square works where the client can't: the client asks for a finished target.

## 6. Checks

These were run at `c524fd6` with this step's files. Up to the base `fed8504` only `check.sh` changed under `agda/`: its part `modules` was divided in three, which CI runs. Agda 2.8.0.2 and GHC 9.12.4 from the study's pin, on four cores:

| Command | Result |
| --- | --- |
| `nix-shell agda/toolchain.nix --run agda/scripts/check.sh` | All five parts passed: 64 sources, 96 clients accepted, 116 files refused as expected; 12 minutes |
| `agda/caf2/run.sh roots` with the core paths in [`agda/ca11d/roots.txt`](../../agda/ca11d/roots.txt), and `Routes` | Exit 0. All seven are in the compatible core, with `--safe -W error` and 71 project modules in their closure |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca11d/run.py'` | 765 runs as expected; under 3 minutes with the build |

**Classes**, by the [policy of PR 481](../ARCHITECTURE.md#agda-audit-classes-and-strictness):

| Class | Modules |
| --- | --- |
| Verified core | `Unique`, `Maps`, `Square`, `Store`, `Operational`, `Controls` |
| Executable support | `Routes`, which reads requests and prints. It imports this step's core, CA10A's and CA10J's clients, and the builtins for characters and strings. It doesn't reach `Agda.Builtin.Strict`, and no core module imports it |
| Outside both | The driver `agda/ca11d/Main.agda`, which does input and output |

`Routes` passed CAF2's stricter test too, though its class doesn't ask for it.

Each of the three refused files has its accepted twin in the same file.

**Trust.** The theorems rest on Agda's compatible core with `--safe`, on the fixed translations of CA8 and CA10F, and on the study's generator as in those steps. The runs also rest on GHC, on the driver `agda/ca11d/Main.agda`, which does input and output and isn't audited, and on the Python account. No time was measured, since nothing here is meant to be faster.

## 7. Limits

- **The trie's certificate isn't independent in all its fields.** Its reader is. `once`, `all` and `agrees` come from the reference through the reader equation. A direct proof of `once` would repeat CA10B's.
- **Only the variant with the trie and the waiting `join` has an operational reader.** The strict trie and the waiting list have induced ones. Their squares hold too, by `Store.change`.
- **The trie's step to more fuel is defined by way of the list.** By uniqueness, any direct one that keeps labels is the same map.
- **Two finite schedulers were joined.** A scheduler with one budget for the whole tree needn't have the inclusion maps, as the review points out. Uniqueness would still hold for it.

## 8. Recommendation

Use `_⇒_` and `square` as the way to add a store or a scheduler. Its author owes one certificate and one map to a run that is already there, and every square with the others then commutes. Three uses follow in this round's joint review. CA11C's compressed trie needs a map to the list. CA11F's resumed search needs one to `search`. CA11A's separate interface can be tested with `x i`, which no check of printed values catches.

I propose no change to `Answers`. If CA11A splits the interface, `Unique` can go with it as it stands, since it imports only `Kics.Base` and `Kics.Bag`. `Maps` needs `Answers` as well.
