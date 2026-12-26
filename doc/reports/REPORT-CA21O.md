# Report: step CA21O (certify the fee query from the source)

26 December 2026 · Claude for Timothy Barbour · Brief [CA21O](../TASK-AGDA-CA21.md) · Builds on [CA18B](REPORT-CA18B.md) and [CA11H](REPORT-CA11H.md) · Trace [`doc/trace/CA21O.md`](../trace/CA21O.md) · Base `c48309a1` · Sources [`agda/clients/CA21O/`](../../agda/clients/CA21O), [`agda/test/refused/CA21O/`](../../agda/test/refused/CA21O)

## 1. Answer

**Yes. The query with the fee is now certified from its generated source term, for every target, both bounds and every fuel.** Up to now its theorems ended at the tree that is searched.

- **From the search to the source.** What the search returns are answers of the source. If it is complete, it has all of them (`certified`).
- **From the source to arithmetic.** The source yields a pair `(x , y)` exactly if `x ≤ b`, `y ≤ c` and `(y + suc y) + x = t`, and in exactly one way (`fee-yields`, `once`).
- **The order.** A complete search returns these pairs with the most twos first, and for each number of twos the most ones first (`found`).
- **Two wrong programs are refuted**: one without the fee, and the query with its two bounds exchanged.

No general link was missing. The study's `derive` made the translation from landed parts, so nothing new had to be assumed.

## 2. The chain

The query draws `x ≤ b` and `y ≤ c`, and returns `(x , y)` if `t` is the sum. The fee is the one unit in it.

| Step | Statement, for all `t`, `b`, `c` | Name |
| --- | --- | --- |
| Source term to program | CA18B's `withFeeᴸ` translates `withFeeᴱ`, for any lifted arguments | `Source.withFeeᵗ` |
| Program to tree | CA18B's `tree-of` has the source's answers | `Source.translation-of` |
| Tree to search | CA8's certificate, at every fuel | `Source.certified` |
| Search to a formula | At every fuel the outcome is two nested draws and an equation, without a tree | `Closed.closed` |
| Search to a list | From `b + c` units on, the outcome is `paying t b c`, complete | `Exact.found` |
| **Source to arithmetic** | **The source's derivations of `(x , y)` correspond one to one to the proofs that it pays** | **`Exact.fee-yields`** |

`Pays t b c x y` is `(x ≤ b) × (y ≤ c) × ((y + suc y) + x ≡ t)`. It mentions no search, no fuel and no enumeration.

## 3. What is equal, and how often

- **Answers and payments:** a correspondence in both directions, and each direction undoes the other. This is more than "the same pairs". It also counts.
- **Each payment has one derivation** (`once`), although the source uses `y` three times: twice in the sum and once in the pair. It is drawn once.
- **Each payment stands once in the list** of a complete search (`listed-once`).
- **Lists are compared in the search's order** (`closed`, `found`). The guard asks for `y` first, so the twos are the outer draw. CA11H's query has the ones outside. Agda refuses the other order (`OnesFirst`).
- **At too little fuel** the certificate still says that every returned pair is an answer (`pays`). It doesn't say which ones are missing. `closed` does.

## 4. The cases of the brief

At most four ones and two twos, with enough fuel. All hold by `refl`, and the last column holds for all bounds.

| Case | Target | Payments | In general |
| --- | ---: | --- | --- |
| Zero | 0 | None | `below-the-fee` |
| The least payment, the fee alone | 1 | `(0 , 0)` | `fee-yields` |
| Several | 5 | `(0 , 2)`, `(2 , 1)`, `(4 , 0)` | `found` |
| The greatest | 9 | `(4 , 2)` | `highest` |
| One beyond it | 10 | None | `too-high` |

**Repeated use of `y`.** With no ones and at most one two, the target 2 can't be paid (`one-draw`). If each use of `y` had a draw of its own, `0 + suc 1` would pay it.

**A missing fee.** `feeless` is generated from the same declaration without the unit. For the target 0 it returns `(0 , 0)`, and the source yields nothing there. So it is no translation of the source (`no-fee-refuted`).

**Exchanged arguments.** Both bounds are numbers, so no type notices when they change places. The target 2 with one coin of one and none of two has the payment `(1 , 0)`. The exchanged tree has none, so the certificate is refuted (`swap-refuted`).

**Refused files**, each with an accepted twin: `NoFee`, `BoundsExchanged` and `OnesFirst`.

## 5. Limits

- **One query.** `derive` needs the query's declaration, so another guard needs its own three lines for the translation. `Closed` is written for the items of this guard.
- **The generator is trusted for nothing here.** The translation is checked by Agda for the term and the program that it made. That the term says what the declaration says is the study's usual reading of the source.
- **The status rule isn't part of this step.** `found` says that `b + c` units are enough. It doesn't say that fewer never are. CA20M, which hadn't landed when I began, has that statement. The two can be joined without changing either.
- **Proofs only.** No program was compiled and nothing was measured. The search that the theorem is about is the one that CA18B's clients run.

## 6. Recommendation

1. **Cite `fee-yields` where a client promises payments with the fee.** It is the statement about coins, and the others are steps to it.
2. **When CA20M has landed, join its status with this certificate** in the next client that needs both. That is a few lines, since both speak of the search of CA18B's `tree-of`.
3. **Don't generalise yet.** A translation for every guard that is a sum would save three lines for each query. Two queries don't justify it.

No decision of Tim's is needed for this step to land.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(grep '^clients' agda/ca21o/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
