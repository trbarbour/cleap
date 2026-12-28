# Report: step CA31A (the guide's connector problem through CA19F.Certified)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA31.md` (PR 1259), CA31A · Trace [`doc/trace/CA31A.md`](../trace/CA31A.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31A/`](../../agda/clients/CA31A), [`agda/test/refused/CA31A/`](../../agda/test/refused/CA31A), [`agda/ca31a/`](../../agda/ca31a)

## 1. Answer

**The guide's problem goes through the certified client as it stands.** The generator accepts `joined`, with its connector, and offers a real package. The reader of the guide adds 21 lines to section 6's `Stock.agda`, and 10 of them are module header and imports (section 2).

**Every reply is that of the guide's own `ask`:** the pairs in their order, each as often, and the status, for all runs, bounds, budgets and fuels (`joined-same`). After decisions it's the guide's search with the same decisions (`joined-after-same`). Order and fuel coincide everywhere, because both search one tree (`one-tree`, by `refl`).

**It saves a lot here.** For a run of 999 with fuel 60, one call of the search answers in 7 ms. The guide's search takes 449 ms, and the installed `CA19F.Client`, without evidence, 254.

**The first confusing error is about the supply.** The guide's `ask` starts its program at `left []`, and CA30A's example, which `CA19F.Certified` points to, starts at `[]`. With `[]` the reply for `joined 4 4 2` is the same, but the proof that they are fails with

```text
[] != false ∷ [] of type List Bool
```

Nothing there says "supply". The fix is `left []` in place of `[]`.

**The charge must be written out in the source.** If it arrives at run time, a long piece takes 3y + y·q, a product. The packages have no product, and that is the first missing operation (section 4).

## 2. What a reader writes

Beside the guide's `Stock.agda`, unchanged:

```agda
{-# OPTIONS --safe --cubical-compatible #-}
module StockCertified where

open import Kics.Base
open import Kics.Runtime
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (∅; _▸_; nat)
open import Search.Programs using (numᴸ)
open import CA19F.HandOver using (hand-over)
open import CA19F.Certified
open import Stock

unquoteDecl joined-offer = hand-over R-joined (quote joined) joined-offer

numbers : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
numbers t b c = ((tt , numᴸ t) , numᴸ b) , numᴸ c

drawn : (t b c : Nat) → Drawn-all _ (numbers t b c)
drawn t b c = ((tt , a-numeral t refl) , a-numeral b refl) , a-numeral c refl

chain : (t b c : Nat) → Chain-offer joined-offer (left []) (numbers t b c)
chain t b c = an-upTo _ b refl , an-upTo _ c refl , tt

after : (t b c fuel : Nat) → Decisions → Outcome (Nat × Nat)
after t b c = ask-chain-after joined-offer (left []) (numbers t b c) (drawn t b c) (chain t b c) 9

same : (t b c fuel : Nat) → after t b c fuel [] ≡ ask joinedᴸ t b c fuel
same t b c fuel = chain-after-right joined-offer (left []) (numbers t b c) (drawn t b c) (chain t b c) 9 fuel []
```

I checked this file with the guide's block copied from the guide. It isn't in the study, because `Stock` isn't.

| Part | Lines | For another problem with the same draws |
| --- | ---: | --- |
| header and imports | 10 | none |
| the offer | 1 | 1 |
| the three numbers as arguments | 2 | none |
| evidence for the arguments | 2 | none |
| evidence for the draws | 2 | none, the same term is accepted (`heavy-chain = joined-chain`) |
| the call, and the theorem | 4 | 4 |

- **`after`** is the call after a preset. With `[]` it's the fresh call.
- **Another charge** is a new source definition, its `certify` line and its offer. The evidence is about the draws and not about the test.
- **Nothing is copied from the study's proofs,** and nobody has to say that the query is a sum. The producer finds that.

**A preset needs the names of choices, and the guide doesn't show them.** `CA31A.Stock.answered` (6 lines) avoids names: it takes yes or no for the search's questions, in their order, and reads the names off the tree. For `joined 4 4 2`, `no ∷ yes ∷ []` means "not four short pieces, but three".

## 3. The problems

| | One long piece takes | t = 4, b = 4, c = 2, fuel 6 |
| --- | ---: | --- |
| `fit` | 3 | (4,0) (1,1) |
| `joined`, one unit of connector | 4 | (4,0) (0,1) |
| `heavy`, two units, the changed charge | 5 | (4,0) |

The guide's other two predictions hold too: `joined 3 2 1` ends without a pair with fuel 3, and is cut with fuel 2. That last one is where the evidence counts. The installed client doesn't know the status after one search (`not-told`), and the certified one does.

**Against enumeration by hand:** all problems with b and c up to 2 and t up to 13 give the pairs of two nested loops over x + 3y, 4y and 5y, as one closed case (`same-as-loops`). That the loops are right for all bounds isn't proved. The guide says the same of its own version, and the coins have such a proof in `CA11H.Exact`.

## 4. Where the generator stops

`CA31A.Charge` has the connector charge q as a fourth argument. The offer is

```text
ordinary "a number is not a sum of variables and units"
```

- **The call still gives right answers,** but it is the ordinary search and prunes nothing (`only-the-search`).
- **Its evidence is `tt`.** Whoever writes evidence for the draws gets `Σ _A _B !=< ⊤`, which doesn't say that there is no package. To see the reason, ask Agda for the value of the offer.
- **The closest faithful restriction** is one definition for each charge, as `joined` and `heavy`. Both agree with `charged` at q = 1 and q = 2 (`one-and-two`).

## 5. Mistakes, and what Agda says

I wrote nine likely mistakes on purpose. This is a rehearsal by the author, and no test with a new reader. The supply error above is the only one that I made without wanting to, apart from a missing import.

| Mistake | Agda says | Clear? |
| --- | --- | --- |
| supply `[]` in place of `left []` | `[] != false ∷ []` | no |
| draws in the wrong order | `b != c of type Nat`, then ten lines of internal names | the first line is |
| an entry for t as well | `b != t of type Nat` | the first line is |
| `a-numeral` for a draw | `upToᴸ … (numᴸ b) != numᴸ b` | yes |
| the last `tt` forgotten | a type of over 40 lines | **no** |
| `an-upTo _ 0 refl` for a closed bound 0 | unsolved metas | no, but `CA19F.Certified` says what to write |
| the registry before `joined` | `joined has no entry in the registry` | yes |
| the evidence left out of the call | a function type isn't an outcome | fairly |
| evidence where there is no package | `Σ _A _B !=< ⊤` | no |

## 6. Counts and times

Calls of the search with a solver, and of the ordinary search, by GHC's counts. Times are medians in ms of seven interleaved rounds after a warm-up, a process each, start included (3.6 ms).

| `joined` unless stated | Reply | Certified | Installed | Guide's search | Certified, ms | Installed, ms | Guide, ms |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| run 999, up to 120 short and 60 long, fuel 60 | cut, none | 1 | 1 + 111,631 | 111,631 | 7.2 | 254 | 449 |
| run 99, up to 2 short and 200 long | ends, none | 1 | 1 | 183,905 | 19 | 18 | 6,692 |
| run 100, up to 100 short and 30 long | ends, 26 pairs | 4,061 | 4,061 | 158,051 | 46 | 46 | 400 |
| the same, `fit` | ends, 31 | 3,731 | 3,731 | 108,172 | 41 | 41 | 254 |
| the same, `heavy` | ends, 21 | 4,047 | 4,047 | 207,751 | 44 | 43 | 509 |
| the same, `joined` after 60 times no | ends, 11 | 961 | takes none | 64,497 | 18 | | 133 |

- **The evidence pays only where the search is cut.** With enough fuel the installed client does the same work. The guide should say so if it ever mentions the certified one.
- **Two of the times spread widely:** 14 to 26 ms, and 16 to 24. All samples, ranges and allocation are in `agda/ca31a/recorded/`.

**Live memory,** MB:

| Case | Certified | Installed | Guide |
| --- | ---: | ---: | ---: |
| run 999, up to 120 short and 60 long, fuel 60 | 0.47 | 0.47 | 0.55 |
| run 99, up to 2 short and 200 long, enough fuel | 3.92 | 3.92 | 4.02 |
| run 100, up to 100 short and 30 long, enough fuel | 0.60 | 0.60 | 0.41 |
| the same without connector | 0.62 | 0.62 | 0.34 |
| the same with two units | 0.57 | 0.57 | 0.41 |
| the same with one unit, not more than 40 short | 0.25 |  | 0.27 |

## 7. Controls

- **Four refused files,** each with an accepted twin: `OtherSupply`, `SwappedDraws`, `OldCharge` (the answer for one unit, claimed for two), `ChargeArgument`.
- **The compiled program** agreed with an account in Python on 155,640 requests, 129,600 of them with the first questions answered. The account loops over x and y and knows only what a long piece takes.
- **Four wrong programs,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| the connector is forgotten | 7,962 |
| the call for two units asks the offer for one | 1,305 |
| yes and no are exchanged | 47,204 |
| the answers are forgotten | 23,583 |

Agda accepts all four, because the program doesn't import the theorems. With `CA31A.Controls` it refuses each of them (tried).

## 8. Recommendation

1. **One sentence in `CA19F.Certified`, for its owner:** the supply must be the one that the caller's own search uses, and that is `left []` for the guide's `ask`.
2. **Leave the guide as it is.** If a section on pruning is wanted, the 21 lines above are enough for it. It belongs to CAU1's owner.
3. **No product for the packages on this evidence alone.** A written charge does the job.

Nothing is installed or changed by this step.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca31a/run.py check'`, and `fault`, `memory`, `measure 7 raw.csv`. Each takes 2 to 5 minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca31a/roots.txt)`. Inventory: `agda/caf3/inventory/CA31A.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh`. CI runs all of it.
- Trusted: Agda and GHC of the pin, one host, and the driver's one postulate for input and output.
