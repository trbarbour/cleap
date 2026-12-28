# Report: step CA30A (the certified chain client by name, and a caller for it)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA30.md` (PR 1202), CA30A · Trace [`doc/trace/CA30A.md`](../trace/CA30A.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`Certified.agda`](../../agda/clients/CA19F/Certified.agda), [`agda/clients/CA30A/`](../../agda/clients/CA30A), [`agda/test/refused/CA30A/`](../../agda/test/refused/CA30A), [`agda/ca30a/`](../../agda/ca30a)

## 1. Answer

**`CA19F.Certified` offers step CA28O's one-search client by name.** It is one module of four imports and no definitions. `CA19F.Client` stays the default, and `CA19F.Improved` stays beside it. No installed module was changed.

| Exported | What a caller does with it |
| --- | --- |
| `Offer`, `tree` | the query, as for the other clients |
| `Drawn-all`, `Chain-offer` | the types of the two pieces of evidence, both explicit arguments |
| `Drawn-number`, `a-numeral`, `an-upTo` | what the evidence is written with |
| `ask-chain o s γ d c k m` | a fresh call |
| `ask-chain-after o s γ d c k m δ` | a call after the decisions `δ` |
| `chain-right`, `chain-after-right` | the laws: these are `search m []` and `search m δ` on the query's tree |

**The evidence is a line for the arguments and a line for the draws,** for all numbers at once. It costs nothing at run time (CA29Q, section 4).

**For whom.** A caller whose query is a chain of `upTo` draws with numerals, and who needs the final status. There one search replaces two. CA28O measured 6 ms against 486 for a long chain that nothing pays, and no gain where the status is known at once. A caller without evidence keeps `CA19F.Client`.

## 2. Where a caller gets each proof

`CA30A.Caller` takes a new query from its source to a theorem about its replies. It takes the client and the evidence from `CA19F.Certified` alone. The query is a parcel that costs `t`, with up to `a` red, `b` blue and `c` double stamps.

| Piece | Where it comes from |
| --- | --- |
| `stamps-offer` | the generator, by the two lines that a user of `CA19F.Client` writes too |
| `Drawn-all`, for the arguments | the caller made them with `numᴸ`, so each entry is `a-numeral n refl` |
| `Chain-offer`, for the draws | one entry for each `bind`, in the order of the source: `an-upTo _ a refl`. Agda computes the draw from the offer and compares |
| the law | `chain-right` and `chain-after-right`, applied to the same arguments |

- **An unused draw needs an entry too,** and a draw that is a plain number gets `a-numeral`.
- **One trap:** for a closed bound of 0 write `a-numeral 0 refl`. With `an-upTo _ 0 refl` Agda can't find the supply, because `upTo` of 0 doesn't use it. For a variable bound `an-upTo` always works.
- **An offer without a package** has the trivial `Chain-offer`, and gets the ordinary search.

## 3. What is proved

For every offer, supply, arguments with evidence, budget `k`, fuel `m` and decisions `δ`:

| Statement | Name |
| --- | --- |
| The fresh call is `CA19F.Client.ask`, and `CA19F.Improved.ask` | `Agree.as-client`, `as-improved` |
| The fresh call is the ordinary search | `chain-right` |
| The call after `δ` is the ordinary search after `δ` | `chain-after-right` |
| After no decisions it is the fresh call | `no-decisions` |
| Another budget, or other evidence, gives the same outcome | `any-budget` |

These are equations of whole outcomes. So order, multiplicity and status are in them. The installed clients take no decisions, so after some there is only the ordinary search to compare with.

## 4. Controls

**Closed cases by `refl`,** results written by hand. The fresh ones hold for all three clients and the ordinary search.

| Case | Outcome |
| --- | --- |
| Three units, one stamp of each kind, fuel 3 | `(1,1)` twice, exhausted |
| The same with fuel 2 | nothing, cut |
| Two red stamps, four units, fuel 3 | `(2,1)`, cut |
| Nothing pays, fuel 3 and 2 | exhausted, and cut |
| Zero fuel with stamps, and without | cut, and exhausted |
| Zero budget | the same outcomes |
| The key of the first draw set, to each side | one way fewer; with one unit of fuel less, cut |
| A decision that passes over an open key | exhausted, with fuel for the keys that are left |
| A key set twice, and a key of no draw | the first entry counts; no change |
| No package, and a target that is drawn | the ordinary search's outcome |

**Three refused files,** each with an accepted twin:

- `Dependent`: the second draw of `bundle` goes up to the first one, so its evidence can't be written. Its ordinary answer is in `Controls.ordinary-answer`: the search ends, and "cut" would be wrong.
- `OtherBound`: the evidence names another bound than the argument.
- `Computed`: a draw that is computed from an earlier one. **The evidence asks for more than it needs to here.** CA28O found no request of this kind where "cut" would be wrong, and CA29S has a weaker condition. This client refuses it.

**The compiled program** agrees with an account in Python on 69,066 requests, 52,218 of them after decisions. The account knows the three draws and the price. It knows nothing of the generator, the solver or the evidence. `agda/ca30a/recorded.txt` has the counts by kind.

**Four wrong clients,** all noticed. The laws had to be left out of them, because Agda refuses each with its law.

| Wrong | Requests that differ |
| --- | ---: |
| an open status is told as "exhausted" | 1,783 |
| the decisions aren't taken | 18,516 |
| one unit of fuel less | 4,368 |
| the caller swaps two arguments | 1,011 |

**No times were measured.** The functions are CA28O's own, so its times and CA29Q's stand.

## 5. Dependencies

**There is no cycle.** `CA19F.Certified` imports `CA19F.Package`, `CA27B.Chains`, `CA28O.Chains` and `CA28O.ChainsRight`. Nothing but CA30A imports `Certified`.

| Module | Modules of the project that it rests on, itself included |
| --- | ---: |
| `CA19F.Certified`, laws included | 100 |
| `CA19F.Client`, and `ClientRight` | 48, and 65 |
| `CA19F.Improved`, and `ImprovedRight` | 51, and 76 |

- **CA27B, CA27C and CA28O are now part of an interface.** A change to one of them must keep `CA19F.Certified` and `CA30A.Agree`.
- **It imports the example queries.** `CA28O.Chains` has its two examples in the same module, so `CA19F.Queries` and the producer `CA19F.HandOver` come along. That is more to load and nothing more to trust: they are in the verified core. Moving the two examples to a module of their own would remove this, and would change a landed step. I left it.
- **It rests on `CA19F.Client` too,** through CA27C's proofs.
- **The laws come with the client,** in one import. `CA19F.Client` and `ClientRight` are two modules. Here a caller already proves something, so it needs no second one.

## 6. Limits

- **Chains only,** with numerals as bounds. It doesn't look for the evidence, and there is no function that tries.
- **CA29Q's client isn't part of this.** It asks for no evidence, and it stays a study.
- **Nothing in the guide yet.** The brief excludes it.

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30a/run.py check'` (three minutes) and `fault` (eight).
- The audit of both sets of roots: `agda/caf2/run.sh roots $(cat agda/ca19f/roots.txt)` and the same with `agda/ca30a/roots.txt`. Inventories: `agda/caf3/inventory/CA19F.tsv`, `CA30A.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh`. Only CI checks the change together with a newer `main`.
- Trusted: Agda and GHC of the pin, and the driver's one postulate for input and output.
