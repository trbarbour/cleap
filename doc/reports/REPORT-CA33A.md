# Report: step CA33A (from the guide's declaration to its answers)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA33.md` (PR 1378), CA33A · Trace [`doc/trace/CA33A.md`](../trace/CA33A.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33A/`](../../agda/clients/CA33A), [`agda/test/refused/CA33A/`](../../agda/test/refused/CA33A), [`agda/ca33a/`](../../agda/ca33a)

## 1. Answer

**The guide's declaration `joined` yields a pair (x, y) exactly if x ≤ b, y ≤ c and x + 4y = t, and each pair in one way.** This is proved for all t, b and c (`joined-yields`, `once`). The equation is a result. No premise mentions it.

**A search with some fuel shows exactly those pairs whose questions fit into the fuel** (`shown≅`). This holds for the guide's `ask` and for CA31A's certified call with any budget of the solver.

**The link alone loses the order.** It compares the source with the tree one value at a time. A tree written by hand is linked to `joined 4 4 2` as well, and lists (0, 1) before (4, 0) (`backwards-is-linked`, `two-orders`). So the order stays CA32A's, which follows the search of the generated tree. `ordered-and-linked` has both: the exact list, and that the declaration yields each entry.

## 2. Three statements that are easy to mix up

| | Says | Knows fuel | Knows order | Name |
| --- | --- | --- | --- | --- |
| Source meaning | which pairs `joined` yields, and in how many ways | no | no | `joined-yields`, `once` |
| Generated tree | the ways through the tree that is searched | no | no | `translation-of`, `tree≅` |
| Observation | what a search with some fuel returns | yes | yes | `shown≅`, `ordered-and-linked` |

From the link alone, without CA32A, follows: what is returned is yielded, also after a cut, and an ended search returns all (`by-the-link`). Which pairs a cut search returns needs CA32A.

## 3. The links, and who vouches for each

| Link | By |
| --- | --- |
| The guide's text to `CA31A.Stock` | Agda, by `refl`, for the seven definitions `fit`, `joined`, their source terms and programs, and `ask`. A script takes the text out of the guide |
| `joined` to its source term `joinedᴱ` and program `joinedᴸ` | **reflection.** The macros compute both again from the declaration's clauses, and refuse an entry that differs (`ForgedEntry`) |
| `joinedᴱ` to `joinedᴸ`, for any arguments at any supply | a theorem, `joinedᵗ`. `derive` proposes it from CA11H's certificates, and Agda checks it |
| The call with three numbers, observed | a theorem, `translation-of`, in the relation of CA8 and CA11H |
| The tree to the list, for every fuel | CA32A |

**What reflection doesn't settle:** that the source term means what a reader sees in the declaration. The reifier would make a mistake twice in the same way. As a check, `Reflected` has the term written by hand from the guide's text, and Agda finds it equal (`declared`).

## 4. A changed connector and a wrong supply

- **Two units of connector:** the program of `heavy` isn't linked to `joined`. For a run of 4 with one long piece the declaration yields (0, 1), and that tree has no such way (`other-connector`). Without long pieces the two trees are equal, and the mistake doesn't show (`without-long-pieces`).
- **The supply:** the link holds at every supply (`at-any-supply`). But the names of the choices depend on it. The preset "not four short pieces" at the guide's supply leaves (0, 1). The same preset does nothing for the same program at another supply, and both answers come back (`supply-matters`). So the link is no licence to move presets between supplies.

**Four refused files,** each with an accepted twin: `ForgedEntry`, `ChangedConnector`, `WrongSupply`, and `CutIsNotAll`, which claims from a cut search that nothing else is yielded.

## 5. Limits

- The meaning is for numerals t, b and c. The link for the declaration is for any lifted arguments (`joinedᵗ`).
- No decisions before the search, but for the example in section 4. CA33B and CA33Q are about them.
- No program was compiled and nothing was timed. The proofs are about Agda's own evaluation.
- **A trap for the next proof:** `once` first took over 5 GB, because Agda unfolded the source derivations of a variable pair. A lemma for any two types (`single-valued`) takes seconds.

## 6. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca33a/section6.py'`, 4 minutes. It also changes the connector and expects a refusal.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca33a/roots.txt)`. Inventory: `agda/caf3/inventory/CA33A.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh`. CI runs all of it, but not `section6.py`.
- Trusted: Agda of the study's pin, and the reifier as in section 3.
