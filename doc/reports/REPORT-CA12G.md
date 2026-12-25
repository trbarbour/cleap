# Report: step CA12G (a source meaning for a match on a pair)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12G](../TASK-AGDA-AFTER-488.md#ca12g) · Trace [CA12G](../trace/CA12G.md) · Base `358a91a` · Sources [`agda/clients/CA12G/`](../../agda/clients/CA12G)

## 1. Answer

**A match on a pair has a source meaning that agrees exactly with what the generator already makes of it.** One rule is enough, and it is the rule for `bindᵉ` with two changes: the pair is never left out, and the part demanded of it is always a constructed pair, even if the arm reads neither field.

For a match `m` on a pair of naturals, its lifted computation `f`, any lifted environment and any earlier decisions of the caller:

- **The program is a runtime bind.** For every observer `O` that asks for a result, `O (f γ) ≡ forceᴾ (g γ) >>=ᵀ λ (a , b) → O (arm (a , b))`, an equation between trees ([`link`](../../agda/clients/CA12G/Pair.agda)). `forceᴾ` is the one of CA11G. It stops at the constructor and hands over both fields unevaluated.
- **The source derivations correspond to it one to one**, for any demanded part of the result (`Demanded`) and for the generated observer (`Observed`). `closedᴾ` is the statement for a whole program.
- **The labels agree.** What the translation reads off the source derivation is the least union of the labels of forcing the pair and those of the arm (`pair-labels`).

This is a proposal, in a local extension. No shared module, generator or refusal was changed, and `certify` still refuses such a match.

## 2. The rule

`e of-pair b` takes `e` apart, and `b` has two new variables. The **first field is bound first**, so it is the older variable. In [`Source`](../../agda/clients/CA12G/Source.agda), `ρ ⊢ e of-pair b ⇓ᴾ (Δ , r)` holds:

1. a derivation of `e` that yields a part `v` of the pair and demands `Δ₁` of the variables. It is judged by `⇓`, and not by `⇓?`, which allows a binding to be left out;
2. a derivation of `b` that yields `r`, with the fields of `v` as the values of its new variables, and demands `Δ₂`, `p` and `q`;
3. the equation `pairᵖ p q ≡ v`: the pair was evaluated exactly as far as the arm asks;
4. the equation of `Δ` with the join of `Δ₁` and `Δ₂`.

| What the arm does | What it demands of the pair |
| --- | --- |
| Reads neither field | `pairᵖ ⊥ᵖ ⊥ᵖ`: the constructor |
| Reads the first, or the second | that field, and nothing of the other |
| Reads one field twice | the join of the two uses (`two-uses`) |
| Isn't demanded itself (`⇓ᴾ?`) | nothing: `none` |

**Sharing.** The pair is evaluated once, and each field at most once. Both branches of a choice of pairs go on with the same supply. That is safe because one derivation takes only one of them.

**Nothing administrative is counted.** Two derivations of one result that make the same choices are equal (`unique-match`), as for the other constructs.

## 3. Which observer sees the result

The link needs an observer that **asks**, in CA11G's sense: it passes on a choice and a failure at the top of the result. The generated observers do, and so does every demand for some part. A demand for nothing doesn't, and for it the equation is false (`asks-nothing`).

For a pair, "the constructor alone" is an observation of its own. `built` makes it, and `built-is-force` shows that this is what the match forces. It separates three cases:

| Case | `built` | Generated observer `observePair` | Match with a constant arm |
| --- | --- | --- | --- |
| Not demanded | isn't run | isn't run | the match isn't demanded either |
| Failure before the pair | fails | fails | no answer |
| A pair whose fields both fail | succeeds | **fails too** | one answer |

`observePair` doesn't tell the last two apart (`not-told-apart`), and the match does (`told-apart`).

## 4. The controls

The programs in [`Programs`](../../agda/clients/CA12G/Programs.agda) are lifted by the unchanged generator. In [`Cases`](../../agda/clients/CA12G/Cases.agda) the expected lists are written by hand. Each is compared, labels included, with the source rule, with the two parts of the bind, and with the search of the generated program.

| Pair | Neither field | First | Second | The arm chooses one | First twice |
| --- | --- | --- | --- | --- | --- |
| fails before the pair | none | | | | |
| `pair failure failure` | 1 | none | | | |
| `pair coin failure` | | 0, 1 | none | | (0,0), (1,1) |
| `pair 0 1 ⁇ pair 2 3` | **1, 1** | 0, 2 | | 0, 1, 2, 3 | |
| `pair coin (fresh coin)` | **1** | | | 0, 1, 0, 1 | (0,0), (1,1) |

An arm that reads both fields, `pair b a`, gives all four pairs of two independent coins. Under a caller that has already decided a coin held in both fields, the arm's choice gives two ways to one answer, and each asks its own field (`Called`).

**Two rewrites are refuted.**

- **Observing the whole pair first** (`not-eager`). It loses the answer of a pair of failing fields. On two independent coins it also gives four answers for one (`eager-count`).
- **Replacing a match with a constant arm by the constant** (`not-constant`). The pair may fail. **It is wrong even for pairs that can be constructed** (`not-constant-if-built`), because a choice of two pairs gives two answers. What holds is `constant-law`: there is one derivation for each way of constructing the pair.

## 5. Where labels are kept, and where they are lost

| Statement | Labels |
| --- | --- |
| `link`, an equation between trees | Kept, in order |
| `pair-labels`, `same-end`, `closed-labels` | Kept as lookups. The order in which choices were made is lost |
| `closedᴾ`, `answers≅` alone | A bijection between derivations. Says nothing of labels |
| The source rule, and its bag `⟦ m ⟧ᴾ` | No labels at all. A derivation says which side it took, and the translation names the choice. In the bag, two choices with one result are two equal entries |

**The order of answers can differ** between the source's bag and the program's search. It does in three of the controls, `swapped-source`, `choose-two-source` and `choose-fields-source`. The lists hold the same rows. No theorem here speaks of order.

## 6. How the proof was made, and what was rejected

**The theorem of `Link.Correct` was generalised, not copied for one case.** It is stated for `Tr`, which can't be extended from outside. Its proof uses only six facts of a construct. [`Means`](../../agda/clients/CA12G/Correspond.agda) lists them, `of-translation` shows that every present translation has them, and `meansᴾ` shows it for the match. No premise is a semantic claim: a user gives unfoldings, regions and translations of the parts.

| Alternative | Why not |
| --- | --- |
| Two projections, each bound by `bindᵉ` | An arm that reads neither field would leave the pair out, and so would answer where the pair fails |
| `⇓?` for the pair, as in `bindᵉ` | The same fault. With a side condition that something is demanded, it is this rule in a longer form |
| `none` as the demand of a constant arm | It can't be told from a match that isn't demanded |
| A second copy of `Exp` with one more constructor | It would repeat ten modules to show what one rule shows |

## 7. Limits

- **One match, at the top.** Its pair and its arm are terms of today's language, so matches don't nest, and a match can't stand under a binder or a call inside a source term. `Demanded` covers a caller on the lifted side only.
- The rule would read the same for other types of field. Only pairs of naturals have a lifted type.
- The six facts don't include `Meaning.Narrow`. Its clause for the match isn't proved.
- The source terms of the arms are written by hand, and the translations are checked against the generated programs. `certify` proposes neither.
- Only successful derivations are compared. Nothing is said of fuel, of a cut search or of cost. Nothing was compiled or timed.

## 8. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, on a clean checkout of `2df55d6` | Exit 0 in 24 minutes on four cores, with the audit alongside for part of it. All seven parts passed. The five modules were found and accepted, and the six refusals were refused as expected |
| `agda/caf2/run.sh roots`, same checkout, all five modules | Exit 0: all in the compatible core under `--safe -W error`, reaching 15 (`Source`), 46 (`Correspond`), 50 (`Pair`), 59 (`Programs`) and 67 (`Cases`) modules |
| Refusals, each with an accepted twin in the same file | Six: the pair left out, a constant arm that demands nothing, the whole pair observed first, a constant arm rewritten, the fields in the wrong order, one field with two values |
| The existing refusal `MatchOnPair` | Unchanged, and still refused in the run above |

All five modules are in the checked core. There is no executable support, and `Agda.Builtin.Strict` isn't reached. There are no postulates and no holes.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA12G/Cases.agda'
agda/caf2/run.sh roots clients/CA12G/Source.agda clients/CA12G/Correspond.agda clients/CA12G/Pair.agda clients/CA12G/Programs.agda clients/CA12G/Cases.agda
agda/scripts/check.sh
```

**Checked, observed, assumed.** Every statement above that names a definition is checked by Agda. The table in section 4 is computed by Agda's evaluator, not by a compiled program. That the rule carries over to `Exp` with one clause for each module is my judgement.

## 9. The next decision

**Should the source language get this constructor?** I recommend waiting for a client that needs it, such as a certified guard that takes a pair of draws apart. The rule is then ready: add `e of-pair b` to `Exp` with the rule of section 2, give `Tr` the constructor `Trᴾ`, and let `certify` propose the term. The proofs of `Pair.agda` become the new clauses, and `Narrow` needs one that isn't written yet. `MatchOnPair` would then have to be replaced by a refusal of something else.

If that isn't wanted, `Means` is still useful: a new construct can be tried in a file of its own, without a change to the core. For the joint review, a guard that only tests for a pair must be given `built`, and not `observePair`.
