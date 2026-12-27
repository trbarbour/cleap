# Report: step CA27A (where the shorter key list loses a known "cut", for every budget)

27 December 2026 · Claude for Timothy Barbour · Brief [CA27A](https://github.com/trbarbour/cleap/pull/1016) · Builds on [CA19F](REPORT-CA19F.md), [CA20F](REPORT-CA20F.md) and [CA25A](REPORT-CA25A.md) · Trace [`doc/trace/CA27A.md`](../trace/CA27A.md) · Base `d4b040b4` · Sources [`agda/clients/CA27A/`](../../agda/clients/CA27A), [`agda/test/refused/CA27A/`](../../agda/test/refused/CA27A), [`agda/ca27a/`](../../agda/ca27a)

## 1. Answer

**The family is proved, for every solver budget k from 2 on.** On `late 1 (2k - 2) 2` with fuel one CA19F knows that the search is cut, and the shorter list for the solver leaves the status unknown, whatever evidence it has. So no fixed budget makes the shorter list safe.

**The proof covers the neighbours too.** For every budget k of at least 1 and every length l of at least 1:

| Length and budget | CA19F | Shorter list, any evidence |
| --- | --- | --- |
| l + 2 < 2k | unknown | unknown |
| **l + 2 = 2k** | **cut** | **unknown** |
| l + 2 > 2k | cut | cut |

So on `late 1 l 2` with fuel one the family is the only loss. The settled outcome of both users is always the ordinary search's: no answer, and cut.

It is a study in the verified core. Nothing that landed is changed.

## 2. Why the two part

`late 1 l 2` pays `y + y + x = 1`. `y` is 0 or 2 by one choice, y₀. `x` is 2 after each of l choices x₀, x₁, …, and 0 if all of them go the other way. No way pays 1.

Each check looks at k constraints at most, and passes on the rest as a debt. A hint at a place of `y` asks for y₀ = 0 and for all l bits of `x`, which is 2k - 1 constraints.

| Check | Told | Looks at | Owes then |
| --- | --- | --- | --- |
| At the root | 2k - 1 | y₀ and the first k - 1 bits of `x` | the last k - 1 bits |
| y₀ goes to 2 | 1 | the debt and this one | refuted, by both solvers |
| y₀ goes to 0 | 1 | the debt and this one | nothing |
| At the second `y` | 2k - 1 | as at the root | the last k - 1 bits |
| **At `x`** | **a contradiction, 2 constraints** | **the debt and its first half** | **see below** |

At `x` one is still to pay and `x` can't be 1. The hint is then a contradiction about the first key of the solver's own list: this key is 1, and this key is 0.

- **The shorter list begins with y₀.** The first half says y₀ = 1, and y₀ = 0 is decided. The solver refutes, and the branch is skipped. There is no fuel for the keys of `x`, so no evidence settles the status.
- **CA19F's list begins with x₀.** The first half says x₀ = 1, which the hints ask for anyway. The second half isn't looked at. The search goes on into `x`, has no fuel, and so finds the cut itself.

Up to there both solvers owe the same bits in the same order, and at the last check both look at exactly k constraints (`where-they-part`). CA19F knows more because it saw less.

With one choice less the debt is shorter by one, CA19F refutes too, and then it knows nothing either. With one choice more neither refutes.

## 3. Why a budget of 1 is different

For k = 1 the formula gives a length of 0. That `x` is just 0 and has no key. One unit of fuel is then enough for y₀, and whoever has evidence knows that the search ends. For every other length both know the cut at a budget of 1.

A loss at a budget of 1 needs another query. CA25A's `late-twice 3 1 2` is one. It reads `x` twice (`read-twice`).

## 4. What is proved

| Statement | Name in `Right` |
| --- | --- |
| **On the family CA19F tells "cut", and the shorter list nothing** | `critical` |
| The debt in its order, the k constraints looked at, and the two results of the last check | `where-they-part` |
| Shorter: neither knows | `shorter` |
| Longer: both know | `longer` |
| If CA19F knows "cut" and the shorter list never does, the length is on the family | `only-there` |
| The settled outcomes | `settled` |

These speak of the landed `ask-quick` and `ask` of CA19F and CA20F on CA25A's generated query. No case is computed for them: the length and the budget are variables.

**How.** `Steps` says what one check does for any budget. If one valuation satisfies all that it looks at, it passes and owes the rest. If a constraint contradicts the store or an earlier one, it refutes there. `Family` has the keys, the two lists and the hints for every length. `Walk` follows the search once, for any list of keys, and only its last check asks which key comes first.

## 5. What was checked

- **Closed cases, by computation** (`Controls`): all lengths from 1 to 4 at a budget of 2, the next member with its two neighbours, and budgets 1 and 3 beside the first member.
- **The compiled clients against an account in Python**, 4,509 requests: four verdicts, the settled outcome, and the nodes, constraints and skips of both reports. All agree. The theorem is right for the 312 of them that it speaks of, with budgets up to 12 and lengths up to 26.
- **The work on the family.** Both solvers look at 5k constraints. CA19F visits three nodes and the shorter list two. This was counted for k from 2 to 12 and isn't a theorem.
- **Two refused files.** `OneShorter` claims the family with one choice less, and `KnownAnyway` claims that the shorter list knows the cut.

## 6. Limits

- **One query, one target, one value and fuel one**, at the empty supply.
- With other targets, values or fuels there are losses too. The account finds 23 of them among the 4,197 other requests, for instance with a value of 3 at the same lengths, and with fuel 2 at length 3 for a budget of 2. They are counted, not explained.
- A budget of 0 isn't covered by the theorem. No check refutes anything there.
- No time was measured.

## 7. What this means for the shorter list by name

A larger budget is no protection. A client that must never know less than CA19F has to repair the first key, as `Use.safe-keys` of CA25A does.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca27a/roots.txt)`: exit 0.
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27a/run.py check'`: about three minutes.
- `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec`: passed.
- `agda/scripts/check.sh` runs in CI and is what this step lands on. I didn't run the whole of it here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
