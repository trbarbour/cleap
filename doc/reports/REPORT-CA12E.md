# Report: step CA12E (derive translations for deterministic recursion)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12E](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-AFTER-488.md#ca12e) · Trace [CA12E](../trace/CA12E.md) · Base `358a91a1` · Sources [`agda/clients/CA12E/`](../../agda/clients/CA12E)

## 1. Answer

**Yes. A match on a number whose step allocates no choice needs no handwritten translation.** Two macros in a private module produce the proof from the source term, and Agda checks it against the generated program. They cover the zero test, the predecessor that fails at zero, `weigh`, and every other match in `Kics.Examples` except `upTo`, whose step chooses.

- **The premise that justifies an empty step region is a certificate, and not a look at the text.** A function is *quiet* if its own translation has the empty region (`Quiet`). A step may call quiet functions only.
- **Text alone would be wrong.** The step of `throughOther` is `suc (other (throughOther n))`. It contains no choice, and `other` draws a coin. [`step-not-quiet`](../../agda/clients/CA12E/Meaning.agda) proves that no translation of this step with an empty region exists, whatever rules one might add.
- **A quiet certificate says something about running programs.** For any arguments, any caller's state and any demand, a quiet function leaves every decision as it was, except for choices that its arguments hold (`decides-nothing`).
- **Nothing in the shared generator or library changed.** All proofs are in the compatible core.

## 2. What is accepted

`quietly q R f` proves that nothing in `f` chooses. `stepwise q t R f` proves the ordinary translation of a match whose step is quiet and whose arm for zero may choose. `q` names the quiet certificates of the callees, and `t` the ordinary ones, for the arm for zero.

| Part of the declaration | Accepted | Premise that the rule needs |
| --- | --- | --- |
| The function | One or two arguments, at most one matched, in either place | `position` of the matched variable |
| Step: variable, numeral, `suc`, `pair`, `failure`, `bind` | Yes | The parts have empty regions, so the union is empty and separation is trivial |
| Step: a call with up to two arguments | If the callee has a quiet certificate | The callee's region is empty, and so are the arguments' |
| Step: `_⁇_`, or a callee without a quiet certificate | Refused by name | There is no rule |
| Recursive call | Once at most, on the immediate predecessor, other argument unchanged. Its result may be shared with `bind` | Its place in the supply, which the producer computes from the source term |
| Arm for zero | With `quietly` like the step; with `stepwise` whatever `Link.Derive` covers | Its region lies below its own place |

The rule itself is one lemma in two forms, `match⁺` and `match°` in [`Quiet`](../../agda/clients/CA12E/Quiet.agda). The recursion's freshness premise holds because the step has nothing that the calls below could collide with. The four equations of the generated function hold by `refl`, against the original lifted body.

## 3. The examples

| Declaration | Shows |
| --- | --- |
| `isNought`, `below` | A zero test, and a predecessor whose arm for zero fails |
| `weigh`, `_+_`, `twice`, `isZero` | The library's quiet matches; the matched argument is the second in `weigh` and the first in `_+_` |
| `shared`, `ending` | An arm for zero that draws a coin, with a quiet step |
| `less` | A step that calls `below`, which itself matches and can fail |
| `interleave`, `sharing`, `halves` | The other argument used in the step, a shared recursive result, a pair as the result |
| `throughAgain` beside `throughOther` | One text but for the callee |

**Comparison with independent translations.** [`Compare`](../../agda/clients/CA12E/Compare.agda) takes `bind x ⇐ coin inn weigh x x` and `bind x ⇐ coin inn less (suc x) x`. For `weigh` the other translation is the one that step CA4 wrote by hand. For `less` I wrote one with the primitive constructors and different regions. In both queries the two translations send **every source derivation to the same way through the program** (`weigh-alike`, `less-alike`). The second query yields 1 twice, once for each side of the coin, and `two-ways` proves that these are different ways. So the comparison sees more than answers. It covers these two queries and isn't a theorem about all pairs of translations.

## 4. The controls

Each file in [`agda/test/refused/CA12E/`](../../agda/test/refused/CA12E) names its accepted neighbour.

| Refused | By | Accepted neighbour |
| --- | --- | --- |
| `IndirectChoice`: a choice through a callee | Producer: no quiet certificate | `throughAgain°` |
| `OrdinaryCertificate`: that callee's ordinary certificate passed off as quiet | Agda: the region isn't empty | `throughAgain°` |
| `ChoiceInStep`: `upTo` | Producer | `endingᵗ` |
| `WrongPredecessor`: the recursive result in place of the predecessor | Agda, at the equation for `suc` | `predecessor°` |
| `AlteredStep`: a constructor fewer | Agda, at the equation for `suc` | `weighs°` |
| `StrayCall`: the recursive call at another place | Agda, at the equation for `suc` | `endsᵗ` |
| `MovingArgument`: a recursion that changes its other argument | `certify`, which has no source term for it | `weigh°` |
| `ThreeArguments` | Producer | `weigh°` |

For the three refused at the equation for `suc`, the pair of program and source term is given directly, without a registry. So the proof obligation catches them, and not only the registry's comparison with the generator.

**A finding: a wrong place isn't always refused, and rightly.** The program of `weigh` with its recursive call at another place is accepted (`elsewhere°`). No part of `weigh` reads its supply, Agda sees this, and the two programs are equal by definition. So a control on places must use a function that chooses somewhere.

## 5. What is left by hand

- **A step that chooses,** such as `upTo`, or one that calls a function that does. The rule `rec⁺` covers it, given a region for the step and a proof that it is apart from the recursion. Producing these from places is the next step up.
- **More than two arguments,** in the function or in a call. The rule doesn't depend on the arity; the brief's limit does. CA12F has the rule for calls.
- **The list of certificates.** The caller names each callee's certificate, as with `Link.Derive`.
- **What the source language lacks:** a recursion that changes its other arguments, two recursive calls, nested matches, matches on pairs.
- **The user's intention.** A derived translation links the program to the declaration, whatever the declaration says.

## 6. Cost of checking

One module proves the same four statements, for `_+_`, `twice`, `weigh` and `isZero`. The figures are medians of seven interleaved runs after one warm-up, on one machine with nothing else running ([record](../../agda/ca12e/recorded/cost.txt), [samples](../../agda/ca12e/recorded/samples.csv)).

| Module | Seconds, imports included |
| --- | --- |
| Imports alone | 1.44 |
| By hand, program and source term named | 1.53 |
| Derived, program and source term named | 1.42 |
| By hand, statement taken from the registry | 3.32 |
| Derived, statement and proof taken from the registry | 5.31 |

**The derivation itself costs nothing that this measurement can see.** The registry costs about half a second at each use, because `check` recomputes every entry, and a derived proof uses it twice: once for the statement and once for the producer. The second use adds no assurance, since the statement already fixes the program and the source term.

## 7. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh` | Exit 0 in 961 s on four cores: 64 sources, 246 files of clients and refusals, and the parts `clients`, `generator`, `collision` and `routes` |
| `agda/caf2/run.sh roots`, all seven modules | Exit 0: in the compatible core. None excluded, and there is no executable support |
| `mypy --strict agda/ca12e/cost.py` | Clean |

**Checked by Agda:** every statement above that names a definition. **Measured:** section 6. **Assumed:** Agda 2.8.0.2 in its compatible mode, and the builtin types that the audit lists. The macros aren't trusted, since their output is checked. **Not compiled:** nothing here is run outside the type checker.

**Limits of the claims.** The proofs of `not-quiet` concern the declarations named, at one supply and argument each, which is enough to refute a certificate. There is no theorem that the producer succeeds on every declaration in the fragment. The examples show it for those listed.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA12E/Compare.agda && agda clients/CA12E/Meaning.agda && agda clients/CA12E/Neighbours.agda'
agda/caf2/run.sh roots clients/CA12E/{Quiet,Produce,Programs,Derived,Meaning,Compare,Neighbours}.agda
agda/scripts/check.sh studies1 studies2
```

## 8. Recommendation

1. **Adopt `Quiet` and the two match rules in `Link`,** in a change of its own after review. They are 120 lines with one new idea, and they replace four of the pilot's six handwritten recursions outright, and `shared` once `coin` has its certificate.
2. **Then let `Link.Derive` try the quiet rules for a match.** Its `term` is private, so [`Produce`](../../agda/clients/CA12E/Produce.agda) repeats its traversal. One traversal with a table of rules, as here, would serve both.
3. **Take the registry check out of the producer** when the goal is already known. That would save about two fifths of the time in the last row of section 6.
4. **Try it with CA12F on a disposable copy,** as the brief plans. The two meet in the rules for arguments alone.

These are changes to shared modules and belong to the coordinator. No decision from Tim is needed now.
