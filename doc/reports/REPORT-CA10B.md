# Report: step CA10B (a right-first search with a proof of its own)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA10B](../TASK-CA10B.md) · Trace [CA10B](../trace/CA10B.md) · Base `e9da3fd` · Sources [`agda/clients/CA10B/`](../../agda/clients/CA10B), [`agda/test/refused/CA10B/`](../../agda/test/refused/CA10B), [`agda/ca10b/`](../../agda/ca10b)

## 1. Answer

**A second search can be justified without the first one.** `searchᴿ` visits the right child before the left one at every open choice. Its reader, the injection at cuts and the bijection on exhaustion are proved by recursion on the tree, in the compatible core, without `search` or its theorems.

**The two searches differ in order and in nothing else that a client of the outcome can see.** For every tree, starting decisions and fuel, so after a cut too, the status is the same, the list is reversed, and corresponding positions have the same labelled derivation.

**CA8's certificate can't be had for it, and the facts that `Answers` needs can.** The one field that fails is `this-run`, which names the left-first search.

**In the compiled program neither search returns an answer early.** Any observation of an outcome, even its status, first evaluates the whole tree up to the fuel. The cause is how the runtime's `join` is compiled (section 5).

## 2. The provider and its reader

| Fact, for every state, tree and fuel | Name |
| --- | --- |
| Each position has a derivation, labelled with the way to it | `Reader.readᴿ` |
| Two positions never have the same one, also after a cut | `read-onceᴿ` |
| An exhausted run has all derivations, each once | `exactᴿ` |
| The map of that bijection is the reader | `exact-readᴿ` |

The front of a joined list is the right child, so `readᴿ` marks it `inr`. That is the only place where the proofs differ from those of the runtime. [`Mirror`](../../agda/clients/CA10B/Mirror.agda) then compares the two searches:

- **`same-status`** and **`reversed`** are equations.
- **`mirror`** is a bijection between the positions, and **`same-label`** says that it keeps the derivation.
- **`opposite`** is the order theorem. The number of entries before a position and the number before its image add up to the length less one.

The last two say more than `reversed` when answers are equal. For a choice between 0 and 0 the lists are the same, and the front is the left occurrence in one and the right occurrence in the other (`twice-front`).

## 3. The link to the source

[`Link`](../../agda/clients/CA10B/Link.agda) takes any `Translation` between a source expression and a tree. It exports `foundᴿ`, `onceᴿ`, `allᴿ` and `agreesᴿ` separately. They have the types of the four fields of `Answers` in [the joint review](../REVIEW-CA8-CAF1.md). There are also `finishesᴿ` and `enoughᴿ` for the fuel.

- **Bags.** An exhausted run has the bag of the source's own results (`bag-of-source`), and the bag of any finished run with a CA8 certificate for the same source, whatever its tree and fuel (`bag-of-ca8`). The second correspondence keeps the source derivation (`bag-keeps-source`).
- **Which occurrence.** `same-sourceᴿ` ties the reader to CA8's `source` along `mirror`, also after a cut. This is the commuting equation that the [independent review](../REVIEW-AGDA-THROUGH-451.md) asks for. Without it a permuted pair of reader and bijection would pass.
- **The generated queries.** `Examples.found`, `as-source` and `as-ca8` hold for `upTo` at every number, fuel and value, and for the duplicated pair.

**Why `this-run` fails.** `upTo 2` with fuel 2 gives 0, 1, 2 right-first and 2, 1, 0 left-first, both exhausted. `this-run` asks for equality with `search n [] t`. No fuel makes that search list 0 first, so there is no certificate at any fuel (`no-certificate`). Every other field has its counterpart in `Link`. When the lists happen to be equal, as for the pair of zeros, `this-run` does hold. It still says nothing about occurrences: the reader of this step gives the front another derivation than CA8's (`other-occurrence`).

## 4. Tests and faults

`Examples` has by `refl` failure, a choice already decided at zero fuel, an open choice at zero fuel, and a tree with a deeper right side cut at fuel 2. It also has one choice shared by nested positions, and one decided separately on both sides.

| Fault | What still passes | What catches it |
| --- | --- | --- |
| Bits reversed when writing | The bag of `ways`, seen as numbers (`bag-survives`) | The labelled leaves (`labels-wrong`); no reader can exist (`no-reader`) |
| Bits reversed when writing and reading | The list from empty decisions, on the tree tried (`from-none`) | A decision made by the caller (`no-reader²`) |
| A reader that kept the left-first order | Its type, and being one to one (`crossed-once`) | Agreement of labels (`crossed-fails`) |
| Left before right in the provider | | The proofs of the reader |
| The left child also sees the right child's decision | | The same |

**The last two and the first are also put into a copy of the provider** by `ca10b/check.sh`. The provider alone is accepted each time, and `Reader` is refused with a mismatch of terms. The leaked decision stands behind the child's own one, so it couldn't change a lookup of this choice. The type refuses it all the same, since `Derivation` names the exact store.

Four files under [`test/refused/CA10B`](../../agda/test/refused/CA10B) each have an accepted twin: `ReversedBits`, `CrossedReader`, `ThisRun` and `AllFromCut`.

## 5. What evaluation does

The driver runs small trees whose parts report when they are entered, and whose leaves report when their value is computed. `L` and `R` are the left and right children of the root, and `LR` is the right child of `L`. These are the runs on the balanced tree with fuel 2.

| Observed | Left-first | Right-first | Right-first, joined by projections |
| --- | --- | --- | --- |
| Status or count | L LL LR R RL RR | R RR RL L LR LL | R RR RL L LR LL |
| Is there an answer? | the same six | the same six | R RR |
| First answer | the same six, then the value LL | the same six, then the value RR | R RR, then the value RR |
| Last answer | the same six, then the value RR | the same six, then the value LL | the same six, then the value LL |
| All answers | the same six, then the four values | the same six, then the four values | each value just after its leaf |

- **The order of the list and the order of evaluation are different things.** The list order is a theorem. The order in which children are entered happens to follow it here, and no theorem says so.
- **Values wait.** Status, count and the test for an answer compute no value. The first and last answer compute one.
- **The tree doesn't wait.** The runtime's `join` matches on both outcomes, and the generated Haskell examines both before it returns anything. So the first answer costs a full search.
- **The cause was tested, not guessed.** [`Lazy`](../../agda/clients/CA10B/Lazy.agda) joins by projections. Agda accepts the two joins as equal by `refl`, and proves the searches equal. Compiled, the second finds its first answer after two steps.
- **At a cut** the projections stop at the first cut child when only the status is asked. With fuel 1 the balanced tree reports `R` alone. The runtime's `join` still enters both children.

These are observations of one build, with Agda 2.8.0.2 and GHC 9.12.4 at the `-O` that Agda passes. They say nothing about time.

## 6. Replay

```
agda/scripts/check.sh        # the study's check, from a clean tree
agda/ca10b/check.sh          # compiled runs, imports of each root, faults; about three minutes
```

Run on 24 December on a cloud machine with four cores, with these files on the base `e9da3fd` and the unchanged pin (Agda 2.8.0.2, GHC 9.12.4):

| Command | Result |
| --- | --- |
| `check.sh modules` | 106 files accepted, 82 refused as expected. That is eight files and four refusals more than the base |
| `check.sh generator collision`, `check.sh routes`, `check.sh clients` | Passed, as before |
| `ca10b/check.sh` | 115 compiled runs printed and evaluated what `expected.txt` says; three faults refused; a planted import noticed; six roots with the imports of `imports.txt`, all in the core's mode |

I ran the parts of `check.sh` separately. The first run of `modules` stopped at `CrossedReader`: the file was refused for the right reason, but I had written the expected message too exactly. The table has the run after that correction. CI doesn't run `ca10b/check.sh`.

**Trust.** The proofs rest on Agda's core mode, on the shared modules in `imports.txt`, and on Agda's builtin types. `Reader`, `Mirror` and `Lazy` reach 13 or 14 modules, of which three are the pilot's (`Kics.Base`, `Kics.Bag`, `Kics.Runtime`). `Link` reaches 45, among them the builtins for reflection, because `Translation` is defined beside CA8's certificate. No postulate is reachable from a proof. The driver has two, for input and output and for `report`, which uses `unsafePerformIO`. The compiled runs also trust Agda's backend and GHC.

**Cost.** The provider has 22 lines, the reader 108, the comparison 202 and the link 72. Another depth-first order would need a new provider and reader of about that size. `Link` uses `mirror` only for the comparison with CA8.

## 7. Limits

- The trees are finite, and there is no claim about progress as fuel grows. Finishing is inherited from `height`, which counts repeated choices too.
- `source-of` is trusted to be the program that was meant, as in CA8.
- What is evaluated is observed and not proved. Agda's equality can't express it.
- Nothing here compares speed or chooses a scheduler.

## 8. Recommendation

**Use `Link`'s four facts for the second instance of `Answers`**, and keep `same-sourceᴿ` as the test that says which branch ran. Keep `Certificate` for the left-first search alone.

**Consider the lazy `join` in the runtime when the search's cost is next changed.** It is equal by `refl`, so no proof about answers should change. It affects anyone who wants a first answer early. It also affects how CA10C's measurements are read, since today a client pays for the whole search whatever it asks. I haven't changed it, because the runtime is shared, and its effect on memory hasn't been measured.
