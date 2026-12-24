# Step CA10B: a right-first search with a proof of its own (24 December)

Source: `doc/TASK-CA10B.md` (PR 453). Report `doc/reports/REPORT-CA10B.md`. New files only, under `agda/clients/CA10B/`, `agda/test/refused/CA10B/` and `agda/ca10b/`. The shared modules, `check.sh`, `ci.yml` and the pin are unchanged, and nothing from another CA10 thread is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Right before left at every open split, joined in that order, by a recursion of its own | `Provider.searchᴿ` | Accepted; the fault `left-first` of `ca10b/check.sh` |
| Bit meanings, branch-local decisions and fuel per path kept | `Provider.searchCᴿ`; `Derivation` of the runtime as the meaning | Faults `reversed-bits` and `leaked-decision`; `shared-below` |
| 1: same status for every state, tree and fuel | `Mirror.same-status` | Core |
| 1: reversal of the list, and a position bijection with its order | `reversed`; `mirror`, `opposite` | Core |
| 1: same labelled derivation under the correspondence | `same-label` | Core; `refused/CA10B/CrossedReader` |
| 1: injection at cuts, bijection on exhaustion with that forward map | `Reader.readᴿ`, `read-onceᴿ`, `exactᴿ`, `exact-readᴿ` | Core; `refused/CA10B/AllFromCut` |
| 1: structural recursion | `Reader` uses nothing about `search` | Its 13 imports, and the names that it opens |
| 2: any `Translation`, at empty decisions, separate facts | `Link.foundᴿ`, `onceᴿ`, `allᴿ`, `agreesᴿ`, `finishesᴿ`, `enoughᴿ` | Core |
| 2: bags compared on exhaustion | `bag-of-source`, `bag-of-ca8`, `bag-keeps-source` | `Examples.as-source`, `as-ca8` at every number and fuel |
| 2: exhausted example with unequal lists; why `this-run` fails | `unequal`, `never-this-run`, `no-certificate` | `refused/CA10B/ThisRun` |
| 3: failure, decided at zero fuel, open zero-fuel cut, asymmetric nested cut, shared decisions, equal values | `Examples`: the equations by `refl`, `uneven`, `shared`, `shared-below`, `twice` | Core |
| 3: reversed bits caught by labels though a bag survives | `Controls`: `labels-wrong`, `bag-survives`, `no-reader`; also `no-reader²` | `refused/CA10B/ReversedBits` |
| 3: compiled small case, what forces evaluation, list order against evaluation order | `Observe`, `Lazy.same-search`, `ca10b/Main.agda` | `ca10b/check.sh`, by hand |
| Closure and modes of each root | `ca10b/imports.txt` | `ca10b/check.sh`, with a planted import |

## Decisions, and what was rejected

**The reader is proved again along the tree**, and isn't the old reader carried over the correspondence. Carrying it over is shorter, but the new provider would then rest on the theorems about the old one. The correspondence is a separate module, and nothing in `Reader` needs it.

**Both the reversed list and the position bijection.** The equation between lists is what most clients would use. It can't say which of two equal values is which, so `mirror` is built along the tree and `opposite` states its order by index.

**No second `Certificate` and no `Answers`.** The first can't exist for this provider (`no-certificate`). The second belongs to CA10A, and its adapter needs the four facts of `Link` and nothing else.

**The provider uses the runtime's `join`**, so that status and answers are combined by the same code. That this join evaluates both outcomes first was found by running it. `Lazy` shows the cause and isn't proposed as the provider.

**Faults are put into a copy of the provider** by `ca10b/check.sh`, and written out in `Controls` where a theorem about them is wanted.

## Left open

The adapter to CA10A's interface. Which scheduler to choose, and whether `join` should be lazy. Infinite trees, which this runtime doesn't have.
