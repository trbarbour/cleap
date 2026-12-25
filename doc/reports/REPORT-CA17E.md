# Report: step CA17E (what a client may rely on that reads answers one by one)

25 December 2026 · Claude for Timothy Barbour · Brief [CA17E](../TASK-AGDA-ROUNDS.md#ca17e), cut to what PR 586 left ([review through #621](../REVIEW-AGDA-THROUGH-621.md)) · Trace [`doc/trace/CA17E.md`](../trace/CA17E.md) · Base `4a1da31a` · Sources [`agda/clients/CA17E/`](../../agda/clients/CA17E), [`agda/test/refused/CA17E/`](../../agda/test/refused/CA17E), [`agda/ca17e/`](../../agda/ca17e)

## 1. Answer

**Yes, reading part of the stream can be certified, and the certificate says exactly how much is known.** Each answer read has its own source derivation, the one that the whole stream has at that place. How much is complete depends on how the reading ended:

| The client asked for k answers and was told | It has | It may conclude |
| --- | --- | --- |
| nothing about the end | exactly k answers | nothing more, even if there are no others |
| `exhausted` | fewer than k answers | these are all derivations of the source, one to one |
| `cut` | fewer than k answers | these are all derivations that the fuel pays for |

This holds for each of the three stores, every program with a certified link, every fuel and every k.

**The memory question has a simple answer: let go of the stream.** A client that keeps the stream while it reads holds every answer, about 41 bytes each on the full tree. The existing `take` and the new reader both hold almost nothing. I had expected `take` to hold its list until the status is read, and that was wrong (section 5).

**So I recommend no new shared interface.** `fold` and `take` of `CA11J.Streams` are enough, and the new theorems speak about `take`. No shared module changes here.

## 2. What was there, and what is new

| Asked for | Already in PR 586 or CA13A | New here |
| --- | --- | --- |
| A consuming fold with the status | `fold`, `fold-is` | |
| A prefix reader | `take`, `take-is`; a seen status means nothing was left out (`take-whole`) | `Reader.read`: at most k answers, folded, and no list |
| A derivation for each answer, never shared | For the whole stream (`answers-of-stream`) | For a partial reading: `derived`, `derived-once` |
| The boundary before the end mark | One example | For every stream: section 3 |
| `cut` against `exhausted` | | Section 4 |
| The hypothesis for covering every derivation | | `covers`, `covered` |
| Memory of a client that keeps the stream | The status first, then the answers (CA13A) | Three ways of reading, with a prefix |

## 3. When the end is seen

`Boundary` speaks of any stream, and not of a search.

| Statement | Name |
| --- | --- |
| With more places than answers, the status is seen | `seen` |
| With as many places as answers, or fewer, it isn't | `unseen` |
| A status that was seen is the stream's own, and there were fewer answers than places | `only-seen` |
| Without a status, all k places were used | `full` |
| With exactly as many places as answers, the client has them all and no status | `exactly` |
| Two streams that differ only in their end give the same reading up to there | `can't-know` |
| The reader gives `take`'s list, folded, and `take`'s status | `read-is` |
| A property of the summary that each step keeps holds when the reading stops | `read-keeps` |

`can't-know` shows that the missing status is no weakness of this reader. A client that wants to know asks for one place more.

## 4. What the answers are

`Certified` places a partial reading in the whole stream, position by position and at the same numbers (`place`, `place-index`, `place-once`). The derivation of an answer is read there.

| Statement, for any store, fuel and k | Name |
| --- | --- |
| Each answer read has a source derivation, and two never share one | `derived`, `derived-once` |
| Its price is within the fuel | `derived-paid` |
| It is the same derivation in each engine's list, and in any finished list of the same source | `in-engine-keeps`, `in-finished-keeps` |
| Once the end was seen, cut or not, every derivation within the fuel was read | `all-paid` |
| Once the end was seen, every derivation was read exactly if the fuel pays for each | `covers`, `covered` |
| After `exhausted` the answers read and the source's derivations correspond one to one | `all-derived` |
| After `exhausted` a value that wasn't read has no derivation | `absent-from` |

**The extra hypothesis for full coverage** is therefore that no derivation costs more than the fuel. `exhausted` shows it. It isn't necessary: a cut may hide nothing but failures, and then everything was read under a `cut` (`Controls.hides-failure`).

## 5. What a reader holds

Most live MB, from one run each that collects after every 64 KB. These are lower bounds ([`memory.txt`](../../agda/ca17e/recorded/memory.txt)). The store is the compressed one, and the client asks for one place more than there are answers.

| Way of reading | Full tree, 4,096 / 16,384 / 65,536 answers | `upTo` 500 / 1,000 / 2,000 | `triangle` 32 / 64 / 128 |
| --- | ---: | ---: | ---: |
| `take`: its list, then its status | 0.04 / 0.06 / 0.07 | 0.11 / 0.16 / 0.27 | 0.13 / 0.30 / 1.01 |
| The new reader | 0.04 / 0.04 / 0.04 | 0.09 / 0.14 / 0.24 | 0.11 / 0.28 / 0.98 |
| The new reader, then the status from the stream that was kept | 0.20 / 0.68 / 2.68 | 0.13 / 0.20 / 0.35 | 0.16 / 0.41 / 1.41 |

- **Keeping the stream is what costs.** On the full tree it grows with the number of answers. Asking for half of the answers holds half as much.
- **`upTo` and `triangle` hold more for other reasons,** the path's decisions and generated numbers, in each of the three ways.
- **Why `take` holds nothing.** Its status is a chain of field selections, one for each answer. GHC's collector shortens such selections by itself. I infer this from the generated code and from the next point, and haven't looked into the collector.
- **It depends on optimisation.** Agda compiles with `-O`. With `-O0` all three ways grow with the number of answers, the new reader too: 10.5, 4.8 and 7.4 MB at 65,536 answers. So neither `take` nor the reader promises anything about memory in an unoptimised build.

## 6. What the reader needs

`Reader` uses the stream's two constructors and the type of the status, and nothing of a search or a store. It imports two modules, `CA13A.Stream` and `Kics.Outcome`. Because the stream's type and its walk stand in one module, the closure also has `Kics.Runtime` and `Kics.Bag`. Moving the type into a module of its own would remove them. That is a shared change, and I don't propose it for this alone.

`Certified` is a module apart. It reaches the search, the prices and the link to the source. A compiled client doesn't import it, and `reading.py` refuses a build that contains it.

## 7. Controls

| Control | Name |
| --- | --- |
| No place asked for; exactly as many as there are answers; one more | `nothing-asked`, `exactly-three`, `one-more-place` |
| A cut on the left with an answer to its right | `cut-left` |
| The value (2,1) read twice, with two derivations, in a run that ends with a cut | `four`, `two-ways`, `ends-cut` |
| Everything read, and told `cut` | `told-cut`, `nothing-more` |
| Refused: a status after exactly the last answer | `StatusAtLast` |
| Refused: full coverage from a `cut` | `CutIsWhole` |
| Refused: the two readings of (2,1) as one derivation | `SameWay` |

## 8. Limits

- The theorems are about values. Memory is measured, on one machine and one version of GHC.
- A reading that stopped can't be continued with this reader: it doesn't return the rest of the stream. A client that wants pages uses the search by rounds or a pausing machine.
- `read` doesn't force its summary. The measured program uses `read!`, which does, and has the same value (`Demands.read!-same`).
- Prices need a program with a link to its source. For a bare tree, `Boundary` holds alone.

## 9. Replay

The study's check covers the five modules and the three refused ones. By hand:

```
nix-shell agda/toolchain.nix --run 'python3 agda/ca17e/reading.py check'       # 2 minutes
nix-shell agda/toolchain.nix --run 'python3 agda/ca17e/reading.py memory'      # 4 minutes
```
