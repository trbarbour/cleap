# Report: step CA5 (what computational univalence adds to reusing a proof)

24 December 2026 · Claude for Timothy Barbour · Scope: [the review of CA4B](../REVIEW-CA4B.md), section 4 · Trace `doc/trace/CA5.md` · Sources `agda/src/Link/Along.agda`, `agda/src/Orders.agda`, `agda/src/Univalence/`

## 1. Answer

**Univalence saves work only when several clients follow one equivalence. In this study an ordinary library lemma saves more, and it computes better.** Proving `along` by hand takes 37 lines, and the library's equivalence for dependent sums replaces them with one. That lemma doesn't use univalence.

| | By hand | Library equivalence | Transport along univalence |
| --- | --- | --- | --- |
| `along` | 37 lines | 1 line | 2 lines |
| Shared infrastructure | none | 7 lines (bridge) | 7 lines (bridge) and 9 (glued family) |
| First client: derivations in which a choice went left | 2 lines | 1 line | 1 line |
| Second client: a test for that, with two laws | 7 lines | no lemma fits, so as by hand | 1 line |
| Forward map on variables | reduces | reduces to the same term | needs a lemma |
| Moved derivation on closed data | reduces | reduces | stuck |
| Moved test on closed data | reduces | as by hand | reduces |
| Compiled and run | yes | no | no |

The line counts leave out statements shared by all routes. The law that connects the two families, 6 lines, is needed by every route.

**Our recommendation:** keep the core proofs explicit, use the library lemma in Cubical client modules, and use transport only where many clients follow one equivalence and none of them needs to run. The decision on CA6 is Tim's (section 7).

## 2. The same dependent sum, three ways

Given a correspondence `c : A ≅ B` and a family `P` over `A`, all three routes relate `Σ b, P (from c b)` to `Σ a, P a`. `Univalence.Compare` proves, for every `c` and `P`:

- The three forward maps are equal. By hand and with the library they reduce to the same term.
- The three inverse maps are equal. The new base, which a caller sees first, reduces to `to c a` by hand and with the library.

The work by hand is a coherence argument: one of the two inverse laws has to be adjusted before the pair of maps fits. The library contains that argument once and for all. Univalence avoids it as well, but the saving over the library is nil.

## 3. A client that depends on a recorded choice

`any-order` relates the derivations of two demands made in either order. The family "choice `i` went left" is defined for one derivation from its own final state. Each side therefore has its own family, and the lookup law of CA4B connects them. Neither family is the other pulled back.

- **First client.** The derivations in which `i` went left.
- **Second client.** A Boolean test for that property, with a proof that it is right in both directions.

Here univalence does what it is meant to do. One path between the two families is built once, and any further client moves along it in one line. By hand the second client needs a new map and two laws. The library has no lemma for such a record.

With these two clients the route by hand is still shorter: 9 lines against 18 by transport with its infrastructure. Each further client like the second would cost 7 lines by hand and one by transport, or about three with an equation for what the moved client computes. So transport would break even at about four or five clients.

## 4. What computes

All of these are checked by Agda, and each `stuck` is a file under `agda/test/refused`.

| Term | Result |
| --- | --- |
| By hand, both clients, closed | Reduces to the literal derivation and `refl`. The compiled driver prints yes for `i` and no for `j` |
| Library, forward, closed | Reduces to the literal derivation and `refl` |
| Library, inverse, closed | The derivation reduces, and the proof beside it is stuck |
| Transport, test, closed | Reduces to `true` and `false` |
| Transport, derivation, closed | **Stuck.** The branch is right, and the equality inside is a transport that never becomes `refl` |
| Transport, test, on variables | **Stuck**, and equal by a lemma |

The stuck terms on closed data come from the core's use of Agda's builtin equality, an indexed family that transport can't reduce. The core uses it so that the same text compiles and checks in three modes. A core written with paths might reduce further. We haven't tested that.

## 5. Controls

- **The swap.** `0 ⁇ 0` has two derivations, and exchanging them is a valid equivalence. A client that counts moves along it, and its answer 2 reduces. For the client that looks at the choice, Agda proves that no path between the families lies above the swap, and that no map does either. Univalence moves a client along the equivalence it is given. It doesn't tell whether that equivalence is the right one.
- **Three ways to count.** For `0 ⁇ 0` there are two derivations, exactly one distinct value, and one proof that a value exists. After truncation the count is gone, as intended.
- **Absence.** To refute every derivation is equivalent to refuting that one exists. For absence, unlike for counting, truncation loses nothing.
- **A search without fuel.** To demand failure and then a coin is exhausted at fuel 0. The coin and then failure is cut at fuel 0 and exhausted at fuel 1. Neither has a derivation. So the correspondence keeps the refutation and doesn't keep the status of a search.
- **Certificates.** A certificate of absence is an amount of fuel, checked by running the search. It is separate from a refutation. The second order above has a refutation at once, from the first order, and has no certificate at fuel 0.

## 6. Cost

| Module | Checking its own text | Peak memory with imports |
| --- | --- | --- |
| `Link.Along` (by hand) | 0.5 s | below 200 MB |
| `Orders` (both clients by hand) | 0.2 s | 200 MB |
| `Univalence.ByLibrary` | 0.1 s | 400 MB |
| `Univalence.ByTransport` | 0.1 s | 410 MB |
| `Univalence.Compare` | 0.3 s | 450 MB |
| `Univalence.Occurrences` | 0.2 s | 590 MB |

Checking is cheap on every route. Loading the Cubical library costs each client module about 3 seconds more. These are single runs, so differences of a tenth of a second mean nothing.

The whole check took 8.9 minutes on four cores, against 8.4 for CA4B. It accepts 53 files and confirms 44 refusals. The faulty generator is still found.

## 7. Limits, and the decision for Tim

- The comparison has two clients and one kind of equivalence. A larger set of clients would favour transport more.
- The library route was measured against a library that has the lemma. Without it, the 37 lines remain.
- `along` now has a module of its own, as the review asks before CA4A's duplicate proofs can go. Nothing has been removed.
- The review also suggests trying the fixed-decisions argument on a small Lean fragment. That belongs to the Lean stream, and we haven't started it.

The bounded question is answered. We recommend **reviewing this step, and then closing the study with CA6 as a short written conclusion**, unless a client appears that needs many transports.
