# CA3 — Take the source and the observers from the declarations

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows [the review of CA2](REVIEW-CA2.md) (section 2) and [REPORT-CA2](reports/REPORT-CA2.md) · [Work streams](STREAMS.md)

**Owner:** the Cubical Agda stream. **Base:** `main` as it is when the work starts, at or after `f07fa1de`. **Files in scope:** `agda/`, `doc/reports/REPORT-CA3.md`, `doc/trace/CA3.md`. **Depends on:** nothing else in this round. Tim asked for the next tasks after Astra's review, which recommends this step, bounded as below.

If a check inside `agda/` is to read a file outside it, or the reverse, `scripts/change_routes.py` has to change in the same pull request. None is expected.

## Goal and scope

CA2 gave source terms a meaning of their own, but the nine terms were written by hand beside the declarations. That link is what this step makes: from a declaration, the source term, the generated name and the observer, each checked against something that didn't come from the same place.

Parts, in stop order:

- **CA3.0** The statement that CA4 is to prove, written down as a type before anything is generated: for an accepted closed expression, its value and the lifted program with the empty path of choices, a correspondence between `e yields v` and `Derivation [] (observe (lift e [])) v`, with the declaration link and the observer named in it. No proof.
- **CA3.1** The source term from a declaration, and a refusal that names the clause.
- **CA3.2** The table of names made when a declaration is generated, and checked.
- **CA3.3** Observers made from a type.
- **CA3.4** The boundary around `Meaning`, checked through all local imports.

## What was checked before this brief

Run with the pinned toolchain, in a copy of `agda/`:

| Question | Result |
| --- | --- |
| The review's two readings at input 1 | `shared` gives 0, 2 and `freshCalls` 0, 1, 1, 2. The recursor with `x₀ + x₀` as its step gives 0, 2, so it would lose the second one |
| `let x = fresh coin in x + x` | 0, 1, 1, 2: the marker is copied with the term |
| `bind x ⇐ coin inn pair (fresh coin) x` | The generated program gives (0,0), (0,1), (1,0), (1,1), the source (0,0), (1,0), (0,1), (1,1): the same bag, another order |
| A recursion with a changing accumulator, `acc (suc n) m = acc n (suc m)` | The generator accepts it today, and the source language can't express it |
| A `match` on a pair | The generator accepts it, and the source language has no eliminator for pairs |
| A table entry checked by generating the declaration again and comparing the clause bodies | Accepts `twice`, `_+_`, `upTo`, `sharedCoin`, `freshPair`. Refuses `oneᴸ` for `twice`, `freshCoinsᴸ` for `sharedCoin`, and a caller made with a wrong table, which has the right type and answers 1 |

The last check compares bodies only, not patterns or telescopes. It can't see a fault of the generator itself, because it asks the same generator twice. **Not run:** any reifier.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| A1 | What is accepted | Constructors, variables, `failure`, `⁇`, `bind`, pairs, calls of declarations that were accepted before, and one recursive call on the immediate predecessor with the other arguments unchanged. That call may be used again through `bind` |
| A2 | What is refused, naming the declaration and the clause | Two recursive calls, a changed argument, recursion on anything but the predecessor, a `match` on a pair, any other construct. Nothing is added to the source language to admit an example |
| A3 | Independence | The reader of source terms doesn't call the generator's traversal of terms, or the reverse. They may share the eta-expansion of `bind`, since without it neither sees the declaration as written; record it as the one shared step |
| A4 | The type of the result | The term is unquoted at `Exp` with the context and type computed from the declaration, so Agda checks scope and types. Argument order isn't visible to types: one test has two arguments of one type that the function treats differently |
| A5 | The nine handwritten terms | They stay, as expected values. A difference such as an unfolded constant is allowed when it is listed with its reason |
| A6 | The table | An entry is made only by the command that generates the declaration, with the source name, the generated name, the entry point and its options. A lookup checks for a missing, a doubled and a conflicting entry, then compares as in the trial above, patterns and telescopes included |
| A7 | `liftFunWith accept-copies` | Outside. An entry made with it is refused by the certified entry point |
| A8 | A generated body corrupted under the right name | Two answers to it: the comparison of A6, and an example at input 1 whose expected answer is written by hand. A fault of the generator that both miss is CA4's; say so in the report |
| A9 | Observers | Made from the type, but the meaning of a whole value stays the handwritten one in `Meaning`. No expected answer is computed from the generated table |
| A10 | The import boundary | `check.sh` walks the local imports of every module under `Meaning`, with `Base` and `Bag`, and refuses a path to the runtime, however long |

## Tests

| Id | Test |
| --- | --- |
| T1 | The nine declarations of CA2 give their nine terms. The printed term, its declaration and its options are kept as expected text |
| T2 | `freshCalls`, the accumulator and a match on a pair are refused, each with its clause. `shared` is accepted and gives 0, 2 at input 1 on both sides |
| T3 | `oneᴸ` for `twice` in a caller: refused though the types agree. Then `twice`'s generated body is changed under its own name: refused, and separately caught by the hand-written answer |
| T4 | A missing, a doubled and a conflicting entry: three refusals with three messages |
| T5 | `pair 0 1`, a pair whose second field fails, and two different choices. An observer that swaps the fields, one that reads the first twice and one that skips the second each fail at least one of them |
| T6 | A dependency from `Kics.Bag` to the runtime, added in a scratch copy: refused, with the path |
| T7 | `let x = fresh coin in x + x` beside `bind x ⇐ fresh coin inn (x + x)`, with the reflected terms printed |

## Acceptance criteria

1. For each accepted declaration, term, table entry and observer can be read in the checked output.
2. Each fault of T3 to T5 is refused, or is listed as an obligation of CA4 with the reason.
3. `--safe` and the cubical-compatible core as before; no change to `agda/toolchain.nix`.

## Out of scope

Unknowns, narrowing, general recursion, pair elimination, any proof of the statement of CA3.0, and work on CA4 to CA6.

## What to report back

The report says which of CA1's and CA2's declarations are outside the fragment and by which clause, what the comparison of A6 costs in seconds, and whether `parts` lists each nonempty approximation once on the accepted types (the review's first question for CA4), as a test and not as a proof. Stop for review after this step.
