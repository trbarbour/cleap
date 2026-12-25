# Report: step CA12H (a declaration against an independent source)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12H](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-AFTER-488.md#ca12h) · Trace [CA12H](../trace/CA12H.md) · Base `358a91a` (#488) · Sources [`agda/clients/CA12H/`](../../agda/clients/CA12H), [`agda/ca12h/`](../../agda/ca12h)

> **Since then** ([CA11J](../trace/CA11J.md), change 6): the first proposal of section 8 is carried out. `Kics.Examples` has `outerOfTwo` and `innerOfTwo`, with handwritten terms in `Agreement`, which now refuses both shifted uses. `replay.sh` expects that.

## 1. Answer

**The three entries are what their declarations say.** I wrote the expected source terms of `sharedCoin`, `freshCoins` and `twoWayPair` by hand from their text. The terms in the registry are equal to them by `refl`, with every binder, use and call.

**The remaining risk is real, and the study has a gap there today.** The generator and the reader of source terms both take their input from one helper, `expandBinds`. I put a fault into a copy of it: in a `bind` directly inside a `bind`, a use of the outer variable becomes a use of the inner one. The pilot's whole check of #488 still passes: all 64 sources and all 231 clients and refusals. The reason is that no declaration in `Kics.Examples` reads an outer binder from inside a second one. One handwritten term finds the fault.

**No comparison of the two outputs with each other can find such a fault.** This is a theorem for a miniature of the generator (section 3).

## 2. The expectations

[`Expected`](../../agda/clients/CA12H/Expected.agda) imports the source language and nothing else: no reifier, generator, registry or example. The replay script checks that with Agda's own dependency graph.

| Declaration | Expected term | Expected looks at a draw |
| --- | --- | --- |
| `sharedCoin = bind x ⇐ coin inn (x + x)` | One binder, read twice | 0, then 0 again |
| `freshCoins = coin + fresh coin` | No binder, two calls of `coin` | 0, then 1 |
| `twoWayPair = bind x ⇐ (0 ⁇ 0) inn pair x x` | One binder over a draw between equal values | 0, then 0 again |

[`Entries`](../../agda/clients/CA12H/Entries.agda) compares these with the entries. A macro takes the declaration's name to its entry after the registry's usual check, so I never name a generated term. `Agreement` already compared these declarations with handwritten terms, after replacing each call of `coin` by its body. The comparison here has no such step.

**The programs are compared by origin.** `origins` replaces the identities in a program's tree by numbers, in the order in which they are first met. Two theorems in [`Origins`](../../agda/clients/CA12H/Origins.agda) say what this keeps:

- A renaming that keeps different identities apart doesn't change the origins (`origins-renamed`).
- Trees with the same origins are one tree under two lists of names, neither with a repetition (`same-origins`).

The trees of `sharedCoin` and `freshCoins` have the same shape and the same leaves. Only the numbers differ.

**The two ends meet.** [`Joined`](../../agda/clients/CA12H/Joined.agda) proves that each generated program has, one to one, the derivations of the **handwritten** term. Nothing about the generator or the reifier is assumed there: they proposed two terms, and both were judged.

## 3. Which check finds which fault

[`Mini`](../../agda/clients/CA12H/Mini.agda) is a miniature of the generator as a pure function: a front end, then one reader for the source term and one for the program.

> `any-front`: for **every** front end and every closed text, the two outputs correspond, one derivation to one.

So a fault in the front end is invisible to a repeated run and to a proof of translation alike. In [`Faults`](../../agda/clients/CA12H/Faults.agda) each row is a computation. ✓ means that the check finds the fault.

| Fault | Declaration | Run it again | Outputs against each other | Set of answers | Bag of answers | Origins | Source term |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Shifted use, source reader only | `pair x y` | – | ✓ | – | – | – | ✓ |
| Shifted use, source reader only | `x` of two coins | – | – | – | – | – | ✓ |
| Freshened use, source reader only | `x + x` | – | ✓ | – | – | – | ✓ |
| Shifted use, both | `pair x y` | – | – | ✓ | ✓ | ✓ | ✓ |
| Freshened use, both | `x + x` | – | – | ✓ | ✓ | ✓ | ✓ |
| Freshened use, both | `pair x x`, equal values | – | – | – | ✓ | ✓ | ✓ |
| Shifted use, both | `x` of two coins | – | – | – | – | – | ✓ |
| Freshened use, program only | `x + x` | – | ✓ | ✓ | ✓ | ✓ | – |

The last three answer columns look at the program, and the last column at the source term. **The source term finds every fault in the first seven rows, and only a check on the program finds the eighth.** Together, the handwritten term and the proof of translation cover both.

**The control with equal values** is `bind x ⇐ coin inn (bind y ⇐ fresh coin inn x)` against the same with `y`, certified by the unchanged generator ([`Programs`](../../agda/clients/CA12H/Programs.agda)). The answers are 0 and 1 for both, in the same order. The origins are equal too, since which of two equal draws is read is a matter of names. Two things tell them apart, the source term and, for one who knows where the generator puts things, the identity itself.

## 4. The same faults in the real generator

`agda/ca12h/replay.sh faults` puts four patches into copies of `Kics.Lift` or `Link.Reify`.

| Patch | First found by |
| --- | --- |
| Shifted use in the source reader | Only `CA12H.Programs`, at `outerᴱ` |
| Shifted use in the shared helper | Only `CA12H.Programs`, at `outerᴱ` |
| Shared draw written out at each use, marked `fresh`, in the shared helper | Handwritten controls: `Kics.Tests`, `Agreement`, `CA12H.Entries`. `Reuse` and `Translated` fail too, since their proofs were written for the right shape. The registry's own check accepts it |
| The same without the marks | The check on copies, at the first such declaration |

For the first two, "only" means that the whole check of #488, without the files of this step, passes on the faulty copy. I didn't look at open PRs.

## 5. What is compared with what

| Layer | Checked against the next one by | What stays open |
| --- | --- | --- |
| What the user means | Nobody but the user | My expectations are one reading of the text. If I misread it, they are wrong in the same way |
| Written text | The replay script checks that the five quoted lines are still there. I read them | No program inside Agda can see the text |
| Elaborated declaration | [`Elaborated`](../../agda/clients/CA12H/Elaborated.agda): three handwritten definitions equal the host's | That Agda elaborates and reflects correctly |
| Source term | `Entries`, by `refl` | That the meaning in `Meaning.Demand` is the wanted one |
| Program | `Joined`, by the study's theorem | Order of answers and fuel. The compiled code |

**`letFresh` shows that the layers differ.** Its text is `let x = fresh coin in x + x`, one name for one draw. Agda writes the draw out twice before anyone can look, and the entry has the term of `freshCoins`. The registry accepts that rightly. A person who expects one draw is contradicted only by a term that they wrote down first. This was known from CA2 and CA3; the comparison makes it a checked statement.

## 6. Limits

- Three declarations, two of my own and one `let`. No recursion, no arguments: `plus` alone is a recursive term here.
- `any-front` is about the miniature. The real generator is a command, so Agda can't quantify over its faults. Section 4 is the evidence for it, by four examples.
- `origins` says nothing about parts of a program that nobody looks at. A dropped unused binder shows in the source term alone.
- The rows of numbers that `Faults` compares are only known to be equal for equal terms. A success is always `refl` on the terms themselves.
- One author wrote the expectations and the study's reader has the same model behind it. Independence here is of code and not of people.

## 7. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh` on a clean checkout | Exit 0 in 16 minutes on four cores: 64 sources, 245 clients and refusals (14 of them this step's, in the group `CA12H`), and all other parts. The replay script's header changed by one word afterwards |
| `agda/caf2/run.sh roots` for the nine modules | All nine in the compatible core, under `--safe -W error`, reaching 12 to 48 modules each. The builtins are listed in the trace |
| `agda/ca12h/replay.sh` | Exit 0 in 3 minutes on four cores: the expectations rest on the source language alone, the text is unchanged, and the four faults come out as in section 4 |
| The whole check on copies with a shifted use, without this step's files | Exit 0 for the shift in the shared helper and for the shift in the source reader: 64 sources, 231 clients and refusals, and the parts `clients`, `generator`, `collision` and `routes` |

All nine modules are in the class **verified core**. There is no executable support, nothing is compiled, and `Agda.Builtin.Strict` is not reached. The Agda issues 9031, 9032 and 6990 concern features that these modules don't reach, according to the audit.

**Replay**, from the repository's root:

```
agda/ca12h/replay.sh
agda/caf2/run.sh roots clients/CA12H/{Expected,Shape,Origins,Elaborated,Entries,Programs,Joined,Mini,Faults}.agda
agda/scripts/check.sh
```

## 8. Proposed next decision

1. **Close the gap in the shared examples.** Add a declaration that reads an outer binder from inside a second one to `Kics.Examples`, and one line with its handwritten term to `Agreement`. It is a shared change, so it belongs to the coordinator. Until then `CA12H.Programs` guards the case in the pilot's check.
2. **For a new form of the source language, ask for one handwritten term for each kind of binder**, next to the proof of translation. The proof covers the program, and the term covers what the proof takes for granted. CA12G's match on a pair would bind two variables at once, which is where a shift is likeliest.
3. **Don't build more.** A second parser or a verified reflection engine would cost much and would still leave the first two layers of section 5 to a person.
4. **Lean:** I checked nothing there. The question to ask is the same: does any example read an outer binder from inside a second one, and is its term written by hand?
