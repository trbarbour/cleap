# Report: step CA33Q (first decisions in the words of the source)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA33.md` (PR 1378), CA33Q · Trace [`doc/trace/CA33Q.md`](../trace/CA33Q.md) · Base `f27d4f0abd5d8c968a43e2004cfffa5753be1a74` · Sources [`agda/clients/CA33Q/`](../../agda/clients/CA33Q), [`agda/test/refused/CA33Q/`](../../agda/test/refused/CA33Q), [`agda/ca33q/`](../../agda/ca33q)

## 1. Answer

**An answer such as "the number of short pieces isn't 4" can be given before the search, if it is first translated into the search's own name for that question.** `names-at` does this for the guide's `joined`. After any list of such answers the search returns the same outcome **at every supply**, for all numbers and every fuel (`mapped`, `any-two-supplies`). That outcome is CA33B's loops over what the answers leave of the two draws, and no name or supply is in it.

**It leads back to the declaration.** At every supply the search returns exactly those pairs that `joined` yields, that the answers still permit, and whose open questions fit into the fuel (`found-is-yielded`, `yielded-is-found`).

**Without the translation this fails,** and no fixed list of names can replace it (`no-list-for-all`).

## 2. The translation

A question is "is the number of short (or long) pieces v?". Its name depends on three things:

| Needs | Because | Without it |
| --- | --- | --- |
| the supply of the call | the draws' places are made from it | CA33A's preset at another supply does nothing, and (4, 0) comes back (`wrong-supply`) |
| the draw's upper bound | the draw starts there and counts down | the name of "is it 3?" in a draw up to 3 is that of "is it 4?" in a draw up to 4. So "not 3" rules out 4 and loses a right pair (`wrong-bound`) |
| which draw | the two have places of their own | the names of the two draws are never equal (`draws-apart`) |

- **One name, one question:** `one-question` and `the-name`.
- **The runtime finds what was said:** `found`. If there are two answers to one question the first one counts, as in the runtime (`first-counts`).
- **A question that nobody asks has no name,** such as a number above the bound, or 0. An answer to it is left out and changes nothing (`unasked-numbers`).

## 3. Why no fixed list does it

`no-list-for-all` is about ANY list of decisions, for the run of 4 with the answer "not 4". There is always a supply where all names are longer than those in the list. There nobody asks for them, both pairs come back, and the right answer has only one.

## 4. What the translation from the source has to show

The theorem needs the PLACE of each draw. The lifted program has it, because the generator gives each call a supply of its own. Agda compares these places with the generated program in `Mapped` (`same-tree`).

**The relation between a source and a tree doesn't have it.** CA33A's hand-written tree is linked to the same declaration, but asks one other question. There the names do nothing (`not-this-tree`). So for a source in general a preset has no meaning until somebody says which question of the source each choice stands for.

What carries over to another program: `Names` is about any two `upTo` draws at places that share no name. What doesn't: a draw that is computed in another way, or whose bound depends on an earlier draw, needs a translation of its own.

## 5. Controls

- By hand: the wrong supply and the right names there, the wrong bound, contradicting answers, answers about numbers that nobody asks for, and the hand-written tree.
- **Three refused files,** each with an accepted twin: `WrongSupply`, `WrongBound` and `LastAnswer`.

## 6. Limits

- It's the guide's connector problem, with numerals as arguments. For another program the places have to be read off again.
- No program was compiled and nothing was timed.
- **A trap for the next proof:** a `with` on a term that has the search in its type made Agda use over 3 GB. `Yielded` therefore proves everything about the list first and brings in the search last.

## 7. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca33q/roots.txt)`. Inventory: `agda/caf3/inventory/CA33Q.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=f27d4f0abd5d8c968a43e2004cfffa5753be1a74 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA33A, CA33B, CA32A and CA32B are used as landed.
