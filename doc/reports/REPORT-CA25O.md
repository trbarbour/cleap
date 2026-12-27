# Report: step CA25O (prepare nothing before an answer is seen)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA25.md` (PR 927), CA25O · Trace [`doc/trace/CA25O.md`](../trace/CA25O.md) · Base `89dd143eadc037bc80fc0351739eb2619116ef57`, a `main` with CA23R (PR 907) · Sources [`agda/clients/CA25O/`](../../agda/clients/CA25O), [`agda/test/refused/CA25O/`](../../agda/test/refused/CA25O), [`agda/ca25o/`](../../agda/ca25o)

## 1. Answer

**The review is right, and CA23R's claim about first answers was too wide.** CA23R spares the first success of the *first tree*. If the client can't go on from there, the first answer comes from the second success, and by then the client has asked for the permission and used a record (`too-early`). [REPORT-CA23R](REPORT-CA23R.md) should be read as "the first success", not "the first answer".

**The client of this step prepares nothing before an answer is seen.** It is proved for every client, all trees, fuel and decisions that no permission is asked for and no record used before that (`nothing-before`). The stream is still the ordinary search's, with its status, also if a cut comes before any answer (`unknown-search`).

**But waiting without a limit is a bad default.** It pays when few successes fail, and it costs the whole gain when most of them do. With `loose 40`, one check of both trees, in ms:

| The client goes on | first answer: search | CA23R | wait always | wait for 2 | all answers: search | CA23R | wait always | wait for 2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| from every first number | 0.1 | 0.1 | 0.1 | 0.1 | 152 | 19 | 18 | 16 |
| not from the first one | 2.6 | 13 | 2.6 | 2.6 | 152 | 15 | 17 | 18 |
| not from the first ten | 23 | 13 | 27 | 14 | 183 | 18 | 43 | 22 |
| only from the last one | 167 | 17 | 153 | 19 | 165 | 17 | 189 | 17 |

**So I recommend a small limit.** After two successes without an answer the client prepares all the same. That kept the first answer fast in the review's case and lost little in the others.

## 2. How it is built

**One new piece, `waiting`.** It goes through the successes of the first tree. While nothing was seen it serves each by the ordinary search, runs the client there to its end, and looks whether an answer came. If one did, the answers are passed on one by one, and all later successes go CA23R's way. If none did, the next success is served the plain way too, with the status that the last one left.

**`Patience` is the limit:** `always`, or `only k` successes without an answer. `only 1` asks at the same places as CA23R in the closed case (`patience`).

The parts are CA23R's own: `afresh`, `listed`, `either`, the three checks and their proofs that a permission is justified.

## 3. The contract

| Statement | Name |
| --- | --- |
| Before the first answer, or before the end if there is none, nothing is asked for | `nothing-before`; for any two ways to serve: `always-quiet` |
| The stream with notes is the client's stream, with notes between its answers | `noted-same` |
| The stream is the ordinary search's: answers, order and status, for every patience, check, tree, fuel and decisions. No premise | `unknown-search`, `unknown-right`; decoded: `unknown-decoded` |
| Every pair has the search's decisions and spare fuel | `unknown-states` |
| The same for trees without a common key, without a check | `apart-search`, `apart-right` |
| The engine is right for every permission that keeps CA23R's promise | `delaying-right` |

**What a note is.** `noted` is a second version of the client that puts a note into the stream wherever it asks for the permission (`asks`) or takes the record (`uses`). `nothing-before` speaks of these notes. That the compiled client computes a check or a record only at these places is an observation, by counting (section 4).

## 4. Measurements

Medians of seven interleaved rounds after a warm-up, in ms for one request. Runs repeat short requests, and a run includes about 4 ms for the program's start. Ranges, allocation and all samples are in `recorded/`. The client goes on from one pair for each first number, so each success gives at most one answer.

**The first answer.**

| `loose 40`, goes on | Search | CA23R, no check | This, no check | CA23R, one check | Wait always | Wait 2 | Wait 8 | CA23R, check each time | This, each time | Check at the start |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| from every first number | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 0.1 | 8.9 |
| not from the first one | 2.6 | 5.3 | 2.8 | 13 | 2.6 | 2.6 | 2.3 | 9.5 | 2.2 | 9.9 |
| not from the first ten | 23 | 6.7 | 23 | 13 | 27 | 14 | 28 | 11 | 24 | 11 |
| only from the last one | 167 | 10 | 144 | 17 | 153 | 19 | 32 | 24 | 156 | 17 |

**The first two answers.** The second one needs a second success with an answer, so every client prepares by then.

| `loose 40`, goes on | Search | CA23R, one check | Wait always | Wait 2 |
| --- | ---: | ---: | ---: | ---: |
| from every first number | 2.3 | 12 | 10 | 12 |
| not from the first one | 4.9 | 10 | 13 | 12 |
| not from the first ten | 26 | 12 | 37 | 14 |
| only from the last one (there is only one) | 157 | 17 | 153 | 17 |

- **For few answers the plain search is hard to beat.** One success costs it about 2.5 ms here, and a check with its record about 10. So preparing pays after about four successes.
- **With a coin below every pair** each success has many answers. If the first success has none, the first answer takes 2.2 ms here and 11.5 with CA23R. All answers take 86 and 80, and 218 with the search.
- **`captured 40`, where the check says no.** One check finds the common key at once, and nothing can be told apart. The keys for a check at each success cost 5 ms before the first answer with CA23R, and nothing here (0.25 ms altogether).
- **The spread is about a quarter** around the medians, so 15 and 18 aren't different.

**Counted in the compiled program**, `loose 12`, the first answer when the first success has none:

| Client | Record of the second tree | Trees cut to the fuel | Keys compared |
| --- | ---: | ---: | ---: |
| CA23R, one check | 181 nodes | 206 | 1,092 |
| this one | 0 | 0 | 0 |

If all answers are asked for, both make one record of 181 nodes.

**Memory.** With `loose 40` this client holds 0.42 MB of live data at most, sampled at frequent collections, CA23R's 0.62, and the stream of the whole tree 5.6.

## 5. Controls

**Closed cases by `refl`**, with results written by hand: the review's example for both clients, four successes of which two have answers, a second tree that fails for the first success, a cut before the first answer, a cut and no answer at all, an end without either, and three limits.

**Wrong: a success without an answer is forgotten together with its cut.** `cut-matters` refutes it.

**Four refused files**, each with an accepted twin: `AskedTooEarly`, `CutForgotten`, `NeverAsks`, `PatienceEnds`.

**The compiled programs** agreed with an account in Python on 43,521 requests, 24 of them with results written by hand. The account also works out where the notes stand.

**Four changed programs:**

| Changed | Requests that differ |
| --- | ---: |
| the notes are made with a patience of one | 331 |
| the client gets the caller's decisions only | 972 |
| the record is used whatever the check says | 534 |
| CA23R's order in the answers alone | 0 |

- **No answer shows the last one,** and none should, since both orders are right. Only the notes, the counts and the time tell them apart.
- **The second one went unnoticed at first,** because every client in the test went on with a key of its own. I added a client that searches the pair again, and now 972 requests see it. The proof (`unknown-states`) had covered the case.

**A correction on the way.** One of my results by hand was wrong at first: I had given a third search one unit of fuel that its pair didn't have left. The program and the account agreed against it, and working it out again confirmed them.

## 6. Limits

- **The answers of the first visible success are copied once** when they are handed on. That is constant work for each of them.
- **The limit is a number of successes,** and not of work. A better rule would compare the work done so far with the price of preparing, which isn't known in advance.
- **CA21N's source verdict isn't joined here.** `apart` is the client for a caller who has the proof. CA23R's `routed` shows how the verdict gives it.
- **The checks have no budget of their own,** as in CA23R.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved. The measurements were made on a copy whose sources for this program are identical to the base's. Afterwards the program got the third continuation, which no measured request uses.

## 7. Recommendation

1. **Replace CA23R's "first success" by a patience of two** where first answers matter.
2. **Don't wait without a limit,** unless the client is known to go on from most pairs.
3. **For one or two answers only,** use the plain stream.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25o/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes five to ten minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca25o/roots.txt)`. Inventory: `agda/caf3/inventory/CA25O.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=89dd143eadc037bc80fc0351739eb2619116ef57 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
