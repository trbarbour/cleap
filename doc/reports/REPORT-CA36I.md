# Report: step CA36I (rows keep their meaning after a stop)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36I in `doc/TASK-AGDA-CA36.md` (PR 1571) · Follows [CA35I](REPORT-CA35I.md) · Trace [`doc/trace/CA36I.md`](../trace/CA36I.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36I/`](../../agda/clients/CA36I), [`agda/test/refused/CA36I/`](../../agda/test/refused/CA36I), [`agda/ca36i/`](../../agda/ca36i)

## 1. Answer

**An envelope around the stored text keeps rows and their reader together, and it needs no change to `Saved`.** The envelope names one of four published layouts. The layout is a value from which both the display and the reader are computed, so an application has no place for a function of its own that writes rows.

| Proved | For | Name |
| --- | --- | --- |
| The reader of a layout gets back exactly the rows that were shown, in order, each as often, and takes no other text | Every layout, all rows, down to characters | `read-back`, `only-shown`, `letters-back` |
| **If a second process answers at all, it writes in the layout of the first one** | Any two policies, any queries whose answers are pairs of numbers | `one-layout` |
| **The rows of both processes, read together, are those of one search that never stopped, and so is the last status** | The same, with CA35I's premise about the calls | `one-reading` |
| If the policy refuses other layouts, a mismatch gives no reply: no page and no text | Any request | `mismatch` |
| One wrong symbol, or two neighbours that changed places, never leads from one envelope to another | Every place in the text, also in the number of the layout | `one-changed`, `two-exchanged` |
| A landed client never takes an envelope, and a text from before is never taken for one | All texts | `old-readers`, `look-saved` |

The other way, to let the display count for the print of the program, also stops the swapped fields. But it refuses every text that is stored today, and every text after a harmless rewrite of the display. Section 4 compares the two.

Nothing here is installed. Whether an application should use the envelope is a question for Tim (section 8).

## 2. An example

`x` is at most 2, `y` at most `x`, `z` at most 2, and `x + 2y + 1 + 3z` is 7. A row has `x + y` and `z`. The first process shows `0,2` and stores `0.1.85.1.1.419428031564349179.2.7.2.0.47.21.` The part after `0.1.85.` is the text as it is today.

The program is then changed, so that it writes `z` first. It is asked to go on:

| Program after the change | Reply |
| --- | --- |
| Landed client, `parts` changed, text without the envelope | `0,4 1,2`. **This is the trap of CA35I** |
| Envelope, other layouts refused | `other layout: sum first` |
| Envelope, going on in the layout of the text | `4,0 2,1` |
| Display bound to the print | `other program` |

## 3. How it works

**Layouts.** There are two orders and two notations: `4,0`, `0,4`, `x+y=4,z=0` and `z=0,x+y=4`. In the first two a row doesn't say what its numbers are: `ambiguous` proves that two different rows look the same. With names no two lists of rows look the same, whatever the order (`names-tell`).

**The envelope** is `0 . version . number of the layout .` in front of the text. Texts of `Saved` begin with 1, so the two kinds can't be confused. The numbers 85, 183, 261 and 418 are chosen so that these three numbers give 0 in the landed check modulo 97. The whole envelope then gives 1, as the text inside does, and the landed theorems about damage hold for all of it. A second check number isn't needed.

**The policy** has three parts: the layout of new searches, what happens with other layouts, and what happens with texts without an envelope. None has a default, so leaving out the question of old texts is a type error.

**Published numbers keep their meaning.** An edit could still change what 85 stands for. `Frozen` states the meaning of each number a second time, for all rows, and the program imports it. After such an edit there is no program. This holds as long as nobody edits `Frozen` along with it.

**A tag alone proves nothing.** `tag-says-nothing` has two clients with the tag 85 and two displays. What makes the number in the envelope reliable is that the display is computed from it.

## 4. The two ways compared

Each change was made on a copy and compiled, and the new program got the texts of the old one.

| Change | Landed | Envelope | Bound to the print |
| --- | --- | --- | --- |
| Fields swapped | **Rows swapped** | `other layout` | `other program` |
| The meaning of published layouts swapped, or two numbers exchanged | Not affected | No program | Not tried: no program |
| The same rows written by other code | Goes on | Goes on | **`other program`** |
| Another query of the same source module | Goes on | Goes on | Goes on |
| The search itself | `other program` | `other program` | `other program` |

| Cost | Envelope | Bound to the print |
| --- | --- | --- |
| Texts stored today | Kept, if the caller says in which layout their rows were written | **All refused** |
| New texts in a landed client | Refused, `other format` | Refused, `other program` |
| Length of a text | 7 or 8 symbols more | The same |
| Going on in the old layout after a change | Yes | No, unless the old client is kept |
| Reason for a refusal | Names the layout | Doesn't tell a display from a search |
| Code | An application layer beside `Saved.Driver` | A few lines around `print-it` |
| Two displays are kept apart | Proved | Computed. By accident two could have one print |

**A trap in the second way.** At first the print was taken from a function that names the display and doesn't use it. For Agda that is the same function for every display, so the type allowed the print of one display beside another one. The refused file `OtherDisplay` was accepted and showed it. Now the function gives the display back (`drawn`), and Agda refuses the mix.

## 5. Texts from before

A text without an envelope doesn't say how its rows were written, and no function of the text can find out (`nothing-tells`). So the caller has to choose: refuse them, or answer for one layout. `legacy-wrong` shows a caller who is wrong: the rows are swapped and nothing notices it. The new text is stored with an envelope, so each old text raises the question once.

## 6. Compiled

- **Mixed sessions:** 280 searches in 22 rounds of new processes. Each part went to one of six programs, chosen at random, and each process served many searches. 693 parts went on, 467 of them in a program whose own layout is another one. 485 requests were refused, each for the expected reason. A reader with only the last text and the kept rows got the rows of the search that never stopped, and those of arithmetic, for all 280.
- **Damage:** 2,160 altered envelopes (each symbol replaced or left out, neighbours exchanged, other versions and numbers). None was admitted.

| Request | Way | ms: median (range) | Allocated, MB | Largest live data, MB |
| --- | --- | ---: | ---: | ---: |
| Never stopped, 7 pages of 10 | Landed | 78.1 (76.3-83.9) | 235.6 | 0.59 |
| | Envelope | 78.5 (76.5-81.1) | 235.6 | 0.59 |
| | Bound | 79.8 (76.7-80.3) | 235.6 | 0.58 |
| Second part, after the first page | Landed | 78.2 (76.7-79.6) | 235.6 | 0.58 |
| | Envelope | 78.0 (75.7-79.8) | 235.7 | 0.59 |
| | Bound | 79.3 (77.0-81.7) | 235.7 | 0.59 |
| 2,000 verdicts on a text | Landed | 35.0 (34.6-35.4) | 185.1 | 0.34 |
| | Envelope | 36.9 (36.5-37.4) | 191.4 | 0.47 |
| | Bound | 29.6 (29.0-30.7) | 161.0 | 0.34 |
| 500 small searches | Landed | 20.9 (20.3-21.1) | 85.7 | 0.13 |
| | Envelope | 21.3 (20.9-21.7) | 88.6 | 0.13 |
| | Bound | 18.9 (18.7-19.6) | 79.7 | 0.13 |

A process that does nothing takes about 3.3 ms in all three. **The envelope costs about one microsecond for a text, and nothing that can be seen in a search.** The bound client's verdicts are faster because its texts happen to end in smaller check numbers, which the landed code finds by counting up. That is chance, and no advantage. Raw samples in [`raw.csv`](../../agda/ca36i/raw.csv).

## 7. Limits

- The layouts are for answers that are pairs of numbers, which all three landed clients have. Other answers need a family of their own.
- That the pair means `x + y` and `z` is part of the search program, and the print covers it.
- `one-reading` is about the rows of a reply as signs, and `letters-back` about their characters. That Agda's strings join them unchanged, and that a line ends its rows with a bar, is tested and not proved.
- Two processes, one stop. More stops are CA36J and CA36T.
- The digits of a number are pinned in `Frozen` by examples. That they can be read back is proved for all.
- A person who changes a stored text on purpose can make a valid one. The check is against accidents.
- Agda's compiler, GHC and the Python account are trusted for section 6 only.

## 8. Recommendation

**Keep `parts` fixed today, as the review of CA35 asks. If saved searches get users whose programs change, prefer the envelope.** It keeps stored texts, says why it refuses, and can go on in the old layout. Its price is that landed clients can't read the new texts, and that each application states once how its old rows were written.

This would be a new layer for applications. `Saved`, its format and `Saved.Driver` would stay. It should wait for CA36T, which follows a layout through many stops.

## 9. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the ten modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36i/run.py check'`, then `measure agda/ca36i` | As in sections 4 and 6, output in [`recorded.txt`](../../agda/ca36i/recorded.txt) and [`times.txt`](../../agda/ca36i/times.txt). By hand, not in CI |
| `mypy --strict agda/ca36i/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca36i/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 001d878051e87f7514eb0b44309bd2989dde4260` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. There are no unresolved assumptions.
