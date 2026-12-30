# Report: step CA32I (a saved place that carries its plan, for another process)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA32.md` (PR 1315), CA32I · Trace [`doc/trace/CA32I.md`](../trace/CA32I.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32I/`](../../agda/clients/CA32I), [`agda/test/refused/CA32I/`](../../agda/test/refused/CA32I), [`agda/ca32i/`](../../agda/ca32i)

## 1. Answer

**A place can now be stored with its plan, and another process can go on from the text.** CA31I's slip couldn't name its plan, since a block holds a function. In a small language of plans a block lists the bits that it answers with instead. Such a plan is data, one fixed interpreter gives its meaning, and it is stored with the slip as numbers in text.

**What is written is read back exactly, and nothing else is read.** A text that was cut off or continued is refused, and so is any other spelling. This is proved for every plan, fuel, decision and place.

**Another plan is refused, also if its first row is the same.** Without the plan, CA31I's slip lets that through: 496 of 1,040 compiled cases then gave other answers or another status, and in 174 of them the first answer was the same.

**An accepted text always goes on rightly.** The state is one that the reader of this request has after some number of answers, so what follows is what the search has from there on.

**It is no proof that anybody had read so far.** The place of any other answer, written by hand, is just as good. Whoever needs the history has to protect the text in some other way.

**Time.** Going on from the text costs the same however much was read before, but reading the text has its price. For a plain block, starting over is faster up to more than 8,192 answers, and going on is about even or a little ahead after 16,383 (11.2 ms against 12.1 for five requests). For a chain of 33 small blocks starting over is faster throughout.

**Recommendation:** use it where a process really ends and many thousands of answers, or a costly search, lie before the place. For less, the new process should start over and pass over what was read. Within one process CA31I's advice stands: keep the state. That a search with more work for each answer pays earlier is my guess, and I timed no such case. This format is private to the study, and the stored formats in use don't change.

## 2. How it works

| Module | Content |
| --- | --- |
| `Codec` | Typed formats for numbers, lists, names, guards. Each has its proofs in the type, and larger ones are put together from smaller ones |
| `Saved` | The plan language, its meaning, the stored record, and the way back with its refusals |
| `Right` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**The plan language** (`Code`) has blocks and splits, as CA19B's plans. A block has its number of names, the names, the guards, and a list of terms: a bit, or the bit at a position. The answer is the list of their values. A position outside of the row is a type error in Agda, and can't be read from a text.

**What is stored** (`Saved`), in this order: the version, the plan with its size in front, the fuel, the first decisions, the choices at the splits, and the bits of the next row. All are numbers. CA22B's text has ten digits and one symbol that ends each number.

**The way back** (`restore`) needs the caller's own plan, fuel and first decisions. It says why it refuses:

| Refusal | When |
| --- | --- |
| `malformed` | The text isn't one that `encode` writes |
| `other-version` | The version isn't 1. It stands for the format, the meaning and the order of the answers |
| `other-plan` | The plan isn't the caller's |
| `other-run` | The fuel or a first decision isn't the caller's |
| `no-such-place` | The choices or the row lead nowhere |

The last two come from CA31I's `admit` and `back`, which are used as they are.

## 3. What is proved

| Statement | Name |
| --- | --- |
| Every format reads back what it wrote, and takes nothing else | `Codec.right`, `no-two` |
| **Decode after encode gives the same record** | `decoded` |
| An accepted text is the one text of its record | `only-its-text` |
| No text continues another one, so what was cut off or continued is refused | `no-longer`, `cut-off`, `continued` |
| Plans are the same just when the comparison says so | `same-plan-is`, `plan-itself` |
| **Another version, plan, fuel or decision is refused,** whatever the place | `another-version`, `another-plan`, `another-run` |
| **The reader's own text gives its state back,** after any number of answers | `own` |
| **Whatever text is accepted, the state is one that the reader comes by,** and all replies from there are the search's | `reachable` |
| An accepted text is of this version and request | `only-this-request` |

`reachable` says "after some number of answers". `own` holds for every such number, so no test on the text can tell which of them the caller had read.

Two codes for the same tree, such as with two guards in another order, count as different plans. That refuses more than needed, and never less.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| A plan with a split, and its text after one answer | The numbers and the later answers, by hand | `fork-right`, `texts`, `goes-on` |
| One number missing or too many, or the end of the text missing | `malformed` | `damaged` |
| A zero in front of a number | The same numbers, but refused | `spelled-otherwise` |
| **One more guard, and the same first row** | CA31I's slip: two answers instead of four. With the plan: refused | `same-first-row`, `unseen`, `seen` |
| The same rows, but less is shown of each | Refused | `shown-otherwise` |
| Other fuel, another decision, another version, a row that isn't there | Four different refusals | `others` |
| **The last row, written by hand** | Accepted, though nobody read the three before it | `accepted-anyway` |

| Wrong account | Refused file |
| --- | --- |
| The text of one plan for another plan with the same first row | `ChangedPlan` |
| A text without its last symbol, read all the same | `CutOff` |
| An accepted text as evidence for how much was read | `History` |
| A block that shows a position it doesn't have | `OutsideRow` |

I also planted eleven faults in copies of `Codec` and `Saved`. Agda refused ten of them. The eleventh reads the number 2 as the bit 1 as well, and the proofs still hold: a text with such a 2 isn't the one that the plan it gives would be written as, so it is refused all the same. That comparison is the reader's real guard.

## 5. Compiled

[`agda/ca32i/run.py`](../../agda/ca32i/run.py) has an account of its own in Python: it writes and strictly reads the format, tries every row, and lists every place of a request.

**2,400 requests agree.** One process writes the text after some answers, equal to the account's text symbol by symbol. For 1,040 of them there is something left. A new process gets only the request and the text, and gives the account's later answers and status: 487 behind a split, 635 with first decisions, 65 with a block behind them that is cut.

**8,731 changed texts agree** in what is accepted or refused, and why:

| Change to a text | Result |
| --- | --- |
| Cut off anywhere, or one symbol behind it | All 2,080 malformed |
| One symbol changed | 894 malformed, 29 other plan, 15 other run, 6 other version, 6 no such place, 1 accepted |
| One symbol more inside | 1,014 malformed, 16 other run, 10 other version |
| Another version, or another fuel | All 2,080 refused as such |
| The caller has another plan | All 1,040 refused as such |
| The last bit of the row changed | 311 accepted, each as another right place, and 610 no such place |
| The place of another answer | All 619 accepted, and rightly continued |

**Work and time in a fresh process.** "From the text" reads the text, compares the plan and gives one answer. "From the start" has only the request, and passes over the answers that were read. Both read the request itself, which has the plan too. Each number is for five equal requests in one new process, in milliseconds: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.9 (3.6 to 4.4).

| Case | From the text | From the start | Writing the text | Reading and writing alone |
| --- | ---: | ---: | ---: | ---: |
| one block of 8 names, after 0 answers | 8.9 (8.4 to 9.2) | 7.1 (6.3 to 8.5) | 7.2 (6.7 to 8.0) | 7.0 (6.7 to 7.7) |
| one block of 8 names, after 255 answers | 8.7 (8.4 to 9.9) | 6.7 (6.3 to 9.3) | 7.2 (6.9 to 15.2) | 7.2 (6.8 to 7.5) |
| one block of 10 names, after 0 answers | 9.3 (8.9 to 11.3) | 7.1 (6.4 to 8.5) | 7.6 (7.2 to 8.0) | 7.7 (7.2 to 9.7) |
| one block of 10 names, after 1023 answers | 9.6 (9.1 to 10.0) | 7.3 (7.0 to 7.6) | 7.9 (7.5 to 8.7) | 7.7 (7.3 to 8.2) |
| one block of 14 names, after 0 answers | 11.2 (10.8 to 11.7) | 7.8 (7.2 to 11.8) | 8.9 (8.4 to 9.3) | 8.9 (8.6 to 9.2) |
| one block of 14 names, after 8192 answers | 11.2 (10.9 to 14.5) | 10.0 (9.5 to 11.4) | 11.5 (11.0 to 11.9) | 8.6 (8.5 to 9.4) |
| one block of 14 names, after 16383 answers | 11.2 (10.8 to 12.0) | 12.1 (11.5 to 12.9) | 12.6 (12.3 to 13.2) | 8.9 (8.3 to 9.6) |
| 32 decisions, one block of 8 names, after 0 answers | 19.4 (18.6 to 20.8) | 11.1 (10.9 to 17.1) | 15.3 (14.4 to 16.3) | 14.5 (13.8 to 15.6) |
| 32 decisions, one block of 8 names, after 255 answers | 19.1 (18.6 to 21.0) | 11.5 (11.1 to 11.9) | 15.2 (14.3 to 16.3) | 14.6 (14.5 to 21.8) |
| 33 blocks of 2 names in a chain, after 0 answers | 53.9 (52.7 to 54.8) | 24.6 (23.7 to 27.1) | 32.5 (31.5 to 32.9) | 32.1 (30.9 to 35.9) |
| 33 blocks of 2 names in a chain, after 66 answers | 56.5 (54.1 to 60.2) | 24.2 (24.0 to 27.2) | 33.6 (32.7 to 58.5) | 36.0 (34.4 to 37.6) |
| 33 blocks of 2 names in a chain, after 131 answers | 60.7 (58.2 to 65.3) | 24.9 (23.0 to 25.8) | 34.6 (33.5 to 35.3) | 42.5 (40.0 to 47.2) |

**What this says:**

- **For a small search it is faster to start over.** Reading, comparing and writing the text again costs more than 1,023 answers of a plain block. For the chain of 33 blocks, with 17,500 symbols after 66 answers, going on takes more than twice as long.
- **The text's cost doesn't depend on how much was read,** as long as the place is in the same block: 11.2 ms after 0, 8,192 and 16,383 answers. Starting over grows from 7.7 to 12.1 ms there. The two meet between 8,192 and 16,383 answers of this block.
- **Going on takes no step for earlier answers.** By GHC's counts, starting over takes 32,752 steps to a next row for the last answer of 14 names, and going on takes none.
- **The strict reader's price is the second writing.** The digits written in the text's way are about twice those of the request alone.

Four processors, a load of 1.00 before the start. While the timing ran I only edited files on that machine. All cases are in `times.txt`, all rounds in `raw.csv`, and the steps by GHC's own counts in `recorded.txt`.

## 6. Limits

- The language covers plans whose answers are lists of bits of the row. Any other payload needs its own terms and interpreter.
- The comparison is by code, not by meaning.
- A text isn't protected. Anybody can write a right place. A digest or a signature would be the caller's.
- Version 1 is a number of this study. Adopting a format in the shared client is Tim's decision.
- The numbers are read digit by digit, and a large number costs its digits. The fuel was then compared by CA31I in unary. Since step [CA34N](REPORT-CA34N.md) that is one comparison of whole numbers.
- Names have up to 74 bits, and plans up to 33 blocks.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh` | Passed, all 13 parts, in one tree with the files of CA32J and CA32G, which share nothing with these |
| `agda/caf2/run.sh roots $(cat agda/ca32i/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32i/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** the times. **Trusted for section 5 only:** the parts of the program that split a line and print, Agda's compiler, GHC and the Python account.
