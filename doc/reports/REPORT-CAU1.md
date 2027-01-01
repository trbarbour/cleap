# CAU1: using the Agda study from its guide

27 December 2026 to 1 January 2027 · Brief: [CAU1](https://github.com/trbarbour/cleap/blob/562f049e35cbf8ed47c3d9a1cc0cc14a59342080/doc/TASK-AGDA-CAU1.md) ([PR 1044](https://github.com/trbarbour/cleap/pull/1044))

## 1. Result

**The guide works as written.** Claude followed it from a cold Nix store. Every documented command gave the documented output, and both predictions that should fail were refused by Agda for the right reason. The same holds from a second fresh copy and on current `main`.

Two small additions would help a first reader (section 4). They came after [PR 1042](https://github.com/trbarbour/cleap/pull/1042), which brought the guide. A second problem of the reader's own also works, and the guide now has a step for it (section 5). On 29 December two exercises on that problem followed: predicting what each fuel finds (section 7), and saving the search and reopening it in another process (section 8). A third, on answers given before the search, followed the same day (section 9). On 30 December the example of step 7 took over the shared driver, and the guide moved to one newer revision (section 10). It was then tried on NixOS, and every block was made safe to repeat (section 11). The whole guide then ran on NixOS, and it now warns about the row display and has a step for large amounts (section 12). On 31 December step 7 got a recovery exercise (section 13). On 1 January the guide got a short route, with a first session that ends at the first answer and a way back (section 14).

This was Claude's own run, mostly scripted, by a reader who knew the brief. It shows that the commands work. It doesn't show how clear the text is to a person. **Tim has not reported on the guide yet.**

| Revision | Commit |
| --- | --- |
| Guide, from PR 1042 | [`f9656b0f`](https://github.com/trbarbour/cleap/blob/f9656b0f4eafba639adfa1c7dac55818ddc2bc2e/doc/GETTING-STARTED-AGDA.md) |
| Source that the guide selects | `73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422` |
| `main` for the second trial | `4cbef56521efa4fbb0a1fa604e8b1c8dad810cff` |

## 2. Setup and times

Ubuntu 24.04 on x86-64, 4 cores, 16 GB, Nix 2.35.4. The store held 73 paths and no Agda, Cubical or GHC. The copies held no Agda build products. The shell gave Agda 2.8.0.2; `toolchain.nix` asserts that version and Cubical 0.9, and the build called GHC 9.12.4.

| Part | Time |
| --- | ---: |
| Fetch, copy and open the pinned shell, all downloads included | 40 s |
| Compile and get the first answer | 45 s |
| Check `MyPayment.agda` | 1 s |
| Both existing proof files in step 4 | 2 min 29 s |
| Rebuild with threes and get the answer | 15 s |

The first two rows were timed with nothing else running. The proofs and the rebuild ran beside two other trials, so read those as rough figures. Everything came from the public Nix cache; a slower connection makes the first row longer.

## 3. What was run

The commands were taken from the guide's code blocks without change. The shell was opened once on a terminal, as a reader would. The later steps ran in the same pinned shell from a script.

| What the brief asks | Outcome |
| --- | --- |
| Fuel 2, 3, 5, 6 at target 4, bounds 4 and 2 | `cut`; `cut (4,0)`; `cut (4,0) (2,1) (0,2)`; `exhausted` with the same three pairs |
| Impossible payment, fuel 2 and 3 | `cut`, then `exhausted`, both without pairs |
| The other store | `exhausted (4,0) (2,1) (0,2)` |
| The independent draw | `exhausted (1,0) (0,0)`, against `(1,0)` when shared |
| All of [`vectors.txt`](../../agda/ca11h/vectors.txt) | 25 requests on both stores: 50 of 50 the same in rows, order and status |
| `MyPayment.agda` as given | Accepted |
| Six changed to five | Refused: `cut != exhausted of type Status` |
| Six restored | Accepted |
| `CA11H/Exact.agda` and `CA19F/Controls.agda`, sources unchanged | Accepted |
| Threes, built in `threes` | `exhausted (4,0) (1,1)` |
| The old program afterwards | Still `exhausted (4,0) (2,1) (0,2)` |
| The old prediction, with threes | Refused: `1 != 2 of type Nat`, which is in the rows |
| The prediction `(4,0) (1,1)` | Accepted |
| Example and prediction restored | Accepted |
| The guide's regression test, `run.py check` | Passed, 23,070 runs, 1 min 50 s |

Both refusals are Agda's error `UnequalTerms` at the `refl` of `four`, with exit code 42. Neither is a missing module or a failed tool.

All of this up to the last row was repeated from a fresh copy of the same source, and again on `main`. The outputs didn't differ. The checkout from which the copies were made was unchanged at the end.

**What still speaks of twos.** With the program changed to threes, `CA11H/Linked.agda` is still accepted, because it certifies whatever the source program is. `CA11H/Exact.agda` is refused: `Closed.agda`, below it, compares the search with loops that pay x+2y. So the link from source to search follows the edit, and the theorems about payments don't. The guide says the same.

## 4. First friction, and the correction

1. **The pinned shell has no editor.** Step 4 asks the reader to change 6 to 5 and stay in the shell, but `nix-shell --pure` hides `vi`, `vim`, `nano` and `emacs`. This was the first place that needed something the guide didn't say. The guide now says so and gives the `sed` commands.
2. **The existing proofs take minutes.** The guide didn't say so, and in `CA19F/Controls.agda` the output pauses for up to 25 s. One sentence now says it.

The new commands were run in another fresh copy: accepted, refused with `cut != exhausted`, and accepted again.

## 5. A second problem

**A reader can write a new problem without changing the study's files.** Claude filled a run of four with pieces of length one and three, and then charged one unit of connector for each long piece. The answers changed as predicted, from (4,0), (1,1) to (4,0), (0,1). This ran on `main` at `4cbef565`.

| Request (target, bounds, fuel) | Outcome |
| --- | --- |
| Without connectors, 4 4 2 6 | `exhausted (4,0) (1,1)` |
| With connectors, 4 4 2 6 | `exhausted (4,0) (0,1)` |
| With connectors, 4 4 2 5 | `cut (4,0)` |
| Without connectors, 3 2 1 3 | `exhausted (0,1)` |
| With connectors, 3 2 1 3 | `exhausted`, no answer |
| With connectors, 3 2 1 2 | `cut`, no answer |
| A wrong prediction, (1,1) in place of (0,1) | Refused in the rows |

Claude first expected both answers at fuel five. Agda refused that prediction. The answer (0,1) needs 4+2 decisions, as many as the empty path.

What the author has to supply:

| Part | Lines | What it takes |
| --- | ---: | --- |
| The problem, its generated programs and six checks | 46 | Eight imports; one call written by hand on lifted numbers |
| A certificate that links the search to its source, at any lengths and fuel | 49 | `derive` for the query, the coins' proofs for `minus` and `settled`, and `Link.Spine` for the call |
| The offer to prune the search (CA19F) | 18 | One generated declaration; the offer is accepted |

The first part is step 6 of the guide, with four of the checks. Its commands were run as printed from fresh copies of the guide's source and of `main`: accepted, refused after the deliberate mistake, and accepted again. The other two parts were tried and aren't in the repository.

**From the terminal.** A driver of 23 lines, with a library file of four, compiles the problem with connectors. It takes the parser and the printer from the coins' clients, and copies only the three lines for input and output. The guide has it in step 6. Run from fresh copies of the guide's source and of `main` at `97e32c45`, it gave the answers of the checks above. For 10 10 3 13 and 40 40 10 50 it gave the pairs of an independent enumeration, in the same order. `4 4 2` and `x` were `not a request`.

**Not done:** a general theorem about the answers, as `Exact.agda` has for the coins.

**Correction, 27 December.** This report first said that the rule for a call with three numbers is private in `CA11H/Linked.agda`, and that sharing it would need a new interface. That was wrong. `Link.Spine.call-of` has covered calls with any number of arguments since 24 December. The work on CA29A found this ([PR 1157](https://github.com/trbarbour/cleap/pull/1157)). With it Agda accepts the same certificate in 49 lines, 15 fewer, and with nothing copied from `Linked`. With the first two numbers exchanged in the proof, Agda refuses it. The guide never contained the copied lines.

## 6. Stopping a search and going on

**The coins' saved searches work from the terminal as they are.** The guide only pointed to their sources, and the requests were described only in comments of `Saved/Program.agda`. Its new step 7 stops a search after one answer and goes on in another process.

| Tried | Outcome |
| --- | --- |
| One page of one answer | (4,0) after 20 steps, and a text |
| The text in a new process, 20 steps and then three pages | (2,1), (0,2), then `exhausted` after 73 steps, as in a search that never stopped |
| The same with the other store | The same answers and numbers |
| Too few steps, or none | `missing`, with the number still needed |
| Another query | `other query` |
| A changed digit | `damaged` |
| The program changed to threes | `other program` |

**Friction.** A first reader would expect the text to continue at once. It has to be given the steps first, and the guide says why. The query and the text's limits must also be typed again.

The step's commands were run as printed from fresh copies of the guide's source and of `main` at `00ab5f02`. The output was the same as printed, character for character.

## 7. Predicting the fuel

**The guide now has the reader predict what each fuel finds,** as [CA32A](REPORT-CA32A.md) and the CA33 review suggested. All four predictions hold.

| Request (target, bounds, fuel) | Predicted and returned |
| --- | --- |
| 4 4 2 2 | `cut` |
| 4 4 2 3 | `cut (4,0)` |
| 4 4 2 6 | `exhausted (4,0) (0,1)` |
| 12 4 2 2 | `cut (4,2)` |

- The rule in the guide is a table of costs. A pair is found when its two costs fit into the fuel, and `exhausted` needs both bounds together. The compiled program at the guide's source agrees with it on all 2340 requests with targets up to 12, bounds up to 4 and 3, and fuel up to 8, in rows, order and status.
- The guide says that this is search fuel, apart from the solver's budget. It also says that the rule fails once a draw has been decided.
- **The proofs are an optional step 8.** CA32A isn't in the guide's pinned source, so that step makes a second copy, at `5a3df3da`. The first check takes about three minutes. `enough` and `too-little` hold for every target. With fuel 5 in place of 6, Agda refuses `enough`: `⊤ !=< ⊥`, at the proof of 4 + 2 ≤ 5. The pin itself is unchanged, and steps 1 to 7 don't need the copy.

## 8. Saving the reader's own search

**The connector problem can be stopped and reopened in another process, without a change to the study.** The reader adds a client of 69 lines and a driver of 14, with a library file of four.

| Tried, each in a new process | Outcome |
| --- | --- |
| One page of one answer | (4,0) after 30 steps, and a text |
| The text, 30 steps, two pages | (0,1), then `exhausted` after 119 steps, as in a search that never stopped |
| Only 20 steps | `missing 10`, and no new text |
| No steps, two pages asked | `missing 30` twice, and no new text |
| Another target | `other query` |
| A changed digit | `damaged` |
| Two units of connector in place of one, rebuilt | `other program` |
| The program restored and rebuilt | The old text is accepted again |

**Friction.** The coins' driver, `Saved.Program`, is written for the coins alone. Its functions for letters, refusals and lines can be imported, but those that handle a request had to be written again for other queries. A driver for any `Queries` would save about 30 lines. That would be a shared interface, so it is only noted here.

**Runs.** The blocks of steps 6 and 7 were run as printed, from fresh copies of `73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422` and of `main` at `5a3df3da925f27308e7ec899c02aec2e32423e3e`. Both gave the printed output, character for character, and the same number for the program. Step 8 ran at the second revision only.

## 9. Answering a question before the search

**The guide has an optional step 9 on what a decision made before the search means,** from [CA33Q](REPORT-CA33Q.md). The reader predicts three replies to the connector problem for a run of four, with at most four short pieces and two long ones, at fuel 6. All were as predicted.

| Told before the search | Reply |
| --- | --- |
| "No" to "four short pieces?", at the guide's supply | `exhausted (0,1)` |
| "No" to "zero short pieces?" | `exhausted (4,0) (0,1)`: the answer has no name, and changes nothing |
| The names of the first answer, at another supply | `exhausted (4,0) (0,1)`: nobody asks for them |
| The first answer, translated for that supply | `exhausted (0,1)` |

- **Zero has no question.** A draw asks for its bound, then each smaller number down to 1, and zero is what remains. So an answer given before the search isn't a rule that a value never occurs. The guide says so.
- **The refusal.** With the untranslated names in place of the translated ones Agda reports `UnequalTerms`, `4 != 0 of type Nat`.
- One line of the client states the first reply for every supply, by CA33Q's `mapped`.

**Friction.** Names that belong to another call are ignored without a warning, so a reader who moves a decision by hand gets a wrong reply that looks right. The step shows it. A warning would need a change to the study, so it is only noted here.

**Runs.** CA33Q is newer than the guide's pin and than step 8's copy, so the step makes a copy of its own, at `792233c37b65f754441c27bf58c994f6867b4e09`, `main` with #1437. Its blocks were run there as printed, from a fresh copy. The first check took 3 min 27 s with the refused one, nearly all for the imported proofs. The step doesn't run at the two older revisions. Steps 1 to 8 are unchanged and weren't run again.

## 10. The shared driver, and one revision for the guide

**The reader's file for saved searches has 28 lines of code, where it had 54.** Tim adopted a shared driver, `Saved.Driver` ([PR 1502](https://github.com/trbarbour/cleap/pull/1502), from [CA34I](REPORT-CA34I.md)). It does what the friction in section 8 asked for. The replies and the saved texts are the same as before, character for character, and so is the number for the program.

**The guide now takes all its steps from one revision,** `587cc97b596b432b5c3097c3bceb6f81308cb4c6`, the first with the driver. It replaces `73d6ec9b`. That revision also has the proofs for steps 8 and 9, so the two extra copies are gone.

**Friction found on the way.** Step 5 changes the coins' program, and only a sentence said how to undo it. With one copy, a reader who missed it would get other replies in step 7 and errors in steps 8 and 9. The first scripted run did exactly that. The restore is now a command of its own.

**Runs.** All blocks of steps 1 to 9 were run as printed and in order, in one fresh copy, with a warm Nix store: 4 min 4 s. Every printed output came back, and the four deliberate mistakes were refused: `cut != exhausted`, `0 != 1`, `⊤ !=< ⊥` and `4 != 0`. The edits that the guide describes only in words were not repeated. Step 9 alone, without step 8, takes about three and a half minutes, and after step 8 a few seconds.

## 11. Repeating, recovering, and NixOS

**A reader can now repeat any block, and stop and go on.** Before, two repetitions did harm. The guide was also tried on a NixOS machine that had never had Agda, and steps 1 to 7 work there. These trials are Claude's, from commands. The source is still `587cc97b`.

**Every block twice.** All blocks after the one that opens the shell were run twice each, in order, in one fresh copy.

| Repeated | What happened | Correction |
| --- | --- | --- |
| Step 5's change | The saved original was overwritten with the changed file. The program then paid with fours, and the restore didn't bring back twos | The original is saved only once |
| Step 7's restore | The prediction got (0,1) twice, and Agda refused the reader's file | The command matches the shortened list only |
| `mkdir` in steps 6 and 7 | A harmless error | `mkdir -p` |

With the corrections all 26 blocks give the printed output both times (5 min 35 s, with the second trial below beside it).

**The edits that were only in words.** All of them gave what the guide says. Those of step 5, the old prediction, the corrected list and its restore, are commands now. Tried too: status or first answer alone (`lsts`, `lst1`), fuel 5 and 6 for the run of twelve, `fit` in place of `joined` in the terminal program, 30 steps given as 20 and 10, malformed requests, and the regression test (23,070 runs, 1 min 25 s).

**Recovery.** With step 5's restore left out, step 7 answers `missing 5`, and step 8 fails in the study's own `CA18B/Payment.agda`. Nothing pointed back to step 5. The guide now has a section "If something goes wrong" with these signs. After step 5's last block, step 7 repeated from its first block gives the printed output.

**On NixOS.** The guest is [`scripts/lu8/guest.nix`](../../scripts/lu8/guest.nix): NixOS 26.11 with its own store of 572 paths and no Agda, 4 virtual cores, 9 GB. QEMU emulated the processor, so the times are ten to fifteen times those of section 2 and say little about a real machine. The commands were typed into a terminal.

| Step | Emulated |
| --- | ---: |
| Clone | 47 s |
| Copy the source and open the shell, all downloads included | 7 min 53 s |
| Compile and get the first answer | 10 min 43 s |
| Steps 2 and 3, and the first check of step 4 | 15 s |
| Terminal closed, network cut, the shell opened again | 40 s |
| The rest of step 4 without its two long proofs, and steps 5 to 7, all without a network | 17 min |

- **All printed lines of steps 1 to 7 came back,** and the deliberate mistakes were refused.
- **Network.** The clone needs github.com. Opening the shell needs github.com and cache.nixos.org, here through a proxy. The guest's store grew to 5.7 GB. After that nothing needs a network.
- **First friction there.** Without a channel, `nix-shell` prints an error that `nixpkgs` was not found, although all is well. The guide told the reader to stop at a Nix error. It now names this one, and says how to see that the shell is open.
- **Not run there:** the two long proofs of step 4, and steps 8 and 9.

## 12. The whole guide on NixOS, the row display, and large amounts

**All of steps 1 to 9 now work on NixOS, with step 4's two long proofs.** The guest is that of section 11, on a new disk: 572 store paths, no Agda, emulated. After the shell was open once, the network was cut, the terminal closed and the shell opened again. Everything below that line ran offline, in the guide's order. Agda refused all five deliberate mistakes, and all 39 printed lines came back, also those that depend on the restores in steps 5 to 7.

| Step | Emulated |
| --- | ---: |
| Clone | 1 min 10 s |
| Copy the source and open the shell, all downloads included. The store grows to 5.7 GB | 8 min 44 s |
| **Network cut.** Open the shell again in a new terminal | 44 s |
| Compile and get the first answer | 14 min 31 s |
| Step 4, without the long proofs | 44 s |
| Step 4's proofs, `CA11H/Exact.agda` and `CA19F/Controls.agda` | 39 min 29 s |
| Step 5, with its restore | 4 min 56 s |
| Steps 6 and 7 | 15 min 51 s |
| Step 8 | 3 min 58 s |
| Step 9 | 2 min 56 s |

Other checks ran beside the guest for part of the time. Natively the two proofs took 2 min 29 s (section 2), so these times say little about a real machine. The new commands on the row display ran there too, in a third terminal. Step 10 did not.

**The row display.** [CA35I](REPORT-CA35I.md) found that a saved text is still accepted after the client writes its rows another way. The guide's client does it too. With `parts` exchanged, the old text gives `there` and then `1,0`, where it gave `0,1` before. The place in the search is right, but two notations end up in one list of answers. Step 7 now shows this, says to begin a new search after such a change, and restores the file. Whether the text should record the display is CA36I's question.

**Large amounts.** The optional step 10 uses [CA19F.GivenAmount](../../agda/clients/CA19F/GivenAmount.agda), which Tim offered by name (#1563). The guide's revision doesn't have it, so the step has a copy of its own, at `001d878051e87f7514eb0b44309bd2989dde4260` (#1569). Steps 1 to 9 stay at `587cc97b`.

| `change` for 4 ones and 2 twos, checked by Agda | Outcome |
| --- | --- |
| 4 due | The three payments of step 1 |
| 1,000,000,000 due, as a number | `exhausted` without an answer, 5 s for the file |
| 1,000,000 due, as `computed` | The same reply, 9 s, against 5 s for 1,000 |
| 10,000,000 due, as `computed` | No reply. The check ended after 31 s, when a process here was killed for lack of memory |
| Another number than the amount | Refused: `numᴸ t != sucᴸ (numᴸ t)`, with the module's name before `sucᴸ` |

The new blocks of step 7, with the rest of that step, and those of step 10 ran twice each as printed, in fresh copies. The first check of step 10 took just under four minutes. The other steps have the same commands as in section 11.

## 13. Recovering a saved search

**Step 7 now ends with a recovery exercise, asked for in the plan for CA37 ([PR 1637](https://github.com/trbarbour/cleap/pull/1637)).** [CA36J](REPORT-CA36J.md) proved that any number of stops gives the rows of one search that never stopped, if the user keeps three rules: go on from the newest text that worked, allow all the steps so far, and keep the old text after a failure. The exercise lets the reader break the first two and recover. It uses the connector program of step 7 at the guide's revision, `587cc97b`. Nothing in the study changed.

Each request begins with `o 4 4 2` and the text of the file named, except the first.

| Tried | Reply |
| --- | --- |
| Save twice, `n 4 4 2 p1,99` to `kept.1`, then `a30 p1,99` to `kept.2` | `4,0`, number 30, then `0,1`, number 112 |
| The older text again, `kept.1` with `a30 p1,99` | `there`, `0,1`, number 112. The duplicate, with no warning |
| One step too few after a new shell, `kept.2` with `a111 p1,99` | `missing 1` twice, `no text` |
| Recovery, `kept.2` with `a112 p1,99` to `kept.3` | `there`, no more rows, `119 exhausted` |
| No page, `kept.2` with `a112` | `there`, and the same text |
| A page that ends without a row, `kept.2` with `a112 p1,3` | `there`, number 115, `cut`, and a new text |

**Whole replies are kept, each in a file of its own.** So no block overwrites a good text, every block can be repeated, and the texts survive the end of the shell, which the variable `text` of the earlier blocks doesn't. The rows and the number to allow stay beside their text.

**Coverage.** Here, in a copy of the guide's revision, steps 1, 6 and 7 ran in order, then the five new blocks twice each, every time in a new `--pure` shell. All ten replies equal the printed ones, byte for byte. The same steps then ran on a fresh emulated NixOS guest as in section 12: 572 store paths and no Agda at first, 3,207 paths and 5.7 GB after the shell was open once, then no network. There each new block was typed twice, the shell was left and opened again where the guide says so, and once more at the end. All replies were as printed. Steps 2 to 5 and 8 to 10 didn't change and were not run again.

| Step, on the guest | Emulated |
| --- | ---: |
| Clone | 55 s |
| Copy the source and open the shell, all downloads included | 7 min 12 s |
| **Network cut.** Open the shell again in a new terminal | 39 s |
| Step 1, compile and get the first answer | 10 min 52 s |
| Step 6 | 2 min 58 s |
| Step 7, before the exercise | 11 min 5 s |
| The exercise, each block twice | Under 1 s a block |
| Leave the shell and open it again | 42 s and 43 s, with the next request |

## 14. A short first session, and a return on another day

**A first session can now end at the first answer, and one command leads back to it.** The plan for CA38 asked for this ([PR 1701](https://github.com/trbarbour/cleap/pull/1701)). The trial used only the guide, from a new clone on a clean emulated NixOS machine: first answer, leave, restart the machine, and return 11 days later by its clock, without a network. It worked, and every reply was as printed.

**What was in the way, and what changed in the guide**

| Friction | Change |
| --- | --- |
| The working copy was in `/tmp`. NixOS deletes what is older than ten days there. On the guest a test directory in `/tmp` was gone after the jump, and the new copy was still there | Step 1 makes the copy in the home directory. The source revision is the same |
| The way back was one sentence before the first build, and it needed the printed name | "Stop, and return another day" comes right after the first answer, with one command |
| Nothing said which steps belong together, or what a good end looks like | A table of sessions at the top, with links and the sign of success. It repeats no command of a step |
| It wasn't said when a return needs a network | It needs none, unless Nix's garbage was collected. Both were tried: without a network the command then fails, and with one it downloads the toolchain again |
| A stop in the middle of step 5 leaves the changed program | The return names the block that restores it. This was tried too |

**Cold and warm times**

| | Here | Emulated guest |
| --- | ---: | ---: |
| Clone | Not measured | 1 min 17 s |
| Open the shell, first time | 41 s | 10 min 2 s |
| First build and answer | 1 min 8 s | 14 min 24 s |
| Same block again, nothing to build | 4 s | 20 s |
| **Return:** open the shell again | 2 s | 58 s after the restart, 37 s later |
| Ask again without a build | Under 1 s | Under 1 s |
| Return after collecting garbage, with a network | Not tried | 7 min 31 s |

Here the Agda toolchain was already in the store, so 41 s is no cold time. Section 2 has one: 40 s. The guest began with 572 store paths and no Agda, and had 3,207 paths and 5.7 GB after the first session.

**Coverage.** On the guest: step 1 with its second block twice, then after the restart the return, steps 2 and 3, step 4 without the two long proofs, and step 5 with a stop after its first block, a return and its last block. Here: step 1 and the return, in a new home directory. Steps 6 to 10 have the same commands as before and were not run again. A person's first session is still missing. This was Claude, who knew the guide.

## 15. Next

- **Open:** Tim's own first session. These runs are Claude's.
- **Next exercise:** the first obstacle that Tim reports.

To repeat this, take the guide at the revision above and run its blocks in order. Between them, make the edits that it describes in words.
