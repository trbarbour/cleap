# CAF12: repeatable checks with limited memory

26 December 2026 · Base `a5558f9` · Brief: CAF12 in `doc/TASK-AGDA-CA25.md` ([PR 927](https://github.com/trbarbour/cleap/pull/927)) · [Trace](../trace/CAF12.md) · Everything is under [`agda/caf12/`](../../agda/caf12/)

## 1. Results

Agda can check the modules of the study one by one, several at a time, with the interfaces of the others ready. CAF11 lost one of 798 such checks to a lack of memory and repeated it by hand. This step makes the limit and the repetition part of the runner, and tests that they can't hide anything.

1. **The result is the same.** All 899 audited modules give the interface of the run together, byte for byte, with four at a time in 8 GB.
2. **Memory stays within the budget.** Each run gets a limit that GHC's runtime enforces. Five modules needed more than their share and passed in a second run with all of it. The peak was 5.0 GB of 8.
3. **A repeated check can't hide a refusal.** Only a run that ended for want of memory, and had said nothing else, is repeated. Of all histories of up to five events, two lead to an acceptance.
4. **The ready interfaces needn't be trusted.** An outdated one and a forged one are both found.

**I recommend this rule for repetitions wherever Agda's checks run in parallel, and the steps in section 6 for a change of the pin.** Nothing is installed, and nothing here needs a decision.

## 2. The runner

[`runner.py`](../../agda/caf12/runner.py) follows CAF7's, with three differences.

**All modules are ready at once.** CAF7 checks a source after what it imports, so its longest chain sets the time. Here each worker has a copy of the study with an interface of every module. It deletes one, and lets Agda make it again. Agda must say that it checked this module and no other, and the new interface must equal the old one.

That is enough for the whole study. Imports have no cycles. If each module gives its ready interface again when the ready interfaces below it are used, then by induction all of them are what Agda makes from the sources alone. The list of modules must be complete for this, so an interface that isn't on it means no verdict.

**The memory has a budget.** Each run gets a heap limit (`+RTS -M`). The limits of the runs at work, with 150 MB more for each, never exceed the budget. A module first gets an equal share. If that is too little, it gets the whole budget and so runs alone. No table of past needs is kept.

**What a run shows is decided apart from the running.** Three pure functions do it, so they can be tested without Agda:

| Agda's run | Finding | What follows |
| --- | --- | --- |
| Exit 0, this module checked alone, no message, the same interface | Accepted | Final |
| Exit 42, and an error with a place in this source | Refused | Final |
| The heap limit (exit 251), or killed (signal 9), and no other word | Short of memory | One more run |
| Anything else | Broken | No verdict, no other run |

A module's verdict comes from the record of its runs: each was started once and gave one result, and all but the last were short of memory. Any other record means no verdict.

The exit code is 1 if a module is refused, whatever else happened. CAF7 ended with 2 if anything was unclear, which could draw attention away from a refusal.

## 3. Faults

**Without Agda** ([`rules.txt`](../../agda/caf12/recorded/rules.txt)): all 15,504 histories of up to five events, in two orders, against a table of the four that say anything. Two of those accept: accepted at once, and accepted after a shortage. And 22 outputs of Agda with the finding that each must give.

**With Agda** ([`cases.txt`](../../agda/caf12/recorded/cases.txt)): 27 small studies, each with one, two and four workers and random delays. The report was the same for all three.

| Fault | Exit | Runs of the module |
| --- | ---: | ---: |
| A run is killed, and the next one passes | 0 | 2 |
| A run is killed, and the module is wrong | 1 | 2 |
| A run is killed twice | 2 | 2 |
| A run is killed after Agda has named a mistake | 2 | 1 |
| A killed run leaves half an interface | 0 | 2 |
| A module needs more than its share; the same with a mistake | 0; 1 | 1 or 2 |
| A module needs more than the whole budget | 2 | 2 |
| A module is never checked | 2 | 0 |
| A result is lost; a refusal is lost | 2 | 1 |
| A result comes twice, the same or another | 2 | 1 |
| A source changed after its interface was made | 2 | 1 |
| A source changed, and only its own interface is new | 2 | 1 |
| A forged interface | 2 | 1 |
| The list lacks a module, or names one that isn't there | 2 | 0 |

**A lost result isn't repeated.** The run may have refused the module, and nobody would know. After a shortage we know that Agda had named no mistake so far, and the next run must say what it finds.

**The forged interface** is the strongest case. `Zero` says that a type is empty. The interface comes from another text in which it isn't, and carries the hash of the right text. Agda takes it for a fresh one and accepts a proof in `Mid2` of something false. The runner checks `Zero` too, gets another interface, and gives no verdict. CAF7's runner and the audit don't rely on ready interfaces, so they aren't open to this. A cache of interfaces would be, without the comparison.

**One rule taken out at a time** ([`mutants.txt`](../../agda/caf12/recorded/mutants.txt)): a trial fails for each of 11.

## 4. What a lack of memory looks like

- **At the heap limit** Agda ends with 251 and leaves no interface. I gave `Controls` 20 limits from 60 to 440 MB, as it is and with a mistake at its end ([`limits.txt`](../../agda/caf12/recorded/limits.txt)). Below 280 MB every run was short of memory. From there on every run gave the full answer. None gave a wrong one.
- **When the kernel kills** it is signal 9. I gave four workers no limits of their own, and all together 4.5 GB from the kernel, for the 40 modules that need the most ([`killed.txt`](../../agda/caf12/recorded/killed.txt)). It killed 7 of 47 runs, and all 40 modules passed in the end. Three of the seven were `Coverage`, `Link.Alike` and `Link.OneWay`, which had room enough in the trial with heap limits. So limits for the heap are better: only a module that needs more is stopped, always the same one.
- **Memory beside the heap** was at most 106 MB over the limit in 904 runs. Hence the 150 MB.

## 5. The present study

The run of all 899 modules together is the reference. Then each by itself, with four workers and 8 GB ([`whole.txt`](../../agda/caf12/recorded/whole.txt), [`whole.tsv`](../../agda/caf12/recorded/whole.tsv)): 902 seconds, 904 runs, five repeated. These five needed 2.2 to 3.8 GB: `CA12E.Derived`, `CA12F.Programs`, `CA13F.Mistaken`, `CA16E.Programs` and `CA16E.Rotated`. Half of the runs took under 1.8 seconds.

**One at a time against several.** I timed 60 modules, every fifteenth by name, in three rounds of changing order ([`paired.tsv`](../../agda/caf12/recorded/paired.tsv)). All gave the ready interface each time.

| Workers, 8 GB together | Seconds | Median | Processor, median | Peak | Repeated |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | 212, 206, 207 | 207 | 206 s | 4.3 GB | 0 |
| 2 | 115, 104, 107 | 107 | 212 s | 4.0 GB | 0 |
| 4 | 143, 146, 153 | 146 | 317 s | 4.3 GB | 2 |

**With 8 GB two workers beat four on these modules.** Two of the 60 are among the five large ones. With four workers each of them runs twice, and the second time alone. In the whole study large modules are rarer, 5 of 899 against 2 of 60, so this doesn't say which number is best there. I didn't time the whole study with two.

**This is no faster way to do the audit.** The run together takes about 1,000 seconds of one processor, and the single checks 3,006, since each starts Agda and loads what it imports. The runner is a check on the audit, for a change of the pin or of the machine.

## 6. Steps for a change of the pin

Changing the pin is Tim's decision. These are the steps that I would take before and after it.

**Before, with nothing changed for the study:**

1. Add the new Agda as a second compiler in `agda/caf1/toolchain.nix` and `agda/caf10/toolchain.nix`, as `v290` is now.
2. Run `trials.py --agda NEW cases` of this step. It shows whether the new Agda still has the exit codes and messages that the runner reads. On 2.9.0 it does: 26 of 26 cases ([`v290.txt`](../../agda/caf12/recorded/v290.txt)). The forged interface is left out there, because 2.9.0 compresses with another program.
3. Run CAF10's `kinds` and `orders` on it, and compare where the two versions ask for a builtin, as in [CAF11](REPORT-CAF11.md).
4. Run `joint` and then `whole` on it. Each module must give the same interface by itself. CAF11 did this for 2.9.0 with CAF10's trial, and I didn't repeat it with this runner. Make the interfaces new, never from those of the old version. A repeated run must be named in the record with its reason.
5. Find a Cubical library that the new Agda accepts, for the provisional modules. 0.9 fails on 2.9.0.
6. In a copy with the new pin, run all of `agda/scripts/check.sh`: the refusals with their messages, the clients' programs, the generator. Neither CAF11 nor this step covers these.
7. Compare compiled programs' answers and counts of work. Time them, if a report's claim rests on times.

**The change itself**, as a pull request that lands alone:

8. Move the revision in all files that hold it: `agda/toolchain.nix`, and the toolchain files of `caf1`, `caf2`, `caf3`, `caf4`, `caf9b`, `caf10`, `ca11i` and `newer`. Assertions compare most of them, so a forgotten one mostly fails at once.
9. Update expected messages only where the new text says the same thing, each one read.
10. Let CI do everything afresh. To go back, revert that pull request.

**Stop and ask Tim** if a module is refused or borrows a builtin, if the interfaces by itself and together differ, or if a refusal changes its reason.

## 7. Limits

- The signal 9 says that something killed Agda, not that memory ran out. A repeated run is as good a check in either case.
- The comparison shows that the results agree with each other. That Agda itself is right is assumed, here as in the audit.
- The induction rests on Agda loading only modules on the list and its own library.
- One machine with 4 cores and 16 GB. Nothing was run on GitHub's machines.
- The harness needs Python 3.12 or later, from the machine and not from the pinned toolchain.

## 8. Replay

```sh
python3 agda/caf12/trials.py rules                      # a second
python3 agda/caf12/trials.py cases                      # a minute
python3 agda/caf12/trials.py mutants                    # three minutes
python3 agda/caf12/trials.py joint DIR                  # 17 minutes
python3 agda/caf12/trials.py whole DIR WORK 4 8000      # 15 minutes
python3 agda/caf12/trials.py paired DIR WORK 15 3       # 20 minutes
python3 agda/caf12/trials.py killed DIR WORK 4500       # as root
python3 agda/caf12/trials.py limits DIR WORK Controls   # a minute
```

Run them from the repository's root.
