# Report: step CAF8 (the Agda audit as two jobs)

26 December 2026 · Claude for Timothy Barbour · Brief [CAF8](../TASK-AGDA-CA20.md#caf8) · Trace [`doc/trace/CAF8.md`](../trace/CAF8.md) · Base `790d90c` · Everything is under [`agda/caf8/`](../../agda/caf8/)

## 1. Answer

**It works, with the same verdict, and the audit then takes a third less time.** The longer of the two jobs needs 504 seconds here, where the present audit needs 756. On 48 changed studies and on the whole study, the split gave the present gate's exit code, findings and result file every time.

**Alone it shortens the whole check on GitHub by about 57 seconds of 796 on average**, by my prediction, since a study job is then the last to finish. Together with CAF7's runner it would be about 160 seconds, a fifth. If a faster check is wanted, the two belong together.

| Here, 4 cores, median of 3 rounds | Time | Most memory |
| --- | ---: | ---: |
| The present audit | 756 s | 4.8 GB |
| Job 1 | 492 s | 4.1 GB |
| Job 2 | 503 s | 3.2 GB |
| The verdict | 5 s | under 0.1 GB |

No check was changed. **Adopting this is Tim's decision**, since it changes how a guarantee is established.

## 2. How it works

1. **The plan.** [`split.py`](../../agda/caf3/shares.py) takes the roots and their classes from the inventory of a commit, and deals them to two jobs. The plan names the commit, the contents of `agda/` and the base. It depends on nothing else.
2. **Two jobs.** Each takes a fresh copy of the commit's files and runs the present collector, unchanged, on its own roots. Agda checks everything that they reach again. The jobs share no interface, and they never meet.
3. **The verdict is the present gate.** `gate.py check` runs with all its rules: the inventory, the comparison with the base, both classes, the builtins, and the roots' coverage. Only its evidence comes from the two jobs instead of one run of the collector.

**The verdict believes the evidence only if**

- the plan is the one that it derives itself from its own checkout;
- there is exactly one result of each job, made for this plan, from the same contents and with the same toolchain;
- each result is one that the gate would accept from the collector, for exactly the roots of that job;
- both say the same of every module that both describe;
- and the condition of the next section holds.

Anything else is "no verdict", which fails.

## 3. What one run sees and two don't

**One run of Agda imports all the roots together, and that is itself a check.** I found one thing that it catches and two runs miss. If two modules each bind the same builtin, such as `NATURAL`, Agda accepts either of them and refuses to import both. With one in each job, nobody would notice.

The verdict therefore looks for modules that bind a builtin. If one is known to a single job, and the other job alone knows another such module or one of Agda's own, there is no verdict. This is stricter than the present gate: it can refuse two modules that would have agreed. Today no module of the study binds a builtin, so it costs nothing.

I went through the collector's own checks for others of this kind. The rest speak of one module at a time, or are made again when the two results are joined. For what Agda itself does on an import I rely on trials and on what I know of it, so this isn't a proof.

## 4. The same verdict

*(The counts here are those of the experiment. Section 7 has those of the adopted form, which the linked records now show.)*

**48 changed studies**, each judged by the present gate and by the split. The exit code, the findings, the reasons for no verdict and the gate's result file were the same every time.

- **36 are CAF3's own mutants** ([`mutants.txt`](../../agda/caf8/recorded/mutants.txt)): dropped roots, changed options, ambiguous modules, a failing collector, forbidden imports in both classes.
- **A correction of 26 December to the 12 below.** In the recorded run these cases had all their new roots in the same job, so it didn't test what their names say. Now a case stops unless its roots are in different jobs. I ran them again on the version of this report. Ten agreed in everything. In the two where different jobs bind the same builtin, both audits gave no verdict, each for its own reason. No conclusion changes. `roots.txt` is the run with section 8's rule. There those two are findings.
- **12 are new** ([`roots.txt`](../../agda/caf8/recorded/roots.txt)), for what can go wrong because the roots are divided: a forbidden import or a false statement in either job or in both, a shared module that breaks a rule, and the builtins above.

**On the whole study**, the result files of the split and of the gate were the same, byte for byte, in all three rounds.

**43 faults and controls of the machinery** ([`faults.txt`](../../agda/caf8/recorded/faults.txt)):

| Fault | Result |
| --- | --- |
| A root is missing from the plan, in both jobs, in the other job, or has another class | No verdict |
| A root is missing from a result, or there twice | No verdict |
| A result is missing, given twice, cut, or from another plan, commit or toolchain | No verdict |
| The inventory changed after the plan | No verdict, and the gate's own finding about the change |
| The results of the commit before, even if they claim the new plan | No verdict |
| The two jobs disagree about a module | No verdict |
| A job is killed | It leaves no result, so no verdict |
| Interfaces lie in the checkout | They aren't read: the result is the same, byte for byte |
| The verdict itself fails, is cancelled, is skipped or is missing | `all green` refuses |

The last row uses the real rule of `all green` with the verdict as one more job that it waits for. The verdict job must run even when a job before it failed. GitHub would otherwise skip it, and `all green` must not take that for a pass. It doesn't.

**What this doesn't defend against:** a job that forges its result. The present gate trusts its collector in the same way, but here a file travels between machines.

## 5. Time and balance

[`time.tsv`](../../agda/caf8/recorded/time.tsv), each step by itself on an idle machine, with the order changed in the second round:

| Round | Present audit | Job 1 | Job 2 | Verdict | Longer job against the audit |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 720 s | 482 s | 503 s | 5 s | 70% |
| 2 | 756 s | 492 s | 504 s | 5 s | 67% |
| 3 | 790 s | 512 s | 493 s | 5 s | 65% |

- **The machine time grows by 32%.** Both jobs and the verdict need 1,000 seconds together, by the medians of the rounds, against 756. Agda keeps one processor busy, so processor time and wall time are the same.

- **Work done twice.** Both jobs check the modules that both need. By a clock on each module, these take 222 of 709 seconds.
- **Memory** is the resident memory of all processes, read five times a second.
- **The balance needs recorded times.** At first I balanced by the length of the files. One round then gave 579 and 381 seconds, because a few modules with generated proofs take far longer than their length suggests. Now the plan uses [`cost.tsv`](../../agda/caf3/cost.tsv), the time of each module in one run. A module without a time counts by its length.
- **Old times are good enough.** With the times of all studies after CA18, CA17 and so on left out, down to CA10, the longer job would need 448 to 511 seconds of module time, against 466 with all of them. So the file needs refreshing only now and then. A wrong time costs seconds and never a root.

**A third job** would help less: the work that all share is a floor. I didn't try it.

## 6. What it would do to the whole check

**This is a prediction**, made with [`model.py`](../../agda/caf8/model.py) from 38 successful runs on GitHub between 20:00 UTC on 25 December and 02:00 on 26 December ([`hosted.tsv`](../../agda/caf8/recorded/hosted.tsv)). Nothing here ran on GitHub.

| | The check ends after, mean | Runs that gain nothing |
| --- | ---: | ---: |
| As it was | 796 s | |
| CAF7's runner alone | about 750 s | 19 of 38 |
| The split alone | about 739 s | 19 of 38 |
| Both | about 628 to 642 s | none |

- **How sure this is.** The runner is taken to save 120 seconds in each job that checks the sources, as CAF7 measured here. If it saved 60 or 150 seconds instead, both together would end after about 683 or 612 seconds.
- **The range in the last row** comes from two things that I don't know: how much of a job on GitHub is preparation (I tried 30 to 120 seconds), and whether both jobs get equally fast machines ([`model.txt`](../../agda/caf8/recorded/model.txt)).
- **Not in the model:** waiting for a free machine. The split needs two machines more, one of them for a few seconds.
- The check has become slower since CAF7's figures. Its 62 earlier runs had a mean of 651 seconds.

## 7. Recommendation

**Tim adopted the split on 26 December, without CAF7's runner.** [`shares.py`](../../agda/caf3/shares.py) is `split.py` made simpler for that. Nobody passes a plan round: each job derives the division from its own checkout, and the verdict compares the roots that a file names with its own division. Evidence doesn't depend on the base, so only the verdict asks for one. The gate takes its evidence as a parameter. [`trial.py`](../../agda/caf8/trial.py) now tries `shares.py`, and its records are of that; the times are those of the earlier form.

With the adopted form I ran everything again: all 44 mutants that `mutants.py` has now, the 12 cases of section 4, and 33 faults. There are fewer faults because there is no plan to break. All went as expected. **By hand nothing changes:** part `roots` of `agda/scripts/check.sh` is still the gate in one run, with all roots imported together.

**What stays open:** one run of Agda imports all roots together. CAF9B (#765) looked in Agda's source for what that finds and two runs miss: two modules that bind the same builtin, two that declare the same primitive, and a collision of name hashes. Section 8's rule covers the first two, and the third is negligible. That is a reading of the source and no formal proof.

The rest of this section is the recommendation as I made it.

1. **If you want a faster Agda check, adopt the split and CAF7's runner together.** Each alone gains nothing in half of the runs.
2. **If only one is wanted, take the split.** It gains slightly more, changes no job that checks the studies, and gives the audit room to grow. An average study adds about 9 seconds to the audit by CAF6's estimate, and a job may last 30 minutes.
3. **The price** is a third more machine time for the audit, two more jobs in the workflow, and results that travel between machines as files.
4. **In CI** the two jobs would each derive the plan from their own checkout, so no job need come before them. The verdict job would derive it again, and `all green` would wait for all three. The verdict job must run even if one of the others failed.

**This needs a decision from Tim only if CI should change.** There is no hurry: the present gate is sound without it.

## 8. A gap in the present gate

**Repaired on 26 December, after Tim approved the rule.** The audit now refuses an audited module of either class that declares a primitive or binds a builtin. Agda's own interface says so, not a search of the text. The condition of section 3 is gone with it: each job reports a module that binds a builtin, whatever the other one has. The rest of this section is what I found before that.

While I looked for differences I found that **a core module can use forcing without the gate noticing.** The policy keeps `Agda.Builtin.Strict` out of verified core. But a module can declare the primitive `primForce` itself, with no import, and Agda accepts that under `--safe`. The gate passed such a module as core, and so did the split. [`roots.txt`](../../agda/caf8/recorded/roots.txt) has the same case with the rule, last in the list.

- **Nothing in the study does this.** I searched all sources for `primitive` and `BUILTIN`.
- **It isn't a way to prove something false.** Agda refuses the one dangerous primitive that I tried, `primEraseEquality`. The gap concerns the boundary between the classes.
- **The repair is one rule:** an audited module declares no primitive and binds no builtin. That would also make section 3's condition unnecessary. It changes an audit guarantee, so I only propose it.

## 9. Limits

- One machine, three rounds, and one commit.
- The trial calls the present gate with another source of evidence, by replacing one of its functions. An adopted version would give the gate a parameter.
- The jobs weren't run on GitHub, and the passing of files between its jobs wasn't tried.

## 10. Replay

```sh
python3 agda/caf8/trial.py mutants      # five minutes
python3 agda/caf8/trial.py roots        # a minute or two
python3 agda/caf8/trial.py faults       # a minute
python3 agda/caf8/trial.py time 3 LOG   # an hour and a half, on an idle machine
python3 agda/caf8/model.py
```

They need Nix, and work on copies.
