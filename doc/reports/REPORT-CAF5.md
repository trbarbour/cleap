# Report: step CAF5 (the audit gate's activation, rehearsed)

24 December 2026 · Claude for Timothy Barbour · Brief [CAF5](../TASK-AGDA-PARALLEL-502.md#caf5) · Trace [`doc/trace/CAF5.md`](../trace/CAF5.md) · Base `fc30442` (PR 500) · Everything is under [`agda/caf5/`](../../agda/caf5/)

## 1. Answer

**The gate can be switched on.** On a copy of the base, with CA11F's Program moved and 93 lines added, all 132 core roots and 4 support roots pass, and the moved program answers its 1,612 requests as before. The gate's rules are unchanged.

**CAF3's prepared CI patch must not be used as it is.** It compares with `HEAD^1`. When a push holds several commits, an entry that the first one removes goes unnoticed. This repository allows rebase merges, which make such pushes. [`activation.patch`](../../agda/caf5/activation.patch) replaces it.

**One more module needs a decision than the review named:** `CA11H.Program` is executable support, because it uses `CA10F.Program`.

Nothing live is changed, and nothing here ran on GitHub's machines. The owner of the real migration has had the scripts since commit `08727da`.

## 2. The baseline

`gate.py inventory` ends with 1 and 93 findings ([`placement.txt`](../../agda/caf5/recorded/placement.txt)):

| | Files |
| --- | --- |
| Without a line, and a kind fits | 92, all of steps CA11A, C, D, E, F, G and H |
| Without a line, and **no kind fits** | 1: `agda/ca11f/Program.agda` |
| Lines whose file is gone | 0 |

So the inventory is out of date for 92 files and can't be completed for one. That file was tried with each of the eight kinds that a line of a module or library can claim here. Each gives exit 1. As support or core:

```text
FINDING     ca11f/Program.agda: an audited module lies under src/ or clients/
```

The collector can't take it as a root either: exit 2, `no such root`. It copies `src/`, `clients/` and `test/` only.

## 3. The move

[`migrate.py`](../../agda/caf5/migrate.py) `move` changes three files:

- `Program.agda` goes to `agda/clients/CA11F/` as `CA11F.Program`. Its opening comment now calls it executable support.
- `agda/ca11f/Main.agda` stays outside, with the foreign binding, and imports the new name.
- `agda/ca11f/resume.py` has the new name in its probe of imports. Its check of what is compiled now expects `Machine` and `Program`.

The library file needs no change. The text of three documents still names the old place: section 9 of [REPORT-CA11F](REPORT-CA11F.md), its trace, and `agda/ca11f/recorded/support.txt`. The owner should correct them with the move.

| On the migrated copy | Result |
| --- | --- |
| `resume.py check` | 19 requests written by hand and 1,593 others print what is expected |
| `resume.py support` | Passes, with the same imports as before |
| The audit, `gate.py check` | 132 of 132 core roots, 4 of 4 support roots; 188 modules reached |
| Where Strict enters | `CA10F.Program` and `CA11F.Program`, nowhere else |
| CAF2 on the seven core roots of CA11F | All seven in the core, exit 0 |
| The study's check, all seven parts | All passed, 18 minutes. 64 sources, 287 files of clients and refusals |

Output: [`full.txt`](../../agda/caf5/recorded/full.txt), [`result.tsv`](../../agda/caf5/recorded/result.tsv), whose revision is a commit of the clone.

## 4. The 93 lines

`migrate.py inventory` writes a file for each step. It stops, and changes nothing, where a person must decide: a driver or a support module that it doesn't know, a file that fits no kind, or a module proposed as core that imports support. The six entries that needed a reason are in its table `REVIEWED`. **They are for the owner to confirm.**

`gate.py propose` suggests `core-root` for `CA11H.Program`. The audit would refuse that, since it imports `CA10F.Program`.

On main at `79f3959`, two CA11B drivers have no reason yet, and the step says so. The inventory must be made on the tree that is integrated, not copied from here.

## 5. Wrong changes, each with a right one

Each case is a small repository with the moved program, the patch, and one change. It runs the job's own command, and all findings must be the expected ones ([`cases.txt`](../../agda/caf5/recorded/cases.txt)).

| Change | Exit |
| --- | --- |
| A valid entry, unchanged | 0 |
| Core imports `CA11F.Program` | 1, with the path |
| Support imports it, and Strict | 0 |
| `CA11F.Program` declared core | 1, three imports |
| Its entry missing | 1 |
| Core reclassified as support without a reason, and with one | 1, and 0 |
| A module deleted without a reason, and with one | 1, and 0 |
| The program put back in its old place | 2, with the finding on its place |

## 6. Which commit to compare with

Each history below ran the step's own script, cut out of the patched workflow, in a shallow clone ([`history.txt`](../../agda/caf5/recorded/history.txt)). **This reproduces the step locally. It isn't a workflow run.** The event's values are supplied by the test.

| History | `HEAD^1` | The whole change |
| --- | --- | --- |
| Push of two commits: the first removes an entry, the last changes a document | **0, missed** | 1 |
| The same in one commit | 1 | 1 |
| Two commits, the first with a reason | 0 | 0 |
| Two commits, the second undoes the first | **1, a false alarm** | 0 |
| Pull request of two such commits, and the push of its merge | 1 | 1 |
| Push after a rewrite of the branch | **0, missed** | 1 |
| The earlier commit is unknown, empty, or all zeros | **0, missed** | 2 |
| A checkout without the parents | 2 | 2 |

For a pull request, `HEAD^1` of GitHub's test merge is the right base. For a push the patch takes `github.event.before` and fetches that one commit if it isn't there. If it can't be had, the part ends with 2.

**Two more openings are closed.** With CAF3's patch, an empty base would have meant no comparison and a pass. Now it means no verdict. And the self-test of `scripts/change_routes.py` refuses a workflow that goes back to `HEAD^1`, drops the earlier commit, or checks out something else ([`policy.txt`](../../agda/caf5/recorded/policy.txt)).

**Recovery when there is no verdict:**

1. Run the job again. A failed fetch may be passing.
2. If the commit is gone, name the last commit of `main` whose run was green, in a full clone: `CLEAP_AGDA_BASE=<commit> agda/scripts/check.sh roots`.
3. Exit 0 there is the missing verdict. Record it. Exit 1 is a finding like any other.
4. Don't fall back to `HEAD^1`, and **land nothing before this is settled**. The next push is compared with the commit that has no verdict, so it would be green and hide the change.

A run started by hand compares with `HEAD^1`, since it has no event to take a base from. It is no substitute for step 2.

## 7. The proposed sequence

| Step | Command | Expected | To undo |
| --- | --- | --- | --- |
| 1. Move | `migrate.py CHECKOUT move` | "2 files that name it are changed". Then `resume.py check` and `support` pass | Revert the commit |
| 2. Inventory | `migrate.py CHECKOUT inventory`; a reviewer settles what it names | `gate.py inventory --base <main>` ends with 0 | Revert, with step 1 |
| 3. Audit | `gate.py check --base <main>` | Exit 0 with all roots | |
| 4. Land 1 to 3 as one PR | | The seven parts are green | Revert |
| 5. Activate, in a PR of its own | `migrate.py CHECKOUT activate` | Eight Agda jobs, `roots` among them, and `all green` | Revert. The other seven parts are untouched |

Between steps 4 and 5 the gate isn't live, so a PR can add files without lines. Repeat steps 2 and 3 on the exact tree of step 5. From then on, each open PR with Agda files needs its own `inventory/<STEP>.tsv` before it lands. Without one its `roots` job ends with 1 and names the files.

If a revert of step 1 comes after step 5, it takes a moved entry away, and needs a line in `changes/`.

## 8. Limits

- **No hosted run.** The time, the fetch from GitHub and the event's real values are untested. The first run of the activation PR shows the pull-request side, and its merge the push side. The Agda jobs have a limit of 30 minutes. Here the audit took under 6 minutes, after about 2 for a cold toolchain (REPORT-CAF3).
- **The comparison looks at both ends of a change**, not at each commit between. An entry removed and restored within one push isn't reported.
- **A removal on `main` is reported once.** The next comparison starts after it. So a red `roots` on `main` must be settled before the next landing, whether it ended with 1 or 2.
- **A reason is only required, not judged.** That is the reviewer's part.
- **Rehearsed on one tree.** `--from <revision>` repeats all of it on another.
- The parts of `rehearse.py full` were run one by one, with the same commands on a clone made in the same way.

## 9. Replay

```sh
python3 agda/caf5/rehearse.py placement   # seconds
python3 agda/caf5/rehearse.py policy      # seconds
python3 agda/caf5/rehearse.py history     # a minute
python3 agda/caf5/rehearse.py cases       # up to 5 minutes
python3 agda/caf5/rehearse.py full        # about an hour, one after another
```

## 10. Decision

**Recommended: the owner takes the sequence of section 7 with `activation.patch`.** No accepted path, class or list of builtins needs to change for it.
