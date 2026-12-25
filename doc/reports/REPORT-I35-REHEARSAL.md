# Report: the hosted rehearsal of step I35

Tim chose the rehearsal on 25 December, 02:15 UTC. It ran that night in `trbarbour/mergetrial`, a disposable public repository under the account that owns CLeaP. Its three protection rules were set by Tim. Nothing in CLeaP was touched or changed. The plan is the appendix of [REPORT-I35](REPORT-I35.md), the driver `scripts/i35/rehearse.py`.

## Answer

**With both settings on, "up to date" and "do not allow bypassing", no change landed on a base that its checks never saw: 0 of 221 races, and 0 of 3 requests one after the other.** With CLeaP's settings of today, the second of two changes tested on the same base landed in 3 of 3 tries.

**This is strong evidence, and it is not a guarantee by the server.** GitHub doesn't document it. 0 of 221 bounds the rate at 1.4% (95%), for these conditions only, and if the trials are independent. So a batch in CLeaP would rest on **a protocol with one writer**, which reads the result after each landing, and GitHub's refusal would be the second line behind it. One path does have a documented guarantee, a fast-forward push. The rehearsal shows that the protection lets it through, and the brief of I35 rules it out for production.

## 1. What was set up

| Family of base branches | Up to date | Administrators exempt | Stands for |
| --- | --- | --- | --- |
| `loose-*` | off | yes | CLeaP's `main` today |
| `exempt-*` | on | yes | the first setting alone |
| `strict-*` | on | no | both settings |

Every other field was read back through the API and compared with CLeaP's: required check `all green` from GitHub Actions only, pull request with 0 approvals, no stale dismissal, no force push, no deletion.

**One base branch for each trial**, instead of one `main` for all, differs from the plan. The rules had to be set only once, and the trials could be prepared side by side. Two more differences: the check takes 2 seconds, not 60, and all requests came from one identity, an administrator's, as in CLeaP.

What came of a trial is read from the branch's own commits, and the answers are compared with it. A contradiction would have stopped the run. There was none.

## 2. Results

| Step | Rule | Asked | Trials | One landed | Both landed, from one base |
| --- | --- | --- | ---: | ---: | ---: |
| R1 | `loose` | one after the other | 3 | 0 | **3** |
| R2 | `exempt` | one after the other | 3 | 0 | **3** |
| R3 | `strict` | one after the other | 3 | 3 | 0 |
| R4 | `strict` | at once, at most 0.5 s apart | 200 | 200 | 0 |
| R4, wider | `strict` | at once, 0.2 to 2.4 s apart | 21 | 21 | 0 |
| added | `loose` | at once | 4 | 4 | 0 |

- **R1 and R2 confirm the open race.** "Up to date" alone changes nothing, because the queue's identity is exempt.
- **R3 is refused with** `405 Required status check "all green" is expected.` It names the check, not the old base, so a tool must not read it as a failed check.
- **R4 is refused with** `405 Base branch was modified. Review and try the merge again.` That is the refusal of the write.
- **The two refusals meet without a gap.** The merge takes GitHub about 2.4 s. A second request that starts up to 1 s after the first is refused at the write. From about 1.3 s on it is refused by the rule, which then sees the new tip already. The 21 wider trials were added to look at the change-over, where a rule judged on an old tip and a write on the new one could let a stale change through: between 1.0 and 1.4 s both refusals occur, and nothing got through.
- **The write itself is conditional, whatever the rules.** Under `loose` the second of two simultaneous requests is refused in the same words. So GitHub seems to build the merge on the tip that it has read, and to write it only if that is still the tip. What today's settings leave open is the longer time before: from the queue's last look at `main` until GitHub reads it.

| Step | What was done | What came of it |
| --- | --- | --- |
| R5 | A batch of three landed by one aggregate | One commit on the branch. All three showed as merged at the first look, 3.7 s after the request, each with its own merge as its merge commit |
| R6 | After the last look, one change got a new commit and one was closed by hand | The tested heads landed. The moved change stays open, the closed one stays closed and isn't shown as merged, and the third is merged. `reconcile` reported only that one and sent the two others to a person |
| R6, deletion | A branch deleted after the last look | **Not done**: the container may not delete branches |
| R7 | The answer was thrown away and the request made again | One landing. **The second request was answered 200, too**, so an answer of 200 doesn't show that this request landed anything |
| R8 | A green commit with an open pull request pushed as a fast-forward | Taken, under `exempt` and under `strict`; the pull request then shows as merged |
| R8, control | An unchecked commit pushed | Refused: `GH006`, a pull request and the check are required |

## 3. What this settles of REPORT-I35, section 3

| Question there | Now |
| --- | --- |
| Does our token bypass "up to date"? | Yes, unless administrators are bound too (R2, R3) |
| Is the rule judged on the `main` that is written? | Never seen otherwise (R4). The model's row "judged on the `main` that is written" fits everything observed |
| Are indirect merges shown, and how fast? | Yes, within 4 seconds |
| Would the pull request rule refuse a fast-forward? | No, if the commit's check is green and it has an open pull request |

**A guarantee, or a protocol?** The review after #554 asks which of the two there is.

- **The merge request: a protocol.** The observations fit a conditional write together with a rule judged on the same tip. But GitHub states neither, and could change either. The queue would keep: one writer; a last look at `main`; after each landing, a check that the new tip has exactly the parents (tested base, tested head) and the tested tree; a stop at anything else. Strict checks for everybody make GitHub refuse most of what the protocol forbids.
- **The fast-forward: a guarantee.** Git's update of a branch names the old value, and a protected branch without force pushes takes only a descendant. A stale batch can't land that way, whoever else writes. It is a direct push, which the brief excludes, and it would put the untested steps inside a batch on `main`'s first line.

## 4. For Tim

**One decision, and today's queue can go on without it.**

1. **Turn on both settings for CLeaP's `main`?** I recommend it. It guards today's single landings as well. The cost: a documentation change needs a refresh now and then, and your own merges by hand have to wait for the check and be up to date (REPORT-I35, 3.3). The queue already brings every head up to date. At either refusal it would stop, which is safe; looking again by itself would be a small convenience. The two boxes are "Require branches to be up to date before merging" and "Do not allow bypassing the above settings" in the rule of `main`.
2. **Batches in CLeaP: nothing to decide yet.** The safety case holds as a protocol with one writer, in the sense above, and only with both settings on. Whether the gain is worth it is measured next by step I36, for the exact rule of a pilot. REPORT-I35's 147 to 45 minutes used a wider rule on a round with many Agda changes ([review](../REVIEW-LEAN-AFTER-554.md)).
3. **The scratch repository**: it has served its purpose. The event logs are kept in `scripts/i35/rehearsal/`. You can delete it when you like.

## 5. Commands

```
scripts/i35/rehearse.py --repo OWNER/SCRATCH --clone DIR --log LOG setup
scripts/i35/rehearse.py … pairs strict --first 10 --count 200
scripts/i35/rehearse.py … batch strict-220 [--disturbed --keep] [--lost]
scripts/i35/rehearse.py … push strict-223
scripts/i35/rehearse.py … summary
python3 scripts/i35/test_rehearse.py      # the driver against a host of local Git, no network
```
