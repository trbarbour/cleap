# Step CA0: CI tells the Lean programme from the Agda study (23 December)

Source: `doc/TASK-CA0.md`; `doc/STREAMS.md`. No report. Rules: `doc/CHECKS.md` CA0, CD1, CQ1.

| Change | Requirement | Verified by |
| --- | --- | --- |
| `scripts/change_routes.py`: one policy, a kind for each path, the suites a change needs, and apart from it whether the queue must test it on the current `main` | Implementation 1, 2 | Its self-test: 31 changes, among them every row of the brief's table and its mixed cases; seven real commits (moves, copies, a deletion, unusual names); every tracked file has a kind or is on a short list |
| The readers of "documentation only" that were there: `ci.yml` (`changes`, `all green`), `integrate.py` (`docs_only`, `is_docs_only`: refresh, pairs, early builds, estimates) and `main_checks.py`. All read the policy now | 1, 2 | `integrate.py --self-test` runs the same 31 changes through GitHub's list of files, with a file kept back and a list at the API's limit |
| Early builds (`shadow.yml`) only for a change that builds Lean | 1 | `builds_lean` in the same test; the front change must have a build of its own already |
| A change to the policy or a workflow needs both suites, by a test in `ci.yml` and not in the policy | 2 | `test_workflow` in the self-test holds `ci.yml` to it |
| `agda/toolchain.nix` (Agda 2.8.0.2, Cubical library 0.9, GHC 9.12.4; one revision of nixpkgs), `agda/scripts/check.sh`, `install-nix.sh`, the job `agda` | 3 | The smoke module: a transport along `ua` computes. Three files that must be refused: a postulate, a wrong result, a recursion that doesn't end |
| `all green` reads `refusal` | 4 | In the self-test: for each of the four routes, each of the seven jobs with each wrong result, or missing |

**Decisions.**

- `scripts` runs for every change, an Agda one too. It installs no Lean and takes under half a minute; it holds the queue's own tests and the trace check.
- Everything under `agda/` is Agda code, its README too. The brief asks for care with Markdown that is a test's input; the job takes about a minute, so there is nothing to win by guessing.
- Markdown among the Lean sources is Lean's for the same reason. One file is concerned, `scripts/fixtures/lake-store/README.md`.
- The Agda job keeps no cache: its toolchain comes built from cache.nixos.org, and our own files check in seconds.
- A push to `main` that changed Agda only publishes no Lean store. The next Lean change then starts from `main`'s newest cache, which holds the same modules once `main`'s run on the last Lean landing has ended. If that costs builds, the store can be looked for at the newest ancestor with the same Lean files.

**Tried by hand (23 December).** Eighteen faults put into the policy, the verdict, `ci.yml` and the queue, one at a time: a self-test failed each time. Seven faults put into `agda/` (a wrong theorem, a wrong expected error, a fixture that passes, a link, no source, a deleted pin, a wrong hash): the check failed each time.

**After the first landings (23 December).** PRs 372, 377 and 378 changed Agda only: `changes`, `scripts` and `agda` ran, the four Lean jobs were skipped, and each run took 1.6 minutes, which became the queue's estimate (since 24 December 7.5 minutes, `doc/integration/merge-log.md` 3.17: the study has grown). The first Lean run after them (PR 373) took the store of `main`'s last Lean landing and compiled no module, so the last decision above needs no more work.

**In parts (24 December).** With steps CA7 to CA8 the check grew from 7 to 15 minutes, and the queue waits for it at every landing of an Agda change. It is now five parts, which CI runs at the same time; the commands and the verdict are the same (`all green` still needs the whole job `agda`). The part `modules` takes the longest.

**Groups at the same time (24 December).** The part `modules` went on growing, to 7.6 minutes with CA10A and CA10D, as every study adds clients and refusals. The sources are still checked one after another. Then each directory of `clients` and `test/refused` is a group with a copy of the checked sources, and the groups run at the same time; the two checks of imports run beside them, on copies of their own. A comparison at the end refuses a division that leaves a file out. The comment on the search for two primitive names now says that it is hygiene, and names the third issue (`doc/REVIEW-AGDA-THROUGH-451.md`, section 5).

**The studies apart (24 December).** Ten more studies were assigned (`doc/TASK-AGDA-AFTER-474.md`). The part `modules` was three parts of work: a minute to install the toolchain, two and a half to three for the sources, which don't grow, and two for the groups, which do. The directories of the steps are now dealt in turn to two further parts, `studies1` and `studies2`, and `modules` keeps the sources, the imports and the files beside those directories. Each part checks the sources that it starts from, so no result passes between machines. Each compares the files that it checked with those that it was dealt, and the deal has no case for a directory without a part.
