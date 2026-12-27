# CAU1: using the Agda study from its guide

27 December 2026 · Brief: [CAU1](https://github.com/trbarbour/cleap/blob/562f049e35cbf8ed47c3d9a1cc0cc14a59342080/doc/TASK-AGDA-CAU1.md) ([PR 1044](https://github.com/trbarbour/cleap/pull/1044))

## 1. Result

**The guide works as written.** Claude followed it from a cold Nix store. Every documented command gave the documented output, and both predictions that should fail were refused by Agda for the right reason. The same holds from a second fresh copy and on current `main`.

Two small additions would help a first reader (section 4). They are proposed to the owner of [PR 1042](https://github.com/trbarbour/cleap/pull/1042).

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

## 4. First friction, and the proposed correction

1. **The pinned shell has no editor.** Step 4 asks the reader to change 6 to 5 and stay in the shell, but `nix-shell --pure` hides `vi`, `vim`, `nano` and `emacs`. This was the first place that needed something the guide doesn't say. The proposal is to say so, and to give the `sed` commands.
2. **The existing proofs take minutes.** The guide doesn't say so, and in `CA19F/Controls.agda` the output pauses for up to 25 s. The proposal is one sentence.

The proposed commands were run in another fresh copy: accepted, refused with `cut != exhausted`, and accepted again. While PR 1042 is open, this step doesn't edit the guide.

## 5. Next

- **Open:** the two additions, with PR 1042's owner. Tim's own first session.
- **Next exercise:** the first obstacle that Tim reports. Without one, a second problem in a client of its own, with no change to the study's sources: stock lengths one and three into a run of four, then a unit of connector cost for each long piece. The prediction is (4,0), (1,1), then (4,0), (0,1).

To repeat this, take the guide at the revision above and run its blocks in order. Between them, make the edits that it describes in words.
