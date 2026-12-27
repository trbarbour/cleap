# Step CA28Q: a limit on what selection keeps (27 December)

Source: `doc/TASK-AGDA-CA28.md` (PR 1037), CA28Q. Report `doc/reports/REPORT-CA28Q.md`. Base `2dd6b0b2ff138ca9e6574dc93e3854d1d81ced7d`, which has CA27G and CA27H. New files only, under `agda/clients/CA28Q/`, `agda/test/refused/CA28Q/` and `agda/ca28q/`, and the step's own `agda/caf3/inventory/CA28Q.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Bound retained selection places over a fork tree of requests | `room`, `Forks` | `sessions-within`, `tree-bound`, `kept-within`, `paths-few` |
| Reject out-of-range ranks before descent | `in-range`, `Bounded.size` | `past-end`, `rejected`, `only-outside`; paths looked at in `recorded.txt` |
| Cap growth by falling back to fresh selection | `adds`, `settled` | `find-adds`, `request-within`, `ask-sound` of CA27G |
| Replies unchanged under arbitrary branching and eviction | `replies`, `evict` | `evict-right`, `replies-right`, `as-fresh` |
| Logical retained places and physical sharing, separately | `logical`; `built`, `ca28q/Held.agda` | `fan-logical`, `fan-built`, `warm-fan`, `built-bound`; `recorded.txt` |
| A cold fan and repeated invalid ranks | `fan`, `past` | `cold`, `warm`, `outside`; `run.py`, `loads` |
| Independent model, compiled output, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `careless`, `one-key` | `not-careless`, `for-the-tree` and their neighbours; the refused files |

## Audit of the roots

`CA28Q.Bounded`, `CA28Q.Forks`, `CA28Q.Exact`, `CA28Q.Bound` and `CA28Q.Controls`, each at `clients/CA28Q/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA28Q.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca28q/Main.agda` and `ca28q/Held.agda` are the drivers, with one postulate each for input and output. The second one's postulate also counts objects in memory. No module declares a primitive or binds a builtin. The files under `test/refused/CA28Q/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**A session around CA27G's, which stays as it is.** Each answer is `ask`'s, and only what is kept depends on the limit. So the replies follow from CA27G's theorem. A new index with the limit inside was rejected.

**What is new is counted before it is kept.** Keeping first and dropping the excess afterwards was rejected: a session would pass its limit for a moment, and a rule for what to drop would be needed.

**No automatic drop.** Which part is worth least depends on the numbers to come. The caller has `evict` for every part, and the theorem covers every choice.

**The fall-back starts from the index.** CA25F's `pick` from the start was rejected. It gives the same answer and was two to sixty times slower with no room, in the loads that were timed.

**The first list of paths is kept.** CA27G gives a place's paths away when it is read, so a dropped part couldn't get them back otherwise. It is one more reference to a list, and no copy.

**Memory is counted by addresses.** Sizes alone were rejected, because they mix places with paths and numbers.

## Left open

A limit for a whole tree, divided among its branches. Rules for dropping by use. An index that goes on when the fuel grows.
