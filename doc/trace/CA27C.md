# Step CA27C: combining two solver budgets (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27C (PR 1016). Starting commit `d4b040b4e08da41f331411834f5893cb8300a5ec`. Report `doc/reports/REPORT-CA27C.md`. New files only, under `agda/clients/CA27C/`, `agda/test/refused/CA27C/` and `agda/ca27c/`, with their lines in `agda/caf3/inventory/CA27C.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private combiner for quick replies on one query and fuel at two budgets | `Use.Reply`, `combine`, `asked`, over `CA19F.Client.ask-quick` | Agda; `run.py` |
| Conflicting known statuses ruled out by soundness against the common reference | `Use.no-conflict`, from `CA19F.ClientRight.told-right` | Agda |
| Any known status is retained | `Use.either`; `Right.small-first`, `large-first` | Agda; `run.py` |
| Answer order preserved, no list appended twice | `Use.Reply.list-right`, `Right.same-lists` | Agda; `run.py` |
| Early exit, always both, one combined budget compared | `Use.early`, `both-asked`, `single` | `run.py`; `measured.txt` |
| A witness or a proof for each dominance | `Right`, parts 1 to 4; `Controls`, parts 1 and 2; report, section 4 | Agda |
| Mixed fuels rejected | The fuel in the type of `Reply`; refused `MixedFuels`; `Controls.mixed` shows the need | Agda |
| A larger budget never knows more | `Ahead.smaller-dominates`, `Right.smaller-knows`, `shorter-knows` | Agda; `run.py` |
| A smallest negative control and a passing neighbour | Refused `LargerKnows`, `MixedFuels`, each with `accepted` | Agda |
| An independent model, inner work, seven interleaved rounds | CA18B's account and an ordinary search; GHC's counts | `run.py`, `recorded.txt`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27C/{Ahead,Use,Right,Controls}` | Verified core | None |
| `clients/CA27C/Program` | Executable support | `Char`, `String` for requests |
| `ca27c/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA27C/*` | Refused | None |

## Decisions, and what was rejected

**The fuel is in the type of a reply**, through the proof that the reply carries. A field with the fuel and a test at run time was rejected: the mistake is found by Agda, and nothing is left to test.

**The first list is kept, and the second isn't read.** Both are the ordinary list. Joining and removing duplicates would lose answers that rightly come twice.

**The proof follows two walks of one tree**, and relates the stores by "has looked further along the same constraints". Comparing the sets of skipped subtrees was rejected. The two budgets skip different subtrees, and only "none" and "a cut was seen" matter for the status.

**Nothing is claimed about constraints looked at.** The two controls go in opposite directions.

**No combiner is proposed for adoption.** One way of asking has the same knowledge, and `ask` has the rest.

## Left open

Two replies with different lists of keys. A bound for the cost of settling against that of a smaller budget.
