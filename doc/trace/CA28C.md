# Step CA28C: when an earlier decision hides a key (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28C (PR 1033). Starting commit `2fef0e49f5874ddb9bf8e7a7e4bcc3acf1291b34`. Report `doc/reports/REPORT-CA28C.md`. New files only, under `agda/clients/CA28C/`, `agda/test/refused/CA28C/` and `agda/ca28c/`, with their lines in `agda/caf3/inventory/CA28C.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A certificate that a particular earlier decision hides an open key | `Hides.Hides`, with the decision and the key | Agda |
| On every continuation of one independent `upTo` draw | `Draw.hidden-key`, `each-open-key` for the converse | Agda; `run.py` |
| The exact remaining worst path price, from the first selected value and the skipped positions | `Price.remaining`, `stop`, `skipped-before`; `Exact.from-positions` | Agda; `run.py` |
| Proof against ordinary search | `Draw.exact-price`, `hidden-no-effect`, `most-of-a-path` | Agda; `run.py` |
| An earlier decision to continue | Any decisions in the theorems; `Controls.went-on`, `went-on-then-selected` | Agda; `run.py` |
| Why charging every open key can overestimate | `Draw.count-too-high`, `charged-by-CA20F`; `Controls.first-selected` | Agda; `run.py` |
| Other draws and the enclosing test out of the claim | The theorems are about `observeNat` of one draw; `Controls.asked-elsewhere`, `in-a-query` | Agda; `OtherDraw` is refused |
| A smallest negative control and a passing neighbour | Three refused files, each with `accepted` | Agda |
| An independent model, inner work, seven interleaved rounds | All continuations listed; GHC's counts | `run.py`, `recorded.txt`, `measured.txt`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA28C/{Price,Hides,Exact,Draw,Controls}` | Verified core | None |
| `clients/CA28C/Program` | Executable support | `Char`, `String` for requests |
| `ca28c/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA28C/*` | Refused | None |

## Decisions, and what was rejected

**The proofs are about a row of different keys,** and `Draw` shows that the generated draw is one. So the generator's names occur in one place only.

**Any selected value before the key is a certificate,** not only the first one. The first is the one that the price needs.

**A continuation is an assignment that agrees with the decisions.** A longer list of decisions would be the other choice. It says less, because it may leave keys open.

**A price for the whole query was left out,** as the brief asks. Two draws may share a key, and adding their prices would then count it twice.

**Two private lemmas of `CA27B.Chains` about the keys of a sum are repeated** in `Draw`, since that module doesn't export them and earlier studies aren't changed.
