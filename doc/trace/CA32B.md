# Step CA32B: a few charges, chosen at run time (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32B and its acceptance (PR 1315). Report `doc/reports/REPORT-CA32B.md`. Starting commit `be9e3a71`. New files only, under `agda/clients/CA32B/`, `agda/test/refused/CA32B/` and `agda/ca32b/`, and the step's own lines in `agda/caf3/inventory/CA32B.tsv`. The modules import `Kics` and landed steps only. The generator is unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The runtime charge of `CA31A.Charge` | `Dispatch.variable-tree`, `ask-charged` | the types of `ask-any-right` and `ask-any-after-right` |
| Charges 0, 1, 2 to the fixed offers, otherwise the ordinary route | `ask-any`, `ask-any-after` | `charges`; `recorded/check.txt` counts both searches |
| Private: callers see no difference | `Charges` | `ask-any-right`, for every charge, fuel and budget |
| The same fuel | `one-draw`, `alike` | `ask-any-right`; `short-of-fuel` |
| Preset decisions only where keys are aligned | `for-x`, `for-y`, checked against all four programs | `charge-0`, `charge-1`, `charge-2`; `preset`, `elsewhere` |
| q = 3 falls back | the last clause | `falls-back`; `NotTheSameProgram`; counts |
| A wrong charge | `off-by-one` | `wrong-charge`, `no-agreement`, `hidden`; `WrongOffer`, `WrongPrice`; `recorded/faults.txt` |
| Proof size, generated size | `run.py size` | `recorded/sizes.txt` |
| Break-even over repeated calls | `run.py measure`, 1, 10 and 100 calls | `recorded/raw.csv`, `recorded/measured.txt` |
| No generator change | new files only | the diff |
| An independent model, seven interleaved rounds, raw samples | `agda/ca32b/run.py` | 110,319 requests |
