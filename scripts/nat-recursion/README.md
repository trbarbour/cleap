# `Nat.strongRecOn` without the choice axiom

An experiment on Lean 4.37.1 and 4.38.0-rc2, outside the production build. It replaces one body in Lean's core and checks all of CLeaP again. Reports: `doc/reports/REPORT-I17D.md` for the change and its result, `doc/reports/REPORT-I17E.md` for what the judge compares. **The changed core is for this experiment only.**

    ../constructive-replay/setup.sh TOOLCHAINS     # the three releases, by SHA-256
    ./run.sh small TOOLCHAINS OUT                  # a minute: proofs, controls, what computes
    ./run.sh core TOOLCHAINS OUT 3000              # Lean's library again; can be stopped and gone on with
    ./run.sh trees TOOLCHAINS OUT                  # CLeaP over the release and over that library
    ./run.sh judge TOOLCHAINS OUT BASELINE         # BASELINE: a 4.36.0 build of ../conservativity/revision, with
                                                   # `lake build` and then `lake build AuditFixtures`
    ./run.sh next TOOLCHAINS OUT                   # 4.38.0-rc2, over what builds there
    ./run.sh outside TOOLCHAINS OUT                # the freed declarations, for two checkers that aren't Lean's

The judge prints `refused` for all three runs, rightly: some tools and tests still need choice. `ledger.py` decides: over their budget are exactly the names in `evidence/residue.tsv`, gone are exactly those in `evidence/missing.tsv`, the definitions that differ from 4.36.0 are exactly those in `evidence/definitions.tsv` with both versions as recorded, no written theorem rests on one that may say something else, and nothing else is wrong. What there is to judge comes from the lakefile and the sources (`expected.py`).

| File | |
| --- | --- |
| `NatRecursion/` | the change with its laws, and the judge |
| `NatRecursion/Records.lean`, `Transitions.lean`, `Moved.lean`, `Laws.lean` | a declaration as it is, carried between versions; whether a changed one is the same; a type in another universe; the equalities that need a proof |
| `NatFixtures/` | small clients, for the controls |
| `pairs.py` | a declaration changed between two versions under an unchanged theorem, from source to verdict |
| `expected.py` | the modules that must be there, from the build's targets |
| `core.patch`, `port.patch` | what changes in Lean and in CLeaP's sources |
| `succ.patch` | for the judge itself: a trial of a second change, in `Nat.succ_ne_zero`, on 4.38.0-rc2 |
| `excluded.tsv` | modules that the judge doesn't read, with reasons |
| `fixtures-4.36.0.tsv`, `conversion.tsv` | expected results of `small` |
| `evidence/` | the results of the runs in the reports. `definitions.records.xz` has both versions of each changed definition; `reviewed.tsv` would have the reason for each one that isn't the same and is reached by a written theorem, and is empty. `next-open.tsv` lists what is open on 4.38.0-rc2, `next-claims.txt` the theorems, and `counts.txt` what each run printed |
