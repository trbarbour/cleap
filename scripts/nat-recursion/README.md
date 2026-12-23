# `Nat.strongRecOn` without the choice axiom

An experiment on Lean 4.37.1 and 4.38.0-rc2, outside the production build. It replaces one body in Lean's core and checks all of CLeaP again. Report: `doc/reports/REPORT-I17D.md`. **The changed core is for this experiment only.**

    ../constructive-replay/setup.sh TOOLCHAINS     # the three releases, by SHA-256
    ./run.sh small TOOLCHAINS OUT                  # a minute: proofs, controls, what computes
    ./run.sh core TOOLCHAINS OUT 3000              # Lean's library again; can be stopped and gone on with
    ./run.sh trees TOOLCHAINS OUT                  # CLeaP over the release and over that library
    ./run.sh judge TOOLCHAINS OUT BASELINE         # BASELINE: a 4.36.0 build of ../conservativity/revision, with
                                                   # `lake build` and then `lake build AuditFixtures`
    ./run.sh next TOOLCHAINS OUT                   # 4.38.0-rc2, over what builds there
    ./run.sh outside TOOLCHAINS OUT                # the freed declarations, for two checkers that aren't Lean's

The judge prints `refused` for all three runs, rightly: some tools and tests still need choice. `ledger.py` decides: over their budget are exactly the names in `evidence/residue.tsv`, gone are exactly those in `evidence/missing.tsv`, the definitions that differ from 4.36.0 are exactly those in `evidence/definitions.tsv`, by hash, and nothing else is wrong.

| File | |
| --- | --- |
| `NatRecursion/` | the change with its laws, and the judge |
| `NatFixtures/` | small clients, for the controls |
| `core.patch`, `port.patch` | what changes in Lean and in CLeaP's sources |
| `excluded.tsv` | modules that the judge doesn't read, with reasons |
| `fixtures-4.36.0.tsv`, `conversion.tsv` | expected results of `small` |
| `evidence/` | the results of the run in the report |
