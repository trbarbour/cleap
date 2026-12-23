Stores that Lake made, one directory per version, for `scripts/checks.d/140-CB1-pruner.sh` (step I16, B4): a library of
three modules, one of them beginning with `module`, and an executable with `supportInterpreter`, built with
`lake build --wfail -o live.jsonl`. `live.jsonl` and `outputs/` are Lake's own files; `artifacts.txt` lists the names in
`artifacts/` (the test makes empty files of them).

| Version | Mark of the live list | Mark of a record |
| --- | --- | --- |
| 4.25.0 | `2025-09-10` | none |
| 4.36.0 | `2026-03-17` | `2026-02-25` |
| 4.37.1 | `2026-03-17` | `2026-02-25` |
