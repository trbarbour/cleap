# group: c
. scripts/checks-lib.sh

./scripts/check-source-deps.sh --self-test  # D1, D2 of doc/TASK-S1.md (CS1)
./scripts/check-owner-imports.sh --self-test  # O8 of doc/TASK-B7.md (CO1)
./scripts/check-trace.sh --self-test  # integration rule 3 (CT2)
python3 scripts/gen-e3-company.py --check  # C4 of doc/TASK-E3.md: the company modules match the clients
