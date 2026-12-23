# group: b
. scripts/checks-lib.sh

# Step I21.1 (doc/TASK-I21.md R1, T1; RD1): every line that reads a constant by `value?` is listed with its reason, and the
# check finds one that isn't. Its self-test: a new line in a scratch file, a second one in a listed file, a stale entry, an
# entry without a reason, no list, the reader's file gone, and what is a comment or another name.
python3 scripts/value_readers.py --self-test || fail "the check of the readers has lost a case (I21 T1)"
python3 scripts/value_readers.py || fail "a constant is read by \`value?\` without a listed reason (I21 RD1)"
