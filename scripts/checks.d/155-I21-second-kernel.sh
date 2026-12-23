# group: a
. scripts/checks-lib.sh

# Step I21.4 (doc/TASK-I21.md T3, SK1): what the weekly job rests on, tried on a small module. Refused: a
# required root that isn't there, a declaration altered in the export, well typed or not, an axiom for a proof, a type that con-ron declines, an empty
# export, and an export of another Lean. The program is no default target, so it is compiled here.
lake build --wfail export-check >/dev/null || fail "export-check doesn't build (I21 SK1)"
lake -q env python3 scripts/second-kernel/second_kernel.py --self-test || fail "the second kernel's job accepts what it must refuse (I21 T3)"
