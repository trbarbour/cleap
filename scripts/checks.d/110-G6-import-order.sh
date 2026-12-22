# group: b
. scripts/checks-lib.sh

# 11. Step G6 (doc/TASK-G6.md T1): the graph commands give the same messages whichever of the two
#     route modules is imported first. The two fixtures are the same file but for their imports, the
#     line that names the order, and the namespace; their pinned messages must agree.
norm_order() { sed -e 's/G6Order[AB]/G6OrderX/g' "$1" | grep -vE '^import |^# Cleap\.Bridge\.G6OrderX: |^doc/TASK-G6\.md T1\.'; }
diff <(norm_order Cleap/Bridge/G6OrderA.lean) <(norm_order Cleap/Bridge/G6OrderB.lean) >/dev/null \
  || fail "the two import orders of the graph modules give different messages (G6 T1)"
[ "$(grep -m2 '^import ' Cleap/Bridge/G6OrderA.lean | tr '\n' ' ')" != "$(grep -m2 '^import ' Cleap/Bridge/G6OrderB.lean | tr '\n' ' ')" ] \
  || fail "the G6 T1 fixtures import the route modules in the same order"
