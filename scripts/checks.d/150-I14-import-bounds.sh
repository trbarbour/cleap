# group: a
. scripts/checks-lib.sh

# Step I14, E3 (doc/TASK-I14.md): the prohibitions of scripts/import-bounds.txt hold, and the check sees a broken one.
python3 scripts/import-bounds.py || fail "I14: a prohibition of scripts/import-bounds.txt is broken"

# Step I43: the build writes modules from the entry files, so an entry's change rebuilds what imports them.
touched=$(python3 scripts/rebuild-sets.py --after WORKTREE --touch Audit/examples/Audit.Load.entry 2>/dev/null)
for m in Audit.InventoryExamples Audit.Coverage Cleap.Bridge.AuditAll; do
  grep -qxF "  $m" <<<"$touched" || fail "I43: rebuild-sets.py misses $m for an entry file"
done

scratch=$(mktemp -d)
bounds_tree() {  # only headers are read, and the names of the examples' entries (I43)
  rm -rf "$scratch"; mkdir -p "$scratch/scripts"
  find . -path ./.lake -prune -o \( -name '*.lean' -o -name '*.entry' \) -print | tar -cf - -T - | tar -xf - -C "$scratch"
  cp scripts/import-bounds.txt "$scratch/scripts/"
}
bounds_expect() {  # $1: case, $2: exit code, $3: text the output must contain
  local out rc
  set +e
  out=$(python3 scripts/import-bounds.py "$scratch" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq "$2" ] || fail "I14 $1: exited with $rc, expected $2: $out"
  grep -qF "$3" <<<"$out" || fail "I14 $1: the output does not say \"$3\": $out"
}
# T1: one edge put back. The path is printed.
bounds_tree
sed -i 's/^import Cleap\.Meta\.Connect$/import Cleap.Meta.Surface/' "$scratch/Cleap/Std/Bool.lean"
grep -q '^import Cleap.Meta.Surface$' "$scratch/Cleap/Std/Bool.lean" || fail "I14 T1: the edge was not put back"
bounds_expect T1 1 "imports Cleap.Meta.Surface"
bounds_expect T1 1 "Cleap.Bridge.AbsCases must not depend on Cleap.Meta.Lift"
# Step I22, T2: the search put back under the meaning reaches the equality of answers too.
bounds_tree
sed -i 's/^public import KicsLean\.Nth$/public import KicsLean.Search/' "$scratch/KicsLean/Meaning.lean"
grep -q '^public import KicsLean.Search$' "$scratch/KicsLean/Meaning.lean" || fail "I22 T2: the import was not put back"
bounds_expect "I22 T2" 1 "KicsLean.Meaning must not depend on KicsLean.Search"
bounds_expect "I22 T2" 1 "KicsLean.Equality must not depend on KicsLean.Search"
# A module that is gone, a line that can't be read and an empty list are errors, and not prohibitions that hold.
bounds_tree
rm "$scratch/Cleap/Bridge/WitnessLaw.lean"
bounds_expect gone 2 "the tree has no module Cleap.Bridge.WitnessLaw"
bounds_tree
echo 'Cleap.Bridge.Graph Cleap.Meta.Lift' >> "$scratch/scripts/import-bounds.txt"
bounds_expect unreadable 2 "is not \`MODULE | FORBIDDEN | why\`"
echo '# nothing' > "$scratch/scripts/import-bounds.txt"
bounds_expect empty 2 "no prohibition"
rm -rf "$scratch"
