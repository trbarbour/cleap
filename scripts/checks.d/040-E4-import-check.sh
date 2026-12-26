# group: b
. scripts/checks-lib.sh

# 4. Step E4 (doc/TASK-E4.md C11): the import check on the inventory, end to end, on a scratch copy
#    of the tree (only headers are read, so nothing is built there). Each case must fail, naming
#    what it names.
expect_inventory() {  # $1: case, $2: text the failure must contain
  set +e
  out=$(lake -q exe inventory "$scratch" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "inventory $1: exited with $rc, expected 1"
  grep -qF "$2" <<<"$out" || fail "inventory $1: the failure does not name $2: $out"
}
fresh_scratch() {
  rm -rf "$scratch"; mkdir -p "$scratch"
  tar --exclude=./.lake --exclude=./.git --exclude=./scripts -cf - . | tar -xf - -C "$scratch"
}
scratch=$(mktemp -d)
fresh_scratch
lake -q exe inventory "$scratch" >/dev/null || fail "inventory rejected an unchanged copy of the tree"
# C1: a new module in no category.
printf 'import Cleap.Bridge.Encoding\n' > "$scratch/Cleap/Bridge/E4Unlisted.lean"
expect_inventory C1 "H2: Cleap.Bridge.E4Unlisted is in no category"
fresh_scratch
# C2: a reusable-bridge module made to import an example.
sed -i '1i import Cleap.Bridge.B4Tests' "$scratch/Cleap/Bridge/PairCase.lean"
expect_inventory C2 "H3: Cleap.Bridge.PairCase (reusable bridge) imports Cleap.Bridge.B4Tests (example)"
fresh_scratch
# C3: a source module made to import a runtime module: refused by the table and by CS1.
sed -i '1i import KicsLean.Core' "$scratch/Cleap/Source/Syntax.lean"
expect_inventory C3 "H3: Cleap.Source.Syntax (source) imports KicsLean.Core (runtime)"
if ./scripts/check-source-deps.sh "$scratch" >/dev/null 2>&1; then
  fail "check-source-deps.sh accepted a source module importing KicsLean.Core (C3)"
fi
fresh_scratch
# C12 after E4.5: the excepted edge is gone with its entry, so the runtime's old edge to the milestone
# fails like any other, and so does a second runtime module importing the same example. (The stale
# entry and the excepted edge itself are tested on synthetic trees in `Audit/InventoryTests.lean`.)
sed -i '1i import KicsLean.ReferenceMilestone' "$scratch/KicsLean/OpenAnswer.lean"
expect_inventory C12a "H3: KicsLean.OpenAnswer (runtime) imports KicsLean.ReferenceMilestone (example)"
fresh_scratch
sed -i '1i import KicsLean.ReferenceMilestone' "$scratch/KicsLean/Sorts.lean"
expect_inventory C12b "H3: KicsLean.Sorts (runtime) imports KicsLean.ReferenceMilestone (example)"
# Step E6.1: a module outside the audit's own that writes the audit's record of what it checked.
fresh_scratch
printf 'import Cleap.Meta.Ext\nopen Lean in\nrun_cmd Cleap.Meta.%s .gate #[`forged]\n' "record""Checked" \
  > "$scratch/Cleap/Bridge/E6Forged.lean"
set +e
out=$(lake -q exe inventory "$scratch" 2>&1)
set -e
# The new module is also unclassified (H2); the check of writers names it regardless.
grep -qF "E6: Cleap.Bridge.E6Forged names" <<<"$out" \
  || fail "inventory did not name a module that writes the audit's record (E6.1): $out"
# Step I19 (T1): a test that imports the audit through another test leaves the audit. The check names it and the path.
# `Cleap.Bridge.V18Tests` stands above the audit itself, with a reason, and passes (the unchanged copy above).
fresh_scratch
sed -i '1i import Cleap.Bridge.V18Tests' "$scratch/Cleap/Bridge/V22Tests.lean"
expect_inventory I19 "I19: Cleap.Bridge.V22Tests is not audited: it imports the audit: Cleap.Bridge.V22Tests → Cleap.Bridge.V18Tests → Cleap.Bridge.AuditAllImports"
# Step I43: a list that the build writes, back in the tree, where the build's own would hide it.
fresh_scratch
printf 'import Cleap.Bridge.AuditGates\n' > "$scratch/Cleap/Bridge/AuditAllImports.lean"
expect_inventory I43 "Cleap/Bridge/AuditAllImports.lean is written by the build"
# Step I33: a fixture that no build compiles any more, so that its checks would never run: its import is only a comment.
fresh_scratch
sed -i 's/^import Cleap\.Tests\.P17Fault$/-- &/' "$scratch/CleapTests.lean"
expect_inventory I33 "I33: the fixture Cleap.Tests.P17Fault is compiled by no build"
rm -rf "$scratch"
# Step I43: a study's package that requires this one can't be loaded unless its manifest names the package `lists` too.
# No other check builds such a package. `lake update` in its directory adds the entry.
missing=$(git ls-files 'scripts/*/lake-manifest.json' | xargs grep -l '"name": "KicsLean"' | xargs grep -L '"name": "lists"' || true)
[ -z "$missing" ] || fail "I43: no entry for the package lists; run \`lake update\` beside ${missing//$'\n'/, }"
# The queue's refresh of a change asks this program to write its files in git (I10 K6): there are none, and the tree conforms.
[ -z "$(lake -q exe inventory --list-generated)" ] || fail "I43: a generated list is in git"
lake -q exe inventory --write > /dev/null || fail "I43: inventory --write doesn't check a conforming tree"
