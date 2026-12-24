# group: b
. scripts/checks-lib.sh

# Step I10 T3 (doc/TASK-I10.md K4; three groups since doc/TASK-I11.md K5, four since 24 December): the runner refuses a file that states no
# group, an unknown group, or that its name would leave out, and lists every file otherwise.
tmp=$(mktemp -d)
good() { rm -rf "$tmp/d"; mkdir "$tmp/d"; printf '# group: a\n. scripts/checks-lib.sh\n' > "$tmp/d/010-x.sh"; }
refuses() {  # $1: what, $2: text the failure must contain
  set +e; out=$(./scripts/test-checks.sh --list "$tmp/d" 2>&1); rc=$?; set -e
  [ "$rc" -eq 1 ] || fail "the runner accepted $1 (exit $rc)"
  grep -qF "$2" <<<"$out" || fail "the runner did not name $1: $out"
}
good
[ "$(./scripts/test-checks.sh --list "$tmp/d")" = "a $tmp/d/010-x.sh" ] || fail "the runner rejected a good directory"
printf '. scripts/checks-lib.sh\n' > "$tmp/d/020-y.sh"; refuses "a file with no group" "020-y.sh does not state its group"
printf '# group: e\n. scripts/checks-lib.sh\n' > "$tmp/d/020-y.sh"; refuses "an unknown group" "020-y.sh does not state its group"
printf '# group: b\n' > "$tmp/d/020-y.sh"; refuses "a file without the library" "020-y.sh does not source"
good; printf '# group: b\n. scripts/checks-lib.sh\n' > "$tmp/d/y.sh"; refuses "a file its name would leave out" "y.sh is not named"
good; rm "$tmp/d/010-x.sh"; refuses "an empty directory" "no checks in"
rm -rf "$tmp"
# CI must run every group that a file states, and no other: a group without a job would never be tested.
groups=$(./scripts/test-checks.sh --list | cut -d' ' -f1 | LC_ALL=C sort -u | paste -sd, | sed 's/,/, /g')
[ "$(sed -n '/^  self-test:$/,/^    steps:$/s/^        part: \[\(.*\)\]$/\1/p' .github/workflows/ci.yml)" = "$groups" ] \
  || fail "the job self-test of ci.yml doesn't run exactly the groups $groups"
