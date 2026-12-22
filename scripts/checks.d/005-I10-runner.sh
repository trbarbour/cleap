# half: a
. scripts/checks-lib.sh

# Step I10 T3 (doc/TASK-I10.md K4): the runner refuses a file that states no half, an unknown half, or that its
# name would leave out, and lists every file otherwise.
tmp=$(mktemp -d)
good() { rm -rf "$tmp/d"; mkdir "$tmp/d"; printf '# half: a\n. scripts/checks-lib.sh\n' > "$tmp/d/010-x.sh"; }
refuses() {  # $1: what, $2: text the failure must contain
  set +e; out=$(./scripts/test-checks.sh --list "$tmp/d" 2>&1); rc=$?; set -e
  [ "$rc" -eq 1 ] || fail "the runner accepted $1 (exit $rc)"
  grep -qF "$2" <<<"$out" || fail "the runner did not name $1: $out"
}
good
[ "$(./scripts/test-checks.sh --list "$tmp/d")" = "a $tmp/d/010-x.sh" ] || fail "the runner rejected a good directory"
printf '. scripts/checks-lib.sh\n' > "$tmp/d/020-y.sh"; refuses "a file with no half" "020-y.sh does not state its half"
printf '# half: c\n. scripts/checks-lib.sh\n' > "$tmp/d/020-y.sh"; refuses "an unknown half" "020-y.sh does not state its half"
printf '# half: b\n' > "$tmp/d/020-y.sh"; refuses "a file without the library" "020-y.sh does not source"
good; printf '# half: b\n. scripts/checks-lib.sh\n' > "$tmp/d/y.sh"; refuses "a file its name would leave out" "y.sh is not named"
good; rm "$tmp/d/010-x.sh"; refuses "an empty directory" "no checks in"
rm -rf "$tmp"
