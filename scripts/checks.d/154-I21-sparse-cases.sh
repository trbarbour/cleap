# group: a
. scripts/checks-lib.sh

# Step I21.3 (doc/TASK-I21.md R4, UP1): what `backward.match.sparseCases` is set for, by the paths to axioms. The probe
# passes on this version, and fails when the option is unknown, when it changes nothing, and when a path is another one.
probe=scripts/upgrade/SparseCases.lean
grep -qx 'backward.match.sparseCases = false' lakefile.toml || fail "lakefile.toml doesn't set the option that $probe is about (I21 UP1)"
lake -q env lean "$probe" >/dev/null || fail "$probe: the option doesn't do what it is set for (I21 UP1)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
refused() {  # $1: case, $2: sed script, $3: text the output must contain
  local out
  sed "$2" "$probe" > "$tmp/Probe.lean"
  cmp -s "$probe" "$tmp/Probe.lean" && fail "I21 UP1 $1: the edit changed nothing"
  if out=$(lake -q env lean "$tmp/Probe.lean" 2>&1); then fail "I21 UP1 $1: the probe passed"; fi
  grep -qF "$3" <<<"$out" || fail "I21 UP1 $1: the output does not say \"$3\": $out"
  grep -qF "says what to repair before a port" <<<"$out" || fail "I21 UP1 $1: it doesn't say what to do: $out"
}
refused gone 's/^def option : Name := .*/def option : Name := `backward.match.gone/' 'has no option `backward.match.gone`'
refused idle 's/opts.insert option (.ofBool value)/opts.insert option (.ofBool false)/' '`leaves` reaches axioms by []'
refused leaking 's/opts.insert option (.ofBool value)/opts.insert option (.ofBool true)/' 'at false: `leaves` reaches axioms by [['
refused path 's/``Nat.hasNotBit, //' 'reaches axioms by [[SparseCases.leaves'
