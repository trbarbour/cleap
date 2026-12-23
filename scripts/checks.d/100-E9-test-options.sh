# group: a
. scripts/checks-lib.sh

# 10. Step E9 (doc/TASK-E9.md W5, T5): the test-only options are set only in fixture modules. The
#     injection options (`cleap.test.*`, Cleap/Meta/Atomic.lean; P16's walk order, Cleap/Meta/Keys.lean) and V14's cancellation mutant
#     (`logic.pairSource.mutantDropCancelled`, Cleap/Meta/PairEnvEmit.lean) and G12's readers
#     (`logic.graph.mutantUndefined`, Cleap/Bridge/GraphGen.lean) and G13's (`logic.graph.mutantSplitRead`,
#     the same module; `logic.graph.mutantUncheckedGuard`, Cleap/Bridge/G13Solve.lean) and G14's failing field
#     (`logic.pairSource.mutantFailedAsUnknown`, Cleap/Meta/PairEnvEmit.lean) and G15's opened pair
#     (`logic.pairSource.mutantOpenTwice`, `logic.pairSource.mutantSwapResultFields`, the same module) and G16's
#     second guard (`logic.pairSource.mutantSecondGuard`, the same module) may be declared and read in
#     library modules; a `set_option`, a `.set` or a raw option name of theirs appears only in the
#     listed files (and the declaring module may only declare them, or clear `injectFailure` for the
#     inner work). A guard against accident, not a proof: a client can still set an option, and a
#     mutant still passes through ordinary proof checking (doc/CHECKS.md).
# The files allowed, one list for each step that adds some (scripts/test-option-setters/<step>.txt: a path, then
# its reason after `#`), so that two steps never edit one list.
mapfile -t test_option_setters < <(sed -e 's/[[:space:]]*#.*$//' -e '/^$/d' scripts/test-option-setters/*.txt | sort -u)
[ "${#test_option_setters[@]}" -gt 0 ] || fail "no test-option setters read from scripts/test-option-setters"
# Prints the offending lines of the given files (code lines only; comments ignored).
test_option_settings() {
  local f
  for f in "$@"; do
    local allowed=0 a
    for a in "${test_option_setters[@]}"; do [ "$f" = "$a" ] && allowed=1; done
    [ "$allowed" -eq 1 ] && continue
    grep -nHE 'set_option[[:space:]]+(cleap\.test\.|logic\.(pairSource|graph)\.mutant)|(cleap\.test\.[A-Za-z]+|mutantDropCancelled|mutantSplitChoiceRoot|mutantUndefined|mutantSplitRead|mutantUncheckedGuard|mutantFailedAsUnknown|mutantOpenTwice|mutantSwapResultFields|mutantSecondGuard)\.set\b|`(cleap\.test\.|logic\.(pairSource|graph)\.mutant)' "$f" \
      | grep -vE '^[^:]+:[0-9]+:[[:space:]]*--' || true
  done
}
# Declarations only in the declaring modules.
test_option_declarations() {
  grep -nHE 'register_option[[:space:]]+(cleap\.test\.|logic\.(pairSource|graph)\.mutant)' "$@" \
    | grep -vE '^(Cleap/Meta/Atomic\.lean|Cleap/Meta/Keys\.lean|Cleap/Meta/PairEnvEmit\.lean|Cleap/Bridge/GraphGen\.lean|Cleap/Bridge/G13Solve\.lean):' || true
}
mapfile -t lean_files < <(git ls-files '*.lean')
bad=$(test_option_settings "${lean_files[@]}")
[ -z "$bad" ] || fail "a test-only option is set outside the fixture modules (E9 W5): $bad"
bad=$(test_option_declarations "${lean_files[@]}")
[ -z "$bad" ] || fail "a test-only option is declared outside its declaring module (E9 W5): $bad"
# T5: a fixture copy in a library module's place is caught (the copy's path is not on the list).
tmp=$(mktemp -d)
mkdir -p "$tmp/Cleap/Meta"
grep -E 'set_option[[:space:]]+cleap\.test\.' Cleap/Bridge/E8Tests.lean | head -1 > "$tmp/Cleap/Meta/Leak.lean"
[ -s "$tmp/Cleap/Meta/Leak.lean" ] || fail "the E9 T5 fixture found no injection setting to copy in Cleap/Bridge/E8Tests.lean"
bad=$(cd "$tmp" && test_option_settings Cleap/Meta/Leak.lean)
[ -n "$bad" ] || fail "the test-only option check accepted a library module that sets an injection option (E9 T5)"
printf 'set_option logic.pairSource.mutantDropCancelled true in\n' > "$tmp/Cleap/Meta/Leak.lean"
bad=$(cd "$tmp" && test_option_settings Cleap/Meta/Leak.lean)
[ -n "$bad" ] || fail "the test-only option check accepted a library module that sets the cancellation mutant (E9 T5)"
printf 'set_option logic.graph.mutantUndefined "drop" in\n' > "$tmp/Cleap/Meta/Leak.lean"
bad=$(cd "$tmp" && test_option_settings Cleap/Meta/Leak.lean)
[ -n "$bad" ] || fail "the test-only option check accepted a library module that sets the readable graph's mutant (G12 T2)"
printf -- '-- set_option cleap.test.injectFailure true in\n' > "$tmp/Cleap/Meta/Leak.lean"
bad=$(cd "$tmp" && test_option_settings Cleap/Meta/Leak.lean)
[ -z "$bad" ] || fail "the test-only option check rejected a comment (E9 T5): $bad"
rm -rf "$tmp"
