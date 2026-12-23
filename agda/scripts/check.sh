#!/usr/bin/env bash
# The Agda study's whole check (doc/TASK-CA0.md; doc/CHECKS.md, CA0). From a clean checkout, with Nix installed:
#
#     agda/scripts/check.sh
#
# It enters the toolchain that agda/toolchain.nix pins and works on a copy, so it leaves nothing in the checkout. It
# checks every Agda file under agda/src, each with --safe and with warnings as errors; and every file under
# agda/test/refused must be refused with the error that its line `-- expect:` names. CI's job `agda` runs this and
# nothing else, so everything that it depends on is under agda/ (scripts/change_routes.py rests on that).
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)

if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  command -v nix-shell >/dev/null || { echo "agda check: needs Nix (https://nixos.org/download)" >&2; exit 1; }
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q' "$here/scripts/check.sh")"
fi

fail() { echo "agda check: $*" >&2; exit 1; }

# A link could make the check read a file that a change elsewhere in the repository edits.
links=$(find "$here" -type l)
[ -z "$links" ] || fail "symbolic links aren't allowed under agda/: $links"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/test" "$here/cleap-agda.agda-lib" "$tmp/"
cd "$tmp"
unset AGDA_DIR AGDA_EXEC_OPTIONS       # no settings and no libraries of the user's: the pinned agda brings its own list
export HOME="$tmp/home"; mkdir "$HOME"

agda --version
agda_files() { find "$1" -type f \( -name '*.agda' -o -name '*.lagda' -o -name '*.lagda.*' \) | LC_ALL=C sort; }
# The options are the library file's: given on the command line they would hold for the Cubical library too, and Agda
# would check it again each time. That they are in force is shown by test/refused/Postulate.agda.
grep -qx 'flags: --safe -W error' cleap-agda.agda-lib || fail "cleap-agda.agda-lib must have the line 'flags: --safe -W error'"

mapfile -t good < <(agda_files src)
[ "${#good[@]}" -gt 0 ] || fail "no Agda file under agda/src"
for f in "${good[@]}"; do
  agda "$f" || fail "$f is not accepted"
done

mapfile -t bad < <(agda_files test/refused)
[ "${#bad[@]}" -gt 0 ] || fail "no Agda file under agda/test/refused"
for f in "${bad[@]}"; do
  want=$(sed -n 's/^-- expect: \([A-Za-z.]*\)$/\1/p' "$f")
  [ -n "$want" ] || fail "$f has no line '-- expect: <error>'"
  if out=$(agda "$f" 2>&1); then fail "$f is accepted; expected $want"; fi
  grep -qF "[$want]" <<<"$out" || fail "$f is refused, but not with $want: $out"
done
echo "agda check: ${#good[@]} files accepted, ${#bad[@]} refused as expected"
