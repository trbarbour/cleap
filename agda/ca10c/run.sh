#!/usr/bin/env bash
# Step CA10C's isolated runs (doc/reports/REPORT-CA10C.md), with Nix installed and by hand; CI doesn't run them. The study's
# check covers the modules in agda/clients/CA10C and agda/test/refused/CA10C.
#
#     agda/ca10c/run.sh check                  builds the program; compares answers and counts with those of counts.py
#     agda/ca10c/run.sh closure                what each checked module reaches, and with which options
#     agda/ca10c/run.sh measure <n> <raw.csv>  the check, then n interleaved samples (about a minute and a half each)
#     agda/ca10c/run.sh later <n> <raw.csv>    the check, then n samples of the first answer, with the runtime's join and
#                                              with one that waits (CA10C.Postponed)
#     agda/ca10c/run.sh profile                calls and time of each function of the uninstrumented search, counted by GHC
#
# It enters the study's pinned toolchain, takes Python 3 from the machine, and works on a copy. Run nothing else on the machine while it measures.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
mode=${1:-check}
raw=$(realpath -m "${3:-/dev/null}")
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca10c/run.sh" "$mode" "${2:-}" "$raw")"
fi
fail() { echo "ca10c: $*" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/clients" "$here/ca10c" "$here/cleap-agda.agda-lib" "$tmp/"
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
cd "$tmp"

# compiled <directory> <file> <flag>...: Agda's own flags are -O -Werror, and the flags are added to them.
compiled() {
  local out=$1 file=$2 flags=() f; shift 2
  for f; do flags+=("--ghc-flag=$f"); done
  (cd "$(dirname "$file")" && agda --compile --compile-dir="$tmp/$out" "${flags[@]}" "$(basename "$file")") > "$tmp/log" 2>&1 \
    || { tail -20 "$tmp/log" >&2; fail "$file is not compiled"; }
}

case $mode in
  check|measure|later)
    compiled out ca10c/Main.agda -rtsopts
    python3 ca10c/counts.py > /dev/null
    python3 ca10c/measure.py check out
    [ ! -e out/MAlonzo/Code/CA10C/Formula.hs ] && [ ! -e out/MAlonzo/Code/CA10C/Projection.hs ] && [ ! -e out/MAlonzo/Code/Cubical ] \
      || fail "a proof is compiled into the program"
    [ "$mode" != check ] || exit 0
    # The client of step CA8, unchanged, beside ours.
    compiled plain clients/main/MainSearchPlain.agda -rtsopts
    cp plain/MainSearchPlain out/
    echo "# $(date -u +%FT%TZ), $(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1), $(nproc) cores, $(agda --version | head -1)"
    sed -n 's/^Calling: /# /p' log | sed 's|/[^ ]*/||g'
    python3 ca10c/measure.py "$mode" out "$2" "$raw"
    ;;
  closure)
    for f in clients/CA10C/*.agda; do
      agda --dependency-graph=graph.dot "$f" > /dev/null || fail "$f is not accepted"
      mapfile -t reached < <(sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' graph.dot | LC_ALL=C sort)
      ours=0 builtins=()
      for m in "${reached[@]}"; do
        case $m in Agda.*) builtins+=("$m"); continue;; esac
        path=src/${m//.//}.agda; [ -e "$path" ] || path=clients/${m//.//}.agda
        [ "$(grep OPTIONS "$path")" = '{-# OPTIONS --safe --cubical-compatible #-}' ] || fail "$f reaches $m, which has other options"
        ! grep -nE '^ *(postulate|primitive)|TERMINATING|COMPILE|REWRITE|TRUSTME|trustMe' "$path" || fail "$f reaches $m, which assumes something"
        ours=$((ours + 1))
      done
      echo "$f: $ours modules of ours, all --safe --cubical-compatible; builtins: ${builtins[*]}"
    done
    ;;
  profile)
    compiled out ca10c/Main.agda -rtsopts -prof -fprof-auto-top
    for request in "lqc 300 300" "lqc 600 600" "lqc 600 300" "lmc 600 600" "lqv 600 600"; do
      (cd out && ./Main +RTS -p -RTS <<<"$request")
      awk '/^COST CENTRE/ { if (table++) exit } table && NF > 3 { print $1, $(NF - 1), $NF }' out/Main.prof | head -6
      # Entries, summed over the places in the call tree.
      for f in sameID decided search searchC; do
        awk -v f="$f" -v r="$request" '$2 == "MAlonzo.Code.Kics.Runtime" && $1 ~ "^du?_" f "_[0-9]+$" { for (i = 3; i <= NF; i++) if ($i ~ /^[0-9]+$/) { if (++k[NR] == 2) n += $i } }
          END { printf "%s: %s is entered %d times\n", r, f, n }' out/Main.prof
      done
    done
    ;;
  *) fail "no such mode: $mode";;
esac
