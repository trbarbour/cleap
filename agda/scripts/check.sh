#!/usr/bin/env bash
# The Agda study's whole check (doc/TASK-CA0.md; doc/CHECKS.md, CA0). From a clean checkout, with Nix installed:
#
#     agda/scripts/check.sh               the whole check
#     agda/scripts/check.sh <part>...     these parts of it; no part needs what another one leaves
#
# It enters the toolchain that agda/toolchain.nix pins and works on a copy, so it leaves nothing in the checkout. It
# checks every Agda file under agda/src, each with --safe and with warnings as errors; and every file under
# agda/test/refused must be refused with the error that its line `-- expect:` names and, where it has a line `-- because:`, with that text.
# Step CA7 adds the clients: programs that import an interface with Cubical theorems, compiled where the backend allows it.
# Step CA8 adds a compiled search with its certificate: the core proof's imports are those in agda/expected/core-imports.txt.
# Step CA11J does the same for a client of the answers and their certificate, with agda/expected/interface-imports.txt: no search.
# Step CA1 adds the routes: the core is checked in three modes from the same text, one option apart, compiled where the
# backend allows it, and run; answers and generated code must be those in agda/expected. CI's job `agda` runs each part
# on a machine of its own, those that its matrix lists, but for `roots`, which the jobs `agda-roots` and `agda-verdict` do on
# five (they must be PARTS: scripts/change_routes.py), and nothing else, so everything that it depends on is under agda/ (scripts/change_routes.py rests on that).
set -euo pipefail
STUDIES=(studies1 studies2 studies3 studies4 studies5 studies6 studies7 studies8 studies9 studies10 studies11 studies12 studies13 studies14 studies15 studies16 studies17)     # these share the studies, one directory for each step
PARTS=(modules studies1 studies2 studies3 studies4 studies5 studies6 studies7 studies8 studies9 studies10 studies11 studies12 studies13 studies14 studies15 studies16 studies17 clients generator collision routes roots)
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)

# Part `roots`: the audit of the study in two classes, verified core and executable support, and of its inventory (step
# CAF3; doc/ARCHITECTURE.md, "Agda audit classes and strictness"). It has a toolchain of its own, so it runs before the
# study's is entered. CLEAP_AGDA_BASE is the commit that the inventory is compared with. If it is empty there is no verdict,
# and if it isn't set the gate says that it compared nothing. It ends with 1 if a rule is broken, and with 2 if there is no
# verdict. CI does the same with caf3/shares.py, whose jobs share the work and end sooner.
roots() {
  command -v python3 >/dev/null || { echo "agda check: no verdict on the roots: part roots needs python3" >&2; return 2; }
  python3 "$here/caf3/gate.py" check ${CLEAP_AGDA_BASE+--base "$CLEAP_AGDA_BASE"}
}

if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  [ $# -gt 0 ] || set -- "${PARTS[@]}"
  others=()
  for part; do
    if [ "$part" = roots ]; then roots || exit; else others+=("$part"); fi
  done
  [ "${#others[@]}" -gt 0 ] || exit 0
  set -- "${others[@]}"
  command -v nix-shell >/dev/null || { echo "agda check: needs Nix (https://nixos.org/download)" >&2; exit 1; }
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/scripts/check.sh" "$@")"
fi

# nix-shell exports a variable `out`, and a function's own `out` below would be exported with it: a message of Agda's over
# 128 kB would then keep every program from starting (step I48).
export -n out

fail() { echo "agda check: $*" >&2; exit 1; }

[ $# -gt 0 ] || set -- "${PARTS[@]}"
for part; do
  case " ${PARTS[*]} " in *" $part "*) ;; *) fail "no part '$part'; the parts are: ${PARTS[*]}";; esac
done
asked=" $* "
case $asked in *" roots "*) fail "part roots can't run inside the study's toolchain; leave that first";; esac
wants() { case $asked in *" $1 "*) ;; *) return 1;; esac; }

# A link could make the check read a file that a change elsewhere in the repository edits.
links=$(find "$here" -type l)
[ -z "$links" ] || fail "symbolic links aren't allowed under agda/: $links"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/clients" "$here/test" "$here/cleap-agda.agda-lib" "$tmp/"
cd "$tmp"
unset AGDA_DIR AGDA_EXEC_OPTIONS       # no settings and no libraries of the user's: the pinned agda brings its own list
export HOME="$tmp/home"; mkdir "$HOME"

agda --version

# The parts `routes`, `clients` and `generator` keep Agda's words to themselves until a whole copy of the sources is done. So they say on
# standard error, each minute, how many modules are finished, which was the last, and which programs are at work with how much processor
# time since the last line (step CAF25). It only looks: at the files that Agda and GHC leave under $tmp, and at /proc. It ends with this
# script: killed below, or by itself when the pipe that it waits on is closed or its parent is gone.
tell() {
  local main=$1 every=$2 pid p rest now count last before=0 at work line
  local -A parent=() name=() used=() had=()
  exec >&2; set +eu
  while :; do
    read -rt "$every" _; [ $? -gt 128 ] || return 0
    parent=() name=() used=()
    for p in /proc/[0-9]*; do
      { rest=$(<"$p/stat"); } 2>/dev/null || continue
      pid=${p#/proc/}; name[$pid]=${rest#*(}; name[$pid]=${name[$pid]%)*}; read -ra rest <<<"${rest##*) }"
      parent[$pid]=${rest[1]} used[$pid]=$((rest[11] + rest[12]))
    done
    [ "${parent[$BASHPID]:-}" = "$main" ] || return 0
    work=
    for pid in "${!parent[@]}"; do
      case ${name[$pid]} in bash|find|awk) continue;; esac
      p=$pid; while [ "${p:-0}" -gt 1 ] && [ "$p" != "$main" ]; do p=${parent[$p]:-0}; done
      [ "$p" = "$main" ] || continue
      at=$(readlink "/proc/$pid/cwd" 2>/dev/null); { mapfile -d '' -t rest < "/proc/$pid/cmdline"; } 2>/dev/null || continue
      [ ${#rest[@]} -gt 0 ] || continue     # it has ended, and its parent hasn't asked for it yet
      work+="; ${name[$pid]} $(((used[$pid] - ${had[$pid]:-0}) / 100)) s in ${at#"$tmp/"}: ${rest[-1]:0:80}"
    done
    had=(); for pid in "${!used[@]}"; do had[$pid]=${used[$pid]}; done
    printf -v now '%(%s)T' -1
    read -r count last line < <(find "$tmp" -type f \( -name '*.agdai' -o -name '*.o' \) -printf '%T@ %P\n' 2>/dev/null | awk '{ n++ } $1 > t { t = $1; f = $2 } END { printf "%d %d %s\n", n, t, f }')
    printf '%.1000s\n' "progress after $SECONDS s: ${count:-0} modules finished, $((${count:-0} - before)) since the last line${line:+, the last one $((now - last)) s ago: $line}${work:-; no program at work}"
    before=${count:-0}
  done
}
if wants routes || wants clients || wants generator; then exec {alive}> >(tell $$ 60); teller=$!; trap 'kill "$teller" 2>/dev/null || :; wait "$teller" 2>/dev/null || :; rm -rf "$tmp"' EXIT; fi

agda_files() { find "$1" -type f \( -name '*.agda' -o -name '*.lagda' -o -name '*.lagda.*' \) | LC_ALL=C sort; }
# The options are the library file's: given on the command line they would hold for the Cubical library too, and Agda
# would check it again each time. That they are in force is shown by test/refused/Postulate.agda.
grep -qx 'flags: --safe -W error' cleap-agda.agda-lib || fail "cleap-agda.agda-lib must have the line 'flags: --safe -W error'"

# Parts `modules` and `studies1` to `studies17`: every module and client is accepted, and what must be refused is. Each starts
# from the checked sources and takes some of the groups below; `modules` also checks what the sources import.
# The source meaning is a second opinion on the runtime only while it doesn't use it, directly or through another module
# (steps CA2 and CA3; L15). Agda itself says what a file imports, however far away. independent <root>: prints the path
# from a module under <root>/src/Meaning to one that isn't allowed, and fails; or accepts all of them.
independent() (
  cd "$1"
  while IFS= read -r f; do
    agda --dependency-graph=graph.dot "$f" >/dev/null || { echo "$f is not accepted"; exit 1; }
    awk '
      match($0, /^ *m[0-9]+\[label="/)  { id=$1; sub(/\[.*/, "", id); n=$0; sub(/^[^"]*"/, "", n); sub(/".*/, "", n); name[id]=n; nodes++; next }
      / -> /                           { to=$3; sub(/;.*/, "", to); edges[$1]=edges[$1] " " to; into[to]=1 }
      END {
        if (!nodes) { print "no modules in the graph"; exit 1 }
        for (id in name) if (!(id in into)) { queue[++last]=id; path[id]=name[id] }
        while (first < last) {
          id=queue[++first]
          if (name[id] !~ /^(Meaning\.[A-Za-z]+|Kics\.(Base|Bag)|Agda\.Primitive|Agda\.Builtin\.(Bool|Equality|List|Maybe|Nat|Sigma|Unit))$/) { print path[id]; exit 1 }
          k=split(edges[id], next_ids, " ")
          for (j=1; j<=k; j++) if (!(next_ids[j] in path)) { path[next_ids[j]]=path[id] " -> " name[next_ids[j]]; queue[++last]=next_ids[j] }
        }
      }' graph.dot || exit 1
  done < <(agda_files src/Meaning)
)

meaning_apart() {
  local way
  mkdir "$tmp/meaning"; cp -r src cleap-agda.agda-lib "$tmp/meaning/"
  way=$(independent "$tmp/meaning") || fail "src/Meaning reaches more than Kics.Base, Kics.Bag and itself: $way"
  # The same check on a copy in which Kics.Bag, which is allowed, imports a module that isn't.
  mkdir "$tmp/indirect"; cp -r src cleap-agda.agda-lib "$tmp/indirect/"
  sed -i 's/^open import Kics\.Base$/&\nimport Kics.Source/' "$tmp/indirect/src/Kics/Bag.agda"
  if way=$(independent "$tmp/indirect"); then fail "an indirect import of Kics.Source into src/Meaning isn't noticed"; fi
  grep -q 'Kics\.Bag -> Kics\.Source$' <<<"$way" || fail "an indirect import is refused, but not by its path: $way"
  rm -r "$tmp/indirect"
}

# Step CA8: the certificate of a search rests on the core alone. Agda says which modules Search.Consumer reaches, however
# far away; they must be the recorded ones, and each of ours must ask for the core's options and no others. (That it is
# accepted with src/Univalence and the Cubical library out of reach is shown by the route cubical-compatible below.)
# imports_of <directory> <file> <record in expected/>
imports_of() (
  cd "$1"
  agda --dependency-graph=core.dot "$2" || exit 1
  sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' core.dot | LC_ALL=C sort > core.txt
  while IFS= read -r m; do
    case $m in Agda.*) continue;; esac
    f=src/${m//.//}.agda; [ -e "$f" ] || f=clients/${m//.//}.agda
    [ "$(grep 'OPTIONS' "$f")" = '{-# OPTIONS --safe --cubical-compatible #-}' ] || { echo "$f has other options"; exit 1; }
  done < core.txt
  diff "$here/expected/$3" core.txt
)
core_imports() { imports_of "$1" src/Search/Consumer.agda core-imports.txt; }

core_apart() {
  local out positions
  mkdir "$tmp/core"; cp -r _build src cleap-agda.agda-lib "$tmp/core/"
  out=$(core_imports "$tmp/core") || fail "the core proof doesn't have the imports of expected/core-imports.txt: $out"
  # Two forbidden dependencies, put into a module far below: one that Agda itself accepts, and one that it refuses.
  mkdir "$tmp/reach"; cp -r _build src cleap-agda.agda-lib "$tmp/reach/"
  positions=$tmp/reach/src/Search/Positions.agda
  sed -i 's/^open import Kics\.Bag$/&\nimport Agda.Builtin.IO/' "$positions"
  if out=$(core_imports "$tmp/reach"); then fail "an indirect import into the core proof isn't noticed"; fi
  grep -qx '> Agda.Builtin.IO' <<<"$out" || fail "an indirect import is refused, but not for itself: $out"
  sed -i 's/^import Agda\.Builtin\.IO$/import Univalence.Bridge/' "$positions"
  if out=$(core_imports "$tmp/reach"); then fail "the core proof may reach a Cubical module"; fi
  grep -qF '[InfectiveImport]' <<<"$out" || fail "a Cubical module below the core proof is refused, but not as such: $out"
  rm -r "$tmp/reach"
}

# Step CA11J: a client that reads answers and their certificate reaches no search. CA11A.Report is such a client, with its
# printing and without a provider. What it may reach is recorded, as above.
interface_imports() { imports_of "$1" clients/CA11A/Report.agda interface-imports.txt; }

interface_apart() {
  local out lists=$tmp/interface/clients/CA9C/Lists.agda
  if grep -xE 'Kics\.Runtime|(Search|Link|Univalence|Cubical)\..*' "$here/expected/interface-imports.txt"; then
    fail "expected/interface-imports.txt records a search as a part of the interface"
  fi
  mkdir "$tmp/interface"; cp -r _build src clients cleap-agda.agda-lib "$tmp/interface/"
  out=$(interface_imports "$tmp/interface") || fail "the answer interface doesn't have the imports of expected/interface-imports.txt: $out"
  # The search imported far below, where no line of the client changes. Agda accepts this. The twin imports what is allowed.
  sed -i 's/^open import Kics\.Bag$/&\nimport Kics.Outcome/' "$lists"
  out=$(interface_imports "$tmp/interface") || fail "an import that the interface may have is refused: $out"
  sed -i 's/^import Kics\.Outcome$/import Kics.Runtime/' "$lists"
  grep -qx 'import Kics.Runtime' "$lists" || fail "no place in CA9C.Lists for the planted import"
  if out=$(interface_imports "$tmp/interface"); then fail "a search below the answer interface isn't noticed"; fi
  [ "$(grep '^[<>]' <<<"$out")" = '> Kics.Runtime' ] || fail "a search below the answer interface is refused, but not for itself: $out"
  rm -r "$tmp/interface"
}

accepted() {
  # The routes below don't use that library file, so each source asks for --safe itself.
  head -1 "$1" | grep -q -- '--safe' || fail "$1 doesn't ask for --safe on its first line"
  agda "$1" || fail "$1 is not accepted"
}

refused() {
  local f=$1 want why out
  want=$(sed -n 's/^-- expect: \([A-Za-z.]*\)$/\1/p' "$f")
  [ -n "$want" ] || fail "$f has no line '-- expect: <error>'"
  if out=$(agda "$f" 2>&1); then fail "$f is accepted; expected $want"; fi
  grep -qF "[$want]" <<<"$out" || fail "$f is refused, but not with $want: $out"
  why=$(sed -n 's/^-- because: //p' "$f")
  grep -qF -- "$why" <<<"$out" || fail "$f is refused, but not because '$why': $out"
}

# group <name>: accepts the clients in clients/<name>, and refuses the files in test/refused/<name>; `.` stands for the files
# beside those directories. Each group has a copy of the checked sources, so groups run at the same time. A module that a
# group imports from another one is checked again there.
grouped() { { agda_files clients | grep -v '^clients/main/'; agda_files test/refused; } }
group_of() { local f=${1#clients/}; f=${f#test/refused/}; case $f in */*) echo "${f%%/*}";; *) echo .;; esac; }
group() {
  local f
  mkdir "$tmp/group-$1"; cp -r _build src clients test cleap-agda.agda-lib "$tmp/group-$1/"; cd "$tmp/group-$1"
  while IFS= read -r f; do
    [ "$(group_of "$f")" = "$1" ] || continue
    case $f in clients/*) accepted "$f";; *) refused "$f";; esac
    echo "$f" >> "$tmp/done/group-$1"
  done < <(grouped)
}

# part_of[<group>]: which part checks it. The files beside the directories belong to `modules`; the directories, one for
# each step, are dealt to the parts in STUDIES in turn. A new directory needs no line here. Each part deals for itself, from
# the names alone, so all deal alike, and a group has one part. That part must exist, or nobody would check the group.
declare -A part_of=()
deal() {
  local g i=0
  while IFS= read -r g; do
    if [ "$g" = . ]; then part_of[$g]=modules; else part_of[$g]=${STUDIES[i % ${#STUDIES[@]}]}; i=$((i + 1)); fi
  done < <(grouped | while IFS= read -r f; do group_of "$f"; done | LC_ALL=C sort -u)
  for g in "${!part_of[@]}"; do
    case " ${PARTS[*]} " in *" ${part_of[$g]} "*) ;; *) fail "the group '$g' is dealt to '${part_of[$g]}', which is no part";; esac
  done
}

# Every module under src is accepted. Done once, however many of these parts are asked for.
sources=()
check_sources() {
  local f
  [ "${#sources[@]}" = 0 ] || return 0
  mapfile -t sources < <(agda_files src)
  [ "${#sources[@]}" -gt 0 ] || fail "no Agda file under agda/src"
  for f in "${sources[@]}"; do accepted "$f"; done
}

# check_groups <part>: its groups, at the same time.
check_groups() {
  local g f mine=() want=()
  deal
  for g in "${!part_of[@]}"; do [ "${part_of[$g]}" != "$1" ] || mine+=("$g"); done
  [ "${#mine[@]}" -gt 0 ] || fail "part '$1' has no group"
  mkdir -p "$tmp/done"
  export tmp; export -f fail agda_files accepted refused grouped group_of group
  printf '%s\n' "${mine[@]}" | xargs -P "$(nproc)" -I{} bash -euo pipefail -c 'group "$1"' _ {} \
    || fail "a client was not accepted, or a file under agda/test/refused was not refused as expected"
  # No file of these groups is left out.
  while IFS= read -r f; do
    g=$(group_of "$f")
    [ "${part_of[$g]}" != "$1" ] || want+=("$f")
  done < <(grouped)
  diff <(printf '%s\n' "${want[@]}" | LC_ALL=C sort) <(for g in "${mine[@]}"; do cat "$tmp/done/group-$g"; done | LC_ALL=C sort) || fail "a group left these files out"
  echo "$1: ${#sources[@]} sources; groups ${mine[*]}: ${#want[@]} files of clients and refusals as expected"
}

modules() {
  local m c i
  meaning_apart & m=$!
  check_sources
  core_apart & c=$!
  interface_apart & i=$!

  # `--safe` doesn't exclude every inconsistency of the Cubical modes: with `primFaceForall`, with `primGlue` at two levels,
  # or with an ordinary use of `Glue` that names neither, an empty type has been given an element (Agda issues 9032, 9031
  # and 8974). The core's mode can't reach these. For the other modules this search for two names is hygiene and no proof;
  # the Cubical library names the second in Cubical.Core.Glue alone, and never uses the first.
  if grep -rnE 'primFaceForall|primGlue' src clients; then fail "a primitive with a known inconsistency is named"; fi

  [ -n "$(agda_files test/refused)" ] || fail "no Agda file under agda/test/refused"
  check_groups modules
  wait "$m" || fail "the check of what src/Meaning reaches failed"
  wait "$c" || fail "the check of what the core proof reaches failed"
  wait "$i" || fail "the check of what the answer interface reaches failed"
}

studies1() {
  check_sources
  check_groups studies1
}

studies2() {
  check_sources
  check_groups studies2
}

studies3() {
  check_sources
  check_groups studies3
}

studies4() {
  check_sources
  check_groups studies4
}

studies5() {
  check_sources
  check_groups studies5
}

studies6() {
  check_sources
  check_groups studies6
}

studies7() {
  check_sources
  check_groups studies7
}

studies8() {
  check_sources
  check_groups studies8
}

studies9() {
  check_sources
  check_groups studies9
}

studies10() {
  check_sources
  check_groups studies10
}

studies11() {
  check_sources
  check_groups studies11
}

studies12() {
  check_sources
  check_groups studies12
}

studies13() {
  check_sources
  check_groups studies13
}

studies14() {
  check_sources
  check_groups studies14
}

studies15() {
  check_sources
  check_groups studies15
}

studies16() {
  check_sources
  check_groups studies16
}

studies17() {
  check_sources
  check_groups studies17
}

# A fault inside the generator: in `liftArgs`, all arguments of a call get one supply. Replaying the generator accepts
# every declaration (step CA4A). SharedSupply.agda, refused above, must be accepted now: it proves that the statement for
# two programs is false. And the first proof in Reuse.agda to be refused must be the one that needs two supplies.
generator() {
  local lift=src/Kics/Lift.agda out
  mkdir "$tmp/faulty"; cd "$tmp/faulty"
  cp -r "$here/src" "$here/test" "$here/cleap-agda.agda-lib" .
  sed -i 's/^\(  liftTerm Γ (goLeft p) a >>=ʳ λ aᴸ → liftArgs Γ \)(goRight p) as/\1p as/' $lift
  [ "$(diff "$here/$lift" $lift | grep -c '^>')" = 1 ] || fail "the fault was not put into $lift"
  agda src/Kics/Examples.agda || fail "the faulty generator is refused by its own replay; the test shows nothing"
  agda test/refused/SharedSupply.agda || fail "the statement isn't refuted for the faulty generator"
  if out=$(agda src/Reuse.agda 2>&1); then fail "the proofs in Reuse.agda accept the faulty generator"; fi
  grep -qF 'has type Agrees twoOthersᴱ twoOthersᴸ observePair' <<<"$out" || fail "Reuse.agda is refused, but not for twoOthers: $out"
  echo "faulty generator: accepted by replay, and refuted by the meaning"
}

# Step CA8, another fault, which SharedSupply.agda can't see: a call is given the supply of the whole clause, so that each
# step of `upTo` chooses with the identity of the step before. Replaying accepts it, and the plain client compiles and has
# lost an answer. RecursiveCollision.agda, refused above, must be accepted: the source yields what is lost. And the clients
# that ask for the evidence must be refused at the translation of `upTo`, those of `_+_`, `coin` and `double` before it
# being accepted.
collision() {
  local lift=src/Kics/Lift.agda out client want
  mkdir "$tmp/collision"; cd "$tmp/collision"
  cp -r "$here/src" "$here/clients" "$here/test" "$here/cleap-agda.agda-lib" .
  sed -i -e 's/^goLeft goRight under : Place → Place$/whole : Place → Place\nwhole (place k _) = place k []\n&/' \
    -e 's/^\( *inr (def fᴸ (vArg (supplyTerm (\)goLeft p)/\1whole p)/' $lift
  [ "$(diff "$here/$lift" $lift | grep -c '^>')" = 3 ] || fail "the second fault was not put into $lift"
  agda test/refused/RecursiveCollision.agda || fail "the translation of upTo isn't refuted for the second fault"
  for client in SearchCertified SearchWithEvidence; do
    if out=$(agda clients/$client.agda 2>&1); then fail "$client, a client with evidence, accepts the second fault"; fi
    for want in 'Translated.agda:' 's₁ != false ∷ (true ∷ []) ++ s₁ of type' 'upToᴸ s₁ (sucᴸ n) ≡'; do
      grep -qF "$want" <<<"$out" || fail "$client is refused, but not at the translation of upTo: $out"
    done
  done
  cd clients
  out=$(agda main/MainSearchPlain.agda 2>&1 && agda --compile --compile-dir=../out main/MainSearchPlain.agda 2>&1) || fail "the plain client isn't compiled with the second fault: $out"
  out=$(../out/MainSearchPlain <<<'u 2 2')
  [ "$out" = 'exhausted 2 0' ] || fail "the second fault should lose 1 from upTo 2, but the answer is '$out'"
  echo "recursive collision: compiled without evidence, where it loses an answer; refused with it"
}

# The answers of each line in increasing order: the contract compares multisets.
sort_answers() {
  local name status answers
  while read -r name status answers; do
    echo "$name $status $(tr ' ' '\n' <<<"$answers" | LC_ALL=C sort | tr '\n' ' ')" | sed 's/ *$//'
  done
}

# route <mode> <"compiles", or the error with which the backend refuses>
route() {
  local mode=$1 want=$2 f out
  mkdir "$tmp/route-$mode"; cd "$tmp/route-$mode"
  cp -r "$here/src" "$here/driver" .
  rm -r src/Univalence src/Smoke.agda
  # The driver postulates `putStrLn`, so this library file can't say --safe.
  printf 'name: route\ninclude: src driver\nflags: -W error\n' > route.agda-lib
  grep -rl -- '--cubical-compatible' src driver | xargs sed -i "s/--cubical-compatible/--$mode/"
  while IFS= read -r f; do
    grep -q -- "--$mode #-}" "$f" || fail "$mode: $f isn't in this mode"
    out=$(agda "$f" 2>&1) || fail "$mode: $f is not accepted: $out"
  done < <(agda_files src)
  if out=$(agda --compile --compile-dir=out driver/Main.agda 2>&1); then
    [ "$want" = compiles ] || fail "$mode: compiled; expected $want"
    ./out/Main > printed
    sed '/^-- generated$/,$d' printed | sort_answers | diff "$here/expected/answers.txt" - || fail "$mode: other answers"
    sed '1,/^-- generated$/d' printed | diff "$here/expected/generated.txt" - || fail "$mode: other generated code"
    echo "route $mode: accepted, compiled, and printed the expected answers and code"
  else
    grep -qF "[$want]" <<<"$out" || fail "$mode: not compiled, but not with $want: $out"
    echo "route $mode: accepted, not compiled as expected ($want)"
  fi
}

# Step CA7: what can a separately compiled program use of a Cubical interface? Each driver in clients/main is accepted
# in the mode that it names itself, and then compiled and run on each input of clients/expected.txt, or refused by the
# backend with the error of its line `-- expect:`. No text is substituted here, unlike in the routes above.
clients() {
  local f name want out input answer code table status
  mkdir "$tmp/clients-run"; cd "$tmp/clients-run"
  cp -r "$here/src" "$here/clients" .
  cd clients
  while IFS= read -r f; do
    name=$(basename "$f" .agda)
    [ "$name" != Interact ] || continue
    want=$(sed -n 's/^-- expect: \([A-Za-z.]*\)$/\1/p' "$f")
    out=$(agda "$f" 2>&1) || fail "clients: $f is not accepted: $out"
    if out=$(agda --compile --compile-dir="../$name" "$f" 2>&1); then
      [ -z "$want" ] || fail "clients: $f is compiled; expected $want"
      # One run of the same program for each input, which it reads from its standard input. In step CA8's table the status
      # and the bag of answers are apart, and the answers of both sides are sorted.
      table=$(sed -n 's/^-- table: //p' "$f")
      while IFS='|' read -r input status answer; do
        [ -n "$table" ] || break
        read -r input <<<"$input"; read -r status <<<"$status"; read -r answer <<<"$answer" || true
        out=$(printf '%s\n' "$input" | "../$name/$name") || fail "clients: $name fails on $input"
        [ "${out%% *}" = "$status" ] || fail "clients: $name has the status of '$out' for $input; expected $status"
        out=$(tr ' ' '\n' <<<"$out" | tail -n +2 | LC_ALL=C sort | tr '\n' ' ')
        [ "${out% }" = "$answer" ] || fail "clients: $name has the bag '$out' for $input; expected '$answer'"
      done < "${table:-/dev/null}"
      while read -r input answer; do
        [ -z "$table" ] || break
        out=$(printf '%s\n' "$input" | "../$name/$name") || fail "clients: $name fails on $input"
        [ "$out" = " $answer" ] || fail "clients: $name answers '$out' to $input; expected ' $answer'"
      done < expected.txt
      echo "client $name: accepted, compiled, and answered as expected"
    else
      [ -n "$want" ] && grep -qF "[$want]" <<<"$out" || fail "clients: $f is not compiled: $out"
      echo "client $name: accepted, not compiled as expected ($want)"
    fi
  done < <(agda_files main)
  # What is left of the theorems in the generated Haskell: the answer keeps its codes alone, the map is the core's, and
  # no module of the proofs or of the Cubical library is generated.
  code=../MainWithEvidence/MAlonzo/Code
  grep -A1 '^newtype T_Converted_' $code/WithEvidence.hs | grep -q '= C_converted_[0-9]* \[MAlonzo.Code.Interface.Choice.T_Code_[0-9]*\]$' \
    || fail "clients: the compiled answer holds more than its codes"
  grep -q 'C_verified_[0-9]* MAlonzo.Code.Interface.Choice.d_straightTo_' $code/Univalence/Verified.hs \
    || fail "clients: the compiled map isn't the one of Interface.Choice"
  [ ! -e $code/Cubical ] && [ ! -e $code/Univalence/Choice.hs ] && [ ! -e $code/Univalence/Bridge.hs ] \
    || fail "clients: a module of proofs is compiled"
  # The same for the search: the certificate is gone from both records, and what is found comes from Search.Programs. The
  # core's proofs are compiled with this client (REPORT-CA8), and must not be with the plain one.
  code=../MainSearchWithEvidence/MAlonzo/Code
  grep -A1 '^newtype T_Searched_' $code/Univalence/Searched.hs | grep -q '= C_searched_[0-9]* MAlonzo.Code.Kics.Outcome.T_Outcome_[0-9]*$' \
    && grep -A1 '^newtype T_Answer_' $code/SearchWithEvidence.hs | grep -q '= C_answer_[0-9]* MAlonzo.Code.Kics.Outcome.T_Outcome_[0-9]*$' \
    || fail "clients: the compiled search holds more than its result"
  grep -A6 '^d_run_' $code/Univalence/Searched.hs | grep -q 'MAlonzo.Code.Search.Programs.d_result_' || fail "clients: the search that runs isn't that of Search.Programs"
  [ ! -e $code/Cubical ] && [ ! -e $code/Univalence/Enumeration.hs ] && [ ! -e $code/Univalence/Bridge.hs ] || fail "clients: a Cubical proof is compiled"
  code=../MainSearchPlain/MAlonzo/Code
  [ -e $code/Search/Programs.hs ] && [ ! -e $code/Search/UpTo.hs ] && [ ! -e $code/Search/Certificate.hs ] && [ ! -e $code/Translated.hs ] && [ ! -e $code/Univalence ] \
    || fail "clients: the plain search is compiled with proofs"
}

routes() {
  local a b c p bad=0
  route cubical-compatible compiles & a=$!
  route erased-cubical compiles & b=$!
  route cubical CubicalCompilationNotSupported & c=$!
  for p in "$a" "$b" "$c"; do wait "$p" || bad=1; done
  [ "$bad" = 0 ] || fail "a route failed"
}

# `modules` and the studies come first and one after another: a fault in a module is then reported by its own name, and the
# sources are checked once. The others run at the same time. Each runs as a command of its own, since bash doesn't stop at a failure inside a function that `||` follows.
for part in modules "${STUDIES[@]}"; do
  if wants "$part"; then "$part"; fi
done
running=()
for part in "${PARTS[@]}"; do
  case " modules ${STUDIES[*]} " in *" $part "*) continue;; esac
  if wants "$part"; then "$part" & running+=("$!"); fi
done
failed=0
for p in ${running[@]+"${running[@]}"}; do wait "$p" || failed=1; done
[ "$failed" = 0 ] || fail "one of the parts${asked}failed"

echo "agda check:${asked}passed"
