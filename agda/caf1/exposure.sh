#!/usr/bin/env bash
# Called by `run.sh exposure`: what the pilot's roots depend on, by Agda's own account, and what the pilot's guards notice.
# It uses the pinned compiler with the library as the pilot has it, on a copy.
set -euo pipefail
pilot=$here/..; copy=$tmp/pilot; mkdir "$copy"
cp -r "$pilot/src" "$pilot/clients" "$pilot/test" "$pilot/cleap-agda.agda-lib" "$copy"; cd "$copy"
library=$("$PILOT" --print-library-dir 2>/dev/null || true)
builtin=$("$PILOT" --print-agda-data-dir)/lib/prim

# closure <file>: every module that it imports, however far away
closure() { "$PILOT" --dependency-graph="$tmp/graph.dot" "$1" > /dev/null; sed -nE 's/^ *m[0-9]+\[label="([^"]*)".*/\1/p' "$tmp/graph.dot" | sort -u; }
# source_of <module>: its file
source_of() {
  local f=${1//.//}.agda d
  for d in src clients test/refused "$CUBICAL" "$builtin"; do if [ -e "$d/$f" ]; then echo "$d/$f"; return; fi; done
  echo "caf1: no source for $1" >&2; return 1
}
# mode_of <file>: the Cubical mode that the file itself asks for, and erasure. The library's own files say `--cubical` in
# its library file.
mode_of() {
  local o; o=$(tr '\n' ' ' < "$1" | grep -oE '\{-# OPTIONS [^#]*#-\}' | sed 's/{-# OPTIONS//; s/#-}//' | tr -s '\n ' ' ')
  case "$1" in "$CUBICAL"/*) o="$o $library_flags" ;; esac
  case " $o " in *" --erased-cubical "*) printf erased ;; *" --cubical "*) printf full ;; *" --cubical-compatible "*) printf compatible ;; *) printf 'no mode' ;; esac
  case " $o " in *" --erasure "*) echo '+erasure' ;; *) echo ;; esac
}
library_flags=$(sed -n 's/^flags: *//p' "$CUBICAL"/*.agda-lib)
echo "The library's flags: $library_flags"
for root in src/Interface/Choice clients/Plain src/Link/Correct src/Link/Component src/Translated \
            src/Univalence/Choice src/Univalence/ByTransport src/Univalence/Occurrences src/Univalence/Compare clients/PlainProof \
            src/Univalence/Verified clients/WithEvidence \
            src/Search/Consumer clients/SearchPlain clients/SearchCertified src/Univalence/Enumeration clients/SearchProof \
            src/Univalence/Searched clients/SearchWithEvidence \
            clients/CA9A/Naturals clients/CA9A/Products clients/CA9A/Labels clients/CA9A/Canonical clients/CA9A/Structured \
            clients/CA9B/Examples clients/CA9B/Controls clients/CA9B/ScriptProof clients/CA9B/Quotient \
            clients/CA9C/Universal clients/CA9C/Bridge clients/CA9C/Partial clients/CA9C/Cases clients/CA9C/Observers; do
  closure "$root.agda" > "$tmp/modules"
  echo; echo "$root: $(wc -l < "$tmp/modules") modules"
  while read -r m; do f=$(source_of "$m"); echo "$(mode_of "$f")"; done < "$tmp/modules" | sort | uniq -c | sed 's/^ */  /'
  named=""
  while read -r m; do
    f=$(source_of "$m")
    for p in primFaceForall primGlue prim^glueU; do if grep -v '^ *--' "$f" | grep -qF "$p"; then named+="  $p is named in $m"$'\n'; fi; done
  done < "$tmp/modules"
  printf '%s' "${named:-  no primitive of issues 9032, 9031 or 8974 in reach by name$'\n'}"
done

echo; echo "Guards, on copies with a false module added"
cp "$here"/exposure/{LibraryGlue,FalseClient}.agda src/
verdict() { local out; if out=$("$PILOT" "$1" 2>&1); then echo accepted; else echo "refused, $(sed -nE 's#.*(error: \[|warning: -W\[no\])([A-Za-z.]+).*#\2#p' <<<"$out" | head -1)"; fi; }
echo "  an empty type inhabited through the library's Glue (9031): $(verdict src/LibraryGlue.agda)"
echo "  a client with a run-time proof of what the core refutes: $(verdict src/FalseClient.agda)"
if grep -rnE 'primFaceForall|primGlue' src clients | grep -vE ':[0-9]+: *--' ; then echo "  the pilot's search for names: noticed"; else echo "  the pilot's search for names: not noticed"; fi
cp "$here/probes/ErasedMatch.agda" src/
echo "  the step at fault of issue 6990, with the pilot's -W error: $(verdict src/ErasedMatch.agda)"
printf '%s\n' '{-# OPTIONS --safe --cubical-compatible #-}' 'module CoreImports where' 'open import FalseClient' > src/CoreImports.agda
echo "  a core module that imports the false client: $(verdict src/CoreImports.agda)"
printf '%s\n' '{-# OPTIONS --safe --cubical-compatible #-}' 'module CoreImportsPrimitive where' 'open import Agda.Builtin.Cubical.Glue' > src/CoreImportsPrimitive.agda
echo "  a core module that imports the primitives of Glue: $(verdict src/CoreImportsPrimitive.agda)"
sed -i '1s/.*/{-# OPTIONS --safe --without-K --erasure #-}/' src/ErasedMatch.agda
printf '%s\n' '{-# OPTIONS --safe --erased-cubical --erasure #-}' 'module ImportsWithoutK where' 'import ErasedMatch' > src/ImportsWithoutK.agda
echo "  issue 6990's step hidden in a --without-K module, imported from the erased mode: $(verdict src/ImportsWithoutK.agda)"

mkdir "$tmp/own"; cp "$here"/probes/{Prelude,Univalence}.agda "$here/exposure/GlueTransport.agda" "$tmp/own"
out=$(cd "$tmp/own" && "$PILOT" --no-libraries -i . GlueTransport.agda 2>&1) && { echo "caf1: GlueTransport is accepted" >&2; exit 1; }
out=$(tr -d '\n ' <<<"$out")
echo; echo "The term for a transport in a Glue type that names no primitive:"
if grep -qF 'primFaceForall' <<<"$out"; then echo "  it has primFaceForall"; else echo "  no primFaceForall"; fi
if grep -qE '~\((i0∨)?(Agda\.Builtin\.Cubical\.HCompU\.)?primFaceForall' <<<"$out"; then echo "  and its negation"; else echo "  not negated"; fi
