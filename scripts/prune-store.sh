#!/usr/bin/env bash
# After a green build and before its store is saved or published: prune the store to that build's live set. The one place
# where ci.yml's build job and the early builds (shadow.yml) choose where the live set comes from (step I38, stage 2):
#
#   recording  from the list that `lake build -o LIST` wrote: the way before step I38, in manual runs;
#   traces     from Lake's trace files (scripts/lake_live.py), after a build without -o: the default. Then a fresh
#              checkout with an empty build directory, this store alone and no network must find every default target up
#              to date, or the script fails: a trace that is missing with its outputs can't be seen in the build directory.
#
# Usage, in the checkout that was built:  scripts/prune-store.sh recording STORE LIST
#                                         scripts/prune-store.sh traces    STORE TOKEN     (TOKEN: lake_live.py begin)
# Any refusal is an error, and there is no way from one to the other: the job is red, and nothing is saved or published.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
way=${1:?way}; store=$(cd "${2:?store}" && pwd); evidence=${3:?list or token}

case "$way" in
  recording) python3 "$here/prune-lake-cache.py" "$store" "$evidence" ;;
  traces)
    tmp=$(mktemp -d); trap 'git worktree remove --force "$tmp/fresh" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
    python3 "$here/lake_live.py" collect "$evidence" --status 0 --out "$tmp/live"
    python3 "$here/lake_live.py" prune "$store" "$tmp/live"
    git worktree add --quiet --detach "$tmp/fresh" HEAD
    alone=(unshare --net --)
    [ "$(id -u)" -eq 0 ] || alone=(sudo -n unshare --net -- sudo -n -u "$(id -un)")
    (cd "$tmp/fresh" && "${alone[@]}" env -u LAKE_CONFIG "PATH=$PATH" "HOME=$HOME" "LAKE_CACHE_DIR=$store" LAKE_ARTIFACT_CACHE=true \
       lake build --no-build --wfail) > "$tmp/out" 2>&1 \
      || { tail -20 "$tmp/out"; echo "prune-store: a fresh checkout can't be served from the pruned store alone" >&2; exit 1; }
    echo "prune-store: a fresh checkout without network needs no compilation" ;;
  *) echo "prune-store: unknown way '$way'" >&2; exit 2 ;;
esac
