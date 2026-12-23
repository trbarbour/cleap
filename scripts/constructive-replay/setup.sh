#!/usr/bin/env bash
# Downloads the three pinned Lean toolchains for Linux x86-64 into DIR (default: ./toolchains) and checks
# their SHA-256. Nothing else is fetched, and `verify.py` doesn't use the network. Needs bash, curl,
# python3, tar and zstd.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
dir=${1:-$here/toolchains}
mkdir -p "$dir"
python3 -c 'import json, sys
for pin in json.load(open(sys.argv[1])).values(): print(pin["version"], pin["sha256"])' "$here/pins.json" |
while read -r version sum; do
  name=lean-$version-linux
  if [[ -x $dir/$name/bin/lean ]]; then echo "$name is there"; continue; fi
  curl -fsSL -o "$dir/$name.tar.zst" \
    "https://github.com/leanprover/lean4/releases/download/v$version/$name.tar.zst"
  echo "$sum  $dir/$name.tar.zst" | sha256sum --check
  tar --zstd -C "$dir" -xf "$dir/$name.tar.zst"
  rm "${dir:?}/${name:?}.tar.zst"
done
