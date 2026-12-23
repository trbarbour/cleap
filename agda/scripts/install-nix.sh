#!/usr/bin/env bash
# Installs the pinned Nix for one user, on a machine that has none (CI's job `agda`). On a machine with Nix, any recent
# version will do: agda/toolchain.nix fixes everything that the check uses.
set -euo pipefail
version=2.34.6
sha256=311b9f406f0239ef640a1e3fbea1df1bac9d3a7c316c4def30df3206dd964960

if command -v nix-shell >/dev/null; then nix-shell --version; exit 0; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
name=nix-$version-x86_64-linux
curl --fail --silent --show-error --location --retry 5 -o "$tmp/$name.tar.xz" \
  "https://releases.nixos.org/nix/nix-$version/$name.tar.xz"
echo "$sha256  $tmp/$name.tar.xz" | sha256sum --check --quiet
tar -xJf "$tmp/$name.tar.xz" -C "$tmp"
"$tmp/$name/install" --no-daemon --no-channel-add --no-modify-profile
if [ -n "${GITHUB_PATH:-}" ]; then echo "$HOME/.nix-profile/bin" >> "$GITHUB_PATH"; fi
