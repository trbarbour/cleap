# The one pin of the Agda study: compiler, cubical library and GHC backend.
let
  rev = "1fbe61b5b2777efca71359c92e61e1a638760997"; # nixos-26.11
  pkgs = import (fetchTarball {
    url = "https://codeload.github.com/NixOS/nixpkgs/tar.gz/${rev}";
    sha256 = "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  }) { };
in
pkgs.agda.withPackages (p: [ p.cubical ])
