# The shell of step CA11I (doc/reports/REPORT-CA11I.md), for run.sh beside this file. CI and the study's own check don't read it.
# Agda and GHC are those of ../toolchain.nix, from the same revision; a C compiler and Python are added from it.
let
  pkgs = import (fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/1fbe61b5b2777efca71359c92e61e1a638760997.tar.gz";
    sha256 = "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  }) { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  agda = pkgs.agda.withPackages (q: [ q.cubical ]);
in
assert builtins.elem agda (import ../toolchain.nix).nativeBuildInputs;   # the pin has moved: move the revision above too
pkgs.mkShell {
  packages = [ agda pkgs.python3 ];
  LANG = "C.UTF-8";
  CLEAP_AGDA_CA11I = "1";
}
