# The one pin of the Agda study's toolchain (doc/TASK-CA0.md; doc/CHECKS.md, CA0): Agda 2.8.0.2, the Cubical library
# 0.9 and GHC 9.12.4, all from one revision of nixpkgs. Nothing of the Lean build reads this file.
let
  nixpkgs = fetchTarball {
    # The branch nixos-26.11 on 23 December 2026.
    url = "https://github.com/NixOS/nixpkgs/archive/1fbe61b5b2777efca71359c92e61e1a638760997.tar.gz";
    sha256 = "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  };
  pkgs = import nixpkgs { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  agda = pkgs.agda.withPackages (q: [ q.cubical ]);
in
# A change of nixpkgs that brings other versions must be seen here.
assert pkgs.agda.version == "2.8.0.2" && pkgs.agdaPackages.cubical.version == "0.9";
pkgs.mkShellNoCC {
  packages = [ agda ];
  LANG = "C.UTF-8";
  CLEAP_AGDA_TOOLCHAIN = "1";   # agda/scripts/check.sh: the pinned toolchain has been entered
}
