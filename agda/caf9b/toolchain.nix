# The tools of step CAF9B, for trial.py beside this file: the pinned Agda with its library, CAF2's reader of interfaces, and
# src/Mentions.hs. The pin is CAF2's.
let
  caf2 = import ../caf2/toolchain.nix { };
  pin = import (fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/1fbe61b5b2777efca71359c92e61e1a638760997.tar.gz";
    sha256 = "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  }) { system = "x86_64-linux"; config = { }; overlays = [ ]; };
in
assert caf2.PILOT == "${pin.agda.withPackages (q: [ q.cubical ])}/bin/agda";
pin.mkShellNoCC {
  packages = [
    (pin.runCommand "caf9b-mentions" { } ''
      mkdir -p $out/bin
      ${pin.haskellPackages.ghcWithPackages (_: [ pin.haskellPackages.Agda ])}/bin/ghc -Wall -Werror -O0 -outputdir $NIX_BUILD_TOP -o $out/bin/mentions ${./src/Mentions.hs}
    '')
  ];
  LANG = "C.UTF-8";
  inherit (caf2) COMPILERS PILOT;
}
