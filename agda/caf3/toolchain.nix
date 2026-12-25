# The program of step CAF3 (src/Collect.hs), for audit.sh beside this file. Everything else is CAF2's: the pinned Agda with
# its library, the reader of interfaces, and the modules that Collect.hs uses. No other pin is made here.
let
  caf2 = import ../caf2/toolchain.nix { };
  # The revision of ../toolchain.nix, as in ../caf2/toolchain.nix; the assertion holds them together.
  pin = import (fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/1fbe61b5b2777efca71359c92e61e1a638760997.tar.gz";
    sha256 = "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  }) { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  sources = name: path: builtins.path { inherit name path; filter = p: _: !(builtins.elem (baseNameOf p) [ "Main.hs" "Reader.hs" ]); };
in
assert caf2.PILOT == "${pin.agda.withPackages (q: [ q.cubical ])}/bin/agda";
pin.mkShellNoCC {
  packages = [
    (pin.runCommand "caf3-collect" { } ''
      mkdir -p $out/bin
      ${pin.haskellPackages.ghc}/bin/ghc -Wall -Werror -O0 -threaded -outputdir $NIX_BUILD_TOP \
        -i${sources "caf3-src" ./src}:${sources "caf2-src" ../caf2/src} -o $out/bin/collect ${./src/Collect.hs}
    '')
  ];
  LANG = "C.UTF-8";
  inherit (caf2) COMPILERS PILOT;
  CLEAP_AGDA_CAF3 = "1";
}
