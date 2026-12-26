# The programs of step CAF2 (doc/TASK-CAF2.md), for run.sh beside this file. CI and the study's own check don't read it.
#
# `names` lists the compilers, by CAF1's names (../caf1/toolchain.nix), that are wanted. `pin` is the study's own and needs
# nothing built but the two small programs. All but `pin` and `v290` build Agda from source, about ten minutes each.
{ names ? "pin" }:
let
  fetch = rev: sha256: import (fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/${rev}.tar.gz";
    inherit sha256;
  }) { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  # The same two revisions as in ../caf1/toolchain.nix; the first is also that of ../toolchain.nix.
  pin = fetch "1fbe61b5b2777efca71359c92e61e1a638760997" "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  newer = fetch "cd291a7750a7ba249c7caabda5f3a65f61d5ba89" "1i34vv311zyxypq3cf7n00k8i2f0xwrzic0yya4q8zlai8b0gpfs";
  caf1 = import ../caf1/toolchain.nix;
  agdas = caf1.released // caf1.upstream;
  wanted = pin.lib.unique (pin.lib.splitString " " names);

  flags = "-Wall -Werror -O0 -threaded -outputdir $NIX_BUILD_TOP";
  sources = name: keep: builtins.path { inherit name; path = ./src; filter = p: _: keep (baseNameOf p); };
  # Reads the interfaces of one compiler, so it is linked with that compiler's own library.
  reader = name: agda:
    let pkgs = if name == "pin" then pin else newer;
    in pkgs.runCommand "caf2-reader-${name}" { } ''
      mkdir -p $out/bin
      ${pkgs.haskellPackages.ghcWithPackages (_: [ agda ])}/bin/ghc ${flags} -i${sources "caf2-tokens" (f: f == "Tokens.hs")} -o $out/bin/reader ${./src/Reader.hs}
    '';
  program = pin.runCommand "caf2" { } ''
    mkdir -p $out/bin
    ${pin.haskellPackages.ghc}/bin/ghc ${flags} -i${sources "caf2-src" (f: f != "Reader.hs")} \
      -o $out/bin/caf2 Main
  '';
  one = name:
    let agda = agdas.${name} or (throw "caf2: no compiler '${name}'; they are: ${toString (builtins.attrNames agdas)}");
    in pin.linkFarm "caf2-${name}" [
      { name = "agda"; path = "${pin.lib.getBin agda}/bin/agda"; }
      { name = "reader"; path = "${reader name agda}/bin/reader"; }
    ];
in
assert agdas.pin == pin.haskellPackages.Agda && agdas.pin.version == "2.8.0.2";
pin.mkShellNoCC {
  packages = [ program (pin.haskellPackages.ghcWithPackages (p: [ p.ieee754 ])) ];
  LANG = "C.UTF-8";
  COMPILERS = pin.linkFarm "caf2-compilers" (map (name: { inherit name; path = one name; }) wanted);
  PILOT = "${pin.agda.withPackages (q: [ q.cubical ])}/bin/agda";   # as in ../toolchain.nix, library included
  CLEAP_AGDA_CAF2 = "1";
}
