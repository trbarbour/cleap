# The tools of step CAF10, for trial.py beside this file: an Agda with its library, and the two programs that read its
# interfaces, src/Kept.hs and CAF2's reader. `name` is a released compiler of CAF1's toolchain.nix, ready built: `pin`, which is
# the study's, or `v290`, to rehearse a change of the pin (step CAF11).
{ name ? "pin" }:
let
  caf2 = import ../caf2/toolchain.nix { names = name; };
  fetch = rev: sha256: import (fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/${rev}.tar.gz";
    inherit sha256;
  }) { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  # The revisions of ../caf1/toolchain.nix; the assertion holds them together.
  pkgs = {
    pin = fetch "1fbe61b5b2777efca71359c92e61e1a638760997" "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
    v290 = fetch "cd291a7750a7ba249c7caabda5f3a65f61d5ba89" "1i34vv311zyxypq3cf7n00k8i2f0xwrzic0yya4q8zlai8b0gpfs";
  }.${name};
  # The Cubical library of the pin, 0.9, isn't accepted by Agda 2.9.0. No audited module uses it, but the study's library file asks
  # for a library of that name, so 2.9.0 gets an empty one.
  empty = pkgs.writeTextDir "cubical.agda-lib" "name: cubical\ninclude: .\n";
  pilot = {
    pin = "${pkgs.agda.withPackages (q: [ q.cubical ])}/bin/agda";
    v290 = pkgs.writeShellScript "agda" ''
      exec ${pkgs.lib.getBin pkgs.haskellPackages.Agda}/bin/agda --library-file=${pkgs.writeText "libraries" "${empty}/cubical.agda-lib\n"} "$@"
    '';
  }.${name};
  tokens = builtins.path { name = "caf2-tokens"; path = ../caf2/src; filter = p: _: baseNameOf p == "Tokens.hs"; };
in
assert pkgs.haskellPackages.Agda == (import ../caf1/toolchain.nix).released.${name};
assert name != "pin" || caf2.PILOT == pilot;
pkgs.mkShellNoCC {
  packages = [
    (pkgs.runCommand "caf10-kept" { } ''
      mkdir -p $out/bin
      ${pkgs.haskellPackages.ghcWithPackages (_: [ pkgs.haskellPackages.Agda ])}/bin/ghc -Wall -Werror -O0 -i${tokens} -outputdir $NIX_BUILD_TOP -o $out/bin/kept ${./src/Kept.hs}
    '')
  ];
  LANG = "C.UTF-8";
  PILOT = pilot;
  READER = "${caf2.COMPILERS}/${name}/reader";
}
