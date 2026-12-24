# Agda 2.9.0 for the comparison of step CA7 (doc/TASK-CA7.md), run by check.sh beside this file. CI doesn't use it, and
# nothing in the study's own check reads it: that pin is ../toolchain.nix. GHC and the Cubical library are those of that
# pin, so only Agda differs.
let
  fetch = rev: sha256: import (fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/${rev}.tar.gz";
    inherit sha256;
  }) { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  # The branch haskell-updates, December 2026: no release branch has Agda 2.9.0 yet.
  newer = fetch "cd291a7750a7ba249c7caabda5f3a65f61d5ba89" "1i34vv311zyxypq3cf7n00k8i2f0xwrzic0yya4q8zlai8b0gpfs";
  pin = fetch "1fbe61b5b2777efca71359c92e61e1a638760997" "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
in
assert newer.haskellPackages.Agda.version == "2.9.0" && pin.agdaPackages.cubical.version == "0.9";
pin.mkShellNoCC {
  packages = [ newer.haskellPackages.Agda.bin (pin.haskellPackages.ghcWithPackages (p: [ p.ieee754 ])) ];
  LANG = "C.UTF-8";
  CUBICAL = pin.agdaPackages.cubical.src;
  CLEAP_AGDA_NEWER = "1";
}
