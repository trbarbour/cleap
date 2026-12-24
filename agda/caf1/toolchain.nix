# The compilers of step CAF1 (doc/TASK-CAF1.md), for run.sh beside this file. CI and the study's own check don't read it;
# their pin is ../toolchain.nix, which is `pin` here.
#
# `released` holds the pin and Agda 2.9.0, both ready built. `upstream` holds commits of github.com/agda/agda, which Nix
# builds from source (each about ten minutes on four cores). Each pair below differs by one upstream commit:
#
#   before8974 -> fix8974     the merged fix of issue 8974
#   master -> fix9031         the head of pull request 9033 (open on 24 December 2026)
#   master -> fix9032         the head of pull request 9034 (open on 24 December 2026)
#
# `allFixes` is `master`, which has the first fix, with the source changes of the other two together.
let
  fetch = rev: sha256: import (fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/${rev}.tar.gz";
    inherit sha256;
  }) { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  pin = fetch "1fbe61b5b2777efca71359c92e61e1a638760997" "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  newer = fetch "cd291a7750a7ba249c7caabda5f3a65f61d5ba89" "1i34vv311zyxypq3cf7n00k8i2f0xwrzic0yya4q8zlai8b0gpfs";

  agda = rev: sha256: fetchTarball { url = "https://github.com/agda/agda/archive/${rev}.tar.gz"; inherit sha256; };
  sources = {
    before8974 = agda "a62bcddab5237e07993bc5bc33778654d1677d6a" "1pl9gyyjg675smfbrfr744gc2g930cj1dclgqbf1d9krfn76dr1b";
    fix8974 = agda "7dbc943bfdc4b9dd3a357b6bec606efcd3825df5" "1mgjrjsxvkxxy87f9n1znp4g2r8azjwx38vqmq6dmiqdm539jckx";
    master = agda "153f16c7496d2ea88f27288d1cb63a9c88b31ac3" "085972x5rb8zfyb76s96rxc27fcq2fchrn2dngn275vwjhac0zj9";
    fix9031 = agda "d04490fe73890d138c017c1b67fe07abff05a2bc" "0mb0jz74qyap9x2li67hpwz1gak0q0980v3dhn0a4wpmka7p4pb0";
    fix9032 = agda "0c7988db1c6785b98fcda8d1dfb13ac0e34228e3" "1vznxwv5js77lj8xyywnmmmjvzj7zfzdxvzsjsid96fqldzg4nl3";
  };
  # The two pull requests conflict in CHANGELOG.md alone, so only their changes under src/ are joined.
  sourcesOfBoth = newer.runCommand "agda-all-fixes" { } ''
    cp -r ${sources.fix9031} $out; chmod -R u+w $out
    cd ${newer.runCommand "sides" { } "mkdir $out; ln -s ${sources.master} $out/a; ln -s ${sources.fix9032} $out/b"}
    diff -ru a/src b/src > /build/fix9032.patch || [ $? = 1 ]
    cd $out; patch -p1 --fuzz=0 < /build/fix9032.patch
  '';

  hl = newer.haskell.lib.compose;
  # The compiler's own optimisation is off where only the verdicts are compared. `-Wwarn` undoes upstream's `-Werror`,
  # which was set for another GHC. No code is changed.
  build = optimise: src: newer.lib.pipe newer.haskellPackages.Agda ([
    (hl.overrideSrc { inherit src; version = "2.10.0"; })
    (hl.overrideCabal (_: { revision = null; editedCabalFile = null; }))
    hl.dontCheck hl.dontHaddock hl.disableLibraryProfiling hl.disableExecutableProfiling
    (hl.appendConfigureFlags [ "--ghc-option=-Wwarn" ])
    # Used by a test program that these commits have beside the compiler.
    (hl.addBuildDepends (with newer.haskellPackages; [ QuickCheck tasty tasty-hunit tasty-quickcheck tasty-silver temporary unix-compat ]))
  ] ++ newer.lib.optional (!optimise) (hl.appendConfigureFlags [ "--disable-optimization" ]));
in
assert pin.agda.version == "2.8.0.2" && newer.haskellPackages.Agda.version == "2.9.0" && pin.agdaPackages.cubical.version == "0.9";
rec {
  released = { pin = pin.haskellPackages.Agda; v290 = newer.haskellPackages.Agda; };
  upstream = builtins.mapAttrs (_: build false) sources // { allFixes = build true sourcesOfBoth; };
  # A directory with one link for each compiler.
  compilers = pin.linkFarm "caf1-compilers"
    (pin.lib.mapAttrsToList (name: p: { inherit name; path = pin.lib.getBin p; }) (released // upstream));
  shell = pin.mkShellNoCC {
    packages = [ (pin.haskellPackages.ghcWithPackages (p: [ p.ieee754 ])) ];
    LANG = "C.UTF-8";
    COMPILERS = compilers;
    PILOT = "${pin.agda.withPackages (q: [ q.cubical ])}/bin/agda";   # as in ../toolchain.nix, library included
    CUBICAL = pin.agdaPackages.cubical.src;
    CLEAP_AGDA_CAF1 = "1";
  };
}
