# The three compilers of the recorded runs, for x86_64 Linux with Nix. Any other Agda with a GHC works with replay.sh too.
#
#     nix-shell --pure compilers.nix -A pin --run ./replay.sh       Agda 2.8.0.2, ready built
#     nix-shell --pure compilers.nix -A release --run ./replay.sh   Agda 2.9.0, ready built
#     nix-shell --pure compilers.nix -A master --run ./replay.sh    upstream's master, built from source (about half an hour)
let
  nixpkgs = rev: sha256: import (fetchTarball { url = "https://github.com/NixOS/nixpkgs/archive/${rev}.tar.gz"; inherit sha256; })
    { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  older = nixpkgs "1fbe61b5b2777efca71359c92e61e1a638760997" "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  newer = nixpkgs "cd291a7750a7ba249c7caabda5f3a65f61d5ba89" "1i34vv311zyxypq3cf7n00k8i2f0xwrzic0yya4q8zlai8b0gpfs";
  hl = newer.haskell.lib.compose;
  # The head of master on 24 December 2026. `-Wwarn` undoes upstream's `-Werror`, which was set for another GHC.
  master = newer.lib.pipe newer.haskellPackages.Agda [
    (hl.overrideSrc {
      src = fetchTarball {
        url = "https://github.com/agda/agda/archive/153f16c7496d2ea88f27288d1cb63a9c88b31ac3.tar.gz";
        sha256 = "085972x5rb8zfyb76s96rxc27fcq2fchrn2dngn275vwjhac0zj9";
      };
      version = "2.10.0";
    })
    (hl.overrideCabal (_: { revision = null; editedCabalFile = null; }))
    hl.dontCheck hl.dontHaddock hl.disableLibraryProfiling hl.disableExecutableProfiling
    (hl.appendConfigureFlags [ "--ghc-option=-Wwarn" ])
    (hl.addBuildDepends (with newer.haskellPackages; [ QuickCheck tasty tasty-hunit tasty-quickcheck tasty-silver temporary unix-compat ]))
    (hl.appendConfigureFlags [ "--disable-optimization" ])
  ];
  # Agda and GHC come from one nixpkgs in each shell. Nothing else is needed.
  shell = pkgs: agda: pkgs.mkShellNoCC {
    packages = [ (pkgs.lib.getBin agda) (pkgs.haskellPackages.ghcWithPackages (_: [ ])) pkgs.stdenv.cc ];
    LANG = "C.UTF-8";
  };
in {
  pin = shell older older.haskellPackages.Agda;
  release = shell newer newer.haskellPackages.Agda;
  master = shell newer master;
}
