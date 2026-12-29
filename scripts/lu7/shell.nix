# Step LU7: a shell with Lean 4.36.0 and Lake for NixOS, where the official release doesn't start as it is.
# It changes nothing but the program loader's path. Nothing of the Lean build reads this file.
let
  # The revision of agda/toolchain.nix.
  nixpkgs = fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/1fbe61b5b2777efca71359c92e61e1a638760997.tar.gz";
    sha256 = "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  };
  pkgs = import nixpkgs { system = "x86_64-linux"; config = { }; overlays = [ ]; };
  version = "4.36.0";
  lean = pkgs.stdenvNoCC.mkDerivation {
    pname = "lean4-release";
    inherit version;
    src = pkgs.fetchurl {
      url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
      hash = "sha256-K3qx7YuS0uar+vQTRII7UQBk28nAJgysc+tJarLepus=";
    };
    nativeBuildInputs = [ pkgs.zstd pkgs.patchelf ];
    dontConfigure = true;
    dontBuild = true;
    dontFixup = true;
    installPhase = ''
      mkdir $out
      cp -r . $out
      for program in lean lake; do
        patchelf --set-interpreter "$(cat ${pkgs.stdenv.cc}/nix-support/dynamic-linker)" $out/bin/$program
      done
      $out/bin/lean --version | grep -F "version ${version}"
      $out/bin/lake --version
    '';
  };
in
# A change of the project's version must be seen here.
assert builtins.readFile ../../lean-toolchain == "leanprover/lean4:v${version}\n";
pkgs.mkShellNoCC {
  packages = [ lean pkgs.git ];
  LANG = "C.UTF-8";
  # So that whoever keeps this shell also keeps what is needed to read this file again without a network (scripts/lu8/OFFLINE.md).
  nixpkgsSource = nixpkgs;
}
