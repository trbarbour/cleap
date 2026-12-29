# Step LU8: a disposable NixOS machine to try the first session on. It has Git and no Lean.
#
#   ssh-keygen -t ed25519 -N '' -f /tmp/guest-key
#   nix-build scripts/lu8/guest.nix -o /tmp/guest --argstr key "$(cat /tmp/guest-key.pub)"
#   cd /tmp && QEMU_NET_OPTS=hostfwd=tcp:127.0.0.1:2222-:22 guest/bin/run-desk-vm
#   ssh -i /tmp/guest-key -p 2222 reader@127.0.0.1
#
# Delete desk.qcow2 for a machine that has seen nothing. Without /dev/kvm it is emulated and very slow.
{ key, proxy ? null, certificates ? [ ] }:
let
  # The revision of scripts/lu7/shell.nix.
  nixpkgs = fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/1fbe61b5b2777efca71359c92e61e1a638760997.tar.gz";
    sha256 = "0vv3cwqzms32d2qhqdjp9dk935w166qyd1fs3hi7y74p761654dw";
  };
  machine = { pkgs, ... }: {
    virtualisation = {
      # Its own store, so that nothing of the host's is seen.
      useNixStoreImage = true;
      writableStore = true;
      writableStoreUseTmpfs = false;
      diskSize = 24000;
      memorySize = 9000;
      cores = 4;
      graphics = false;
    };
    networking.hostName = "desk";
    networking.proxy.default = proxy;
    security.pki.certificateFiles = certificates;
    services.openssh.enable = true;
    users.users.reader = {
      isNormalUser = true;
      extraGroups = [ "wheel" ];
      openssh.authorizedKeys.keys = [ key ];
    };
    security.sudo.wheelNeedsPassword = false;
    environment.systemPackages = [ pkgs.git ];
    documentation.enable = false;
    system.stateVersion = "26.11";
  };
in
(import (nixpkgs + "/nixos/lib/eval-config.nix") {
  system = "x86_64-linux";
  modules = [ (nixpkgs + "/nixos/modules/virtualisation/qemu-vm.nix") machine ];
}).config.system.build.vm
