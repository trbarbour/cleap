# Reusing the first session without a network

For a train, a restricted machine, or a classroom. Everything here was tried; [the report](../../doc/reports/REPORT-LU8.md) says where. The Lean project fetches nothing itself: `lake` uses only the checkout, and only the clone and the tools need a network.

## While you have a network

- [ ] Clone the repository, and note the commit: `git rev-parse HEAD`.
- [ ] **On NixOS**, fetch the shell, and keep it. Otherwise the next garbage collection may remove it. It takes about 4 GB. The last line enters it, and you stay in it for the steps below:

```sh
nix-shell scripts/lu7/shell.nix --run 'lean --version'
nix-build scripts/lu7/shell.nix -A inputDerivation -o ~/cleap-shell
nix-shell scripts/lu7/shell.nix
```

- [ ] Build what you want to use. This is what the guides, both desk sessions and the exercises need:

```sh
lake build Cleap.Bridge.NegFind Cleap.Bridge.GraphGenPair Cleap.Bridge.NegTableGen Cleap.Bridge.M2Client Cleap.Bridge.M9Client
```

- [ ] Run the same line again. It should end within seconds and build nothing.
- [ ] Save the pages that you want to read: `doc/GETTING-STARTED.md`, `doc/TUTORIAL.md`, `scripts/lu6`, `scripts/lu7`, `scripts/lu8`, `scripts/lu9`, `scripts/lu10`, `scripts/lu11` and `scripts/lu12` are in the checkout. Links to other sites won't open.

## Without a network

- [ ] Enter the same shell, or put the same Lean on your path. `lean --version` has to say **4.36.0**.
- [ ] Stay on the commit that you built. Another commit or another Lean builds again. That works without a network too, but takes minutes.
- [ ] `lake env lean FILE` checks a file of your own. You can also build modules that you haven't built before.
