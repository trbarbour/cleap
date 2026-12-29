# Report: step LU8 (the installed first session)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1314.md`, LU8 · base: main 0364a7df, Lean 4.36.0 · trace: `doc/trace/LU8.md`

**The first session works on a real NixOS machine that has never had Lean.** The shell of step LU7 supplies Lean 4.36.0 there, and both guides, both desk sessions and the exercise print all 78 replies there. The machine was emulated, so its times say nothing about a real one.

- **The guide's advice for NixOS could not be followed** and is corrected: no branch of Nixpkgs that I looked at supplies Lean 4.36.0.
- New: a script that runs both guides, both desk sessions and an exercise, block by block, a checklist for work without a network, and a ten-minute exercise on repairs.
- **No person has tried any of this yet.** No command or default changes.

## 1. On NixOS

The guest is `scripts/lu8/guest.nix`: NixOS 26.11 with its own kernel, systemd, disk and Nix store, 4 virtual cores and 9 GB. It is no container. It has Git and no Lean, and sees nothing of the host's store. This container has no `/dev/kvm`, so QEMU emulated the processor.

| Step | Result | In the emulator | Here, natively |
| --- | --- | --- | --- |
| Clone, enter `scripts/lu7/shell.nix` for the first time | Lean and Lake 4.36.0 | 8 min 22 s | 41 s (step LU7) |
| Enter it again | the same | 23 s | 1 s |
| `lean-toolchain` changed to 4.36.1 | **refused**, with both names in the message | | |
| A small build, `Cleap.Meta.Atomic` | 5 jobs | 40 s | |
| First example of the first session, with its cold build | all 5 replies | 3,557 s | 299 s |
| `#logic_neg_find`, with the rest of the build | all replies | 1,900 s | 184 s |
| The same build again | nothing built | 5 s | below 1 s |
| All blocks | 35 of 35 steps, 78 replies | | 35 of 35 steps, 78 replies |

- **The first attempt hung.** While the guest set up Lean for the first time, it stopped making progress, and I ended it after 14 minutes. The second, on a new disk and with the same Lean, went through. I didn't find the cause.
- **A harmless message can frighten a reader.** Without a channel, `nix-shell` prints an error that the file `nixpkgs` was not found, and then uses the Bash that is there. The guide says so now.
- The native times were taken with the emulator beside them.

## 2. How the replies are checked

`scripts/lu8/session.py` takes the blocks from the documents. It makes one Bash script of them, which needs no Python and so runs in the guest too, and compares what was printed with the documents.

- The tutorial says in words where a block goes and what to change. The script does that as well: the other endpoints, and the negative control with day 4, which Lean has to refuse.
- The second desk session is the revised one, whose open reply comes from a choice. That reply is among the 78.
- If a document gets another block, the script stops with a message.

## 3. Without a network

[`OFFLINE.md`](../../scripts/lu8/OFFLINE.md) is the checklist. Its steps were tried in the guest, in this order:

| Step | Result |
| --- | --- |
| Keep the shell, then `sudo nix-collect-garbage -d` | 0.9 GB removed, the shell stays |
| Cut the network. Neither the proxy nor cache.nixos.org can be reached | |
| Enter the shell | Lean and Lake 4.36.0 |
| The finished build again | 5 s, nothing built |
| A module that wasn't built before, with what it needs | built |
| **Control**: don't keep the shell, collect, enter | **fails**: it wants to download Nixpkgs |

`scripts/lu7/shell.nix` has one new line for this: whoever keeps the shell also keeps the Nixpkgs source, without which the file can't be read offline. Lean itself is the same.

**Not tried:** copying the kept shell to another machine.

## 4. What changes in the guides

- `doc/GETTING-STARTED.md`: "On NixOS" names the shell, its size and the harmless message. It used to advise looking for a Nixpkgs revision with 4.36.0. The guide also named an old commit as its source. It now names the one that the replies were compared with.
- `doc/TUTORIAL.md`: one line that points to the exercise.

## 5. The exercise

[`REPAIRS.md`](../../scripts/lu8/REPAIRS.md) asks for buses with 49 and 57 seats.

- **Exact:** 200 people fill no buses to the last seat. "Exactly 4 more is enough (204)" settles 201 to 203 as well, but not 205, which fails again.
- **Undecided:** for 2,687 people the search for a repair stops at its own limit. One more or one less would do, as two plain questions show.

`session.py plans` confirms these numbers by trying all plans.

## 6. What is open

- **A first reader.** `scripts/lu7/READERS.md` has no entry. The changes for the tutorial that steps LU6 and LU7 prepared still wait for one.
- **A NixOS machine that isn't emulated**, and one that someone uses every day.
