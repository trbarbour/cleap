# Report: step LU7 (a second desk session)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1258.md`, LU7 · base: main 3175c06d (the round's base be9e3a71 and PR 1313, which is Agda only), Lean 4.36.0 · trace: `doc/trace/LU7.md`

**[`scripts/lu7/TRY.md`](../../scripts/lu7/TRY.md) can be given to a reader now**, after the first desk session or without it. All 19 printed replies are what Lean says. It has an exercise with [answers apart](../../scripts/lu7/ANSWERS.md), a [log for real readers](../../scripts/lu7/READERS.md), and a shell for NixOS.

**No person has tried it.** No live guide, command or default changes.

## 1. What a reader sees

- **A total in two ways.** `named` has the rule `atom!(aMon + aTue + bMon + bTue = total)`. `direct` has the sum as its result. Both find the same plan with 9 hours in all. The direct question has the shorter reason when a value is excluded.
- **One number changes, and the reply with it.** Monday needs 5 hours: a plan with 9 in all. It needs 6: 9 is excluded, and 10 works. It needs 9: no plan.
- **The open reply is a real one.** "Any result" of a direct sum of more than two numbers is `undecided` in today's command, although there is a plan. The named total answers it. So the reader sees that an open reply isn't a no, and what to do about it.
- **An excluded value can say more.** Where the list of conflicting rules leaves out the requested value, the rules conflict by themselves, so no other value works either. No guide said so.
- **A grouping mistake.** "Ben comes on one day only" is written without the outer brackets. Lean warns by itself. The query's "plan" is that nobody works.

**If step M154's proposal is adopted** (Tim decides), the direct "any result" gets an answer, and this reply and one of the exercise's have to change. `check.py replies` will say so. "Which of the two should you write?" changes too.

## 2. How it is checked

- `check.py replies` runs all blocks in the printed order in one shell and looks for each printed reply, in its order, after the block that it follows. It takes 29 s. Control: a total changed from 9 to 8 is reported.
- `check.py plans` answers the 11 questions without Lean, by trying all plans up to 9 hours a day, and all bakings that the oven has places for.
- `check.py patch` makes the change to `doc/TUTORIAL.md`, as a section before "Where to go next" with the next free number. It applies to main. As in step LU6 the patch is made from `TRY.md` and isn't kept in git. It waits for a reader.

## 3. NixOS: what was tried

**No NixOS machine was at hand.** Tried instead, with Nix 2.35.4 in an Ubuntu container: the whole session from a fresh clone, in a root directory with nothing but `/nix`, `/bin/sh`, `/proc`, `/dev`, `/tmp` and the network's certificates. The tools came from `scripts/lu7/shell.nix` only. Clone 3 s, build 289 s on four cores, all blocks 28 s, all 19 replies as printed.

- **The official release doesn't start there** ("required file not found"), as on NixOS, since its programs name a loader in `/lib64`. `shell.nix` fetches the same release by its hash and changes that one path in `lean` and `lake`. Entering it for the first time took 41 s here. It refuses to open if `lean-toolchain` names another version.
- **Nixpkgs has no ready 4.36.0 that I found.** The branch nixos-26.11 has 4.35.0. The 18 builds of the unstable branches that I looked at have 4.35.0 up to pre1144857 and 4.37.1 from pre1145073. So the advice in the first session to find a fitting revision may not lead anywhere now.
- **Elan from Nixpkgs is untested.** It installs, but this container's network refuses the server that it takes Lean from.

## 4. Readers

`READERS.md` has no entry yet. It asks for no name, says that an unfinished session is useful, and keeps people's runs apart from Claude's. It serves both desk sessions.

**Next:** a first reader for either session. If `shell.nix` works on a real NixOS machine, the first session's paragraph on NixOS could name it.
