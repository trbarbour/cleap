# Report: step CA34L (shared paths and shared places)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34L in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33L](REPORT-CA33L.md) and [CA33S](REPORT-CA33S.md) · Trace [`doc/trace/CA34L.md`](../trace/CA34L.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34L/`](../../agda/clients/CA34L), [`agda/test/refused/CA34L/`](../../agda/test/refused/CA34L), [`agda/ca34l/`](../../agda/ca34l)

## 1. Answer

**The gap can be closed without a new representation.** A remembered clear names a part of an index by the way of bits that leads to it. Where no path has drawn a key, one index serves both bits, so one place has two names, and CA33S calls them apart. If each wish is written in one normal form, with 0 at such a key, then equal parts have equal names. CA33S's rule for ways then finds exactly the places that all sessions give up.

| Proved for any history | Name |
| --- | --- |
| Every lookup, fork, opening and refusal tells what it told before, at any two budgets | `as-in-CA31L` |
| **After every command: if all sessions with a version give up a place, it is gone** | `none-in-vain` |
| **When places are given back, each session with the version gives up each of them** | `none-needed` |
| The budget holds, and there are no more wishes than sessions | `charge-within`, `wishes-few` |

CA33S proves the second line only for the part that its rule finds common. Here it is about the places themselves.

**The gap, measured.** In 8,540 random histories CA33S found 330 times that all sessions wished and their ways lay apart. In 49 of these, 15 percent, they had places in common, 79 in all. That is little room: added up over all commands, normal ways charge 94,613 places and CA33S 94,729.

**What it costs.** The normal form is worked out only when no session keeps the version, so clears that a sibling blocks cost no more time than before. A wish that stays takes about 135 bytes more. The worst history takes twice as long: two sessions give back one place in each round, and read it again at once.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`normal` walks from the root of the index along the bits of the way:

| At | The way goes on with |
| --- | --- |
| A key that no path has drawn (`same`) | 0 |
| A key that some path has drawn (`split`) | The bit as it was asked |
| What was not read, or the end | One 0, and it stops. Nothing lies there to give back |

**The pool is CA33S's.** `tidied` rewrites the way in a clear for the index that its session has, and hands the command on. So a history with normal ways is a history of CA33S's pool, for other commands (`as-written`), and CA33S's theorems need no second proof.

**When a version is replaced.** A wish is about one version, whose index never changes. A lookup that adds places and a clear that takes some make a new version, and the wishes about the old one end. So a normal form can't grow stale. This matters, because the form of a way can change with the index: a way into a side that wasn't read stops there, and once a lookup has read that side, it leads on.

## 3. What is proved

For one index, whatever was asked before (`Normal`):

| Statement | Name |
| --- | --- |
| **The normal way drops the same index,** not only the same places | `normal-same` |
| Writing it twice changes nothing | `normal-again` |
| A place goes if and only if the normal way leads to it or above it. None is new, and the count falls | `goes`, `only-goes`, `none-new`, `counts-less` |
| What goes with a common part is given up by each. This holds for ways as asked too, so CA33S was safe | `only-all-give` |
| **If each of several normal ways gives up a place, they have a common part, and the place goes with it** | `all-give` |
| **Where the ways as asked have a common part, the normal ways have the same one.** So the two rules differ only where the old one finds nothing | `old-then-same` |
| The walk passes at most as many places as the way has bits, and as there are keys | `walk-short`, `walk-low` |

For any requests, fuels and earlier decisions, any slots and budget, and any history (`Kept`): the four lines in section 1, and that each wish stays in normal form for every index with its version (`step-normal`).

No conjecture of this step failed. One tempting claim is false and isn't made: that normal ways never charge more. In 7 of the 8,540 histories they charge more after some command, since room that is free earlier can go to a longer index. CA33L found the same for its wishes.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| **A disagreement of CA33S.** Two sessions give up one place, one of them under 0 and the other under 1 | One place is left, where CA33S keeps two | `freed` |
| The same, with lookups after it | The same words as CA33S | `lookups-kept` |
| The neighbour: a path has drawn the key | Nothing goes, by both rules | `truly-apart` |
| **A version is replaced.** The way 0, 1 before and after the side 0 was read | It becomes 0, 0 and then 0, 1. The wish ends between them | `stops-then-leads`, `asked-again` |
| **It costs more than it saves.** Three clears while the sibling keeps the index | A walk of two places each, if it is made, and the charges of CA33S | `walked-for-nothing` |

**Wrong ways,** each with a passing neighbour that Agda accepts:

| Wrong | Refuted by |
| --- | --- |
| 0 at every key, also where a path has drawn it | `at-drawn-keys`, `AllZeros`: two places go that a sibling still needs |
| The form from before the version was replaced | `after-replacement`, `still-needed`, `OldForm`: one place goes that its session didn't give up |
| Ways compared as they were asked | `TwoNames`: a place stays that nobody wants |

**Tested by hand, not in CI.** Thirteen faults were put into copies of `Normal` and `Tidy`, and Agda refused the proofs each time: at an undrawn key the bit is kept, is 1, or is left out; at a drawn key 0 for 1, or the other side; an unread side or the end that gives the empty way; a decided key that takes a bit; the whole index that becomes a side; a way that isn't rewritten, or is for another session's index; a clear that becomes a whole clear, or goes to another session.

## 5. Compiled

**8,540 histories with 204,960 commands agree** with an account in Python that shares no code with the program. For the new rule it intersects sets of places and compares no ways. For CA33S's rule it compares ways. Compared after each command are what is told, the charge, each session's family, entry and places, each wish with its way, each version with how many have it and how many wish, and how many places the walk passes. 6,202 clears had another way in normal form. If 0 is written at every key, the sessions are others in 408 histories.

| When all sessions with a version wish | CA33S | Normal form |
| --- | ---: | ---: |
| Places are given back | 2,364 | 2,384 |
| Nothing would be given back | 2,908 | 3,186 |
| The ways lie apart, and so do the places | 281 | |
| The ways lie apart, though they share places | **49** | |

**Larger histories.** Four keys are drawn, and the keys before them by no path. Counts are nodes met by the walk, and by the search for the common part. Times are medians of seven rounds after a warm-up, interleaved, with a new process for each history and replies only.

| Keys, sessions | History | Walk | Common part, CA33S | Common part, normal | CA33S | Normal |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 8, 2 | **All ask for one place under two names, then a lookup; 1,024 rounds** | 16,384 | 10,235 | 5,120 | **17 ms** | **34 ms** |
| 8, 32 | The same, 64 rounds | 16,384 | 131,105 | 4,160 | 18 ms | 18 ms |
| 8, 256 | The same, 8 rounds | 16,384 | 919,809 | 4,104 | **46 ms** | **16 ms** |
| 48, 256 | The same, 8 rounds | 98,304 | 919,809 | 4,104 | **221 ms** | **67 ms** |
| 8, 4,096 | The same, 1 round | 32,768 | 8,193 | 8,193 | 55 ms | 75 ms |
| 8, 256 | 2,048 clears, a sibling keeps the index | 0 | 0 | 0 | 13 ms | 13 ms |
| 48, 256 | The same | 0 | 0 | 0 | 55 ms | 49 ms |
| 48, 256 | All ask, half for the other side of a drawn key, and 2,048 more | **105,552** | 1,051,137 | 1,051,137 | 249 ms | 252 ms |
| 48, 256 | Many families, each clears its last place | 12,288 | 3,860 | 3,860 | 100 ms | 98 ms |

- **It saves most where many ask.** Once CA33S has all wishes and they lie apart, every further clear looks at all of them, in vain. In normal form the place goes, and the wishes with it.
- **It costs more than it saves** in three of these histories. With two sessions one place of eight is given back in each round and read again at once. With 4,096 sessions one walk for each saves one place in all. And where the parts lie apart in truth, 105,552 steps save nothing, though that can't be seen in the time.
- Many of the ranges overlap. Only differences as large as those in bold should be read as such.
- With 4,096 sessions and parts that lie truly apart, the normal way took 540 ms and CA33S 968, with equal counts and allocation. I haven't found out why. It may be where the lists lie in memory, and nothing here rests on it.

**Memory.** All but one session ask for the last place, and that one keeps the index and makes 2,048 lookups. The wishes stay, and their normal forms are never needed:

| Keys | Wishes that stay | Live, CA33S | Live, normal | More for each wish |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 255 | 251 KB | 285 KB | 135 bytes |
| 8 | 4,095 | 2,776 KB | 3,348 KB | 140 bytes |
| 48 | 255 | 786 KB | 820 KB | 133 bytes |

A wish then holds the way as it was asked and what is needed to rewrite it. Live data are the median of nine collections near the end of the lookups, with `-G1 -A64k -F0.1`. The largest live data of a whole run are the same for both, at most 9.8 MB. Starting and stopping alone take 0.7 ms. No run was stopped. Everything is in [`times.txt`](../../agda/ca34l/times.txt), [`recorded.txt`](../../agda/ca34l/recorded.txt) and [`raw.csv`](../../agda/ca34l/raw.csv).

## 6. Limits

- **A lazy form is a matter of compiled code.** That a blocked clear doesn't walk was counted, not proved. In a strict language each clear would walk once, by `walk-short` at most as many steps as its way has bits.
- `none-needed` is about one settling, for every sound state. It says who gives up what goes, in the list of sessions that CA33S's map is proved equal to.
- CA33S's other limits stay. Each clear walks through all wishes if they lie apart in truth, and the rest of a larger wish is lost when a common part goes.
- The random histories have four keys and short ways. How often real queries carry a key that no path draws isn't known.
- Counts, times and memory are measured, not proved.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34l/run.py check'`, and `measure 7 agda/ca34l/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca34l/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca34l/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 792233c37b65f754441c27bf58c994f6867b4e09` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output. There are no unresolved assumptions.

## 8. Recommendation

1. **Don't introduce sets of places.** Normal ways have the same common part, and need one function and one rewritten command.
2. **Use normal ways where requests can have keys that no path draws and many sessions share an index.** Elsewhere CA33S as it is loses little.

No decision of Tim's is needed for this step to land.
