# Step M99: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-867.md`, M99. Tree: a5558f9c with `Cleap/Bridge/M99Keep.lean`. When this was written `Kept.reuse` had run on the systems of `M99Tests` only.

**The questions:** a system without a solution is changed step by step, and after each step somebody asks for evidence again. How often does the last exclusion do? Is it better to keep the whole system or only the
rows that the derivation names? What do lookup and validation cost, next to a new search and a new check?

## The streams

They start with the requests of step M70's five sets that step M46's finder excludes on the original rows, with 1,000 simplex steps. The others are left out. Each request gives two streams, from a fixed seed (99):

| Kind | Steps, one of each class, in an order from the seed |
| --- | --- |
| `strong` | `new`, `double`, `order`, `tighter`. The system never gets a new solution |
| `mixed` | these, `delete`, `looser`, `input` |

| Class | The change |
| --- | --- |
| `new` | a row of some request of the set with as many unknowns, put in anywhere |
| `double` | a row of the system, put in anywhere again |
| `order` | all rows in another order |
| `tighter`, `looser` | a constant 1 or 2 larger, or smaller |
| `delete` | a row goes, whether it is needed or not |
| `input` | a public number in two guards: one constant gets larger by 1 or 2 and another one smaller by as much |

The classes are equally frequent because I chose them so. So the results are given for each class.

## The ways

| Way | After each step |
| --- | --- |
| `search` | step M46's finder. If it excludes, its derivation is checked |
| `whole` | `Kept.reuse` with all rows of the last exclusion |
| `small` | `Kept.reuse` with the rows that the derivation names (`Kept.narrow`) |
| `map` | the map of `small` is carried through the edits (`step`), and then compared with the rows (`fits`). No derivation is made |
| `look` | the rows of `small` are looked up (`places`), and compared (`fits`). No derivation is made |

Where a way fails, the finder is asked, and what it excludes is kept from then on. If it excludes nothing, the old exclusion stays, as a later step can make it usable again. `map` and `look` use what `small` keeps.
A map that is lost is looked up again when `small` succeeds.

## The measures

1. **Checked at every step, or the run ends:** what `reuse` returns is accepted; `small` succeeds where `whole` does, and where a map fits; there is never a point where a way succeeds; `look` fits where `map` does.
2. For each class: steps, those that the finder excludes, and those where each way succeeds.
3. Time of the compiled code for each way, and of the finder and the check of its derivation.
4. For the first 200 streams of each file, where `small` succeeds with a map that fits and the finder excludes as well: the kernel's time on a theorem with the rows as literals, for the finder's derivation, for the
   carried one, and for the comparison of the map (`mapped`).

Median of three runs, the second with the ways in the other order.

**The rule:** `small` is recommended over `whole` if it succeeds at least as often in every class and takes no more time in total. Reuse is recommended if lookup, validation and the searches after its failures take less
time in total than searching and checking at each step, in both kinds.

## Added after the first run

The first run ended at the check that `small` succeeds where `whole` does. That was my mistake in the protocol: after a deletion `whole` keeps a new exclusion while `small` still has the old one, and then either can
succeed alone. The check is now made only where both come from the same exclusion. The counts in measure 2 show the rest. Nothing else was changed.

The review of the pull request found that `input` changed a single constant where the two draws gave the same row, in about a fifth of the streams. The second row is now always another one, unless the system has only one.
The streams were drawn and measured again. The report has the new numbers.
