# Step CA35E: a short reason why blocks have no tuple in common (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35E (PR 1507). Starting commit `7e6261fac493e606c37f0c6597398a549b8a5fa4` (PR 1505). Report `doc/reports/REPORT-CA35E.md`. New files only, under `agda/clients/CA35E/`, `agda/test/refused/CA35E/` and `agda/ca35e/`, with their lines in `agda/caf3/inventory/CA35E.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A short, checkable certificate for a contradictory cycle | `Cycle.Certificate`, `check` | `Right.check-sound`, `check-complete` |
| Fixed bits by a distinguished constant | `Cycle.Point`, whose `nothing` is 0 | Agda |
| Sound after CA27F's renaming, hidden names apart | `Right.nothing-shared`, `none-in-both`, about `CA27F.Union.joint` itself | Agda; `Controls.hidden-apart`, `through-hidden`; `HiddenNames` is refused |
| x = 0, x = y, y = z, z = 1 is refused | `Controls.in-one`, `refused-membership` | Agda, by `refl` |
| z = 0 permits a tuple, with identical proper counts | `Controls.permitted`, `same-proper` | Agda, by `refl` |
| Construction and checking against a full joint solve | Ways `f`, `c`, `n`, `s` of `Program` | `measured.txt` |
| A failed search licenses no claim | `Cycle.try`; `Right.try-right` speaks only of a certificate | `Controls.stopped`, `not-a-tuple`; `StoppedSearch` is refused |
| Coverage | All conditions of CA13H's language; every empty block has a certificate | `Right.always-found` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35E/{Cycle,Right,Controls}` | Verified core | None |
| `clients/CA35E/Program` | Executable support | `Char`, `String` for requests |
| `ca35e/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA35E/*` | Refused | None |

## Decisions, and what was rejected

**The certificate is a list of places, without directions.** The checker sees from the point where it stands which way a condition is taken. A list with directions would be longer and could say something wrong in one more way.

**The search is CA13H's store with walks.** A search through the graph would need its own proof that it finds every cycle. Here the store is the same (`same-store`), so CA13H's theorem gives this.

**Each kept walk is shortened when it is made.** Without this, the walks could double with each name.

**The last shortening is checked and not proved.** The closed walk may begin and end with the same condition. The search drops these and keeps the shorter walk if the checker accepts it, and the longer one otherwise.

## Left open

Shortest certificates, and a proof that none has more conditions than names and one.
