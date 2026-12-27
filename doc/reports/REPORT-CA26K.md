# Report: step CA26K (what a client must remember between two amounts of fuel)

26 December 2026 · Claude for Timothy Barbour · Brief: CA26K in `doc/TASK-AGDA-CA26.md` (PR 975) · Builds on [CA24G](REPORT-CA24G.md) and [CA13D](REPORT-CA13D.md) · Trace [`doc/trace/CA26K.md`](../trace/CA26K.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26K/`](../../agda/clients/CA26K), [`agda/test/refused/CA26K/`](../../agda/test/refused/CA26K), [`agda/ca26k/`](../../agda/ca26k)

## 1. Answer

**It depends on how the next reply is asked for.** The query is the generated `change`, `x + 2·y = t`. The client has some first part of the answers.

| The client says | It must remember | Theorem in `Remember` |
| --- | --- | --- |
| "Go on up to fuel 7", an absolute limit | the number of answers received | enough: `count-enough`; needed: `any-memory` |
| "Give me 2 more units", a grant | that number **and** the fuel so far, up to `b + c` | enough: `fuel-enough`; needed: `grant-memory` |

Both rows hold for every target, both bounds and every fuel. "Needed" means that any memory at all, of any type, from which the right replies can be computed, determines these numbers.

**The number says how to go on. It doesn't say that the client is right.** That takes the rows themselves (section 4).

## 2. Two states with the same number

`x + 2·y = 2` with bounds 2 and 1 has (2, 0) at price 2 and (0, 1) at price 3. After fuel 0 and after fuel 1 nothing has come.

| Fuel so far | Received | One more unit brings |
| --- | --- | --- |
| 0 | 0 | nothing, and the search is cut |
| 1 | 0 | (2, 0) |

So no rule can compute the reply from the query, the number and the grant (`Controls.number-and-grant`, for every rule). With an absolute limit the two states are the same state: limit 1 brings nothing and limit 2 brings (2, 0).

## 3. Why the number is enough with a limit

With more fuel the answers go on where they ended (`goes-on`). This uses CA24G's theorem that the answers are the front of one line.

**The invariant** is that the client has exactly a first part of what its fuel paid for (`Received f ds`). Then the reply is the answers under the new limit without the first `n`. Together with what was there it is the whole list (`count-enough`). The old fuel occurs in the invariant, and not in the reply.

The invariant holds again after a reply that is read whole (`read-all`), or in part (`read-part`).

**Read in part.** Under fuel 5, `x + 2·y = 4` with bounds 4 and 2 has three answers. A client that has read two gets the third next, at limit 5 or 6 (`Controls.rest`). The fuel alone isn't enough here: it can't tell what was read (`fuel-alone`).

**Only the status changes** from limit 5 to 6 in the same query: no new answer, and `exhausted` instead of `cut` (`status-only`). The status depends on the limit and the bounds, so nothing more needs to be kept for it.

**With grants,** two amounts of fuel up to `b + c` are told apart by the status of some grant, in every query (`fuel-needed`). From `b + c` on nothing changes, so a larger fuel can be stored as `b + c` (`full-same`).

## 4. To go on, and to check

| Question | What it takes |
| --- | --- |
| What comes next, for a client that kept the invariant? | the number |
| Did the client keep the invariant? | its rows and the old fuel: `valid`, exact by `valid-right` and `valid-all` |
| Can the number be refuted? | sometimes: more than there are under the limit is a mistake (`not-too-many`) |

**No test of the number, the old fuel and the limit is exact** (`number-is-no-check`). One client has (4, 0), another has lost it and holds (2, 1). Both say "1". The second one is then sent (2, 1) again, and never learns of (4, 0) (`twice`).

If the invariant holds, the number names the rows (`number-names-rows`). So a service that keeps the sessions itself needs no rows. A service that takes the number from outside must trust it, or be given more. This study doesn't treat digests or signatures.

## 5. Faulty rules

| Faulty rule | Refuted by | Passes for |
| --- | --- | --- |
| The number and the grant fix the reply | `number-and-grant`; refused `SameGrant` | one absolute limit |
| The old fuel is enough | `fuel-alone` | clients that read all |
| A plausible number is a right one | `number-is-no-check`; refused `LostRow` | the row that came first |

## 6. Limits

- Only `change`, whose answers are a front. For two coins of the same worth a new answer can come between two old ones, and then the invariant isn't kept.
- "Needed" is about what a memory determines. No size in bits is claimed.
- The reply here is defined by dropping rows from the whole list, which is a specification and no fast program. A fast program is the subject of CA25M, which isn't on the base and isn't used.
- Nothing was compiled or timed. The brief asks for none.

## 7. Recommendation

**Let the client send an absolute limit and the number of answers it has.** That is the smallest memory, and a request that is sent twice gives the same reply. If a client counts in grants, let it keep the sum. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(grep '^clients' agda/ca26k/roots.txt)`: both core modules pass.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its eight parts run in CI. Here only the audit, the two modules and the two refused files were run.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes, postulates or unresolved assumptions.
