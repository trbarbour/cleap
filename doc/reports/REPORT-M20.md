# Report: step M20 (read a requested sum of natural numbers)

24 December 2026 · brief: `doc/TASK-LEAN-PARALLEL-478.md`, M20 (PR 501) · base: b3d2053 (the fixed baseline) · reader and proofs: `Cleap/Bridge/M20Linear.lean` · clients: `M20Client.lean` · tests: `M20Tests.lean` · trace: `doc/trace/M20.md`

**A request for one value of a sum can be excluded as step M15 does it for a single unknown.** `pinnedSum` returns `a + b`, and its guards allow only 0. At 1 the table says "no rule applies" today. With the sum's equation, the multipliers `[1, 1, 0, 2]` exclude it.

- **The rows are exactly the request.** For total public inputs, natural numbers satisfy every row if and only if the value is a result (`request_iff`). So nothing is lost by going from the query to the rows.
- **One sum of the rows can still miss an exclusion.** `a + a = 1` has no solution, but one half solves it in fractions, so no multipliers refute it.
- **If this reader is adopted, the condition that step M18 proposed for exactness must ask it.** Today's "the equation isn't read" is no proof of a miss any more (section 4).

No rule, table, certificate, text or default is changed.

## 1. What is read (M20.1)

`R ::= name | 0 | R + 1 | R + R | let name := R; R`

A name is an unknown that the query binds first, a public input, or a `let`. The unknowns and the leading guards are passed as the library's `system` passes them. The reader accepts exactly this grammar (`read_iff`).

| Point | How it is handled |
| --- | --- |
| Repeated operands | Their coefficients are added: `a + a` has the coefficient 2 |
| Order | By position, the innermost unknown first, as in the guards' rows. The number of coefficients is in the type |
| Public inputs | Their numbers go into the constant. An input that isn't a number is a reason (`undefined_input`), where the old reader puts 0 |
| `let` | Read where the name is used. A part that can't be read and isn't used does no harm (`unused`). 24 shared doublings are read at once (`shared_names`) |

**Why `let` is in the grammar.** The brief names constants, unknowns and addition. The library already recognises sums of names (`sumView?`), and `valueCons` then drops every equation that isn't a difference. Lifting that filter would be enough for `a + b`. But `(a + b) + c`, and `a + (b + 2)` as well, are written by the translation as `let s := …; …`, which `sumView?` refuses (`three_sum`). Without `let` the grammar would stop at two names.

**Unsupported and inconsistent are two types.**

- `Unread` says why there is no equation: a choice, a test, another recursion, a projection, an unknown or a guard behind a leading guard, `monus`, another type, an undefined input, or a requested value that isn't a number. There are then no rows and no certificate (`unsupported`, `unsupported_none`). `either_zero` is such a request, and its value is a result.
- `Impossible` says why an equation that was read can't hold, whatever the guards are: the value is below the constant, or it misses the step of the coefficients. It excludes the value (`impossible?_excl`).

## 2. What is proved (M20.2)

For every query, environment, value and list of multipliers, unless a line says otherwise.

| Statement | Theorem |
| --- | --- |
| The total values of a result that is read are the number that its form says, and no other. This needs numbers for the names that are read | `read_value` |
| The two rows hold exactly where the form is the requested number | `rows?_iff` |
| Every derivation of a total value gives numbers that satisfy every row | `request_sol` |
| For total public inputs, the converse too | `request_iff` |
| An accepted list excludes the requested value, if that is total | `linearOk_excl` |
| Where numbers satisfy every row, or nothing is read, no list is accepted | `noSum_exact` |
| If numbers satisfy every row and the inputs are total, the value is a result | `noSum_result` |
| For total public inputs, the rows are the old ones where those exist, and every certificate of step M15 is one here | `rows?_old`, `linearOk_old` |

**An accepted list speaks of one request.** `linearOk` builds the rows from the environment, the term and the value each time, so a list from another request is only a proposal.

## 3. The controls (M20.3)

| Control | Result | In `M20Tests` |
| --- | --- | --- |
| `a + b` (`pinnedSum`) at 1 | excluded by `[1, 1, 0, 2]`, found by step M14's elimination | `sum_rows`, `sum_one`, `sum_found` |
| The same at 0, satisfiable | a result, and no list is accepted | `sum_zero` |
| The same list at 0, 2 and 3 | refused at 0; a proof at 2 and 3 | `changed_request` |
| The equation's rows exchanged; a negative multiplier; a wrong length | refused | `malformed` |
| `a + a` (`twice`), with `a ≤ 1` | 3 and 4 excluded by a sum; 0 and 2 are results | `twice_sums` |
| `a + a` at 1 | not a result, no sum can say so, `Impossible` does | `twice_odd` |
| `(a + b) + c` (`three`) at 0 | excluded | `three_sum`, `three_zero` |
| A constant 2, asked for 1, 2 and 3 | excluded, a result, excluded | `constant_result` |
| `a + k` (`shifted`), `k` public | at `k = 2` the value 6 is excluded; at `k = 4` it is a result and the list is refused | `public_input` |
| `a · a` by recursion, a choice, a predecessor, a late unknown, a late guard and others | each refused with its reason | `unsupported` |
| `pinned`, the single unknown of step M15 | the same rows and the same certificate | `old_control` |

`pinnedSum`, `twice`, `three` and `shifted` are queries made by the public commands. The other terms are written by hand.

## 4. What would change if the reader were adopted (M20.4)

**Exactness.** Four requests above have the reply "no rule applies" today and a certificate here (`unread_no_more`, `open_today`). That reply is right for today's certificates. If a value sum over these rows became one:

- `noSums` of step M18 would be wrong as it stands. Its first case, "the equation isn't read", holds of `pinnedSum` at 1. `noSum` here is the same condition with this reader.
- The unread forms of section 1 still have no certificate, so there "no rule applies" stays. For a sum it stays only where numbers satisfy every row. Those are results for total inputs, and the command shows them as such.
- `a + a` at 1 would become "no certificate found". Today it is "no rule applies". A check of the step (`Impossible.step`) would answer it, which would be another kind of certificate.

**The reader and `valueClash`.** `valueCons` also feeds the search for cycles and splits, which reads differences. I'd leave it as it is and give the sum its own rows. Since both agree where both read (`rows?_old`), the two can't contradict each other.

**Diagnostics.** The reply for `pinnedSum` has the line "the result is not read (a sum of numbers that reads one private unknown, or each of two once)". `Unread` is more precise. It could be shown as a note, as step M18 proposes. It must not be shown as a reason why the value is no result; `Impossible` may.

**Text.** A certificate's text needs no new form: it is a list of multipliers, the last two for "at most" and "at least". The line above would need new words, and pins with it.

## 5. Limits

- **Only guards that lead are read.** In `let s := a + b; guard; s` the guard comes after a `let` (`named`). `system` doesn't read it, so I refuse the result as well. Reading it needs a change to `system`, which this step doesn't own.
- **An unknown that is bound behind a guard** is refused for the same reason.
- **Differences and other operations on results** aren't in the grammar. All coefficients that it gives are 0 or more.
- **I have no measure of what this brings.** None of the 100,000 generated requests of step M15 has a sum as its result.
- **Finding the multipliers is not part of this step.** The tests use step M14's elimination with 500 rows and combinations, and take supplied lists.

## 6. Recommendation

1. **If the value sum is registered, build its rows with this reader.** The certificate keeps its form, and results with more than one unknown come along.
2. **Then use `noSum` of this module** for exactness.
3. **Leave the step of the coefficients for later.** I know only small examples made for it.

## 7. Acceptance and trust

| Brief | Evidence | Kind |
| --- | --- | --- |
| M20.1 | section 1; `read_iff` | theorem; eight unsupported forms as examples |
| M20.2 | section 2 | theorems for every request |
| M20.3 | section 3 | finite examples, checked in the kernel |
| M20.4 | section 4 | the four replies are checked; the rest is from reading the code |

**Differences from the brief:** the grammar also has `let`, for the reason in section 1. The converse of "every derivation supplies a solution" is an addition, and so is `Impossible`, which the brief asks for only as a distinction. No multiplier list is claimed to exist: `twice` at 1 is the smallest obstruction, and what can be said there is `impossible?_excl`.

**Trusted:** Lean's kernel. The examples use `decide +kernel`, never compiled code. Axioms are `propext` and `Quot.sound` at most, pinned in `M20Tests`. For the queries made by commands, that their source term says what was written is the trust of those commands, as before.

## 8. Checks

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, and the self-tests of the integration scripts, none of which this step touches.

**Shared files touched:** `Cleap/Bridge/AuditAllImports.lean` and `Audit/InventoryExamples.lean`, regenerated by `lake exe inventory --write`. New files beside them: entries and pins for the three modules, and `scripts/classical-free/M20.txt`.
