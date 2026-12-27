# Report: step CA26M (predict from the source whether records serve twice)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA26.md` (PR 975), CA26M · Trace [`doc/trace/CA26M.md`](../trace/CA26M.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26M/`](../../agda/clients/CA26M), [`agda/test/refused/CA26M/`](../../agda/test/refused/CA26M), [`agda/ca26m/`](../../agda/ca26m)

## 1. Answer

**Yes, for one shape of program.** `forecast` reads the source term of a pair. It says `shared-first` if the first field first uses up the draws of one variable and only then draws on its own. Then CA24N's scoped product makes at most one record for each way through that variable's draws, however many successes the first field has. This is proved for every program that translates the term, for all fuel and all decisions of the caller (`foreseen`, `foreseen-records`).

**Shared keys alone don't tell.** CA21N's check says "a key is shared" of all four programs below. `early` and `late` even have the same second field and the same draws in the first. Only the order differs.

| Program, for 12 with enough fuel | Criterion | Ways through the shared draws | Records made | Successes of the first field |
| --- | --- | ---: | ---: | ---: |
| `captured`: both fields draw up to one drawn number | shared first | 13 | 13 | 91 |
| `early`: `x + upTo n`, and then `upTo x` | shared first | 13 | 13 | 169 |
| `late`: `upTo n + x`, and then `upTo x` | unknown | 13 | 169 | 169 |
| `triangle`: `x`, and then `upTo x` | shared only | 13 | 13 | 13 |

**In time, ms for one request, all answers:**

| Program | Criterion | Ordinary search | Records in scope |
| --- | --- | ---: | ---: |
| `captured 40` | shared first | 126 | 22 |
| `early 25` | shared first | 37 | 8 |
| `loose 40` | shared first, with no draws to share | 173 | 11 |
| `late 25` | unknown | 32 | 30 |
| `triangle 60` | shared only | 17 | 40 |

**The classification costs 0.7 to 2 microseconds** for a program, CA21N's check included. It reads the term and searches nothing.

**It's careful.** It says `unknown` of `under-suc`, whose records serve just as often as those of `captured`.

## 2. The criterion

For each expression, and with what the caller says of the variables, `Order` works out three things:

| Asked of a value | Answer |
| --- | --- |
| Whose keys can it hold? | none, only those of the field's own draws, or any |
| Is it *flat*? Nothing but choices and failures stands before its numbers | yes or not known |
| Is there a variable whose draws all come before the others? | that variable, or none is known |

**The rule that matters is the one for recursion.** A recursion on a value passes that value's choices on, with their keys, before it does anything else. So if it runs on `x` and its other parts read no foreign key, all of `x`'s draws come first. `upTo x` and `x + upTo n` are of this kind. In `upTo n + x` the other part reads `x`, so nothing is said.

**At the pair,** a flat variable leads itself. The first field gets

- `shared-first`, if a variable leads it and it can draw on its own,
- `shared-only`, if a variable leads it and it can't, and
- `unknown` otherwise.

`loose`, whose fields share nothing, is `shared-first` with a leader that has no draws. The bound is then one record, which is right.

## 3. What it predicts

**The bound.** `records` counts the records of CA24N's scoped product: a new one begins at each decision on a noted key, and it's made when a success uses it. For any set of noted keys that holds only keys of the second field:

| Statement | Name |
| --- | --- |
| Records are at most the ways through the leader's draws that the fuel allows | `few-records`, `foreseen-records` |
| So if there are more successes than such ways, a record serves twice | `reused`, `foreseen-reuse` |
| If two successes lie below one way, within the fuel that is left there, there are fewer records than successes | `Twice`, `two-below` |
| There are never more records than successes | `at-most-each` |

**The fuel.** The two successes have to be paid for after the shared draws. In `captured n`, for every `n` from 1, the first shared way costs one unit and two successes below it two more. So with three units or more some record serves twice (`captured-reuse`). With two units, `captured 2` has two successes and two records (`two-units`).

**The environment.** The caller has to say truly which variables are flat. A plain number is, and so is what `upTo` makes of one. If a caller calls `suc (upTo 2)` flat, the bound would be one record, and there are six (`word-needed`).

**The other way round.** If the first field is a flat number and the second begins with all of that number's draws, each success makes a record of its own (`each-its-own`). This holds for `triangle n` for every `n`, all fuel and all decisions (`triangle-no-reuse`).

**The theorem doesn't count the compiled program's records.** `records` follows CA24N's `scoped` clause by clause. That the two agree was seen in the compiled product, where I counted how often `record-of` ran: 42 cases, all equal.

## 4. Measurements

**Records in the compiled product,** counted with GHC's `-fhpc`. "Ways" are those through the shared draws that the fuel allows.

| Program | Fuel 2, for 2: ways / records / successes | Fuel 3, for 2 | Fuel 8, for 12 | Enough, for 12 |
| --- | --- | --- | --- | --- |
| `captured` | 3 / 2 / 2 | 3 / 3 / 6 | 8 / 7 / 28 | 13 / 13 / 91 |
| `early` | 3 / 1 / 1 | 3 / 3 / 5 | 8 / 7 / 28 | 13 / 13 / 169 |
| `loose` | 1 / 1 / 3 | 1 / 1 / 3 | 1 / 1 / 8 | 1 / 1 / 13 |
| `triangle` | 3 / 3 / 3 | 3 / 3 / 3 | 8 / 8 / 8 | 13 / 13 / 13 |
| `late` | 3 / 1 / 1 | 3 / 5 / 5 | 8 / 28 / 28 | 13 / 169 / 169 |
| `under-suc` | 3 / 2 / 2 | 3 / 3 / 6 | 8 / 7 / 28 | 13 / 13 / 91 |
| `not-at-front` | 3 / 1 / 1 | 3 / 5 / 5 | 8 / 13 / 28 | 13 / 26 / 104 |

**Time.** Medians of seven interleaved rounds after a warm-up, 28 requests, ms for one request. I took off about 4 ms for the program's start. `recorded/` has ranges, allocation and every sample.

| Program | Search | Records in scope | Criterion and CA21N's check, µs |
| --- | ---: | ---: | ---: |
| `captured 40` | 126 | 22 | 0.9 |
| `early 25` | 37 | 8 | 2.0 |
| `loose 40` | 173 | 11 | 0.8 |
| `under-suc 40` | 129 | 26 | 0.7 |
| `not-at-front 25` | 22 | 8 | 1.1 |
| `late 25` | 32 | 30 | 1.4 |
| `triangle 60` | 17 | 40 | 0.7 |

- **The classification is charged separately** and isn't in the other columns. It was asked 200,000 times in one run, with an environment that changes from one time to the next, so that nothing could be kept.
- **A record that serves once isn't always a loss.** `late` takes the same time either way, and `triangle` more than twice as long. The criterion predicts records and not time.
- **The spread is up to a third** around the medians, and more for the criterion on `late`.

## 5. Controls

**Closed cases by `refl`** with counts written by hand, for all seven programs, two and three units of fuel, and an environment that breaks its word.

**Four refused files,** each with an accepted twin: `LateIsForeseen`, `TriangleReuses`, `NoWord`, `TwoUnitsAreEnough`.

**The compiled program** agreed with an account in Python on 3,066 requests, 26 of them with results written by hand. The account lists ways and joins them, and doesn't search. It also looks at the order of the draws in each way, for numbers up to 6: wherever the criterion speaks, the shared ones do come first.

**Four wrong criteria,** all noticed:

| Wrong | Requests that differ |
| --- | ---: |
| the rest of a recursion may read shared keys | 4 |
| a number is flat with choices under a constructor | 4 |
| no difference is made whether the first field draws on its own | 4 |
| every variable leads itself, flat or not | 13 |

The numbers are small because only 40 or so requests ask for the criterion.

## 6. Limits

- **It promises no reuse from the term alone.** `shared-first` gives an upper bound on records. That two successes lie below one way also depends on the number and the fuel. `captured 0` has one success and one record.
- **`unknown` says nothing.** Draws under a constructor (`under-suc`), a first field that starts with a choice of its own (`not-at-front`), and a leader found only inside the field are refused, though the first two do reuse some records.
- **One leader.** If a field first uses up `x` and then `y`, both shared, nothing is said.
- **Pairs only,** and only pairs that stand below bindings and calls, as in CA21N.
- **The number of records isn't their size,** and not the time.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Ask the criterion after CA21N's check has said no.** If it says `shared-first`, use records in scope. If it says `shared-only`, use the ordinary search. This isn't built here, as the brief asks to leave the dispatch alone.
2. **Leave `unknown` to the default.** In the two cases here with reuse, records won, and in `late` they were no slower than the search.
3. **Draws under a constructor would be the next extension.** The tree of a value under `suc` has the same choices, so the bound should hold there too.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26m/run.py check'`, and `measure 7 raw.csv`, `count`, `fault`. Each takes two to six minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca26m/roots.txt)`. Inventory: `agda/caf3/inventory/CA26M.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
