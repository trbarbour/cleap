# Step CA20I: a request that says how much work it did (26 December)

Source: the brief CA20I in `doc/TASK-AGDA-CA20.md` (PR 691). Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Report `doc/reports/REPORT-CA20I.md`. New files only: `agda/clients/CA20I/`, `agda/test/refused/CA20I/`, `agda/ca20i/`, `agda/caf3/inventory/CA20I.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A private counted version of CA11J's list request | `Counting.more-counted`, `serve-counted` | `Exact.same-reply`, `same-replies`: without the number it is `more` and `serve` |
| R2. The number is CA19J's `used-by` | `Exact.same-count`, `same-total` | `Controls.early`, `only-failures`; the model in `run.py` |
| R3. The numbers add up over histories | `Exact.adds-up` | `Controls.divided`; divided requests on generated trees in `run.py` |
| R4. Actual transitions, no idle ones | `Exact.none-idle` | `Controls.no-more`; GHC's count and the rounds opened make the number reported |
| R5. Count and reply from one traversal, without the specification | `Counting.ask-counted` returns the rest of the quota | `run.py check`, part 4: 2,047 for both, either order, and each part alone |
| R6. No proof in the executable | `Counting` and `Program` import none | `run.py check`, part 3 |
| R7. Quota 0 and demand 0 | `Controls.zero-quota`, `zero-demand`, for every session | The model |
| R8. Early answer, later failures, the end | `Controls.early`, `only-failures`, `all-of-it`, `no-more`, `last-answer` | `WholeQuota` refused |
| R9. A request that ends as a round opens | `Controls.before-the-round`, `just-opened`, `open-now` | The model |
| R10. A history where adding quotas is wrong | `Controls.the-sum`, `by-count`, `by-quotas` | `AddedQuotas` refused |
| R11. A second walk is detected | `Program.second-walk`, `not-opaque`, `named` | `run.py check`, part 4, requires another count for each |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA20I/{Counting,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA20I/Program` | Executable support | `--safe --cubical-compatible` | Those of `CA10F.Program` and `CA10J.Program`, which it imports |
| `ca20i/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA20I/*` | Refused, outside both | The core's | None |

## Manual checks

`python3 agda/ca20i/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca20i/recorded/` has the measurements. No threshold for time or memory is in any check.

## Decisions, and what was rejected

**The rest of the quota, not a counter (R5).** The search has the rest at hand at every step. A counter also gives the right number, but it allocated more in each measured load, and held more live data in one long request.

**Opaque, and one record for the reply (R5).** This is CA11J's reason for `more`. A copy that isn't opaque runs the search four times.

**A theorem about idle steps (R4).** `used-by` comes from a specification whose steps may do nothing at the end of a search. Equality to it alone doesn't say that each step counted was one.

**The checkpoint as the use of the number.** CA19J asks for it. `noted` takes its two numbers from the replies.

**No change to CA11J (R1).** The brief wants a private version. The report recommends the addition.

## Left open

The compressed store. The search that can stop within the opening of a round.
