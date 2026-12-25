# Step CA17E: a certified reader for the stream of answers (25 December)

Source: `doc/TASK-AGDA-ROUNDS.md`, CA17E; `doc/REVIEW-AGDA-THROUGH-621.md`, which asks to credit PR 586 first and to fill only what is missing. Report `doc/reports/REPORT-CA17E.md`. Base `4a1da31a`.

## Requirements

| Requirement | Met by | Checked by |
| --- | --- | --- |
| CA13A's stream and CA10A's contract are used as they are | Imports of `Certified` | The diff |
| The reader in a private client, the proofs that reach the search in another module | `Reader`; `Boundary`, `Certified` | The module lists of `agda/caf2/run.sh roots` |
| A consuming fold with terminal evidence | `CA11J.Streams.fold` (PR 586); `Reader.read` with `read-is`, `read-keeps` | The core's mode |
| A prefix reader | `Reader.read`; `take` (CA13A) | `nothing-asked`, `exactly-three`, `one-more-place` |
| A source derivation for each delivered position, injective | `derived`, `derived-once` | `two-ways`; `SameWay` refused |
| A partial reading as part of the certified whole | `place`, `place-index`, `place-once`, `in-engine-keeps`, `in-finished-keeps` | The core's mode |
| At a seen end, a bounded cut apart from exhaustion | `all-paid` against `all-derived` | `CutIsWhole` refused |
| The exact extra hypothesis for covering every derivation | `covers`, `covered` | `told-cut`, `nothing-more` |
| Zero requested, exactly k, k + 1, duplicates, a left cut with a success on the right | `Controls` | `refl`; `StatusAtLast` refused |
| A reader that holds the stream against one that drops cells | `Demands`, `ca17e/reading.py` | Output compared with an account without a search |
| Which imports the reader needs, and why | Report, section 6 | `agda/caf2/run.sh roots` |
| CA16A's walk and shared interfaces untouched | No file of theirs is changed | The diff |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `agda/clients/CA17E/{Reader,Boundary,Certified,Controls}` | Verified core | None |
| `agda/clients/CA17E/Demands` | Executable support | `Agda.Builtin.Strict`, also through `CA13A.Demands` |
| `agda/ca17e/Main.agda` | Driver, outside the study's check | One postulate, for input and output |
| `agda/test/refused/CA17E/*` | Refused | None |

## Decisions, and what was rejected

**The theorems are stated about `take`, not about a new type.** So they serve today's interface. The reader follows by `read-is`.

**The boundary is proved without a search.** It is a fact about streams, so its module names no program, store or fuel.

**Coverage after a cut is stated with prices** (CA11E), as in CA13C. Without them a cut would allow no conclusion at all, although the client has everything that the fuel pays for.

**The reader doesn't return the rest of the stream.** Then a client could go on reading. But whoever holds that rest from the start holds every answer, which is the mistake that the measurement shows.

**No change of `take`.** I had expected it to hold its list. The measurement says otherwise.

## Left open

A module for the stream's type alone. Promises about memory in unoptimised builds.
