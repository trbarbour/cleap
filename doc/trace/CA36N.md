# Step CA36N: one form checked in one pass over the references (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36N (PR 1571), and Tim's request of 30 December, 19:38 UTC. Starting commit `001d878051e87f7514eb0b44309bd2989dde4260`. Report `doc/reports/REPORT-CA36N.md`. New files only, under `agda/clients/CA36N/`, `agda/test/refused/CA36N/` and `agda/ca36n/`, with their lines in `agda/caf3/inventory/CA36N.tsv`. CA34T's reader and format, CA35T, shared modules, the generator, `check.sh`, CI and the pin are unchanged. Version 3 stays private.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Check bounds | `bounds`, `if-next` | `form-right`; `no-place`, `both`; refused `NowhereComesFirst` |
| Uniqueness of places | `enter` | `enter-right`, `new-different`; `double`; refused `TwiceIsNoForm` |
| First use | `if-earlier`, `if-next` | `form-right`; `other-order` |
| Absence of unused entries | The end of `walk` | `form-right`; `unused`; refused `UnusedIsNoForm` |
| Without writing a second text | `strictly-once` has no call of `encode` | `recorded.txt`: only the decoder's own check of the spelling is left |
| The same decisions and refusal priority as CA35T's strict reader | `answered`, `if-fit` | `same-as-strict`, for every text and every request |
| Malformed input unchanged by normalisation | | `same-as-strict`, `unchanged`; `recorded.txt` |
| Indexed and scan costs | `How` | `same-form`; `recorded.txt`, `times.txt` |
| Distinct places, many repeats, a bad final reference, early refusal | `run.py` | `recorded.txt`, `times.txt` |
| Slow closed proofs in a module that no other step imports | `Controls` | A changed result in a copy is refused |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36N/{OnePass,Right,Controls}` | Verified core | None |
| `clients/CA36N/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca36n/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA36N/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The places are walked beside the references.** In the one form the next new number is always the next place in the list. So no place is looked up by its number, and unused places are those that are left in the end. Rejected: a table of the first use of each place, compared with the order afterwards.

**After the first fault the pass goes on, for the bounds only.** CA35T refuses a reference to no place before it refuses the form. Rejected: to stop at the first fault. It would be faster for a bad text, but a client would see another refusal.

**The pass has three answers (`Form`),** and one statement says what each means (`Says`). At most one of them can be right (`says-one`), so that the index and the list agree follows without comparing how they work.

**CA35N's key and CA11C's trie** as the index. CA35N and CA35T have proved that equal keys are equal places. Rejected: keys of bits for the numbers alone. The same place can have several numbers, and that is what must be found.

**A list as the second way.** It needs no key and is a dozen lines. The brief asks for the comparison.

**The reply is made as before,** by CA34T's `resolved`. Rejected: taking the replies from the pass. A repeat needs the earlier reply by its number anyway.

## Left open

Steps to a place for the reply stay quadratic, as in CA34T.
