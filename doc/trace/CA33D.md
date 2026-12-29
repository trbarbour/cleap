# Step CA33D: an exact number from pairs and triples, for three classes of blocks (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33D (PR 1378), and Tim's request of 29 December, 00:10 UTC. Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`. Report `doc/reports/REPORT-CA33D.md`. New files only, under `agda/clients/CA33D/`, `agda/test/refused/CA33D/` and `agda/ca33d/`, with their lines in `agda/caf3/inventory/CA33D.tsv`. CA29D, CA31D, CA32E, CA32P, CA32R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Union + pairs = singles + triples, for three classes of members that are apart | `Fourth.exact`, `apart-three` | `Right.whole`; `the-number` |
| Known numbers from CA32R's ledger | `Classes.read`, with CA32P's `known` | `sound-after`, `union-is` |
| Zeros from certified pairs | `unproved` asks for a high number of 0; only questions across classes are read | `unproved-apart`, `partners-total`, `thirds-total` |
| Unknown if data are absent, and the missing entries | `lacking` | `last-triple`, `nothing-solved`; refused `MissingTriple` |
| The 14 + 13 + 13 planes, missing entries and extra solves | `run.py` | `recorded.txt`: 4,078, none missing, none extra |
| Refuse a class with an unproved overlap | `together` | `crossing`; refused `WrongClasses` |
| A fourfold common tuple catches an unsound extension | | `one-too-many`, `in-one-class`; refused `FourInOne` |
| A ledger paid in part keeps sound intervals | `closed-by` | `closed-inside`, `union-closed`, `still-safe` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33D/{Classes,Fourth,Right,Controls}` | Verified core | None |
| `clients/CA33D/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca33d/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA33D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A theorem for all families, with the exact condition.** What the newest member shares with the earlier ones is itself a family, and CA29D's theorem for pairs applies to it. So one induction gives the inequality, the equation and the converse. Rejected: a proof for three disjoint unions only, which says nothing of other families.

**The ledger is the only evidence that two members are apart.** A zero proved by position is in it already, and an empty pair that was solved is as good. Rejected: a certificate of its own for each class, which would be a second source for the same fact.

**The classes are an unchecked claim, and the verdict checks them.** So the theorem needs no premise about them. Rejected: a type of classes with proofs, which the caller would have to build.

**The verdict names what is wrong or lacking.** Rejected: `Maybe Nat`, which would make a wrong class look like a missing solve.

**Only questions across classes are read.** The others are 0 once the classes are accepted. Rejected: reading all 10,660 pairs and triples.

## Left open

Finding the classes. That a number stays one after more solves. A client that stops on this verdict is CA33R.
