# Step CA34L: shared paths and shared places (29 December)

Source: `doc/TASK-AGDA-CA34.md` (PR 1439), CA34L. Report `doc/reports/REPORT-CA34L.md`. Base `792233c37b65f754441c27bf58c994f6867b4e09`, which has CA33S. New files only, under `agda/clients/CA34L/`, `agda/test/refused/CA34L/` and `agda/ca34l/`, and the step's own `agda/caf3/inventory/CA34L.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Normalise unused branches under a fixed request | `normal`, `tidied` | `normal-same`, `normal-again`, `step-normal` |
| Prove lookup preservation | `as-written` | `normal-same` for one index, `as-in-CA31L` for any history |
| Compare the common releasable places with the existing rule | `all-give`, `old-then-same` | `none-in-vain`; the counts in `recorded.txt` |
| One of the reported disagreement histories | `two-names` | `freed`; `TwoNames` |
| A version replacement | `near`, `far` | `stops-then-leads`, `asked-again`; `OldForm` |
| A case where normalisation costs more than it saves | `in-vain`, `walk` | `walked-for-nothing`; `recorded.txt`, `times.txt` |
| Never clear a place a sibling still needs | `only-all-give` | `none-needed`; `AllZeros` |
| Independent model, compiled output, matched demand, times | `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| Smallest negative control and a passing neighbour | `Controls` | the three refused files, each with its neighbour |

## Audit of the roots

`CA34L.Normal`, `CA34L.Tidy`, `CA34L.Kept` and `CA34L.Controls`, each at `clients/CA34L/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA34L.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca34l/Main.agda` is the driver, with one postulate for input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA34L/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Ways in normal form, not sets of places.** With sets the common part is an intersection, which is plainly right. But each wish would hold as many entries as places it gives up, and CA33S's map, rule and proofs would be done again. `all-give` and `only-all-give` show that normal ways lose nothing. The account in `run.py` uses the sets, so the two are compared.

**The command is rewritten, not the pool.** A pool of its own that stores normal ways was weighed. Rewriting the way before CA33S's pool sees it makes each history one of that pool, and its theorems hold as they stand.

**The form is made with the wish, not when a version is settled.** At the settling, each clear would write all wishes again. With the wish it is written once, and it holds as long as the wish, since the index of a version never changes. Compiled, it is worked out when it is first needed.

**An undrawn key gives 0.** Leaving the bit out was rejected: the way would no longer have one bit for each open key, which `dropped` needs.

**A way beyond what was read ends in one 0.** The empty rest would be wrong: it names all that lies there. The index would drop the same places, but forget the paths that it holds ready, so `normal-same` would fail.

**Places are named by their normal ways** (`has`). A theorem about places then needs no choice between two names.

**The theorem after every command is about places.** CA33S's `nothing-left-over` is about the part its rule finds. `none-in-vain` follows from it, once each wish is known to stay in normal form for every session with its version.

## Left open

Forcing the form when the wish is made, which would save its 135 bytes and cost each clear a walk. The common part in each node of the map of wishes, as CA33S left it.
