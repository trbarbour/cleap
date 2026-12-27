# Step CA30T: choosing between single and batch selection (27 December)

Source: `doc/TASK-AGDA-CA30.md` (PR 1202), CA30T. Report `doc/reports/REPORT-CA30T.md`. Base `8171999636a5b5fc09b40614c4ffded8a405bb35`, a fresh one after CA30H (PR 1222) and CA30P (PR 1235) landed. New files only, under `agda/clients/CA30T/`, `agda/test/refused/CA30T/` and `agda/ca30t/`, and the step's own `agda/caf3/inventory/CA30T.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A selector switching between one-shot and batch replay | `Switch.switched`, `with-search`, `checked` | `choices`, `ends-held`; the choices worked out again in `run.py` |
| On their proved common domain | `Way`, whose search needs `Allowed`; `asks-only` finds the proof | the type; `not-covered`, `unchecked-fails`, `checks` |
| Pointwise agreement | | `answers-exact`, `ways-agree`, `switched-exact`, `with-search-exact`, `checked-exact` |
| Reordered duplicates and a final miss | `extent-of` leaves misses out | `in-any-order`, `miss-ignored`, `merged-fails`; `run.py` |
| Charge the switch itself | | the columns `read`, `sought` and `decided` of `recorded.txt`; the times of both rules beside the ways |
| Where each loses | | section 5 of the report |

## Audit of the roots

`CA30T.Switch`, `CA30T.Exact` and `CA30T.Controls`, each at `clients/CA30T/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA30T.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca30t/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA30T/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**"One-shot" is two ways here.** CA30P's selection works from the paths of a search, and CA29G's from solved blocks. Each is the better one somewhere, so both are compared with the batch.

**The proof is in the choice.** A separate argument for coverage would be needed even where the search isn't chosen. With the proof in the constructor, a rule for all requests has the same type as one for covered requests.

**The theorem is about the way, not about the rule.** So a new rule needs no new proof.

**The distance of the outermost numbers, not of all.** Gaps between neighbours need the numbers in order. Sorting them costs more than the choice can gain.

## Left open

A rule for lists with a few numbers far from the rest. Limits for other plans.
