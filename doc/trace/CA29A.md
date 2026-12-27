# Step CA29A: one proof rule for calls with three numbers (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29A (PR 1148), and Tim's request of 27 December, 14:19 UTC. Starting commit `b19ded70933e805712f383c5b68402905aaaf960`. Report `doc/reports/REPORT-CA29A.md`. New files only, under `agda/clients/CA29A/`, `agda/test/refused/CA29A/` and `agda/ca29a/`, with their lines in `agda/caf3/inventory/CA29A.tsv`. Shared modules, earlier studies, the generator, the guide, `check.sh`, CI and the pin are unchanged. No other CA29 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One private lemma over the existing translation interface | `Call.Called`, with `translated` and `certified` | Agda, for all numbers, supplies and fuels |
| Used for `change` | `Clients.change-certified`, about CA11H's own source, tree and result | Agda; `Controls.same-program` |
| Used for a function with different argument use | `Clients.bundle-certified`, about the tree of CA19F's package | Agda |
| A closed client without a second copy of the proof | Both clients instantiate `Called` | Their text |
| Evidence that stays specific | `Clients.bundleᵗ`; the report's section 3 | Agda |
| Swapped arguments refused, on an asymmetric case | Refused `SwappedNumbers`; `Controls.in-order`, `swapped` | Agda's error; `refl` |
| A wrong supply refused | Refused `WrongSupply`; `Controls.own-place`, `shared-place` | Agda's error; `refl` |
| Client lines saved, dependencies, a candidate signature | The report's section 4; `agda/ca29a/landed.patch` | The four changed files and their 41 direct importers checked by Agda on a copy |
| No edits to CAU1 or shared modules | New files only | The diff |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA29A/{Call,Clients,Controls}` | Verified core | None |
| `test/refused/CA29A/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**On top of `Link.Spine`, and not a copy of CA11H's proof.** The brief asks for the idea of the private rule. The library has had it since 24 December, for any number of arguments. A second proof for three would be one more copy.

**Three numerals, and not a list of any length.** The brief asks for three. A rule for any number would need a type for lists of numerals over a context, and `call-of` with one `▹⁺` for each argument is as short (`Controls.four`).

**The rule goes up to the certificate.** Stopping at the translation would leave each client the same three definitions: source, tree and certificate.

## Left open

Whether `Called` becomes a shared module, and whether the guide names `Link.Spine`.
