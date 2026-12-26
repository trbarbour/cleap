# M48 decision on supplied derivations

**Tim approved option A on 26 December 2026**, including both recommendations in the [M48 report](reports/REPORT-M48.md). Extend `#logic_neg_confirm` to accept supplied derivations using **exact integer bound tightening**. Keep the existing table entries. [PR #783](https://github.com/trbarbour/cleap/pull/783) tracks implementation separately.

## What the table authorises

An entry authorises a claim. The method used to discover its proof can change independently. Any producer may supply a derivation. Check it against the original query, public input and requested scope, and require the corresponding entry even when the arithmetic is correct.

| Entry | Premises available to the derivation | Permitted conclusion |
| --- | --- | --- |
| `guardsClash` | Guards alone | No result exists, or a requested total value is excluded |
| `valueClash` | Guards and the equation for the requested value | That total value is excluded |

Require totality for every value exclusion. A contradiction that relies on the value equation cannot establish absence of all results. Report the first failing line and its reason. Preserve the existing checks and audit guarantees, including compatibility checks for the M33 tools outside the build.

## Why the bounds are exact

Use **exact integer bound tightening** for the operation called rounding in earlier reports. For integer `x`, the upper bound `2x ≤ 1` is equivalent to `x ≤ 0`. The lower bound `2x ≥ 1` is equivalent to `x ≥ 1`. Together they admit no integer. Truncating both endpoints towards zero would admit zero, which fails the original lower bound. The [M23 division lemma](reports/REPORT-M23.md) establishes equivalence when the positive divisor divides every variable coefficient.

## Scope of approval

Keep one confirmation command. Existing tables that enable these entries accept a wider class of evidence. Without supplied evidence the command keeps its existing behaviour. [Option B](reports/REPORT-M38.md), automatic discovery of these derivations, remains deferred. Reader changes, solver defaults and new permissions are outside this decision.
