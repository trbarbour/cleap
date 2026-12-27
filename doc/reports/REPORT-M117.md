# Report: step M117 (which reasons need an input number)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M117 (PR 1017) · base: main d4b040b4, Lean 4.36.0 · theory: `Cleap/Bridge/M117Early.lean` · tests: `M117Tests.lean` · trace: `doc/trace/M117.md`

**For evidence that is a list of multipliers, every reason but the last follows from the table, the term and the evidence. No public number and no value has to be read for it.** This is proved for `freeN` (the
guards alone) and for a sum with the equation of the requested value.

- **Only one question needs the numbers**, and it comes last: is the constant of the sum positive?
- **The command reads them earlier than it has to.** With the equation it counts the value first. So at the value 2,001 even "5 rows need a multiplier each, and there are 2" is lost in "maximum recursion depth".
- **Nothing is proposed for the command now.** Section 4 says what an adoption would be.

## 1. The order of the reasons

| | `freeN`, the guards alone | A sum with the equation |
| --- | --- | --- |
| 1 | the evidence is about one value, and the request about all (never for `freeN`) | the same |
| 2 | the table doesn't have the rule | the same |
| 3 | another number of unknowns | the equation isn't read |
| 4 | another number of multipliers | the same, with two more rows |
| 5 | the first negative multiplier of an inequality | the first negative multiplier |
| 6 | | the first unknown left over with a negative coefficient |
| **7** | **it doesn't check** | **the sum says `k ≤ 0` with a `k` that isn't positive** |

Only row 7 needs the input. For `freeN` it also covers an unknown left over, because the command has one reason for both.

## 2. What is proved

`early? table term evidence` gives a refusal or nothing. The input and the value aren't arguments, so it can't read them.

- **`refusal?_early`:** where it answers, that is the command's own refusal, with the reason that comes first, at every input. `refusalAny?_early` is the same for a request about every value.
- **`only_last`:** where it doesn't answer, the command accepts, or refuses with row 7.
- **`same_everywhere`:** so evidence that is refused with another reason than row 7 is refused with that reason at every input.
- **Why it holds:** the coefficients of the rows don't depend on the input, and only the constants do (`system_shape`, `valueCons_shape`). `early?` puts 0 for every number.

**The first read that can't be left out** (`needs_input`): for `boxes` the same multipliers `[0, 1, 1]` are refused at 1,999 and accepted at 2,000.

**Where it stops:**

- With the equation, the value has to be total. For the undefined value the reason is another one (`needs_total`). The command asks for this proof anyway.
- `early?` says nothing about the lines of a derivation, nor about the table's other certificates. For those it only asks the table.

## 3. What the command loses today

The command's own reading, under Lean's usual limits. All are pinned in `M117Tests`.

| Evidence | At | The command says | `early?` says |
| --- | --- | --- | --- |
| `freeN`, 2 multipliers for 3 rows | k = 2,001 | the reason | the reason |
| `freeN`, first multiplier negative, the row with k left out | k = 2,001 | the reason | the reason |
| **`freeN`, first multiplier negative, the row with k used** | k = 2,001 | **depth limit** | the reason |
| `freeN`, count and signs right, no contradiction | k = 100 | the reason | nothing |
| `freeN`, the same | k = 1,999 | depth limit | nothing |
| A sum, rule not in the table | value 2,001 | the reason | the reason |
| **A sum, 2 multipliers for 5 rows** | value 2,001 | **depth limit** | the reason |
| **A sum, a negative multiplier** | value 2,001 | **depth limit** | the reason |
| **A sum, an unknown left over** | value 2,001 | **depth limit** | the reason |
| A sum, the last question | value 2,001 | depth limit | nothing |

This closes the open point of REPORT-M107. Its one trial had a wrong count for `freeN`, and that is a case in which nothing is counted.

The check adds the rows up from the last to the first. So a negative multiplier in front is seen only after the later rows, and their numbers, have been added. That is why the third row is lost and the second isn't.

## 4. For later

**P1.** The command could read `early?` first, and its present refusal only where that gives nothing. By `refusal?_early` no message would change, and four lost ones would appear. It changes a public command, so Tim decides.
I wouldn't do it before users supply multipliers with large numbers: the finder makes them itself, and derivations are read another way with step M107A (approved, landing after this base).

**P2.** For row 7 the reading needs the numbers written out, as step M107 does for derivations. The equality for multipliers isn't proved here.

**First unmet obligation:** P2, for `freeN` first. Its rows are built by `splitN`, which reads a variable of the environment and not a list of numbers.

## 5. How to check it

`lake build Cleap.Bridge.M117Tests`. Nothing was measured. No command, table, rule or default changes.
