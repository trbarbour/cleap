# Report: step M120 (what reading a reply costs)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M120 (PR 1017) · base: e65d299ebdfe1738a78609e81c482d219e9962e5 (PR 960), Lean 4.36.0 · module: `Cleap/Bridge/M120Read.lean` · tests: `Cleap/Tests/M120Tests.lean` · trace: `doc/trace/M120.md` · the rules were written down before the measurements, in `scripts/m120/PROTOCOL.md`

**Reading a reply is computing its status.** That is 92% of the work of reading. Making the record, taking its fields, decoding and the message together are under 1%.

**The command already reads in the best of the four ways that I tried.** The other ways to read the same parts save nothing, and reading each part for itself doubles the time. So I propose no change.

A study: no table and no command changes.

## 1. Where the work is

`#logic_neg_show` reduces the reply in `Meta` to data: the number of the round, the rules' names, the cuts, the status and the detail. The parts of one reading, one after another with `Meta`'s caches kept, for the 216 client requests:

| Part | Heartbeats | Seconds | What it is |
| --- | ---: | ---: | --- |
| the outcome's and the record's constructors | 0.2 million | 0.03 | nothing inside is computed yet |
| **status** | **682.2 million** | **82.8** | the rules and the search run here |
| cuts | 38.3 million | 5.4 | the round's own run |
| detail | 20.2 million | 2.4 | the reason, from what the status needed |
| names, round | 0.3 million | 0.06 | |
| decoding the literal | 0.2 million | 0.09 | |
| the operands' names and the message | 0.2 million | 0.15 | |

- **The record costs nothing by itself.** `Meta` computes only what is asked for. So there is no construction to save.
- **The cuts have a nearly fixed price**, 0.27 million heartbeats at most. For small requests they matter: at the median they are a quarter of the reading, and the status two thirds.
- **The rule left out** would cost 47 million more. The command doesn't read it unless it must (step M81).

Heartbeats count what is allocated.

## 2. Together or one by one

Four ways to read the same parts of the same term. All give the same literal, for every request.

| Way | Seconds for all | At the median | Heartbeats |
| --- | ---: | ---: | ---: |
| **`together`**: a record of five projections (the command's) | 81.6 | 91 ms | 749 million |
| `record`: reduce to the record once, then its fields | 81.0 | 92 ms | 742 million |
| `carry`: the detail at the status that was read | 81.5 | 92 ms | 744 million |
| `apart`: each part for itself, with nothing kept | 169.6 | 161 ms | 1,424 million |

- **`Meta` already shares.** The status is needed by itself and for the detail, and the caches of one reading find it again. `apart` loses exactly that.
- **`carry` needs a proof**, since it reads another term: `value_parts` and `any_parts`. With step M81's evidence they give the whole displayed reply (`value_whole`, `any_whole`).
- **The kernel's work is the same.** An equation for each part instead of one for all: 336.0 against 335.7 million heartbeats. In the one run that I made, two requests took more than 100 ms longer: `pinned() 1` (3.5 → 4.2 s) and `pinnedBy(1) 1` (6.1 → 6.6 s).

**Reading alone, more than 100 ms slower** than `together` at the median: `pinnedOff() 1` with `record` (1.74 → 1.92 s) and with `carry` (→ 1.89 s), after eleven runs; 87 requests with `apart`.

## 3. The whole command

| | All | At the median | More than 100 ms slower |
| --- | ---: | ---: | --- |
| today | 137.0 s | 166 ms | |
| with `record` | 137.2 s | 169 ms | `priced(2, 3) 3`: 18.6 → 19.2 s |
| with `carry` | 136.9 s | 167 ms | `priced(2, 3) 3`: 18.6 → 18.8 s |

The rule was 5% less time. Neither comes near it. The requests that looked slower ran ten or eleven times, the others two or three. All messages are the same, byte for byte.

## 4. Failures and unused parts

What can still be read if something can't be computed (`M120Tests.missing`):

| Can't be computed | Parts that fail |
| --- | --- |
| an input | status, detail, rule left out |
| the round's schedule | cuts |
| the round's number | round, cuts |
| too little depth | cuts, status, detail, rule left out |
| (an unknown input, `⊥`) | none: "unattainable" is a status |

- **All 216 client requests** give every part, also the rule left out (`each.tsv`).
- **The command shows a message only if all parts can be read.** With an uncomputable schedule the status could be shown, but the message names the cuts, and the kernel confirms the whole. I'd keep that.
- **One part is never displayed:** the number of the round. It costs nothing that counts.

## 5. What this means

Faster reading needs a cheaper computation of the status. Another order or another grouping of the parts can't give it. The cuts are the only other part that a user could notice, up to about 25 ms for each request.

## 6. Checks

**Commands:** `scripts/m120/measure.py DIR read 3`, `command 2`, the repeats, and `summary`; about an hour on a quiet machine. **Raw data:** `read.tsv`, `command.tsv`, `each.tsv`, `summary.txt` there.

**Axioms:** `value_whole` and `any_parts` depend on `propext` and `Quot.sound`. **Assumptions:** none beyond the theorems' own.

**First unmet obligation:** the limit of 5%. **My expectation** that `record` saves a few milliseconds for each request was wrong in time: it saves 1% of the heartbeats, and no time that can be seen.

**Not measured:** generated requests. The 19 difficult ones fail for lack of depth in every way of reading that was tried before (steps M65, M81).
