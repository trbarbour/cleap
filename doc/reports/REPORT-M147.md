# Report: step M147 (large requested values)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1147.md`, M147 · base: main 16c38b1f, Lean 4.36.0 · code: `Cleap/Bridge/M147Wanted.lean`, tests `Cleap/Tests/M147Tests.lean`, `scripts/m147/` (`PROTOCOL.md` was fixed before the comparison) · trace: `doc/trace/M147.md`

**A requested value of 10,000 fails before any command sees it.** `Request.value` proves by `rfl` that its value is defined throughout, and for that Lean goes through 10,000 successors. The search itself never counts a requested number.

**With a proof that doesn't count, `#logic_neg_find` answers at 10^30 in 50 ms, without any change of its own.** At 3,000 the same request takes 50 ms instead of 650. One lemma is enough: every number is defined.

**Proposal: let `Request.value` try that lemma before `rfl`** (`scripts/m147/default.patch`, two defaults and one lemma). Undefined values stay refused, with the same words. The change concerns the public request, so it is Tim's to decide. Nothing uses it yet.

**Adopted (Tim's decision, 27 December 2026).** The lemma is now `NegTable.isTotal_ofNat`, and `Request.value` and `Request.make` try it first. The rest of this report describes the state before that: "today" is `rfl` alone, and `default.patch` is what was adopted.

## 1. Where a large number stops a request

Each request ran in a process of its own, step by step, watched from outside (120 s, 4 GB). None reached those limits.

| | 3,000 | 10,000 | 10^30 |
| --- | --- | --- | --- |
| **Public input**, `#logic_neg_find` | answered | answered | answered |
| Public input, `#logic_neg_show` | answered | fails in the table's reply | the same |
| **Requested value as written today**, both commands | answered | **fails while the request is elaborated** | the same |
| Requested value with the new proof, `#logic_neg_find` | answered | answered | answered |
| Requested value with the new proof, `#logic_neg_show` | answered | fails in the table's reply | the same |

Each failure is Lean's limit on depth, 16,384 inside the commands. Outside a command, in a `def`, the limit is 512 and 3,000 fails already.

- **Reading** the numbers, the test whether the search applies and the rows: 26 ms together at the median, and no more at 10^30.
- **The kernel**: about 25 ms at every size with the new proof. With `rfl` it is 294 ms at 3,000, since the kernel counts again when it checks the request.
- **How the number is written** makes no difference: `.ofNat n`, `.succ (.ofNat n)`, a sum, a definition for the number or for the value.
- **What still fails**: 10,000 successors made by a function, which nothing but counting can read; and `a + a + 1` at a large value, which goes to the table because the search doesn't read sums. Step M143 has the way for sums (PR 1216).

## 2. The repair for large inputs (step M138, section 5)

Four requests with 10^30 beside another input, `.succ .nzero` included, now get the right answer from `#logic_neg_find`: three from the search, one from the table since its result is a sum. So the gap that M138 reported is closed by #1205. **`#logic_neg_show` still fails on three of the
four**, after 1.8 s: it doesn't have the second attempt that #1205 gave to `#logic_neg_find` (`M115Parts.mix?`). The steps of the two commands are recorded separately, and each ends as the whole command does.

## 3. What is proved

- **`isTotal_ofNat`**: a number is defined, whatever it is. By the existing proof about numbers, without evaluation.
- **`isTotal_part`**, the bridge that the brief asks for: the short test of a value's parts (step M115) gives the test of the original value. `part_isTotal` says that the two are equal, so nothing is refused either.
- **`total_value`** builds that proof from how the value is written. It also covers `.succ` of a number and pairs.

Axioms: `propext` and `Quot.sound` at most.

**Refused as before**: `.bot`, `.succ .bot` and a pair that contains one. A large defined value at an undefined input still says "not defined". Evidence that is wrong by one, with numbers up to 10^30, was refused by the kernel all 92 times.

## 4. What the table still needs

The table reads a number back from a value with `Val.num?`, which removes one successor at a time. `Val.num? (.ofNat 3000)` reduces at the command's depth and `Val.num? (.ofNat 5000)` doesn't. That one reduction is what remains. The equation `Val.num? (.ofNat n) = some n` is proved for every `n`
(`ValRule.num_ofNat`), but Lean can't use it while it reduces.

So the table's rules would have to be stated about numbers that were read before, as the search's are. That is a change of the table, and I don't propose it: the search answers these requests.

## 5. Times

Whole commands, one process for each request, medians of five, in ms:

| Request (value excluded) | `find`: today | new proof | `show`: today | new proof |
| --- | ---: | ---: | ---: | ---: |
| 3 | 48 | 47 | 110 | 106 |
| 300 | 104 | 54 | 242 | 193 |
| 3,000 | 654 | 50 | 1,557 | 945 |
| 10,000 | fails, 951 | 45 | fails, 948 | fails, 504 |
| 10^30 | fails, 965 | 50 | fails, 965 | fails, 569 |

No median is more than 100 ms slower with the new proof; the largest difference is 82 ms, at 10,000 successors that nothing but counting can read, where both fail. Every answer agrees with the one known beforehand. The other ways of writing the number are in `scripts/m147/summary.txt`.

**Step M137's reading** takes 4 ms at the median, also at 10^30, where the present steps take 26 ms together. For 3,000 successors that only counting can read, it is 7 ms against 450. Both give the same number of rows in every request. Its milliseconds flatter it, since it ran after the others in the same process. It answers nothing more at
large values written as numbers, so this step gives no new reason to adopt it.

## 6. Which proof should the request use?

| | for | against |
| --- | --- | --- |
| **The lemma first, then `rfl`** (proposed) | One line and no program. It also accepts a number that is a variable, which `rfl` can't. | `.succ (.ofNat (10^30))` and pairs with large numbers still fail |
| `total_value` | those too | a program in every request, and its modules would have to move below the table's |
| Leave it, and write the structure with `Total.ofNat n` | works today | five fields to write, and nothing tells a user that they should |

**The proposal was tried on a copy of the whole project.** Everything builds, audits included, except one expected text in `Cleap.Tests.M120Tests`: a request at a depth limit of 100 on purpose used to get no message and now gets one. The patch updates that line. `Trial.lean` has requests as users write them today.

## 7. Limits

- Two queries with one or two inputs carry most of the measurements. Larger queries weren't timed.
- The trial shows that what exists still builds. It doesn't measure build times.

## Commands

```
cd scripts/m147 && lake build && python3 measure.py phases OUT.jsonl && python3 measure.py time OUT.jsonl
python3 scripts/m147/measure.py tables scripts/m147/data
```
