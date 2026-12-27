# Step CA26F: the winners of a block, by number, in the order of the request (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26F. Report `doc/reports/REPORT-CA26F.md`. Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. New files only, under `agda/clients/CA26F/`, `agda/test/refused/CA26F/` and `agda/ca26f/`, and the step's own `agda/caf3/inventory/CA26F.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA19B's solved conditions | `Block.conditions`, `solutions` | `winners-solved` |
| CA24K's free classes | `Digits.opens`, `Block.digits` | `free-digits` |
| Rank and unrank on total assignments | `Block.number-of`, `row-of`, `page` | `run.py`, engines `p`, `c`, `a` |
| Branch on the first occurrence of a still-free signed class in request order | The request's first key is the store's oldest unknown | `row-winner`: the order is that of the filtered table |
| Requested keys outside the block | They stay open in the store | `unlike-rows`, `twice-rows` |
| Both inverse laws | | `number-row`, `row-number`; on a store `rank-unrank`, `unrank-rank` |
| Agreement with small filtered tables | `Exact.winners` | `unlike-filtered`, `twice-filtered`; for all sizes `page-winners` |
| Under coverage | | `winners-found`, `enough`; `uncovered` |
| Complemented class, duplicate names, impossible block, rank out of range | | `unlike-rows`, `twice-rows`, `against-itself`, `impossible`, `long`; for all cases `served` |
| Start with the final count, without fuel or general trees | `digits` | `how-many` |
| Smallest negative control and a passing neighbour | `block-first` | `not-block-order`, `not-all-digits` and their neighbours |

## Audit of the roots

`CA26F.Digits`, `CA26F.Block`, `CA26F.Exact` and `CA26F.Controls`, each at `clients/CA26F/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA26F.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca26f/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA26F/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Solve over the request, not over the block.** The block's own store has its classes led by the block's first keys. Then each class would need a new leader and perhaps a turned sign, and the keys outside the block a case of their own. Over the request both come for free.

**Read a number's digits from the last one,** with half and remainder. CA22G's and CA23H's lists of powers would be the other way. They need the count first, and a comparison and a subtraction for each digit.

**An unnamed key counts as `false`,** as in CA20C's `assigned`. So the laws need no hypothesis, and coverage appears only where the search does.

**`nothing` for an impossible block,** and not a count of zero digits, which would mean one winner.

## Left open

Plans with several blocks. Sharing between the rows of a page. Wide requests in less than quadratic time.
