# Report: step CA34D (each number of the interval as four actual sets)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34D in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33E](REPORT-CA33E.md) and [CA31R](REPORT-CA31R.md) · Trace [`doc/trace/CA34D.md`](../trace/CA34D.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34D/`](../../agda/clients/CA34D), [`agda/test/refused/CA34D/`](../../agda/test/refused/CA34D), [`agda/ca34d/`](../../agda/ca34d)

## 1. Answer

**For each number in CA33E's interval there are four finite sets that share so many elements and have the same fourteen numbers.** CA33E proved this for fifteen region sizes only. Now the elements exist, can be compared and are listed, and the numbers are counted from the lists.

**So CA31R's client can never exclude such a union, for blocks or anything else** (`never-excluded`). It holds for all rounds, checkpoints and parts. The client needs no complete ledger, and nothing is assumed about what it asked before, except that it asked about pairs and triples only. Its limits always contain CA33E's whole interval (`never-narrower`).

**No rule that reads only the fourteen numbers, and is right for finite sets, is better than the interval** (`no-better-rule`).

The sets need not be blocks. That is the only way left to know more: use what is special about blocks, or ask about all four.

## 2. The sets

An element is a tag and a number. A set says for each tag how many numbers it has, and has the first ones.

- **What two sets share** is the smaller number for each tag.
- **The size** is the sum. `number-right` proves it for every list that has each element once.
- **The four sets** have fifteen tags, one for each region of CA33E. Each set has all elements of the regions it is part of.

These sets have the same interface as CA27F's blocks, so CA31R's and CA33E's theorems hold for them without a change.

## 3. What is proved

| Statement | Name |
| --- | --- |
| Elements can be compared, each set has a list of its elements, and its number is right | `element-discrete`, `elements`, `number-right` |
| **The four sets have the regions' fourteen numbers, and share the last region** | `sets-numbers`, `sets-all` |
| Their union has the number that CA33E computes | `from-regions` |
| **Each number in the interval of any four members is attained** | `each-attained` |
| An attained union is in the interval for the union | `attained-inside` |
| The answer to any pair or triple question is one of the fourteen numbers, in any order and with repetitions | `answer-is` |
| Two families of members of different kinds with the same answers get the same limits | `same-limits` |
| **CA31R's client never excludes an attained number** | `never-excluded` |
| Nor do CA31D's limits after any list of questions, with any plan | `not-by-questions` |
| The client's limits contain the whole interval | `never-narrower` |
| No other rule for sets is better | `no-better-rule` |

**What is assumed.** The members show finitely many things that can be compared, as blocks do. The client's knowledge comes from single members, pairs and triples. With the question about all four, or with knowledge from elsewhere, the theorems say nothing, and the first case shows why.

## 4. Closed cases

| Case | Result | Name |
| --- | --- | --- |
| **The parity numbers,** 1 or 0 in all four | Sets with a union of 7, and others with 8 | `both-sets` |
| The blocks with 7 tuples | 8 is attained, and the client ends at 7 to 8 | `eight`, `ends` |
| The same with the question about all four | 7, and the 8 is excluded | `with-fourfold` |
| **A forced 0 with no empty triple** | Four sets of 3 elements, a union of 4, and no other number is attained | `forced-sets`, `only-four` |
| Even sums with two more names | Four sets of 16 elements share 3. Blocks can't | `three-shared` |
| A triple question that names a member twice | The number of the pair | `which-number` |

**Refused:** sets that share 5 where the interval ends at 4 (`TooMany`), a union of 7 with nothing in all four (`OneMore`), and the triple's number for a question with a repetition (`Repeated`). Each has a passing neighbour. Fifteen faults planted in the four modules were each refused by a proof.

## 5. Limits

- **Nothing runs here,** so there are no times. The lists are for proofs.
- **Four members only,** as in CA33E.
- **The theorem says nothing about blocks as the witnesses.** Three shared tuples are attained by sets and by no four blocks.

## 6. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 792233c3…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

CA33E's comparison already found sets for each number in each of 32,768 intervals, so it wasn't repeated. No module declares a primitive or binds a builtin.

## 7. Recommendation

1. **Look for no better limits from these fourteen numbers alone.** This is now settled for sets.
2. **A filter for blocks has to use that they are blocks.** CA34E and CA34R are about how much that gives.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
