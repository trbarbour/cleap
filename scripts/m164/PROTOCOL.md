# Step M164: one reader for requested values, fixed before the comparison

Question: can step M154's reader (`plain`) take the place of step M143's (`flat`) where `#logic_neg_find` reads a requested value? What does it add, and is anything lost?

Base: main be9e3a71 (#1312), with step M143A (#1295) and step M154 (#1309). Only the request for a value changes. "Any result" is the command's own program in the variant.

Seen while the files were written: the requests of `Cleap/Tests/M164Tests.lean` had been answered (13 to queries of steps M143 and M154). No request of the sets below had been put to the variant, and nothing had been timed.

## Requests

1. **Step M143's**, all of its groups: 49 `fallbacks`, 14 `later` ones, 250 `others`, `ada` and `ada by a guard`, 80 `held` ones and the 9 of its `choice`.
2. **Named**: step M154's queries `packs`, `week`, `steps`, `evens`, `trio`, `chosen` and `capped`, now with requested values, and `backward`, `again`, `balance` and `fork` of `HeldValues.lean`. In all of them but `trio` a named
   total stands in a guard. `chosen` and `fork` have a choice, `capped` a part that isn't a sum: they stay with the table.
3. **Undefined inputs**: `packs`, `backward` and `chosen` with an input that isn't defined.

The requested values follow step M143's rule: for each input the number below the least result, the least, the first impossible one between two results, the greatest, and the one after it. So each value that is no result has a
feasible neighbour. `measure.py` finds the results by trying all numbers, with the queries as functions of the names. `evens` has no
greatest result; the greatest with both unknowns up to 20 is taken.

## Ways

`find` is `#logic_neg_find` of the base, `plain` is the variant, and `find again` is `find` once more, to show how much two equal runs differ.

## What is compared

- **Verdicts**: a request that `find` answers by its search must have the same verdict with `plain`. One that the table answers must not get another verdict.
- **Witness and wording**, counted by themselves: other private numbers, other rows, another derivation, other names, another text.
- **Names**: for each reply of set 2, the text is read as a person would. The numbers under the displayed names must satisfy every guard in Python and give the requested value. Each displayed guard must follow from the guard with
  that number, and the lines must fail together, on all numbers up to 5. Then every two names are exchanged and the text is checked again.
- **Evidence**: each new answer of set 2 is put to every other request of the same query, and changed in up to nine ways. The kernel must agree with Python both ways.
- **Time**: one Lean process and nothing else running, all ways in turn. Which is first changes. Three repeats, medians, and heartbeats. The requests are those of set 2, step M143's fallbacks (each different one once), its
  held-out sums and Ada's hours at 7 and 9.

## Rules

- **Stop** and report first if a verdict is lost or changes, if an answer or a displayed name is wrong, or if the kernel's verdict on evidence isn't Python's.
- Each request that takes more than 100 ms longer than with `find` is named.
- **Replacing `flat` is worth it** if the rules above hold, the requests that `find` answers today take at most 5% more time in all, and set 2 gains answers.
- Budget: 30 minutes.
