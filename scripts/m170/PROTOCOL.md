# Step M170: requested values by coefficients, fixed before the comparison

Question: for any result `#logic_neg_find` reads a query with names for sums (step M163A). Can the same reader take a requested value, so that a displayed number can be asked back? Where should it stand, and what does it cost?

Base: main 5a3df3da (#1375). Only a request for a value changes. "Any result" is the command's own program in all variants.

Seen while the files were written: nothing had been put to the variants, and nothing timed. That the nine slower requests of step M163A stop at a search limit is known from its report.

## Requests

1. **Step M164's 572**, by its own program: step M143's nine sets, `named`, `undefined`. Among them are the requests that end in every way at the table: the query's form, an input that isn't defined, an answer that the request brings
   along, a listing, and a choice.
2. **Back** (`measure.py`, `back`): the queries of steps M154 and M163, now asked for values. For each input: the number that the command displays for any result (from step M163A's records), and step M143's rule: the number below the
   least result, the least, the first impossible one between two results, the greatest, and the one after it. Without a result: 0 and 3. `shades`, `quoted` and `turns` have names used twice and unknowns after a guard.
   With whole boxes (`boxes`, `crates`, `trays`): 0, `p - 1`, `p` and `p + 7`; there any number from `p` is a result if nothing is left over, and none is otherwise. Two queries at 10^30.
   Held out, in `HeldBack.lean`: `ladder` (doublings under one name, an unknown after them with the first one's name), `fixed` (one number alone is a result), `tariff` (a name for a sum of a public number).
3. **Nine**: step M163A's nine slower requests as they were, for any result.

## Ways

`find` is `#logic_neg_find` of the base. The three variants differ in what the new reader takes:

- `fallback`: requests that the command leaves to the table because of the query's form. Its own two readers are asked first.
- `second`: all that the command reads a second time, with the result written out. That is where step M164 put its reader.
- `every`: every request for a value.

`find again` is `find` once more, to show how much two equal runs differ.

## What is compared

- **Verdicts**: a request that `find` answers by its search must have the same verdict. One that the table answers must not get another verdict.
- **Witness and wording**, counted by themselves. **Names**: the text of each reply to `named` and `back` is read as a person would, and every two names are exchanged as a test of that reading (step M164's program).
- **Evidence**: each new answer of `back` is put to every other request of the same query, and changed in up to nine ways. The kernel must agree with Python both ways.
- **Time**: one Lean process and nothing else running, all ways in turn. Which is first changes. Three repeats, medians, and heartbeats. The requests are those that step M164 timed, `back` and `nine`.

## Rules

- **Stop** and report first if a verdict is lost or changes, if an answer or a displayed name is wrong, or if the kernel's verdict on evidence isn't Python's.
- Each request that takes more than 100 ms longer than with `find` is named, and Ada's two (seven hours, nine hours) and the nine are listed in any case.
- **A place holds** if the requests that `find` answers today take at most 5% more time in all, and `named` and `back` gain answers. The limit is step M164's.
- Of the places that hold, the one that leaves the fewest readers is the better one (`every`, then `second`, then `fallback`), unless it has a loss above 100 ms that another place doesn't have.
- Budget: 40 minutes.
