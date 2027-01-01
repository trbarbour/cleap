# Step M220: up to two equal parts for a late check, fixed before the run

Base: `main` at b89a8f2a82 (#1700). The program is step M197's (`scripts/m197/Trial.lean`), whose private copy makes both readings. Sides:

- `command`: `#logic_neg_find`.
- `left`: the copy with the rule before step M197A: the check has what the search left.
- `share`: the copy with the command's rule: all that is left of the fast way, and one equal part at least.
- `spare`: **the one rule of this step** (`M220Spare.spare`): as `share`, but up to two equal parts, if each alternative that comes after can still have both of its parts within three quarters of the whole limit. What the pieces so far were over doesn't count.

## Why this rule

An answer of the table is lost if a check is stopped and the table had less to spare than what the check used. **A smaller part narrows that range but loses answers that checks give now**, which the brief excludes. With a larger part every check that is accepted now still is (`accepts_mono`), and the three lost answers of step M212 should come back as answers of the checks. The price: a check that is stopped all the same costs up to one equal part more (`ran_spare`). No rule avoids both losses without knowing what a check needs (`failed_costs`, `less_misses`).

## Known before this was written

Step M212's records, in which the three checks were stopped with one part (264, 451 and 548 thousand heartbeats). `held3`'s check needs 520 thousand. No run with `spare` was made.

## Requests

1. **Constructed** (37): step M212's, `scripts/m212/falls.py`, unchanged. The rule was made with them in view.
2. **Held out** (30, `held.py`): the same guards in numbers and at places that no step tried: `held0` to `held4`, 3 alternatives (place 2), 6 (place 4), 12 (first) and 16 (first, last), all others easy; and five pairs of expensive ones that step M212 doesn't have, with six easy ones after them. **With 16 alternatives a part is small, so these are the ones where the rule may lose.**
3. **Ordinary use** (222): step M197's own requests.

**Added after the first held out run, before its own**: the command searches at most eight alternatives, so the 15 requests with 12 and 16 go to the table at once and try nothing. In their place, `more` (28): `yes`, and `held0` to `held5`, whose check is the dearest known (1.03 million), at places that no step tried: third of 5, fourth of 7, fourth and sixth of 8. The rule stays as it is. The limits are the grid's up to 16,720: from 16.5 million on two parts of eight are enough for every check here. **If a loss against `share` can be found with these guards, it is here.**

## Limits

- 1 and 2: the grid of step M212, 39 limits from 6,000 to 38,310 thousand heartbeats, with `left`, `share` and `spare`; and step M197's six with `command` too.
- The three lost answers and the one between the grid's limits (`after_held3_8_0`): every 100 thousand heartbeats around each, 8,000 to 9,000, 10,700 to 12,000, 13,800 to 15,200 and 16,800 to 18,500. (First it was 8,000 to 18,500 for all four, which took too long. It was changed before any result was seen.)
- 3: step M197's six limits, `share` and `spare`.

## What is written down

Each set apart. For each limit and each pair of rules: answers won and lost, by name. What a failed check cost the table. Whether `ran_spare` held, with the 40 thousand heartbeats by which two runs may differ.

Times: one process, nothing else running, three repeats with the sides in turn, medians, at 20,000: the constructed and the held out requests, `share` against `spare` and against itself a second time. Each request more than 100 ms slower is named, and every loss at a first run.

**Added after the first times**: `share` against itself was up to 1.2 s apart there, in both directions, so the machine wasn't steady. What was more than 100 ms slower is timed again, five pairs in alternating order, and so are the requests with another reply at 10,000.

## Hypotheses

1. The three answers and the one between the limits come back.
2. No answer that a check gives with `share` is lost anywhere.
3. On the constructed requests no answer of the table is lost against `share`. On the held out ones some may be.

## Rules

- **Stop and tell Tim** if a reply is wrong, if a check that `share` accepts isn't accepted with `spare`, or if a run goes beyond `ran_spare`.
- The rule is recommended for the command only if it loses nothing against `share` in any of the three sets. Otherwise the losses are named and weighed.
- No other rule is tried, whatever comes out.
