# Step M163: named sums read in bounded work, fixed before the comparison

Question: does a reader with one coefficient for each unknown (`Cleap/Bridge/M163Plan.lean`) give the same replies as step M154's, which writes each named sum out, in work that repeated doubling can't blow up? Are
the displayed names right?

Base: main be9e3a71 (#1312), with step M154 (#1309).

Seen while the files were written: the requests of `Cleap/Tests/M163Tests.lean` had been answered (step M154's eleven, `names` and `bounded`). Doubled sums had been put to both readers once, up to 100 doublings: step
M154's reader failed at 8 with Lean's usual depth, and at 12 with the command's. The new one failed at none. No request of `HeldNames.lean` had been asked, no new input of `boxes`, and no command had been timed.

## Requests

1. **Step M154's 60**, as they are.
2. **Names** (`HeldNames.lean`): `tiers`, `shades`, `turns`, `quoted`, `spare`. Unknowns out of alphabetical order, one name for three unknowns and a sum, an unknown bound after two doublings and a guard, a source name
   that looks like a displayed one (`«b#2»` beside two `b`), and an unknown that nothing reads. No query is the same after two of its unknowns are exchanged.
3. **Misses**: `boxes` with four more inputs, and `crates` and `trays`, which have the same trap (whole boxes with a rest that can't be) with other sizes and names. Whether the search stops at its limit there wasn't
   known.
4. **Doublings**: the terms of `Doubling.lean`, 1 to 200 doublings and then a guard on the last name. Both readers, in the way in which the command reads them and in the kernel. Step M154's only up to 14, since it took all memory at 200. Not requests: `#logic_graph` stops
   after a few.

## Ways

`find` is `#logic_neg_find` of the base, `any` is step M154's variant, `plan` is step M163's, and `find again` is `find` once more, to show how much two equal runs differ.

## The check of the names

`measure.py` has each guard and each result in Python as a function of the names. It reads the text of a reply as a person would, with nothing from Lean but the text. For "has a result", the numbers under the
displayed names must satisfy every guard and give the result. For "no result", each displayed guard must follow from the guard with that number in Python, on all numbers up to 5, and together they must fail on all of them.
To show that this check can fail, every two names of every reply are exchanged and the text is checked again.

## Rules

- **Stop** and tell Tim first if a displayed name is wrong. Stop and report first if an answer is wrong, if `plan` loses an answer of `any`, or if the kernel's verdict on evidence isn't the one worked out in Python.
- **Same**: each reply of `plan` has the text of the reply of `any`.
- **Evidence**: as in step M154, for the requests of 2 and 3 that are answered.
- **Time**: one Lean process and nothing else running, all four ways in turn. Which is first changes. Five repeats, medians. The heartbeats are given too, as they don't depend on the computer.
- Each request where `plan` is more than 100 ms slower than `find` is named, and each where it is more than 100 ms slower than `any`.
- **Worth it** if the rules above hold, `plan` takes at most 5% more time than `any` over all requests, no request takes 100 ms more than with `any`, and 200 doublings are read.
- Budget: 30 minutes.

## Changes

- The first version of the exchange in `measure.py` also changed the words around the names (`a` in "has a result"). It now changes only the numbers' names and the displayed guards. The requests, the ways and the rules
  are as they were.
