# Step CA5: three routes for reusing a correspondence (24 December)

Source: `doc/REVIEW-CA4B.md`, section 4, which Tim approved on 24 December. Report `doc/reports/REPORT-CA5.md`. All code is under `agda/`. The generator and the Lean build are unchanged.

| Part | Requirement | Verified by |
| --- | --- | --- |
| `Link.Along` | A: the explicit proof, in a module of its own | Agda; used by `Link.Caller` and `Orders` |
| `Univalence.Bridge` | A: conversion between builtin equality and paths, counted separately | Agda |
| `Univalence.ByLibrary`, `Univalence.ByTransport` | A: the same statement by a library equivalence and by transport | Agda |
| `Univalence.Compare` | A: agreement of forward and inverse maps, on open terms | `forward-…`, `backward-…`, for all correspondences and families |
| `Orders`: `WentLeft`, `ByHand` | B: a client of `any-order` with a family for each side | `same-left` from the lookup law; `located`, `tested` |
| `Univalence.Occurrences` | B: the swap; occurrences, values, existence; truncated refutation | `still-two`, `no-families`, `no-law`, `one-value`, `refutations` |
| `Orders`: `absent?`, `no-status` | B, and section 2 of the review: exhaustion apart from refutation | `certified`; searches by `refl` |
| `test/refused`: `TransportedDerivation`, `TransportedTest`, `LibraryInverse` | C: reduction on closed data and on variables | Refused with the stuck term |
| Driver | C: actual compilation | `moved-test-left-i`, `moved-test-left-j` in `expected/answers.txt` |

## Decisions, and what was rejected

**Each side has a family of its own.** A family on the second side pulled back from the first would make the central obligation disappear, as the review says.

**The family between the two ends is glued.** The library's `ua→` gives a path as well, with a composition inside it that every later equation would have to undo. Gluing has the right ends by definition, and then agreement is one line.

**The second client is a record of functions**, since a dependent sum alone would favour the library, which has a lemma for it.

**The route by hand stays in the core**, outside `Univalence`, so that it is checked in three modes, compiled and run.

**The two orders have moved from `Controls` to `Orders`**, so that the driver doesn't load the translation proofs.

**A certificate is an amount of fuel**, and its check is a run of the search. A certificate that held a refutation would mix the two things that the review wants apart.

## Left open

A core with paths in place of builtin equality; retiring the duplicate proofs of CA4A; CA6; the fixed-decisions argument in Lean.
