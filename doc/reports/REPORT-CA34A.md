# Report: step CA34A (first answers for a draw whose bound was drawn)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA34.md` (PR 1439), CA34A · Trace [`doc/trace/CA34A.md`](../trace/CA34A.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34A/`](../../agda/clients/CA34A), [`agda/test/refused/CA34A/`](../../agda/test/refused/CA34A), [`agda/ca34a/`](../../agda/ca34a)

## 1. Answer

**First answers can also be given for a draw whose bound is another draw, but only to the question "is y equal to x less k?".** For CA19F's landed `bundle` the answers are translated into the search's names, and the search then returns the same rows, in the same order and with the same status, **at every supply**, for all numbers and every fuel (`mapped`, `any-two-supplies`).

**The question one would first think of, "when x is u, is y v?", can't be supported.** The search has one name for "x = 1, y = 1" and for "x = 2, y = 2". No list of decisions, whichever names it uses, can rule out the second and leave everything else as it was (`no-branch-of-its-own`).

## 2. The draw

`bundle b t c` draws x up to b, then **y up to x**, then z up to c, and keeps (x + y, z) if t = x + 2y + 1 + 3z. The site is y's: `y-at s = left (left (right s))`. `searched` compares it with the generated program, and `the-offer's` with the tree that `bundle-offer` searches.

| | Bound | Where it comes from |
| --- | --- | --- |
| Initial bound | b | the argument. It isn't in y's draw. |
| Realised bound | the x of the branch | the lifted number `upToᴸ (x-at s) b`, once the search has decided it |

`Settled` proves what a draw does when its bound is a lifted number that the decisions settle: it's CA33B's rest of a draw up to that number (`drawn-below`). CA33B had this for numerals only. So `searched` gives the outcome after ANY decisions, at any supply, by three loops, where the second one starts at x.

## 3. Which questions, and what they mean

| Question | Name | Answer is about |
| --- | --- | --- |
| is x v? | as in CA33Q, from b | the draw of x |
| is y equal to x less k? | the k-th of y's draw, from no bound at all | **every branch where x is more than k** (`in-every-branch`, `only-larger`) |
| is z v? | as in CA33Q, from c | the draw of z, in every branch |

- **A preset is not local to one earlier branch.** The one exception is the last question, k = b − 1. Only the branch x = b asks it (`last-is-local`).
- **To speak about one branch,** say what x is as well. The other branches are then gone (`in-one-branch`).
- **Supported questions never share a name** (`no-alias`), and the runtime finds what was said (`found`).

## 4. Why the restriction is needed

- "When x is u, is y v?" and "when x is u′, is y v′?" have the same name exactly if u − v = u′ − v′ (`shares`, `in-every-branch`). The smallest pair is u = v = 1 and u′ = v′ = 2 (`smallest`): nobody asks "is y 0?", so u and v are at least 1.
- Take b = 2 and c = 1. Target 7 is paid by x, y, z = 2, 2, 0 and by 1, 1, 1, target 3 by 2, 0, 0. Ruling out y = 2 for x = 2 alone should leave (2, 1) for 7 and (2, 0) for 3. `no-branch-of-its-own` proves for EVERY list of decisions and every supply that it doesn't do both. The proof goes through the 243 possible states of the five questions of this problem.

## 5. Controls

| Case | Result |
| --- | --- |
| A value asked for under one bound and not under another | y = x − 1 is a question for x = 2, but not for x = 1, where it is 0. "No" loses the row of x = 2, y = 1 only (`not-one-less`) |
| The initial bound in place of the realised one | another question's name. The answer has no effect on x = 2 (`initial-bound`) |
| Contradicting answers | the first one counts (`first-counts`) |
| The wrong supply | at `left []` the names do nothing. **At `right []` they do harm:** y's name there is x's first question, so "y isn't x" is read as "x isn't 2" (`wrong-supply`) |
| Status | with x and y answered one unit of fuel is enough, without them it is cut (`less-fuel`) |

**Three refused files,** each with an accepted twin: `InitialBound`, `OneBranch` and `WrongSupply`.

## 6. Limits

- It's one program, with numerals as arguments. The places are read off the generated program by hand. CA34B is about deriving them.
- The theorem is about the plain search of the offer's tree. The quick paths of the offer, `ask` and `ask-quick`, aren't covered.
- Nothing links the outcome back to the source's meaning here, as CA33Q's `Yielded` does.
- `Settled` carries over to any place that asks for its number (`Strict`) and any lifted bound.
- No program was compiled and nothing was timed.

## 7. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca34a/roots.txt)`. Inventory: `agda/caf3/inventory/CA34A.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA33B's rests and CA33Q's names are used as landed.
