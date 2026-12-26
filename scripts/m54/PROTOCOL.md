# Step M54: what is compared

Written before the run that the report uses. Two trial runs came before it, to find faults in the scripts. The ways, the limit and the difficult requests were chosen before those. After them I raised
the sample from 100 to 500 requests, and added the count of contradictions by request.

- **Requests:** those of step M35, from its fixed seeds (`scripts/m35/cases.py`): the 45 difficult requests and the 13 with bounds, and the first 500 each of `fresh`, `unit` and `sparse`. `difference` is left
  out, since every order there ends already.
- **Orders:** every order of all unknowns but the first. Each way gets the same orders.
- **Ways:** `pointwise` is step M42's rule, run by step M42's driver. `single` makes the same deletions with certificates of one row or none. `exact` then tries each row that is left, from the first to the
  last, with several others. `rounding` does the same and then tries again with rounding.
- **Search:** in Python, by elimination over the rational numbers with the multipliers kept. It isn't trusted. A certificate with the multiplier 0 for the row is never used to delete it. It is counted apart.
- **Limit:** 200 rows, for a list as it is made.
- **Measures:** orders and requests that end; those that `exact` ends and `pointwise` doesn't, and those that `rounding` ends and `exact` doesn't, both also the other way round; the most rows made and left; the
  rows and multipliers of a certificate; orders and requests with rows that contradict each other.
- **Checks:** Lean's reply for each run and way is what Python computes with its own code. `single` gives `pointwise`'s replies. Runs of one request that end allow the same values of the first unknown, and none
  where a contradiction was found. A completed point satisfies the original guards.
- **Controls:** each certificate of the 58 requests, and changed ones: the row's multiplier 0 or one more, one multiplier smaller, left out or added, another place, a rounding certificate without rounding. Lean and
  Python have to give the same reason. For each accepted one, all points with numbers from 0 to 3 are tried.
- **Not measured:** time.
