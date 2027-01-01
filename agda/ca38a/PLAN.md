# CA38A: the plan, written before any timing

- **Requests:** `cases.py`, with a seed for training and another for the test. 180 requests each, 20 of each group. None is dropped.
- **The frozen rule** is CA37Q's: the solver with full pruning if z's bound is 16 or more, and otherwise the ordinary search.
- **One more rule at most** is fitted, on the training requests only. It may look at both bounds and the target. Its text is committed before the test requests are timed.
- **Compared,** with CA37Q's selection and the whole reply printed: always ordinary, always target only, always full pruning, the frozen rule, the fitted rule. Selection is also timed alone.
- **Reported:** the sum, the 95th percentile and the longest, the greatest loss against the best of the three searches, and timeouts. A process is stopped after 10 s, and counts as 10 s in a sum, so such a sum is a lower limit.
- **Rounds:** a warm-up and seven interleaved rounds, a process for each request.
