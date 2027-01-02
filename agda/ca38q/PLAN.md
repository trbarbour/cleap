# CA38Q: the plan, written before any timing

- **Requests:** `cases.py`, with seeds of its own. 180 requests, 15 of each of twelve groups. None is dropped. No rule is fitted, so there is no training set.
- **Compared,** all through CA38B's caller and with the whole reply printed: always ordinary, always the solver for the target, CA37Q's rule (z's bound 16 or more) and CA38A's rule (bounds and target). Both rules are frozen.
- **Selection apart:** CA37Q's selection and CA38B's are each timed alone, in processes of their own. The saved work of a strategy is the ordinary search's time less its own. The selection is the same in both.
- **Recommendation beforehand, from CA38A:** always the solver for the target. A rule has to beat that by more than the noise between rounds to be worth it.
- **Reported:** the sum, the 95th percentile and the longest, the greatest loss against the best of the two searches, and timeouts. A process is stopped after 10 s and counts as 10 s, so such a sum is a lower limit.
- **Rounds:** a warm-up and seven interleaved rounds, a process for each request.
