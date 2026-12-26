# Step M67: how evidence of a miss is compared with a replay

Written before the measurement, after the trials listed at the end. Base: commit `cf83846ae29528ce7e2e739ab03a8aba67974fe8`.

**The claim.** The search of `libXVChecker` in the request's own table returns nothing: `absent tbl ρ e = none`, or `check tbl ρ e v = none` for one value.
Both ways prove this same statement, and the kernel checks the proof.

* `replay`: the kernel runs the search of each rule. This is what `#logic_neg_show` does.
* `evidence`: `absentFails` or `checkFails` with one entry for each rule of the table. The entries for `freeN` and `guardsClash` are found by `Seek.lean`, outside
  the kernel. Every other rule is run again (`run`). So is one of the two for which nothing was found that passes.
* For `freeN` and `guardsClash` alone the same two ways, and for `guardsClash` also the way of first cases (`first`), and
  its own search again without the four trials for a witness (`search`), which needs no evidence.

**The requests.**

* `client`: those of step M33's 216 client requests whose checker is the library's own and which the table misses.
* `wide`, `equalities`, `permuted`: step M33's generated systems, the ones on line 1, 41, 81, … of `wide`, and on line 1, 101, 201, … of the others, if the table misses them.

**The runs.** A file of requests is one Lean process (`-j1`, `backward.match.sparseCases=false`, no heartbeat limit), with nothing else running. The clock is around
`Environment.addDeclCore`, so it has the kernel's work only. Client requests are timed three times and generated ones twice, the ways in the reverse
order every other time. The median counts, or the mean of two. The time to find the evidence isn't compared; the summary doesn't claim anything about it.

**The size** of the evidence is the number of nodes of its term. A replay has none.

**The controls.** On every missed request the kernel must refuse the list with an entry left out, with one twice, the empty list, the entries of the two rules
exchanged, the divisor zero, a way that leads nowhere, and a way that ends one step early. A request that the table does certify must refuse the evidence of
a missed one. A list that is accepted stops the run.

**What counts as a gain.** The evidence is worth a proposal if the whole claim takes at most half the time in total on the client requests or on the generated ones,
and no request loses more than 100 ms.

**Trials before this text.** The client requests once, and every hundredth line of the three generated files once, while another measurement ran.

**After the measurement.** One request, `wide:80` (any result), lost more than 100 ms. It was timed four more times, both ways, in `again.txt`. The rule was judged with the first runs.
`shorter.patch` was tried on a copy of the project (build and tests). It wasn't timed.
