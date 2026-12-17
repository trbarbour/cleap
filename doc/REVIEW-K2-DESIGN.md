# Four design recommendations from K2

17 December 2026 · [REPORT-K2 §2](reports/REPORT-K2.md#2-design-findings) · [Architecture §10](ARCHITECTURE.md#10-weakest-sufficient-assumptions)

The distinction between L24 and L13 matters most for W7. A policy can deliver credit without a uniform cap. A scheduler that computes budgets still needs a way to calculate how much credit to supply. The following recommendations describe the intended design and identify where further proofs would be needed.

## W1 · Let the scheduler select the solver stage

Adopt the explicit stage option in D40. The scheduler chooses the approximation, the driver spends fuel, and the store describes solutions. For the [reference solver](../KicsLean/RefSolver.lean), the scheduler can supply `refSolverC closer r` for the round. This keeps the driver independent of box enumeration. A reserved radius column would force projection, store comparison and splitting to account for an operational detail. Remaining fuel also varies between siblings at the same stage.

Keep `Progress` as a sufficient law for a fixed solver. Give a staged family its own guarantee relating stage, store and required budget. Keep refutation separate. Exhausting a box can leave models outside it.

**Schedule obligation.** For a fixed successful derivation of depth `d`, branching bound `A`, slice `c` and exact leaf store `Γ` of width `w`, [H5](../KicsLean/LocalDiscovery.lean) gives a sufficient root credit of

```text
(2 * (2*r + 3)^w + d*c) * A^d
```

The node budget must also reach `width A d`, and the radius must cover a model. Doubling radius and credit together eventually falls short of this sufficient bound for width at least two. That observation alone proves no failure of discovery. A candidate schedule uses radius `j` and credit `2^j`. For each fixed path and store the exponential eventually dominates the polynomial. Prove eventual domination together with the other resource obligations before claiming convergence. Where exact store construction fails, extra credit alone cannot obtain a witness.

## W8 · Report the backward bound for known paths

For a reported path, start with the required leaf credit `L` and work back towards the root. At each edge use `R ↦ k * (R + c)`, with that edge's branching bound `k` and charge bound `c`. K2 reports 39 instead of 128 on `tb` and 16 under either calculation on the chain. Retain `delivery_stage` for scheduling before a path is known.

[The Lean statements](../KicsLean/DeliveryPolicy.lean#L146-L185) delimit the claim. `reqBack_le_forward` compares uniform edges. For varying edges bounded by the same maxima, the comparison also uses monotonicity of the recurrence. The result is sufficient and can overestimate the minimum, for example when a child receives a remainder from division.

`EdgePath` assumes each child belongs to `keptP` in the run. To predict success when rerunning with a different budget, start from a derivation valid under one valuation throughout. Show that certified pruning preserves it, that the node budget reaches it and that the backward requirement delivers the leaf credit. This avoids assuming the very traversal the prediction must justify.

## W7 · Keep caps optional and specify delivery separately

Retain [`FeePolicy.Capped`](../KicsLean/DeliveryPolicy.lean#L31-L42) as a convenient sufficient condition and the slice as the default. A policy taking the whole share at a charged edge shows that some restriction is needed for positive delivery. A policy taking `s / 2` (natural division) leaves at least half the share, yet has no uniform cap. This counterexample rules out making a cap a prerequisite for delivery.

For a scheduler computing a sufficient budget robust to extra credit, the following is a possible interface. This is a design sketch.

```lean
structure DeliveryBound (pol : FeePolicy) where
  need : Nat → Nat
  sufficient : ∀ L s, need L ≤ s → L ≤ s - min s (pol.allow s)
```

| Charge on a share of size s | Sufficient incoming share for L |
| --- | --- |
| Zero | L |
| At most c | L + c |
| Half, rounded down | 2L |
| All of s | Impossible for L > 0 |

The universal quantifier over larger shares matters. A policy could leave all even shares untouched and consume every odd one. Its residual credit is unbounded, yet no threshold guarantees even one unit for every larger share.

A charged edge now uses `k * need R` and a free edge uses `k * R`. Substituting `need R = R + c` recovers W8 on charged edges. The proof in `Prop` certifies the function in `Type`. A purely qualitative theorem can use a weaker hypothesis if its client never computes the threshold. Keep the current capped proofs and introduce the general interface when a client needs it.

## H13 · Specify open pairing now and implement it for a parameterised declaration

Accept [the closed pairing of sumChoice](../Cleap/Bridge/SumChoice.lean) for H13. Use `sumTo` as the first open example when proving a reusable theorem for a parameterised declaration. Returning a pair and having an open context are independent. A closed pair-valued T6 alone would give no reason to extend the reader.

Read the body into `Tm [.nat] .nat`. State correspondence under related typed environments, carrying the argument's support and freshness obligations. Instantiate the theorem at a choice by binding the argument once through `Cmp.let_`. Quantification over ground naturals alone would miss the sharing obligation for a nondeterministic argument.

**Regression test.** Choose `k` from 1 and 2, constrain fresh naturals by `x + y = k`, and return `(k, x)`. Returning only `x` yields the same set as fixing `k = 2`. Require exactly

```text
{(1,0), (1,1), (2,0), (2,1), (2,2)}
```

Losing the first two pairs exposes a lost alternative. Admitting `(1,2)` exposes a broken correlation between the guard and the returned target. Check the joint relation as well as the theorem for the declaration.
