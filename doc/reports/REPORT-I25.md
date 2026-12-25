# Report: step I25 (prove a shared binding once)

24 December 2026 · Claude for Timothy Barbour · Brief: "I25" in `doc/TASK-LEAN-AFTER-476.md` · Trial `Cleap/Tests/I25Walk.lean` · Tests `Cleap/Tests/I25Binding.lean` · Measurements `scripts/i25/` · Trace `doc/trace/I25.md` · Base: main `c524fd6`

## 1. Answer

**Yes, for all six evidence proofs.** On twelve nested shared bindings `@[logic] def` takes 0.95 s in the trial and 37 s today. Each further binding adds the same amount of work, where today it doubles it.

| Shared bindings | Today | Trial | Factor |
| --- | --- | --- | --- |
| 8 | 2.7 s | 0.50 s | 5 |
| 10 | 7.9 s | 0.65 s | 12 |
| 12 | 37.0 s | 0.95 s | 39 |
| 16 | more than 300 s (stopped) | 1.9 s | |
| 32 | not tried | 4.9 s | |

> **Corrected on 24 December 2026.** An earlier version of this report gave 39 s and 1.2 s. Those timings were taken without the project's compiler option for `match`. All timings below are new, and section 11 has the old ones beside them. No count, proof size, conclusion or recommendation changed.

**How.** The generator unfolds a program with `simp only`, which puts each shared value in place of its name, and then proves the same thing again at every use. The trial keeps the binding. It proves the property of the value once, and the rest for any value that has the property.

**What to carry to production** is in section 7: one option in the unfolding, one rule in the walk, one small addition for scopes, and the present behaviour as a fallback. I changed no production code. `addGenTheorem` and the flatness proof are as they were.

**Three things to know before adopting it.**

1. **It proves more.** Four definitions of the library get proofs of goodness and legality that the generator misses today (section 6). None loses any.
2. **Two tests of the library would have to change**, because they look at how a proof was found (section 6).
3. **Key consistency still expands in some programs**: where a guard or a recursive call is handed to another call. That is 61 of 1,107 attempts in the library (section 5).

## 2. Where the work is first duplicated

In the unfolding, before the walk starts. `simp only [q.L, …]` replaces each `have` by its value (zeta reduction). The goal is still small in memory, because the copies share storage, but the walk doesn't know that two subterms are one: it visits each.

| Case | Goal that the walk for goodness starts from, in nodes as a tree: today → trial | Goals visited by the six walks: today → trial | Lemmas in the trial | Times one was used |
| --- | --- | --- | --- | --- |
| `share 8` | 6,641 → 243 | 4,341 → 234 | 42 | 42 |
| `share 10` | 26,609 → 301 | 17,397 → 292 | 54 | 54 |
| `share 12` | 106,481 → 359 | 69,621 → 350 | 66 | 66 |

`share 12` has eleven bindings that are read more than once, so eleven lemmas for each of six proofs. No value was copied. As distinct subterms the goal has 143 nodes today and 147 in the trial: the size was never in the program, only in the copies.

The counted walk is a copy of the generator's, with counters. It leaves the same proofs, term for term, which `I25Binding` checks for two to six bindings.

## 3. Method

- **The trial replaces no generator.** It gives some of their syntax another meaning inside a scope: the unfolding step, the five walk tactics and the key-consistency tactic. The unchanged `@[logic] def` runs them. So everything around the proofs is production's: statements, order of attempts, records, registration and rollback.
- **The rule.** For a goal `P (have x := v; b)`: prove `P v`, then `P b` for any `x` with a hypothesis `P x`. `P` is the predicate that the generator already states of an argument of that type.
- **Values that post constraints** need `KeyS.share` for key consistency, the library's rule for one value read again. The trial applies it at the binding.
- **Substituted all the same:** a value read at most once, and a value that is only another name. Neither copies work.
- **Copied all the same:** a value with an undetermined metavariable, a value of a type about which the generator states nothing, and a function without a lemma. In the library's closed walks that happens 14 times, each time for a function.
- **Where the walk fails**, the bindings are expanded and the generator's own tactic runs.

I started with monotonicity, then took the other five. All six share.

**Local lemma or table of proved goals?** The brief allows either. A table needs a key that holds the goal and everything it depends on: the local context, the supply, the type, the instances, the environment and the metavariables. If one is left out, a proof of one goal may be offered for another; the kernel would refuse it, so the cost would be a missing proof, not a false one. With a local lemma there is no key. It also gives smaller proofs, since the lemma is stated once in the term. A table would do better where one subterm occurs twice without a binding, which the lifter doesn't produce from a shared value.

## 4. Measurements

Four virtual cores, Intel Xeon at 2.10 GHz, Lean 4.36.0, nothing else of mine running. Each run is a new process, started by `lake lean`, which applies the options of `lakefile.toml`. The script stops if they are missing. The arms take turns, and another one goes first in each round. Three rounds, 300 s timeout. Medians, with the least and the greatest in brackets. `scripts/i25/results.txt` has every phase.

The families are those of I24. `call k` is `share k` over a call: three of its six proofs are refused, today and in the trial, so it shows what the fallback costs.

**The whole command, in milliseconds.**

| Case | Today | The same walk, counted | Trial |
| --- | --- | --- | --- |
| `share 2` | 205 (177–261) | 206 (203–255) | 190 (185–313) |
| `share 4` | 393 (378–459) | 350 (297–385) | 334 (287–415) |
| `share 6` | 698 (651–877) | 754 (597–1,040) | 373 (369–556) |
| `share 8` | 2,727 (1,691–2,808) | 2,137 (1,722–2,860) | 497 (488–701) |
| `share 10` | 7,938 (6,511–9,069) | 8,758 (8,098–11,494) | 648 (603–801) |
| `share 12` | 37,023 (27,968–39,283) | 40,891 (34,603–44,274) | 945 (943–1,121) |
| `right 8` | 438 (408–602) | 508 (427–552) | 445 (399–587) |
| `right 16` | 1,210 (1,040–1,391) | 1,347 (1,111–1,473) | 1,180 (1,097–1,328) |
| `full 4` | 1,108 (888–1,350) | 1,144 (1,002–1,230) | 1,285 (1,057–1,378) |
| `full 5` | 4,436 (3,169–5,607) | 3,671 (3,363–4,203) | 3,708 (3,690–4,721) |
| `call 8` | 996 (987–1,047) | 1,433 (934–1,567) | 493 (466–656) |
| `call 10` | 3,440 (3,194–4,731) | 3,505 (3,106–4,592) | 1,240 (1,220–1,781) |
| `call 12` | 13,780 (11,329–13,821) | 12,416 (12,153–17,175) | 1,750 (1,062–1,921) |

One further run each: `share 16` takes 1.9 s in the trial and was stopped at 300 s today; `share 24` takes 3.0 s and `share 32` 4.9 s in the trial. `right` and `full` have no bindings, so the trial hands them to the generator's own tactic, and nothing changes.

**The six proofs, in milliseconds, today → trial.** Each includes its unfolding, walk, registration and kernel check.

| Case | mono | good | typed | alts | legal | keys |
| --- | --- | --- | --- | --- | --- | --- |
| `share 8` | 278 → 27 | 332 → 40 | 1,315 → 312 | 205 → 27 | 301 → 47 | 228 → 34 |
| `share 10` | 678 → 26 | 951 → 43 | 3,156 → 368 | 809 → 22 | 918 → 39 | 1,240 → 30 |
| `share 12` | 3,091 → 34 | 4,213 → 57 | 15,378 → 562 | 3,319 → 34 | 4,184 → 62 | 4,664 → 46 |
| `call 12` | 2,911 → 33 | 2,461 → 59 | 423 → 381 | 399 → 318 | 366 → 342 | 6,778 → 41 |

In "typed" on `share 12` the walk itself went from 15,548 ms (counted) to 57 ms. The rest of its 562 ms lies outside the walk, and by I24's profile that is mostly `ctx_flat`.

**Sizes of the proofs, as a tree / distinct subterms.**

| Case | mono | good | typed | alts | legal | keys |
| --- | --- | --- | --- | --- | --- | --- |
| `share 8`, today | 91,743 / 197 | 186,993 / 382 | 62,457 / 241 | 57,367 / 168 | 191,085 / 229 | 53,293 / 223 |
| trial | 979 / 255 | 1,982 / 353 | 1,118 / 267 | 928 / 194 | 2,408 / 303 | 824 / 293 |
| `share 12`, today | 2,318,431 / 273 | 4,661,361 / 668 | 1,425,401 / 333 | 1,343,511 / 232 | 4,726,893 / 317 | 1,277,997 / 307 |
| trial | 1,451 / 355 | 3,006 / 501 | 1,662 / 367 | 1,368 / 266 | 3,656 / 419 | 1,184 / 401 |

**Kernel, `Meta` and memory**, the six proofs together. The kernel column is a second check of the finished proofs. The `Meta` column is `Meta.check` on them, which the generators don't call. Memory is what the command added to the process's peak.

| Case | Kernel, ms | `Meta.check`, ms | Memory, MiB |
| --- | --- | --- | --- |
| `share 8` | 14 → 9.4 | 311 → 22 | 55 → 27 |
| `share 10` | 46 → 8.4 | 4,616 → 19 | 152 → 27 |
| `share 12` | 214 → 13 | 113,175 → 30 | 557 → 36 |

## 5. When a hypothesis may be used

There is no table, so nothing is looked up. A lemma is a hypothesis about one bound variable, in the local context of the goals that may use it.

| To be told apart | What does it | Test in `I25Binding` |
| --- | --- | --- |
| Binders with one spelling | each binding makes a new local variable | `shadowing`, `capture` |
| Two calls with one text | two bindings, two lemmas | `two calls` has 4 + 2 lemmas, `one call, read four times` has 2 + 1; `twoCalls` keeps its answers 0, 1, 1, 2 |
| Types and local instances | they are in the hypothesis's type, which the unifier compares | `two types` |
| Supply paths, scopes, contexts | the same | every row; `below two choices` for a scope that grows |
| Environments | nothing outlives a walk | after a failed command the same command does all its work again |
| Undetermined metavariables | the value is copied | the last test |

In every case the kernel checks the finished proof against the generator's statement. The tests also run `Meta.check` on each proof. That found one mistake of mine: a first version wrote the proof with `have`, whose body may not use the value, and the kernel accepted it although `Meta` did not. It is now a function applied to the value and its lemma.

**Still expanding: some proofs of key consistency.** The generator makes up to three attempts at the keys. The later two first share a guard, or a recursive call, that is handed to another call. The trial has only the rule for a binding, so such a program goes back to the expanded form. A program with many nested bindings and such a call would still double, for this one proof of the six.

## 6. What changes, and what doesn't

**Single programs.** `I25Binding` runs 30 programs by the generator and by the trial, from the same environment, and compares constants, kinds, statements, axioms, recorded proofs, binder origins, the reason for each refusal, and messages. 27 are the same. In three the trial has more proofs: keys in `under a choice` and `pair`, goodness and legality in `call in each alternative`. Nothing is missing anywhere.

**Failures.** A fault injected into each proof, and into the whole command, leaves the same as by the generator. A failed command followed by the same command leaves what a clean run leaves. One fault point is no longer reached: `keysSides` lies in the generator's last attempt at the keys, and the trial's first attempt succeeds.

**The library.** `scripts/i25/library.py` copies the repository, gives the trial to every generator, and builds, tests and audits the copy.

| Attempts at a proof in the library, programs with a binding | mono | good | typed | alts | legal | keys |
| --- | --- | --- | --- | --- | --- | --- |
| proved with the bindings kept | 1,035 | 1,021 | 838 | 922 | 892 | 943 |
| proved only after expansion | 2 | 1 | 1 | 1 | 1 | 61 |
| refused in both forms | 5 | 7 | 127 | 89 | 51 | 103 |

The copy builds with `--wfail` and passes `lake test`. `lake exe coverage` reports the same key proofs by form, and no difference between expected and checked pairs. It finds two pins changed, because of the new proofs below.

- **Two tests fail**, and I ran the copy with the generators' own tactics in those two modules. `P24Tests` injects a fault at the point that is no longer reached, on a program whose keys are now found earlier. `V26Keys` prints the call sites inside the value that a key proof shares, and in the trial's proof that place holds the bound variable. Its substance holds: the two calls with one text are shared apart.
- **24 more proofs**, for four definitions: `addTwo`, `letFn` and `twoHaz` in `V10Tests`, and `e5addTwo` in `E5Registration`. All are goodness and legality, and what follows from them. The cause: a call is bound and then used inside an alternative, where the scope is larger. The generator can carry a hypothesis about a value into a larger scope, but not its hypothesis about every call. The trial has the lemma about the bound value, and carries that.
- **The controls of Q16 and REP7** are in the copy, and their modules (`Q16`, `REP7Read`, `REP7Refused`) build unchanged.

## 7. The smallest change worth carrying to production

1. **Keep the binding when unfolding**: `simp -zeta only` in `unfoldTac` (`Cleap/Meta/Evidence.lean`) and at the six other places that write `simp only [$unf,*]`.
2. **The rule for a binding** in `MonoTac.walk`: `bindStep` and its helpers, about 150 lines. The predicates exist already.
3. **`widen`**, 12 lines: a scope that is larger by several choices.
4. **The fallback**: on failure, expand and walk as today. It keeps the reason of every refusal.

Then change the two tests above, and regenerate the pins of `E5Registration` and `V10Tests`.

**Shifted costs.** **A refused program is tried twice**, once with its bindings and once expanded. For the three refused proofs that costs little here, and the ranges overlap. The refused typing took 531 ms (402–545) on `call 10` and 349 ms (333–452) today, but 381 ms (320–579) on `call 12` and 423 ms (345–561) today. The whole command is faster on both. A small program with bindings costs about as much as before; `share 2` was 190 against 205 ms, with overlapping ranges. A build of the whole library took 865 s with the trial and 859 s without it, once each, and the times of the modules add up to 3,008 and 3,020 s: the library has few deep bindings. No work moves to the kernel, to registration or to memory.

**What it doesn't touch.** `ctx_flat` takes most of what is left on queries with many sites (step I26), and is most of the remaining "typed" column here. `Meta.check` in `addGenTheorem` is not called for these six proofs.

**Not needed first:** the sharing of guards handed to a call, which would remove the last doubling. The three attempts at the keys could then become one. That is a larger change, and I haven't tried it.

## 8. Differences from the brief

- The trial is a test module, `Cleap/Tests/I25Walk.lean`, and not `Cleap/Bridge/I25*.lean`. Several tests pin lists of bridge modules, and a prototype has no place in them.
- "Unused bindings": the lifter drops a binding that nothing reads, so the walk never meets one. The two tests show that; a binding read only by an unused one is dropped as well.
- The extra proofs are more than the brief asked for. They come with the rule and can't be separated from it without extra code.

## 9. Evidence, by kind

- **Proved:** every proof that a generator emits is checked by the kernel, with at most `propext` and `Quot.sound`. No theorem says that the walk always finds a proof, or that its work is linear.
- **Finite controls:** the 30 programs, the chains of two to six bindings, the library.
- **Measured:** section 4, on one machine. Section 11 has a comparison with and without the compiler option.
- **Trusted inputs:** the kernel; Lean's clock; that the scoped tactics are what runs, which the counters show; that the copy of the lift in `scripts/i25/measure.lean` does what the command does (I24 compared the names it leaves).

## 10. Commands and outcomes

On `c524fd6` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1918 jobs |
| `lake test` | passed: 38,111 declarations, no violations |
| `lake exe coverage` | passed: 37,527 pairs in 793 modules, no pin changed |
| `lake exe inventory` | passed after `--write`: 854 modules, no excepted edge |
| `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, with the new files added to git | passed |
| `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c` | a and c passed; b stopped at `153-I21-value-readers.sh`, which found a `value?` in a test of mine, and passed from there on after the correction |
| `python3 -m mypy --strict scripts/i25/measure.py scripts/i25/library.py` | passed |
| `scripts/i25/measure.py run RAW`, by `lake lean`, then `share 16` for today and the trial, and `share 24` and `share 32` for the trial, with `--processes 1` | section 4 |
| `scripts/i25/library.py COPY --generators Cleap.Bridge.P24Tests Cleap.Bridge.V26Keys --commands "lake build --wfail" "lake test" "lake exe coverage"` | section 6 |
| the same with `--off` and only the build | section 7 |

Left to CI: a build from nothing, and the integration scripts' self-tests. This step doesn't change those scripts.

## 11. The timings before the correction

`lakefile.toml` sets `backward.match.sparseCases = false`. It decides how Lean compiles a `match`, and so what the generators have to work through. `lake build` and `lake lean` apply it, and `lake env lean` doesn't. My script used `lake env lean`. Step I31 found the fault.

The whole command in milliseconds, medians with the least and the greatest:

| Case | Today, option missing | Today, corrected | Trial, option missing | Trial, corrected |
| --- | --- | --- | --- | --- |
| `share 2` | 212 (181–265) | 205 (177–261) | 246 (226–282) | 190 (185–313) |
| `share 4` | 350 (317–372) | 393 (378–459) | 343 (338–381) | 334 (287–415) |
| `share 6` | 747 (698–919) | 698 (651–877) | 515 (452–521) | 373 (369–556) |
| `share 8` | 2,471 (2,426–2,653) | 2,727 (1,691–2,808) | 595 (531–700) | 497 (488–701) |
| `share 10` | 8,975 (6,970–8,981) | 7,938 (6,511–9,069) | 962 (906–982) | 648 (603–801) |
| `share 12` | 38,664 (35,523–39,966) | 37,023 (27,968–39,283) | 1,195 (1,167–1,421) | 945 (943–1,121) |
| `right 8` | 689 (594–719) | 438 (408–602) | 669 (561–687) | 445 (399–587) |
| `right 16` | 1,829 (1,342–1,842) | 1,210 (1,040–1,391) | 1,672 (1,631–1,968) | 1,180 (1,097–1,328) |
| `full 4` | 1,270 (1,256–1,615) | 1,108 (888–1,350) | 1,366 (1,326–1,503) | 1,285 (1,057–1,378) |
| `full 5` | 6,032 (5,944–6,497) | 4,436 (3,169–5,607) | 6,009 (5,260–6,970) | 3,708 (3,690–4,721) |
| `call 8` | 1,215 (1,061–1,372) | 996 (987–1,047) | 637 (480–726) | 493 (466–656) |
| `call 10` | 4,428 (4,263–4,872) | 3,440 (3,194–4,731) | 1,462 (1,357–1,618) | 1,240 (1,220–1,781) |
| `call 12` | 15,659 (12,989–16,317) | 13,780 (11,329–13,821) | 1,468 (1,403–1,510) | 1,750 (1,062–1,921) |
| `share 16` | more than 300 s | more than 300 s | 1,300 | 1,889 |
| `share 24` | – | – | 2,800 | 2,991 |
| `share 32` | – | – | 5,300 | 4,863 |

- **What was affected:** every timing of a single program, in sections 1, 4 and 7.
- **How much of the difference is the option.** The two series were run hours apart, and this machine's speed varies. So I ran three programs with and without it in turn, four times each, by today's generator. The "typed" proof of `full 5` takes 3.1 s (2.9–3.6) with the option and 5.6 s (4.3–6.3) without it, and that of `right 16` 0.87 s (0.76–0.95) and 1.2 s (1.1–1.4). The whole command on `share 10` takes 7.2 s (6.3–8.6) and 8.0 s (6.8–8.4), which is within the noise. So the option matters for programs with many sites, through `ctx_flat`, and hardly for nested bindings.
- **What wasn't:** the tests in `I25Binding`, the trial build of the library and its comparison build, and the audit. Lake ran them, with the option. The two whole-library times of section 7 therefore stand.
- **The counts agree.** All 1,371 counts of goals, lemmas, refusals and proof sizes are the same with and without the option.
- **The recommendation stands.** The doubling comes from the unfolding, which the option doesn't touch.

`scripts/i25/results.txt` has the corrected phases, and `scripts/i25/results-without-option.txt` the old ones.
