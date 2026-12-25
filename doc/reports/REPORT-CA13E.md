# Step CA13E: evidence of freshness for recursion that chooses

24 December 2026 · Base `fc3044219e04c35b14e88c5f5226a5a1c39301d9` · [Brief](https://github.com/trbarbour/cleap/blob/main/doc/TASK-AGDA-PARALLEL-502.md#ca13e) · [Trace](../trace/CA13E.md)

## 1. Result

**Yes. The way from a step to its recursive call determines all of the evidence.** A user describes that way with the constructs of the source: "the call is in the second alternative of the step's own choice". From it follow, at every supply:

- the place that the call gets;
- the region that is left to the step;
- the proofs that this region is inside the step's place and apart from the call.

**The region is the largest possible.** A region meets the two premises of `rec⁺` on a step exactly if it lies in the inferred one (`only-beside`, `beside-enough`). So no choice of a better region is left to anybody.

Applied to the shipped `rec⁺`, this proves the translations of `upTo` and `shared` and of six new recursions. None of these proofs names a place, a prefix or a region, or argues about identities.

**Recommendation:** move `Beside` (133 lines, a third of them to prove that nothing more could be allowed) into the shared study when its generator work is next open, and `Step` with it once a producer writes the certificates of the parts (section 6). Nothing shared is changed here.

## 2. The evidence

A way is a list of turns, `L` or `R`, in the order in which they are taken from the step's place. For `upTo (suc n) = suc n ⁇ upTo n` it is `R ∷ L ∷ []`: right into the second alternative, then left, where every callee stands.

[`beside t s`](../../agda/clients/CA13E/Beside.agda) is the identity at each place where a turn is taken, together with the whole side that is not taken. Three facts hold by recursion on the turns: the call's room is below `s` (`follow-in`), so is `beside` (`beside-in`), and the two are apart (`fresh`). `split` shows that together they are everything below `s`. That gives `only-beside`.

**The order of the bits.** A supply has its last turn in front. So the bits put before `s` are the turns backwards. `R ∷ L ∷ []` gives `false ∷ true ∷ s`, which is `left (right s)`. Going on by `u` after `t` appends turns and prepends bits: `path (t ++ u) ≡ path u ++ path t`. The bits don't depend on the place (`follow-path`), which is why one prefix serves `rec⁺` for all supplies.

**A test at the root can't see a mistake in this order.** Putting the bits behind the parent gives the same place if the parent is empty (`same-at-root`). At the parent `right []` the call can then leave the parent's room altogether (`leaves-the-parent`).

## 3. The description of a step

[`Step r τ e f t`](../../agda/clients/CA13E/Step.agda) has a constructor for each position in which the call can stand: under `suc`, in a field of a pair, in either alternative of a choice, in the bound part or the body of a `bind`, and in an argument of a call with one or two arguments. Agda finds the source term `e`, the program `f` and the turns `t` from the constructors. A step has exactly one way to its call. What the way passes by brings an ordinary certificate for the whole of its place, so `shared` leaves the whole right side to `x + x`.

| Supplied by | What |
| --- | --- |
| The registry, independently of the proof | Both ends of each statement: source term and generated program |
| Inferred | Prefix, region, inclusion, freshness, translation of the step |
| By hand | Which argument is matched; the certificate of the arm for zero; the constructors on the way; the certificates of the parts passed by, callees among them |
| By hand, always `refl` | Four equations: the program unfolds at zero, at a successor, at a choice and at a failure. The macro `unfolds` writes them |

For `upTo` this comes to:

```
recursion upToᴸ here zero⁺ (chosen-right (λ s → suc⁺ s (var⁺ (left s) (there here))) recursive) (unfolds upToᴸ)
```

**A description can't be wrong unnoticed.** It meets the program only in the equation at a successor. The macro checks the four one by one and names the one that fails. It is not trusted: Agda checks what it writes.

## 4. Controls

Each file under `agda/test/refused/CA13E/` has an accepted twin.

| Fault | Refused at |
| --- | --- |
| Turns in reverse (`ReversedPrefix`), bits behind the parent (`BitsBehind`) | Successor equation |
| The step's choice at the root of the call (`StepAtCall`) | Successor equation |
| The same as a bare claim about regions (`RegionAtCall`) | Freshness; `root-refused` refutes it for all turns |
| A changed argument (`ShiftedArgument`), another callee (`WrongCallee`) | Successor equation |
| Another function's certificate, of the same type (`WrongCertificate`) | Certificate of the callee |
| Two calls at two places for one bound result (`TwoPlacesForOne`) | Successor equation |
| Two draws at one place (`TwoDrawsAtOnePlace`) | Separation of the two arguments |
| Two ways in one step (`TwoCalls`) | Type of the description |

**Freshness alone doesn't notice reversed turns.** A choice made at `s` is fresh for any call further inside (`fresh-though-crossed`). The equation is needed as well as the regions.

**One value twice, or two draws at one place.** The program is the same in both cases, and the source decides. Two calls at one place are one value, so they translate `shared`, which binds its result (`calledTwiceᵗ`). A coin at one place added to itself translates `bind x ⇐ coin inn (x + x)`, and provably not `coin + fresh coin`, since the answer 1 is lost (`one-place-isn't-two-draws`).

**A fault put into the generator.** [`fault.sh`](../../agda/ca13e/fault.sh) gives each call the supply of its whole clause, in a copy. The generator's own replay accepts that. The proof for `upTo` is refused at the successor equation.

## 5. Finding: `rec⁺` is stricter than `recᵗ`

The step that chooses at the root of its call is not always wrong. It depends on the arm for zero.

| Program | Arm for zero | What happens |
| --- | --- | --- |
| `rootedᴸ`, for `ends` | Chooses | The answer 0 is lost, though the search ends. No certificate exists (`no-rooted`) |
| `shiftedDownᴸ`, for `upTo` | Chooses nothing | Correct for every argument (`shiftedDownᵗ`) |

In the second program each step uses the root of the next place, and the next step the root of the one after. `rec⁺` refuses it, because it lets the arm for zero choose anywhere below the place. The older rule `recᵗ` accepts it with a smaller room for the whole recursion. I see no reason to relax `rec⁺`: the generator never places a choice so, and the strict rule lets a step be checked without looking at the other arm.

## 6. What still blocks automatic certification

1. **The certificates of the parts passed by.** `Link.Derive` makes such proofs, but its `term` is private and its public macro only takes a whole declaration. Making `term` public would let a producer read the way and the parts from the source term. This is the main obstacle.
2. **The arm for zero**, for the same reason.
3. **A certificate for each callee.** The table is written by hand, as for `derive`.
4. **A match whose step doesn't call itself.** There is no way to follow, so this description doesn't cover `isZero`. `rec⁺` still wants a prefix, for a place that the step leaves free.
5. **Calls with three or more arguments**, a match inside a step, and more than one matched argument.

Finding the constructors is no obstacle: the source term has one variable for the result, and the generator allows it one recursive call.

## 7. Scope

- The statements hold for all supplies and all arguments, for the pilot's generator and its placement of parts. A different placement needs other constructors. `Beside` stays as it is.
- A step whose parts choose nothing is covered as a special case. No rule for such steps from a pending PR is used.
- The answers written by hand in `Controls` are tests at small arguments. Nothing was timed, and no claim about speed is made.

## 8. Replay

```
agda/scripts/check.sh
agda/caf2/run.sh roots clients/CA13E/{Beside,Step,Equations,Programs,Applied,Controls,UpToAlone}.agda
agda/ca13e/fault.sh
```

The smallest checked witness is [`UpToAlone.agda`](../../agda/clients/CA13E/UpToAlone.agda).
