# Report: step CA29A (one proof rule for calls with three numbers)

27 December 2026 · Claude for Timothy Barbour · Brief: CA29A in [`doc/TASK-AGDA-CA29.md`](../TASK-AGDA-CA29.md) · Builds on [CA11H](REPORT-CA11H.md), [CA12F](REPORT-CA12F.md) and [CA19F](REPORT-CA19F.md) · Trace [`doc/trace/CA29A.md`](../trace/CA29A.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29A/`](../../agda/clients/CA29A), [`agda/test/refused/CA29A/`](../../agda/test/refused/CA29A), [`agda/ca29a/`](../../agda/ca29a)

## 1. Answer

**One private rule serves every generated function of three numbers** (`Call.Called`). A client gives its generated term, its generated program and the translation of its body. It gets the certificate for all three numbers and every fuel. The rule is proved once and used for two functions:

| Client | What is different about it |
| --- | --- |
| CA11H's `change` | the target comes first, and the two draws are independent |
| CA19F's `bundle` | the target is the second number, the second draw depends on the first, and one count is used three times |

**The shared library already has the hard part, for any number of arguments.** `Link.Spine.call-of` has been there since 24 December (CA12F, taken over with CA11J). CA11H's private proof was written seven hours before that. CA21O, CA23N and CA26L copied it later, and [CAU1](REPORT-CAU1.md) copied it for the guide's problem. All of these copies were avoidable: with `Link.Spine` the 15 lines of the proof become two.

**So no new shared proof rule is needed.** What could still be shared is a convenience of 28 lines (section 4).

## 2. The rule

`Link.Spine` lists the arguments one after the other, each with its translation at the place that the generator takes. For three numerals:

`call-of s (ε⁺ ▹⁺ numᵗ a _ ▹⁺ numᵗ b _ ▹⁺ numᵗ c _) fᵗ`

Agda finds the three places. That the arguments make no choice of each other's is proved in the library, by one induction over their number. `Controls.four` does the same with four numerals, for CA19F's `wider`, without a new rule.

## 3. What stays with each definition

| Evidence | `change` | `bundle` |
| --- | --- | --- |
| The generated term and program | `changeᴱ`, `changeᴸ` | `bundleᴱ`, `bundleᴸ` |
| The translation of the body | CA11H's `changeᵗ`, by `derive` | `bundleᵗ`, by `derive`: one line |
| Translations by hand of the functions that match on a number | CA11H's `minusᵗ`, `settledᵗ` | the same two |
| The order of the numbers | target, ones, twos | bound, target, threes |

Nothing else is specific. The certificates speak of what the earlier steps run: `change-certified` of CA11H's own source, tree and result, and `bundle-certified` of the tree that CA19F's package searches. CA19F's report left the second one open.

## 4. Lines saved, and a candidate signature

I put `Link.Spine` in place of the four copies, on a copy of the repository ([`landed.patch`](../../agda/ca29a/landed.patch)). Types and names stay the same.

| File | Lines out | Lines in |
| --- | --- | --- |
| `CA11H/Linked` | 17 | 5 |
| `CA21O/Source` | 16 | 4 |
| `CA23N/Query` | 16 | 4 |
| `CA26L/Query` | 18 | 6 |
| Together | 67 | 19 |

Agda accepts the four changed files and the 41 modules that import them directly.

With `Called`, a new client is shorter still. In CA21O, 30 lines of code come after the translation of the body. In `Clients`, `bundle` needs three: the module, and the type and the body of the certificate.

**The smallest candidate** has one theorem, over the shared modules only:

`certified : Translates e f → (a b c fuel : Nat) → Certificate (source-of a b c) (tree a b c) fuel (search fuel [] (tree a b c))`

for `e : Exp (∅ ▸ nat ▸ nat ▸ nat) τ` and `f : Supply → Natᴸ → Natᴸ → Natᴸ → Lifted τ`, where `source-of` and `tree` are the obvious call and its tree. It imports twelve modules of `agda/src` and no earlier step.

## 5. What is refused

| Case | Agda says | What it would cost |
| --- | --- | --- |
| `bundle` with its first two numbers exchanged in the program (`SwappedNumbers`) | `t != b` | other answers: (2, 0), (0, 1) for bound 2 and target 4, and (1, 0) the other way round (`Controls.in-order`, `swapped`) |
| The callee gets the arguments' part of the supply (`WrongSupply`) | `false != true` | nothing for plain numerals, see below |

**For numerals the wrong supply does no harm by itself,** because a numeral makes no choice. It matters as soon as an argument is drawn. `Controls.shared-place` draws a bound at the place of the callee's first draw, and one of two answers is gone. The rule keeps the generator's places in every case, so a client needn't know which one it has.

## 6. Limits

- The arguments are closed numerals. A call with drawn arguments has the same shape in `Link.Spine`, with their own translations in place of `numᵗ`.
- Results are numbers or pairs of numbers, as in the rest of the study.
- Functions that match on an argument still need a translation by hand.
- Nothing here runs: the step has no compiled program and no times.

## 7. Recommendation

1. **Use `Link.Spine.call-of` in new clients now.** It is shared already, and needs no decision.
2. **Mention it in the guide.** The 20 lines that CAU1 had to copy become two. That is for CAU1's owner, who hasn't been sent any change.
3. **Leave the four landed copies.** They are right, and changing them saves 48 lines only. The patch is there if they are touched anyway.
4. **Whether `Called` becomes shared is for Tim.** I would wait for a third client that wants it.

## 8. Reproducing this

- From `agda/`: `agda clients/CA29A/Clients.agda` and `agda clients/CA29A/Controls.agda`.
- The four copies: `git apply --directory=agda agda/ca29a/landed.patch` on a disposable copy, then check the four files.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca29a/roots.txt)`: passed.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit. Its parts run in CI, and not here.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged. No holes or unresolved assumptions.
