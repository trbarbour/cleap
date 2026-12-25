# Report: step CA12F (translate calls of any arity)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12F](../TASK-AGDA-AFTER-488.md#ca12f) · Trace [CA12F](../trace/CA12F.md) · Base `358a91a` · Sources [`agda/clients/CA12F/`](../../agda/clients/CA12F)

> **Since then** ([CA11J](../trace/CA11J.md), change 6): sections 6 and 8 are carried out. The rule is `Link.Spine`, the library's `derive` uses it, and `derive-any` and the refusal `LibraryArity` are gone. `Kics.Examples` has a call with three arguments, so `Coverage` now refuses both faults of section 4. The text below describes the step as it was at its own commit.

## 1. Answer

**Yes. One inductive rule covers calls with any number of arguments, and the unchanged generator already meets it.** [`Spine`](../../agda/clients/CA12F/Spine.agda) has two constructors, for no arguments and for one more. `call-of` turns a spine and the callee's translation into the translation of the call. The rules of `Link.Places` for none, one and two arguments are its first three cases, with the same types.

- **Generated functions of three and four arguments are proved** for arbitrary lifted input, any earlier decisions of the caller and any partial demand (`three-everywhere`, `four-everywhere`, and in general `call-everywhere`).
- **Swapped slots, colliding supplies and an ignored argument that is forced are all detected**, each by a refusal and by a proof that no translation exists.
- **A finding about our tests:** two faults inside the generator that show only from the third argument on pass its own replay and the library's evidence. The new rule refuses both (section 4).
- **The generator showed no limit on arity.** The narrower limits are in the proofs around it (section 6).

Everything is in the compatible core under `--safe`. No shared file was changed.

## 2. The rule

The generator gives a call at the supply `s` two parts: `left s` to the callee and `right s` to the arguments. The arguments take theirs from left to right. The one after `n` others chooses below `place n s = left (rightⁿ s)`.

| Asked for | Statement |
| --- | --- |
| Context and environment order | The first argument is the callee's outermost variable. `at-slot`: the variable `x` stands for the source argument and the lifted argument at `x`, and these two correspond |
| Placement | `Spine` requires each argument's translation at its own place |
| Separation from the callee | `callee-apart` |
| Separation of siblings | `places-apart`, for any two different positions |

**One induction replaces the pairwise proofs.** `used-apart` says that all that the first `n` arguments may choose is apart from all that is left. So adding an argument needs one step, and not a comparison with every earlier one.

**The separation concerns only the choices that an argument makes itself.** Nothing is claimed about what it reads. Two arguments may hold one choice of the caller's through a variable:

| Program, where `three a b c = pair (suc a) (b + (b + a))` | Answers |
| --- | --- |
| `bind x ⇐ coin inn three x x failure` | (1,0), (2,3) |
| `three coin (fresh coin) failure` | (1,0), (1,2), (2,1), (2,3) |

## 3. What it was applied to

The programs are in [`Programs`](../../agda/clients/CA12F/Programs.agda). `four` takes a pair in its third slot and makes a choice of its own. Two open callers permute their variables and nest a call of `three` inside one of `four`. The answers in [`Cases`](../../agda/clients/CA12F/Cases.agda) were worked out by hand and agree with the source meaning and with the search. For two of the lists I read the order on the source side off its output, and not the answers. The ignored last argument is a failure in both `unusedFailure` programs, and no answer is lost.

`turned-by-hand` uses the rule directly. The other proofs come from [`derive-any`](https://github.com/trbarbour/cleap/blob/49ee5310f5fd90acdd223b390a6b99a1e9a74c0f/agda/clients/CA12F/Derive.agda), a private macro that proposes a derivation for Agda to check. [`Matched`](../../agda/clients/CA12F/Matched.agda) adds a match on the middle one of three arguments, proved by the existing rule for recursion.

## 4. The controls

| Fault | Its effect | Excluded for every region by | Refused as |
| --- | --- | --- | --- |
| The first two slots exchanged | (1,2) becomes (2,1) | `not-swapped` | `SwappedSlots` |
| Slots 1 and 2 of `three` with one supply | (1,2) and (2,1) are lost | `no-collided-three` | |
| Slots 2 and 4 of `four` with one supply | (0,4) and (1,3) are lost | `no-collided-four` | `OneSupply` |
| An argument with the callee's supply | (2,4), (0,3) and (1,3) are lost | `no-collided-callee` | `CalleeSupply` |
| The ignored argument forced to its first constructor | A failure loses the answer, and a coin doubles it | `not-eager` | `EagerArgument` |

The proofs are in [`Faults`](../../agda/clients/CA12F/Faults.agda). Each refusal has a passing twin in its file. A fifth, `LibraryArity`, records that the library's `derive` stops at two arguments.

**Faults in the generator itself.** [`faults.sh`](../../agda/ca12f/faults.sh) changes a copy of `Kics.Lift` in two ways: from the third argument on, every argument gets the supply of the second; or the first two of at least three arguments are exchanged. Replay accepts both, because the same fault is made twice. So does the library's evidence for all its declarations (`Coverage`), which holds no call with three arguments. `Programs` is refused, at `freshFour` for the first and at `turned` for the second.

**What the rule can't see, and needn't.** If a callee ignores two slots, exchanging those two leaves the same program after unfolding. The rule accepts it, soundly.

## 5. How the proofs grow

[`arity.py`](../../agda/ca12f/arity.py) generates a caller `bind x ⇐ coin inn last x (suc x) x …` for each arity, and proves it. The counts are of the proposed derivation, computed by Agda and equal to a formula worked out from the rules.

| Arity | Rules and variables | Nodes that spell out places | Agda's time for the proof, ms |
| --- | --- | --- | --- |
| 1 | 10 | 9 | 1,103 |
| 2 | 14 | 20 | 1,039 |
| 4 | 21 | 41 | 1,197 |
| 8 | 35 | 101 | 1,318 |
| 16 | 63 | 293 | 1,823 |
| 32 | 119 | 965 | 1,875 |
| 96 | 343 | 7,493 | 10,253 |

**The rules grow linearly and the text of the places quadratically**, since each place is written out from the supply. The proof by hand grows with the number of arguments alone, because `place n s` is written with a number.

**The times are an indication only.** They are single runs, in three batches beside other work, without a reserved slot. About a second of each seems to be the replay of the whole registry, which every use of the macro repeats; I infer that from the time at arity 1.

## 6. Limits

- **`derive-any` stops at 96 arguments** in the family above. It has the depth bound of 99 that the library's macro has. At 97 it is refused with `too many arguments`. The rule has no bound.
- **Matches and recursions still need a certificate by hand**, at any arity.
- **A match on two arguments, a nested pattern and a function as an argument** are still refused by the generator. A function of many arguments is more likely to want the first.
- **Results and arguments** are numbers and pairs of numbers, as before.
- `derive-any` repeats about 60 lines of `Link.Derive`, which can't be extended from outside.

## 7. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, all seven parts on a clean checkout | All passed: 64 sources accepted, and 242 files of clients and refusals as expected, of which 11 are new |
| `agda/caf2/run.sh roots` for all six modules | All in the compatible core, reaching 35 to 52 modules. None excluded |
| `agda/ca12f/faults.sh` | Both faults accepted by replay and by `Coverage`, and refused in `Programs` |
| The library's evidence with `derive-any` in place of `derive`, on a temporary copy | `Coverage` accepted, all its declarations included |

**Trust.** The proofs rest on Agda 2.8.0.2 in its compatible mode and on basic builtin types. The macros reach the reflection builtins, and Agda checks what they propose. There are no postulates and no Cubical dependency. Nothing was compiled.

**Checked by Agda:** every statement above that names a definition, and the counts in section 5. **Observed at run time:** the times, and the verdicts of `faults.sh`. **Conjectured:** nothing that a conclusion rests on.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && for m in Cases Faults Matched; do agda clients/CA12F/$m.agda; done'
agda/caf2/run.sh roots clients/CA12F/{Spine,Derive,Programs,Cases,Faults,Matched}.agda
agda/ca12f/faults.sh
nix-shell agda/toolchain.nix --run 'python3 agda/ca12f/arity.py'
agda/scripts/check.sh
```

## 8. Recommendation

1. **Put `Spine` into `Link.Places`, and its one case into `Link.Derive`**, in one shared change by the coordinator. The three rules by arity can then go, or stay as names for the first cases. `derive-any` goes.
2. **Add one call with at least three arguments to `Kics.Examples` in that change.** Until then the library's evidence is blind to a whole class of generator faults.
3. **For CA12E:** a recursion with further arguments can take `at-slot` and `places-apart` as they are. I haven't tried the two together.

No decision from Tim is needed.
