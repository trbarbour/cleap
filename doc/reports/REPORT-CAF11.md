# CAF11: testing the audit's check of tokens

26 December 2026 · Base `01be3ec` with [PR 871](https://github.com/trbarbour/cleap/pull/871) · Brief: CAF11 in `doc/TASK-AGDA-CA24.md` ([PR 866](https://github.com/trbarbour/cleap/pull/866)) · [Trace](../trace/CAF11.md)

## 1. Results

The brief asks to test the check of tokens that [CAF10](REPORT-CAF10.md) proposed, before it goes into the audit. Tim approved it before the brief was written, and PR 871 builds it in. So this report tests the check as PR 871 has it.

1. **It finds every borrower I made, and refuses no correct module that I made:** 47 cases of 47.
2. **It refuses nothing in the study,** and costs no time that I could measure.
3. **Two mistakes of CAF10's prototype came out, and PR 871 corrects both.** One would have refused correct modules. The other hid a borrower.
4. **The comparison works on another Agda.** With 2.9.0 all small cases and all orders give the same results. All 744 audited roots are accepted there, and each of the 798 modules gives the same interface by itself.

**I recommend keeping the rule of PR 871 as it is.** Nothing here needs a decision.

## 2. Three checks compared

`agda/caf10/trial.py kinds` compares the rule on names (PR 807), the rule on tokens and Agda on the module by itself ([`kinds.txt`](../../agda/caf10/recorded/kinds.txt)).

| | Names | Tokens | By itself |
| --- | --- | --- | --- |
| Seven ways to borrow, in a public definition | Seen | Seen | Refused |
| The same in a private or unnamed definition | **Not seen** | Seen | Refused |
| Their twins with the import | Nothing | Nothing | Passes |

Seven controls are easy to misjudge. The tokens and Agda by itself agree on each:

| Control | Borrows |
| --- | --- |
| A `let` without `in`, in a `do` within a `with … in` | Yes |
| The same with the import | No |
| A `with` without `in`, and later a `do` with both kinds of `let` | No |
| A `let … in` within a `with` without `in` | No |
| Comments, names such as `x3`, the number of a fixity, the text of a warning | No |
| A number of a type of its own, by `Agda.Builtin.FromNat` | No |
| A plain number, beside another module that brings `FromNat` | No |

## 3. The two mistakes

**A harmless spelling taken for a use.** Agda gives the 6 in `infixl 6 _and_` the kind of a number, and the text in a `WARNING_ON_USAGE` pragma the kind of a text. Neither needs a builtin. The smallest wrong refusal is a module with one fixity and no import of `Agda.Builtin.Nat`. The study has no such module, so CAF10 didn't see it.

**A missed import.** The smallest case:

```agda
f x with (do
    let y = x
    z ← y
    z) in e
```

The prototype gave the `in` to the `let`. Agda's parser accepts a `do`, a `λ` or a `let` in the expressions of a `with` only within brackets. So the check now matches brackets, and a bracket's end closes whatever was opened in it. By that grammar the rule is exact. I tried nine nestings on the pin, and that is evidence, not a proof about the parser.

**Syntax that the check doesn't know.** A token of another kind is ignored. That can miss a borrower, and never refuses a correct module. But if a number or a text can't be one, or a bracket has no partner, there is no verdict, because then the tokens aren't those of the source.

## 4. The present study

On the 694 modules that CAF10 kept, with the rules of PR 871:

- 384 modules write a token that asks for a builtin. None borrows.
- All brackets match, also in Agda's own 36 modules.
- Reading all interfaces took 19.1 to 20.7 seconds without the check and 19.4 to 21.8 seconds with it, three runs each.

The whole audit passes with the rule.

## 5. Rehearsal of a new pin

`trial.py` now takes `--agda v290`, and builds its programs and CAF2's reader against Agda 2.9.0 ([`v290.txt`](../../agda/caf10/recorded/v290.txt)). The study's pin is unchanged, and changing it is Tim's decision.

| | On the pin, 2.8.0.2 | On 2.9.0 |
| --- | --- | --- |
| Small cases | 47 of 47 | The same, line for line |
| Orders | 216 of 216 | The same, line for line |
| All roots together | Passes | Passes: 744 roots, 798 modules, 560 s |
| Borrowers | None | None, by names and by tokens |
| Each module by itself, same interface | 694 of 694, in CAF10 | 798 of 798, 253 s on four cores |

- **One of the 798 needed a second run.** Four runs at once used up the machine's 15 GB, and `CA10A.Controls`, the largest, was killed. By itself it gave the same interface.
- **The Cubical library of the pin, 0.9, isn't accepted by 2.9.0.** `Cubical.Core.Primitives` fails with a parse error. No audited module uses the library, so the rehearsal has an empty one in its place. A real change of the pin needs another version of the library for the provisional modules.
- **Is there a new way to borrow in 2.9.0?** I compared where the two versions' scope checker and type checker ask for a builtin, and their keywords. I found none that needs no name. That is a reading of the source.

**For a real change of the pin:** add the new Agda to `agda/caf10/toolchain.nix`, run `kinds`, `orders` and `whole` on it, and compare where the two versions ask for builtins. That took about 20 minutes here.

The rehearsal covers the audited roots only. It doesn't run the refusals, the clients' programs or the generator on 2.9.0, so it doesn't say that the study is ready for it.

## 6. Limits

- The seven ways come from reading Agda's source. A way that isn't on the list, in a definition that Agda drops, is seen only by checking each module by itself.
- The small cases show the rules at work and prove nothing about Agda.

## 7. Replay

```sh
python3 agda/caf10/trial.py kinds                          # half a minute
python3 agda/caf10/trial.py --agda v290 kinds              # the same on 2.9.0
python3 agda/caf10/trial.py --agda v290 orders             # half a minute
python3 agda/caf10/trial.py --agda v290 whole DIRECTORY    # 14 minutes on four cores
```

Run them from the repository's root.
