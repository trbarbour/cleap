# Report: step CA16E (renaming under binders, checked without the generator)

25 December 2026 · Claude for Timothy Barbour · Brief [CA16E](../TASK-AGDA-AFTER-559.md#ca16e) · Continues [CA13F](REPORT-CA13F.md) · Trace [`doc/trace/CA16E.md`](../trace/CA16E.md) · Baseline `699aec04` (#559) · Sources [`agda/clients/CA16E/`](../../agda/clients/CA16E), [`agda/test/refused/CA16E/`](../../agda/test/refused/CA16E), [`agda/ca16e/`](../../agda/ca16e)

## 1. Answer

**The generator treats the parameters under nested binders correctly in every form tried.** Ten declarations, among them CA13F's six forms, were written a second time with their three number parameters in another order. The generator's terms equal the terms written by hand, and they equal what an independent renaming makes of the original terms.

**The renaming itself is proved right for the whole source language.** It obeys the laws for identity, composition and binders. A renamed term also has exactly the derivations of the original one, in the same order.

**Identity and composition are not enough to test a renaming.** One wrong version, which moves the bound variable too, passed every identity and composition check that I made. The law for binders refutes it.

**One question per form is a sufficient test.** With t = 0, b = 2 and c = 1 all ten forms have different answers. There, each form also shows every mistake in the renaming that any small question to it shows. CA13F's six forms need one addition: none of them has a third binder, so none notices a mistake that starts there. The form `deep` does.

Nothing shared was changed.

## 2. The reference

[`Rename`](../../agda/clients/CA16E/Rename.agda) renames by a function on variables. Going under a binder, `lift r` keeps the new variable and moves the result for each older one a place further out. The two binders of a recursion step are two such lifts. The module imports the source language and lists, and not the generator or its helper `expandBinds`.

| Statement, proved for every term and context | Name |
| --- | --- |
| The identity renames nothing | `rename-id` |
| Renaming twice is renaming once by the composition | `rename-∘` |
| A term moved under a binder and then renamed there is the renamed term, moved | `under-binder` |
| `lift` is the only choice that keeps the new variable and obeys the last law for variables | `lift-only` |
| A permutation is undone by its inverse | `undone` |
| If `r` keeps different variables apart, the renamed term has the derivations of the original one in the environment read through `r`: the same results, in the same order, with the demands moved along | `Interpret.renamed` |
| For a permutation, the derivations correspond one to one | `Interpret.permuted≅` |
| The project's own `Unfold.rename` gives the same terms | `Shared.same-rename` |

The condition in `renamed` is needed. If two variables become one, the demand on that one counts for both. `Mistaken.merged-demands` is an example.

## 3. The finite checks of the generator

These concern ten declarations and are no theorem about the generator.

The first six forms are CA13F's: `ignoring`, `asking`, `unread`, `drawn`, `renamed`, `inside`. (CA13F's report counts five; there are six.) The bound term of `inside` contains a further bind. `drawn` ends in `pair x y`, where the last binder can be contracted away. Four forms are new:

| Form, for t, b, c | Why |
| --- | --- |
| `deep`: x = t; y drawn up to b; z = x + c; the pair (z + b, y + x) | three binders, each part reading an older variable |
| `oneDraw`: x = t; y drawn up to b; the pair (y + x, y + c) | one draw, read twice |
| `twoDraws`: x = t; two fresh draws up to b, plus x and plus c | two draws under a binder |
| `passed`: x drawn up to c; the pair (`latter failure t`, x + b) | an unused argument that fails |

The second order is c, t, b, a rotation. An exchange of two parameters is its own inverse, so it would hide a renaming in the wrong direction.

| Check, for all ten forms | Module |
| --- | --- |
| The reference turns the first handwritten term into the second | `Agree` |
| The generator's terms are the handwritten ones, in both orders | `Programs` |
| The rotated program, with its arguments put back, equals the original one for every supply and all arguments | `Programs` |
| Both programs return the source's answers for the one question, each as often, and end by themselves | `Programs`, from `Regression` |

## 4. Mistakes in the renaming

All of these are well typed, because every variable is a number.

| Mistake | Identity law | Composition law | Law for binders |
| --- | --- | --- | --- |
| older variables renamed, but not moved a place further out | broken | not tested | not tested |
| older variables looked up by their place inside the binder | kept | broken | not tested |
| the bound variable renamed as if it were an older one | kept | kept in the two cases tested | broken |

The first row is the case that the brief asks for. With the identity on three parameters, the four variables under a binder should stay at 0, 1, 2, 3, and they go to 0, 0, 1, 2. The bound variable is right, and the newest parameter is now confused with it.

**Which forms show them?** `Mistaken` computes this for all ten.

| Mistake | Shown by answers | Only the term differs | Not shown |
| --- | --- | --- | --- |
| older ones not moved | all ten | | |
| older ones looked up inside | nine | `asking` | |
| bound variable renamed | nine | `asking` | |
| renaming in the wrong direction | nine | `asking` | |
| older ones not moved, from the third binder on | `deep` | | the nine others |

`asking` returns nothing whatever its parameters are, so a comparison of its answers says little. "Only the term differs" means that the answers agree for all values with a sum below 5.

## 5. Faults in the generator

[`agda/ca16e/faults.sh`](../../agda/ca16e/faults.sh) puts CA13F's five accepted faults, one at a time, into a copy of the generator. It then asks each form the one question. The table gives the original order.

| Fault | Wrong term | Wrong answers for the one question |
| --- | --- | --- |
| `outer-as-inner` | `asking`, `drawn`, `renamed`, `inside`, `deep`, `oneDraw` and none else | the same six |
| `exchanged` | all but `twoDraws`, `passed` | the same but `asking` |
| `bounds-exchanged` | all but `twoDraws`, `passed` | the same but `asking`, `unread` |
| `redrawn-nested` | all but `twoDraws`, `passed` | **`oneDraw` only** |
| `inlined` | `renamed`, `deep`, `oneDraw`, `twoDraws` | the same four |

- **`redrawn-nested` gives none of CA13F's six forms other answers for this question**, although all six terms are wrong. It draws a value again at each use. Only a form that reads one draw twice can show that.
- **The second order changes what a fault does.** With c, t, b the fault `inlined` makes the generator refuse `renamed`, where it silently accepts a wrong term for t, b, c. `bounds-exchanged` leaves `ignoring` and `asking` right in the second order. So the second order doesn't replace the first.

`passed` shows none of the five faults, and `twoDraws` only `inlined`. They are there because the brief asks for an ignored failure and for fresh draws under a renaming.

CA13F's three other faults aren't asked again, because the generator refuses them itself.

## 6. The smallest regression set

- **To tell the six forms apart:** the six forms, each asked once. The smallest values are t = 0, b = 1, c = 1. But b = c hides an exchange of the bounds, so I recommend **t = 0, b = 2, c = 1**. No smaller sum tells the forms apart and also shows the mistakes of section 4.
- **To notice every mistake and fault listed here:**
  - by comparing terms, `deep` alone is enough;
  - by comparing answers, `deep` and `oneDraw` are needed and enough. Only `deep` shows the mistake at the third binder, and only `oneDraw` shows `redrawn-nested`.

So the recommended set is CA13F's six forms with `deep` and `oneDraw`: eight questions. Comparing the terms as well costs nothing more and is the stronger test.

## 7. Limits

- The checks of the generator cover ten forms, two of the six orders, and number parameters only.
- "Smallest" is relative to the mistakes and faults listed. Another mistake may need another form.
- `lift-only` and the laws are about renaming variables by variables. Substituting terms isn't covered.
- Matches on pairs, and binders that bring two variables at once, are left to [CA14E](../TASK-AGDA-AFTER-528.md#ca14e).
- The theorem on derivations speaks of the source meaning. It says nothing of fuel or cost. Nothing was compiled or timed.
- `inside` returns its answers in another order than the source lists them, so the runs are compared sorted.
- The forms are private to this step. The shared fixtures and the registry are unchanged.

## 8. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, on a clean checkout of `3675ed6` at the baseline | Exit 0 in 17 minutes on four cores: all seven parts. The eleven modules were accepted and the six refusals refused as expected |
| `agda/caf2/run.sh roots`, same checkout, all eleven modules | Exit 0: all in the compatible core under `--safe -W error`. They reach 12 (`Rename`), 13 (`Expected`), 14 (`Interpret`, `Shared`, `Tests`), 17 (`Agree`), 19 (`Mistaken`), 37 (`Regression`), 42 (`Further`), 43 (`Rotated`) and 44 (`Programs`) modules |
| `agda/scripts/check.sh modules studies1 studies2 clients`, with the same files on `main` at `ac5ac43` | Exit 0 in 14 minutes. The other parts don't read these files and weren't run there |
| `agda/caf3/gate.py check --base origin/main`, on the same trial with this step's inventory | Passed |
| `agda/ca16e/faults.sh` | All six copies as expected, in about 8 minutes beside other work. Its self-test gives it a wrong term verdict, a wrong run, an unexpected fault and an unknown part, and it notices each |
| Refusals, each with an accepted twin beside the wrong line | Six: an older variable not moved, the bound one renamed, the other direction, two draws for one, two variables merged, the order of the parameters forgotten |

There are no postulates and no holes.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA16E/Programs.agda'
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA16E/Mistaken.agda'
agda/ca16e/faults.sh
agda/scripts/check.sh
```

**Proved, computed, assumed.** Section 2 is proved for all terms. The tables of sections 3 to 5 are finite computations of Agda's evaluator. I wrote the handwritten terms from the declarations, and nothing but reading connects them with the intention.

## 9. Recommendation

**Keep the reference and the eight questions as a private regression test**, as they are. `check.sh` already runs them. The script with the faulty copies is run by hand; it needs about seven minutes and is worth repeating when `expandBinds` changes.

**Not advised yet:** replacing `Unfold.rename` by the reference. They are proved equal, so it would gain nothing now.
