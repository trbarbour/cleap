# A Boolean that is proved false and printed as true (Agda issue 6990)

A standalone version of the program in [agda/agda#6990](https://github.com/agda/agda/issues/6990), which Nils Anders Danielsson (nad) reported in November 2023. The original postulates erased univalence, its computation law, and that `not` is an equivalence. Here everything that is proved is checked under `--safe`, with only Agda's builtin modules. The equivalence that swaps the Booleans is proved in the style of the example in [#8974](https://github.com/agda/agda/issues/8974).

| File in [`example/`](example/) | `--safe` | What it is |
| --- | --- | --- |
| `Unbox.agda` | yes | The match that issue 6990 says should be rejected |
| `Swap.agda` | yes | An erased path from `Bool` to `Bool` that swaps its elements. The type of a Boolean with an erased proof that it is false |
| `Flipped.agda` | yes | A Boolean, and the proof that it is false |
| `Control.agda` | yes | The same claim for a program with an explicit map, which doesn't use `Unbox` |
| `Print.agda` | **no** | Output: one postulate, bound to a Haskell function |
| `Main.agda` | **no** | Prints the Boolean of `Flipped` |
| `MainControl.agda`, `MainTrue.agda`, `MainFalse.agda` | **no** | Print the control's Boolean and the two literals |

## By hand

With Agda 2.8.0 or later and GHC, in a copy of `example/`:

```sh
agda --no-libraries Flipped.agda              # accepted, with a warning at Unbox.agda:13
agda --no-libraries --compile Main.agda
./Main                                        # prints true
agda --no-libraries --compile MainControl.agda
./MainControl                                 # prints false
```

## All at once

```sh
./replay.sh [agda] [directory for the logs]
```

It needs `agda` and `ghc` on the `PATH`, and takes about half a minute. It repeats the steps under four policies for warnings, each in a new directory, and compares the table with [`expected.tsv`](expected.tsv). Exit code: 0 if the defect shows as recorded, 1 if the controls hold and something else changed, 2 if a control failed, so that nothing is decided. With Nix, [`compilers.nix`](compilers.nix) provides the three compilers that we used. [`recorded/runs.txt`](recorded/runs.txt) has their versions.

[`upstream-tests/`](upstream-tests/) holds proposed tests in the layout of Agda's own `test/` directory. They haven't been submitted. The two in `Fail` fail until the issue is fixed. Until then they can go in `test/Bugs`, with `Bugs/Issue6990.warn` beside the first.
