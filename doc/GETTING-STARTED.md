# A first session with CLeaP in Lean

Ask for a natural number between two endpoints. Then ask Lean to check why **4 is impossible between 1 and 3** and why **nothing at all is possible between 3 and 1**. These are different claims. You can try both before learning to write a proof.

## Prepare the checkout

Use a shell with Git, Lean and Lake. The Lean project uses Lean core and its own local packages. You can leave Agda, mathlib and the full audit out of this session.

```sh
git clone https://github.com/trbarbour/cleap.git
cd cleap
git rev-parse HEAD
cat lean-toolchain
lean --version
lake --version
```

With an existing checkout, start at its root and skip the clone. Keep the commit ID with your notes. This guide uses [the Lean sources at 73d6ec9](https://github.com/trbarbour/cleap/tree/73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422). Keep your current branch if you have work in progress.

The [toolchain file](../lean-toolchain) specifies **Lean 4.36.0**. Check the version before building. If you use [Elan](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/), run the commands inside the checkout so it sees the pin. A first use may need network access for the toolchain.

**On NixOS**, if you already have an exact 4.36.0 development shell, use it. Otherwise you can check what your Nixpkgs supplies with `nix shell nixpkgs#lean4 --command lean --version`. If it reports 4.36.0, enter `nix shell nixpkgs#lean4` and check both tools above. If it differs, use a [Nixpkgs](https://nixos.org/manual/nixpkgs/stable/) revision that supplies the pinned compiler and its Lake, or a working Elan environment. Keep the repository pin unchanged. A Nix shell supplies tools. Lake still compiles the CLeaP sources on the machine where you run it.

## Run the first example

From the repository root, run these separately. The first command builds the example and its dependencies. The second asks Lean to process the source again so you can see the messages even with a warm build cache.

```sh
lake build Cleap.Bridge.M2Client
lake env lean Cleap/Bridge/M2Client.lean
```

Look past the messages about generated declarations. Find the following phrases in order. The actual messages give additional evidence.

| Request in the [source file](../Cleap/Bridge/M2Client.lean) | What to look for | What it establishes |
| --- | --- | --- |
| `at13` | `has a result: 1` | 1 works. Other values may work too. |
| `at13v0` | `this value is excluded` | 0 violates the lower bound. |
| `at13v4` | `this value is excluded` | 4 violates the upper bound. |
| `at22` | `has a result: 2` | The endpoints can coincide. |
| `at31` | `no result at this input` | The two guards contradict each other. |

The last examples deliberately give the search zero nodes. A budget cut can appear alongside a checked answer. That combination is expected. [The tutorial](TUTORIAL.md) explains why and shows how to change the question.

## If something goes wrong

- **Missing module or object file.** Run the targeted build first. Check that it succeeded and that you used `lake env lean` from the same checkout.
- **No messages after a successful build.** Run the second command explicitly. Regression tests also use `#guard_msgs` to consume expected output. Start with the client.
- **Wrong compiler, missing executable or a toolchain download failure.** Resolve that before investigating the query. On a restricted machine arrange the toolchain on the build host first.
- **Build is large.** A single client still imports the proof infrastructure. Run one target at a time. A bare `lake build` selects the much larger project build.
- **A limit was reached.** Keep the exact message. Running out of resources alone settles neither the query nor the validity of submitted evidence.

For a reproducible report, save the commit ID, Lean version, command, edited query, expected result and full diagnostic. If you want the regression checks for this example, run `lake build Cleap.Bridge.M2Tests`. For the repository audit see [Checks](CHECKS.md).

**Next** · [Edit a query and use a generated theorem](TUTORIAL.md) · [Project assessment](LEAN-OUTLOOK.md)
