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

With an existing checkout, start at its root and skip the clone. Keep the commit ID with your notes. All replies in this guide and the tutorial were last compared with Lean's on 29 December 2026, at [0364a7d](https://github.com/trbarbour/cleap/tree/0364a7df7858bbbb21eb369ddd28fc76762095d9). Keep your current branch if you have work in progress.

The [toolchain file](../lean-toolchain) specifies **Lean 4.36.0**. Check the version before building. If you use [Elan](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/), run the commands inside the checkout so it sees the pin. A first use may need network access for the toolchain.

**On NixOS**, enter the shell that the repository supplies, at the root of the checkout:

```sh
nix-shell scripts/lu7/shell.nix
```

It fetches the official Lean 4.36.0 release, about 600 MB, and changes only what its programs need to start on NixOS. Git is in it too. The first time takes a minute or more, and about 4 GB. Nix may complain that the file `nixpkgs` was not found and then use Bash from your environment. That does no harm. If you already have an exact 4.36.0 development shell, use it. On 28 December 2026 neither the branch nixos-26.11 of Nixpkgs (4.35.0) nor the unstable one (4.37.1) supplied this version. Keep the repository pin unchanged. A Nix shell supplies tools. Lake still compiles the CLeaP sources on the machine where you run it. [A checklist](../scripts/lu8/OFFLINE.md) says how to go on without a network.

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

## Ask about the query itself

The commands above ask the example's **table**, the list of proof rules that its author allowed. `#logic_neg_find` asks about the **query**. It is the quicker first question: a search over whole numbers looks for a result or for guards that can't hold together, and Lean's kernel checks what it found, the numbers included. You need a checkout that has the file [NegFind.lean](../Cleap/Bridge/NegFind.lean).

```sh
lake build Cleap.Bridge.NegFind
cat > /tmp/Find.lean <<'LEAN'
import Cleap.Bridge.M2Client
import Cleap.Bridge.NegFind
open Cleap.Bridge.NegTable Cleap.Bridge.M2Client

#logic_neg_find between.replyAny at13 full
#logic_neg_find between.replyAny at31 full
#logic_neg_find between.replyAny (Request.any (between.input 1 1000000)) full
#logic_neg_find between.reply (Request.value (between.input 1 1000000) (.ofNat 1000000)) full
LEAN
lake env lean /tmp/Find.lean
```

The second message names the two guards that conflict:

```text
no result at this input, since these can't hold together:
  guard 1: 3 ≤ y
  guard 2: y ≤ 1
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
```

- The last line asks whether one value is a result. Inputs and requested values can be large. Write them as numbers: a value that Lean has to count, such as a long chain of successors, stops at a few thousand.
- A result can be a sum, such as all the hours of a week. Ask then for one value of it with `Request.value`: can the total be 7? The message has a plan with that total, or the guards that exclude it. `Request.any` asks whether there is any total at all.
- A query may choose between sums, as in `(guards &> a) <|> (guards &> b)`. For `Request.any` or `replyAny` the message then names the alternative that has a result, or gives the conflicting guards of each: "no result at this input, since no alternative has one". A request for one value is answered in the same way: "this value is excluded, since no alternative has it". It takes up to eight alternatives, counted from the left. A `match` on a number is read as one alternative for 0 and one for the other numbers. Where the search can't read one of them, such as one that uses a function which calls itself, it still looks for a result in the others, but only the table can say "no result" then. [An exercise](../scripts/lu9/CHOICE.md) has a plan, proofs that there is none, and an alternative that stays open. [A short session](../scripts/lu11/TOGETHER.md) needs nothing before it, and [another](../scripts/lu12/OWN.md) leads to a query of your own.
- A query may give names to sums and use them again, also between its guards. The message then tells each private number by its name in the source, the second `x` as `x#2`. If the command says that there is a result, you can ask for that number with `Request.value` and get the same numbers. A name may also have private numbers and guards of its own, as in `let y := (let z := free; atom!(z ≤ 7) &> z); add y y`. Both uses of `y` share one `z`.
- **How much is missing?** Name one input before the request: `#logic_neg_find (changing := hi) between.replyAny at31 full` adds the line `hi: exactly 2 more is enough (3)`. [The tutorial](TUTORIAL.md#ask-how-much-is-missing) says how to read it, and [an exercise](../scripts/lu10/FIX.md) lets you predict the replies.
- Where the search isn't made for a request, the message begins with **asked the query's table**, gives the reason, and then shows what `#logic_neg_show` says. A query with more than eight alternatives is one case.
- If the table is asked and stops at one of Lean's limits, the message begins with **undecided** and has both reasons: why the search had no answer, and where the table stopped. It says nothing about the query. The last line names the option that raises the limit.
- **How much does the table's evidence exclude?** `#logic_neg_show (explaining)` says it below its usual answer: one number, every number on one side of it, or everything. [The tutorial](TUTORIAL.md#ask-how-much-the-evidence-excludes) has an example.
- The command declares no theorem and adds nothing to the table. [The tutorial](TUTORIAL.md#ask-the-query-in-place-of-its-table) has a query whose table can't answer although the query has no result.

## If something goes wrong

- **Missing module or object file.** Run the targeted build first. Check that it succeeded and that you used `lake env lean` from the same checkout.
- **No messages after a successful build.** Run the second command explicitly. Regression tests also use `#guard_msgs` to consume expected output. Start with the client.
- **Wrong compiler, missing executable or a toolchain download failure.** Resolve that before investigating the query. On a restricted machine arrange the toolchain on the build host first.
- **Build is large.** A single client still imports the proof infrastructure. Run one target at a time. A bare `lake build` selects the much larger project build.
- **A limit was reached.** Keep the exact message. Running out of resources alone settles neither the query nor the validity of submitted evidence.

For a reproducible report, save the commit ID, Lean version, command, edited query, expected result and full diagnostic. If you want the regression checks for this example, run `lake build Cleap.Bridge.M2Tests`. For the repository audit see [Checks](CHECKS.md).

**Next** · [Edit a query and use a generated theorem](TUTORIAL.md) · [Project assessment](LEAN-OUTLOOK.md)
