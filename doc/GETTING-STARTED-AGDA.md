# Try CLeaP on Agda

You can run a real search today. This tutorial starts with a generated program, changes its inputs and then changes the program itself. The client reads **one request per process**. You write new logic in Agda source.

The example asks how to pay four units using at most four ones and two twos. Predict the ordered answers, then try to find the smallest search limit that returns them all. The limit that proves the search finished is different.

[Project status and outlook](CA-OUTLOOK.md) · [Source program](../agda/clients/CA11H/Workload.agda) · [Expected outputs](../agda/ca11h/vectors.txt)

## 1. Build one example

Use Bash on x86-64 Linux with Git, tar and Nix providing `nix-shell`. NixOS is a good fit. Use a machine that can obtain the pinned sources and dependencies, or one where they are already available. The [toolchain](../agda/toolchain.nix) pins Agda 2.8.0.2, Cubical 0.9 and GHC 9.12.4. The first download or build may take longer than the experiment. No Lean build is needed.

From an existing CLeaP checkout, run the following. For a new checkout, first run `git clone https://github.com/trbarbour/cleap.git` and `cd cleap`. Use your usual authenticated remote if necessary.

```bash
git fetch origin main
rev=73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422
work=$(mktemp -d)
printf 'Tutorial copy in %s\n' "$work"
git archive "$rev" agda | tar -x -C "$work" &&
  cd "$work/agda" &&
  nix-shell --pure toolchain.nix
```

This takes just the Agda tree from [the tutorial revision](https://github.com/trbarbour/cleap/tree/73d6ec9bcf1d7d2f39282d86f8a846a5bebb0422/agda). It leaves your working tree and branch alone. With a shallow clone missing the revision, fetch the history first or use a full checkout. In a restricted development VM, prepare the pinned shell on the builder first. The example still needs permission to compile its own Agda and Haskell files locally.

If the shell did not open, stop here and resolve the fetch or Nix error before editing anything.

**Inside that shell**, stay in the copied `agda` directory for the rest of the tutorial. The build command follows [the existing driver](../agda/ca11h/run.py). Relative paths to the neighbouring `clients` and `src` directories matter.

```bash
agda --version
(cd ca11h && agda --compile --compile-dir=../out --ghc-flag=-rtsopts Main.agda)
printf '%s\n' 'lstr 4 4 2 6' | ./out/Main
```

Look for this final line after the build messages.

```text
exhausted (4,0) (2,1) (0,2)
```

Each pair is (number of ones, number of twos). The program draws the largest possible number of ones first. All three pairs pay four. `exhausted` says that this search has no unexplored branches.

## 2. Read a request and change the fuel

In `lstr 4 4 2 6`, the letters are three adjacent fields. The numbers are target, maximum ones, maximum twos and search fuel. Use single spaces between the numeric fields.

| Field | Meaning | Another choice |
| --- | --- | --- |
| `ls` | List of decisions and strict search | `ts` uses a trie for decisions |
| `t` | Share the draws between test and result | `l` deliberately makes a fresh draw |
| `r` | Return status and rows | `s` returns status alone and `1` only the first answer |

Run the same problem four times.

```bash
for fuel in 2 3 5 6; do
  printf 'lstr 4 4 2 %s\n' "$fuel" | ./out/Main
done
```

```text
cut
cut (4,0)
cut (4,0) (2,1) (0,2)
exhausted (4,0) (2,1) (0,2)
```

Fuel limits fresh decisions **along a path**. Following a choice already made on that path is free. Each alternative starts with its own remaining allowance. Fuel counts neither answers nor elapsed time.

For a draw from b down to zero, choosing positive x costs b−x+1 decisions. Choosing zero costs b, since the last choice separates one from zero. So (4,0) costs 1+2, (2,1) costs 3+2 and (0,2) costs 4+1. Fuel five reaches every payment. The unsuccessful (0,0) path still needs 4+2. This explains why the third line still says `cut`.

Try an impossible payment and switch stores.

```bash
printf '%s\n' 'lstr 5 2 1 2' | ./out/Main
printf '%s\n' 'lstr 5 2 1 3' | ./out/Main
printf '%s\n' 'tstr 4 4 2 6' | ./out/Main
```

```text
cut
exhausted
exhausted (4,0) (2,1) (0,2)
```

The second line establishes that no payment exists. The first leaves that question open. You can also rule out five independently because the available coins total at most four. For this shared query, fuel b+c suffices for all targets. Other queries can need different bounds.

## 3. Make a plausible mistake

Pay one with at most one coin of value one and no twos. Compare the two versions of the query by changing `t` to `l`.

```bash
printf '%s\n' 'lstr 1 1 0 2' | ./out/Main
printf '%s\n' 'lslr 1 1 0 2' | ./out/Main
```

```text
exhausted (1,0)
exhausted (1,0) (0,0)
```

How could zero coins pay one? Read the two definitions in [Workload.agda](../agda/clients/CA11H/Workload.agda). The first is the actual source program.

```agda
change : Nat → Nat → Nat → Pair
change t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + (y + y))) (pair x y))
```

- `upTo` offers a descending choice of natural numbers. The two `bind` expressions name shared draws.
- `minus` fails on underflow. `settled` accepts the pair only when the remainder is zero.
- In `redrawn` the test uses `fresh (upTo b)` in place of x. It can test one and return zero. The search faithfully implements the different question.

Use explicit sharing when two occurrences must agree. Agda may substitute a plain `let` away before reflection sees it. [Kics.Source](../agda/src/Kics/Source.agda) explains why the generator needs these names.

## 4. Ask Agda to check your prediction

Still in the copied `agda` directory, create a small client. Its claim concerns a single closed computation. The equality includes order, multiplicity and status.

```bash
cat > clients/MyPayment.agda <<'AGDA'
{-# OPTIONS --safe --cubical-compatible #-}
module MyPayment where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted)
open import CA11H.Workload using (result; tied)

four : result tied 4 4 2 6 ≡
       outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted
four = refl
AGDA
(cd clients && agda MyPayment.agda)
```

A successful check exits without a type error. `refl` asks Agda to reduce the computation and compare the two sides. Change the fuel in this file from 6 to 5 and check again. Expect rejection even though all the pairs are right. The error says `cut != exhausted`. Restore 6 before continuing.

The pinned shell has no editor. Edit the file from another terminal, in the directory that `pwd` prints here, or use `sed`.

```bash
sed -i 's/tied 4 4 2 6/tied 4 4 2 5/' clients/MyPayment.agda
(cd clients && agda MyPayment.agda)
sed -i 's/tied 4 4 2 5/tied 4 4 2 6/' clients/MyPayment.agda
(cd clients && agda MyPayment.agda)
```

For a general result, run the existing proofs while the example is unchanged. This takes a few minutes, with pauses in the output.

```bash
(cd clients && agda CA11H/Exact.agda && agda CA19F/Controls.agda)
```

[Linked.certified](../agda/clients/CA11H/Linked.agda) connects the generated source term to the search. [Exact.pays, all-there and found](../agda/clients/CA11H/Exact.agda) say that returned pairs pay, exhaustion gives completeness, and enough fuel recovers the descending nested loops. These claims are stronger than the example. They do not verify the Haskell compiler or terminal I/O.

## 5. Change the denomination and rebuild

Replace twos by threes. Predict the result for four before running it. These commands change **only the scratch copy**. Confirm the directory before running them. They edit one definition and keep the original executable for comparison.

```bash
pwd
cp clients/CA11H/Workload.agda Workload.original &&
sed '/^change t b c =/s/(y + y)/(y + (y + y))/' Workload.original > clients/CA11H/Workload.agda
grep '^change t b c =' clients/CA11H/Workload.agda
(cd ca11h && agda --compile --compile-dir=../threes --ghc-flag=-rtsopts Main.agda)
printf '%s\n' 'lstr 4 4 2 6' | ./threes/Main
```

The expected line is `exhausted (4,0) (1,1)`. You have changed the test to x+3y=4. The third number in this invocation now bounds threes. The old `redrawn` example, direct loops and general theorems still describe twos. Keep using `lstr` here.

Run `(cd clients && agda MyPayment.agda)` again. The old prediction should fail. Replace the list in the file with `(4 , 0) ∷ (1 , 1) ∷ []` and check it again. This is a new example check. A general proof for threes would need a revised mathematical specification and a connection to the new program.

To restore the original module, run `cp Workload.original clients/CA11H/Workload.agda` and restore the original prediction too.

## 6. Write a problem of your own

You need no change to the study's files. Create one file beside `MyPayment.agda`, as below. The problem is to fill a run of four with pieces of length one and three. In `joined` each long piece also needs one unit of connector. Predict both results before you read the two equations at the end.

```bash
cat > clients/Stock.agda <<'AGDA'
{-# OPTIONS --safe --cubical-compatible #-}
module Stock where

open import Kics.Base
open import Kics.Source
open import Kics.Runtime
open import Kics.Examples
open import Kics.Types using (Natᴸ; Pairᴸ)
open import Link.Certify
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (minus; settled; coin-links)

-- At most b pieces of length one and c of length three, for a run of t.
fit : Nat → Nat → Nat → Pair
fit t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + (y + (y + y)))) (pair x y))

-- One more unit for each long piece.
joined : Nat → Nat → Nat → Pair
joined t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (x + ((y + (y + y)) + y))) (pair x y))

unquoteDecl fitᴸ fitᴱ R-fit = certify coin-links (quote fit) fitᴸ fitᴱ R-fit
unquoteDecl joinedᴸ joinedᴱ R-joined = certify R-fit (quote joined) joinedᴸ joinedᴱ R-joined

ask : (Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ) → (t b c fuel : Nat) → Outcome (Nat × Nat)
ask f t b c fuel = search fuel [] (observePair (f (left []) (numᴸ t) (numᴸ b) (numᴸ c)))

plain : ask fitᴸ 4 4 2 6 ≡ outcome ((4 , 0) ∷ (1 , 1) ∷ []) exhausted
plain = refl

costed : ask joinedᴸ 4 4 2 6 ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted
costed = refl

impossible : ask joinedᴸ 3 2 1 3 ≡ outcome [] exhausted
impossible = refl

undecided : ask joinedᴸ 3 2 1 2 ≡ outcome [] cut
undecided = refl
AGDA
(cd clients && agda Stock.agda)
```

- **`fit` and `joined`** are the problem. For another one, start with these definitions. Every function that they call needs a registry entry. `coin-links` has the entries for `minus` and `settled`, and for the study's shared functions such as `upTo` and `+`.
- **Each `unquoteDecl`** generates the search program (`ᴸ`), the source term (`ᴱ`) and a registry that adds the function to the one it names. A second function continues from the first one's registry.
- **`ask`** runs a generated program with three numbers. It is the same for every problem of this shape.
- **The equations** are your predictions. The last two show an impossible run, with enough fuel and with too little.

Change the answer `(0 , 1)` in `costed` to `(1 , 1)` and check again. Agda refuses it, since the piece of three with its connector already fills the run. Restore `(0 , 1)` before going on, because the program below imports this file.

```bash
sed -i '/^costed :/s/(0 , 1)/(1 , 1)/' clients/Stock.agda
(cd clients && agda Stock.agda)
sed -i '/^costed :/s/(1 , 1)/(0 , 1)/' clients/Stock.agda
(cd clients && agda Stock.agda)
```

As in step 4, these are single checks. They don't show that the search is right for every length. The study does that for the coins in [Linked.agda](../agda/clients/CA11H/Linked.agda) and [Exact.agda](../agda/clients/CA11H/Exact.agda), and a new problem needs its own versions.

### Ask your problem from the terminal

To use the problem as a program, give it a small driver of its own. This one reads four numbers: the run, the two bounds and the fuel. It borrows the reading and printing from the coin example.

```bash
mkdir stock
cat > stock/stock.agda-lib <<'LIB'
name: stock
include: ../src ../clients .
depend: cubical
flags: -W error
LIB
cat > stock/Main.agda <<'AGDA'
{-# OPTIONS --cubical-compatible #-}
module Main where

open import Kics.Base
open import Meaning.Demand using (nat; _⊗_)
open import Asking using (showOutcome)
open import CA11H.Program using (numbers; refused)
open import Agda.Builtin.IO
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.Unit
open import Stock

{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate interact : (String → String) → IO ⊤
{-# COMPILE GHC interact = T.interact #-}

answer : String → String
answer line with numbers 4 (primStringToList line)
... | just (t ∷ b ∷ c ∷ fuel ∷ []) = showOutcome (nat ⊗ nat) (ask joinedᴸ t b c fuel)
... | _                            = refused

main : IO ⊤
main = interact answer
AGDA
(cd stock && agda --compile --compile-dir=../stock-out Main.agda)
for request in '4 4 2 6' '3 2 1 3' '10 10 3 13'; do
  printf '%s\n' "$request" | ./stock-out/Main
done
```

```text
exhausted (4,0) (0,1)
exhausted
exhausted (10,0) (6,1) (2,2)
```

The first two lines are the predictions `costed` and `impossible`. The third is a new question. For another problem, change `joinedᴸ` in `answer` and the pattern of numbers above it. As with the coins, Agda doesn't verify the Haskell compiler or the reading and printing.

## 7. Stop a search and go on later

The study has a second program for the coins, which stops after each page of answers and prints a short text. A later process can go on from that text. Restore `Workload.agda` first if you haven't done so in step 5, because the program is built from it.

```bash
(cd saved && agda --compile --compile-dir=../saved-out Main.agda)
printf '%s\n' 'n l 1 4 4 2 0 p1,99' | ./saved-out/Main
```

```text
4,0 | 20 cut
1.1.1206283723484961203.1.4.4.2.0.20.33.
```

The request begins a new search (`n`) with the list store (`l`). The query is `1 4 4 2`: shared draws, target four, at most four ones and two twos. This search raises the fuel by itself, starting here from 0. `p1,99` asks for a page of one answer, within 99 steps.

The first line of the reply has the page, the steps made so far and the status. The second is the text to keep. It holds a number for the program, the query, the first fuel, the 20 steps and a check number.

Now store the text, and go on in a new process:

```bash
text=$(printf '%s\n' 'n l 1 4 4 2 0 p1,99' | ./saved-out/Main | tail -n 1)
printf '%s\n' "o l 90 - 1 4 4 2 $text a20 p1,99 p1,99 p1,99" | ./saved-out/Main
```

```text
there
2,1 | 46 cut
0,2 | 59 cut
| 73 exhausted
1.1.1206283723484961203.1.4.4.2.0.73.3.
```

- `o l 90 -` opens a text of at most 90 characters and takes the first fuel from it. The query comes again, because a text never chooses what is run.
- `a20` allows 20 steps. The text says how far the search had come and doesn't hold its state, so the program makes those steps again. Without enough of them it answers `missing` and the number that it still needs.
- `there` means that the old place is reached. The next answer is (2,1), and nothing is lost or repeated.

Try a text that belongs to another query, and one with a changed digit:

```bash
printf '%s\n' "o l 90 - 1 5 4 2 $text a20 p1,99" | ./saved-out/Main
printf '%s\n' "o l 90 - 1 4 4 2 ${text/.20./.21.} a20 p1,99" | ./saved-out/Main
```

```text
other query
damaged
```

A program that has changed since is refused too, as `other program`. One changed digit is always noticed, but a few insertions and deletions aren't, so keep an intact copy. To store searches of your own problem, start from [Saved.Coins](../agda/clients/Saved/Coins.agda), the 34 lines that do it for the coins. [The design](DESIGN-SAVED-SEARCH.md) explains the format.

Exit the shell with `exit`. The directory printed in step 1 is disposable.

## Where to go next

- **Pruning.** Read [bundle](../agda/clients/CA19F/Queries.agda) and [pays-seven](../agda/clients/CA19F/Controls.agda). Here y is bounded by x. The test is x+2y+1+3z=7 and the result is (x+y,z). With bounds 2 and 2 the same three pairs appear as in step 1, for a different reason. [CA19F.Client](../agda/clients/CA19F/Client.agda) takes solver budget first, search fuel second. `ask-quick` may return `not-known` about status. Use `ask` for the reference status. An unsupported guard can fall back to ordinary search.
- **Regression test.** With Python 3 on PATH, from the original repository root outside the pure shell run `nix-shell agda/toolchain.nix --run 'python3 agda/ca11h/run.py check'`. This compiles another copy and compares it with independent accounts. It does not test the threes edit.

If you see `not a request`, check the four letters, four nonnegative numbers and single spaces. If Agda cannot find modules or the Cubical library, check that you entered the pinned shell and built from the indicated subdirectory. If the old output persists, check the edited source line and use `./threes/Main` for the new binary.
