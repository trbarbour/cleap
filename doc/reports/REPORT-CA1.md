# Report: step CA1 (Cubical Agda as a host for KiCS)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-CA1.md` · Trace `doc/trace/CA1.md` · Sources `agda/`

Run everything with `agda/scripts/check.sh`. It needs only Nix, works on a clean copy, and takes under a minute once the toolchain is installed.

## 1. Answer

**A safe, reflected, executable fragment can coexist with computational univalence, as two layers and not as one.** The core is written in safe, cubical-compatible Agda, where it is generated, checked, normalised and compiled. A full Cubical development imports it and applies univalence to it. Full Cubical Agda accepts the same text and normalises it, but its compiler refuses it.

Three limits matter more than the choice of mode:

1. **Agda's `let` cannot carry sharing.** It is substituted away before any reflected program can look (section 4). Sharing must be written with a constant, here `bind x ⇐ e inn b`.
2. **Univalence saved a few lines and cost some reduction** on the example tried (section 6). Nothing here shows that the transformation itself needs it.
3. **Nothing general is proved about the transformation.** The search is proved sound and complete for the tree it is given. That the generated tree means what the source means is tested on examples only, and is CA4's question.

**Recommendation:** go on with the compatible core, and keep univalence in a proof layer that imports it. Section 8 has the decision for Tim.

## 2. Versions and trust

| Item | Choice |
| --- | --- |
| Pin | `agda/toolchain.nix`: nixpkgs `1fbe61b5` (nixos-26.11), with its hash |
| Agda, library, backend | Agda 2.8.0.2, cubical 0.9, GHC 9.12.4 |
| Core | `--safe --cubical-compatible`, builtins only. No postulate, unchecked termination, unsafe option or replacement implementation |
| Univalence | `--safe --cubical --guardedness`. The last option is there only because the library is built with it |
| Outside the verified fragment | `agda/driver/Main.agda` postulates `putStrLn` and prints. `agda/scripts/check.sh` compares the text. The compiled result also rests on GHC and Agda's GHC backend |

`--safe` guards the generator too: what it defines is checked for typing, coverage, positivity and termination like any other declaration. Two fixtures show that reflection can't get round the last two (`NotPositive`, `NotTerminating`).

Two inputs of the generator are trusted. The record pairing each constructor with its lifted one, and the list pairing each function with its lifted one, are written by hand. Agda catches a pairing whose types differ, and no more.

## 3. The two routes

Both are checked from the same text. The script copies the core and changes one option. The third mode was not asked for by the brief and is recorded apart.

| | Compatible core (`--cubical-compatible`) | Full Cubical (`--cubical`) | Extra: `--erased-cubical` |
| --- | --- | --- | --- |
| Safe checking, no warnings | yes | yes | yes |
| Reflection and generation | yes | yes | yes |
| `let` preserved | no | no | no |
| Tests decided by normalisation | all | all | all |
| Compilation with GHC | yes | **no**: `CubicalCompilationNotSupported` | yes |
| Compiled run | expected answers | not possible | the same output |
| Univalence | in modules that import the core | anywhere | only where erased (`CompileUnivalence` is refused) |

The JavaScript backend compiled a small compatible program. It refused the other two modes. This was tried by hand, and is not in the script.

The core can't import a univalent module back (`CoreImportsCubical`). So a compiled program can use a theorem obtained by univalence only through a statement that is erased, or not at all.

Two places needed care to keep one text for all modes. Matching on an equation between two different constructors gives a warning that the function won't compute under transport, so the search's completeness is stated by recursion instead. In the cubical modes the binder of a bare `λ x` might also be a path, so one test needed a type on it.

## 4. Sharing

`Kics.Sharing` holds the smallest counterexample, checked by `refl`:

```agda
letCoin    = let x = coin in x + x
freshCoins = coin + coin

let-is-lost : definitionOf letCoin ≡ definitionOf freshCoins
```

The two have different answers by the contract, 0, 2 and 0, 1, 1, 2, and one definition by the time reflection sees them. A lifting that took them at their word would give `letCoin` the answers 0, 1, 1, 2 (`let-goes-wrong`).

| How the binding is written | What reflection sees |
| --- | --- |
| `let x = coin in x + x`, also as the argument of a macro, and also parsed from a string | `coin + coin` |
| `(λ x → x + x) coin` | `coin + coin` |
| `where x = coin` | two calls of a definition `x` |
| `with coin` | one call of an auxiliary function, so the binding survives |
| `double coin` | the call, so the binding survives |
| `bind x ⇐ coin inn (x + x)` | the constant `share`, with a function: the binding survives |

So identity is fixed at the call of a named function or of `share`. No earlier capture point was found within reflection. One would need the text before elaboration, hence a tool outside Agda's type checker.

**What the generator does about it.** It refuses a clause in which a call that can choose occurs twice (`LetShared`, `CopyUnderBinder`, `CopyWithBinder`). This also refuses an honest `coin + coin`, which must be written `coin + fresh coin`. The mark says that this one occurrence is a new evaluation, and it covers neither a copy beside it nor one inside it. A `let` used once, or not at all, needs no care. The check is a diagnostic. It can't recover what the writer meant.

**Corrected after review** (`doc/REVIEW-CA0-CA1.md`, section 1). The first version of the check missed a copy that contains a `bind` of its own and stands under another binder, and gave 0, 1, 1, 2 for 0, 2 without a word. It numbered the variables inside such a copy by where the copy stood. The review's own example was refused, because Agda contracts `λ y → suc y` to `suc`; the same example with uncontractible binders wasn't. The same step replaced a waiver that covered a whole declaration by `fresh`, and made `bind x ⇐ e inn f x` work, whose binder Agda contracts away.

**Demand** can be read off only where one argument is matched, at depth one. Reflection returns clauses and not the case tree, so with two matched arguments the order of demand isn't visible. Those programs are refused.

## 5. What is generated, and the contract

`liftData` generates a data type with a choice and a failure added. `liftFun` generates a function with a supply of identities as an extra argument, and pushes choices and failures out of the matched argument. `agda/expected/generated.txt` shows all 19 declarations as Agda prints them. The structurally recursive `_+_`, taken as the builtin declares it, becomes:

```agda
_+ᴸ_ s zeroᴸ m = m
_+ᴸ_ s (sucᴸ n) m = sucᴸ ((left (left s) +ᴸ n) m)
_+ᴸ_ s (choiceᴺ i l r) x = choiceᴺ i ((s +ᴸ l) x) ((s +ᴸ r) x)
_+ᴸ_ s failᴺ x = failᴺ
```

| Contract | Observed | Status of the program | Normalised | Compiled |
| --- | --- | --- | --- | --- |
| `coin` | 0, 1 | generated | yes | yes |
| `let x = coin in x + x` | 0, 2 | generated, written with `bind` | yes | yes |
| the same with Agda's `let` | refused; 0, 1, 1, 2 if forced | inspection | yes | no |
| `coin + coin` | 0, 1, 1, 2 | generated, written `coin + fresh coin` | yes | yes |
| `(λ _ → 1) coin` | 1 once | generated, with a named function | yes | yes |
| `(λ _ → 1) failure` | 1 once | generated, with a named function | yes | yes |
| `let x = coin in (x,x)` | (0,0), (1,1) | generated, written with `bind` | yes | yes |

For every row the runtime (`Kics.Runtime`) and the observation that demands a number to its end, or both fields of a pair, are **handwritten**. Seven more examples cover structural recursion, recursion on a choice, a failure and searches with too little fuel. The expected answers are in `agda/expected/answers.txt`, written from the contract and compared as multisets.

**Unsupported inputs** are refused with a reason: nested patterns, two matched arguments, catch-all clauses, function arguments, parameters, calls to functions that weren't lifted. There are 18 refusal fixtures, beside the three of CA0.

**A fuel cut is not absence.** `run` returns `every`, with a proof that no answer was missed, or `some`. The proof can be made only from an exhausted search. `coin + failure` gives a proof of `NoAnswer`. With no fuel the same request doesn't type-check (`CutIsNotAbsence`). For `coin` with no fuel the list is empty, though 0 is an answer. "Answer" here means a derivation in the generated tree, not in the source.

## 6. What univalence contributed

`Univalence.Selection` moves a client from a two-constructor tag to a two-element index. The client is an operation that selects a branch, with the laws for left and right.

| | Transport along `ua` | Explicit conversion |
| --- | --- | --- |
| The equivalence with its two inverse laws | needed | needed |
| Operation and both laws on the new type | 1 line, independent of the structure | 3 lines, one for each part |
| The two tags | `refl` | `refl` |
| Selection on closed values, including a search over the generated `coin` | `refl` | `refl` |
| Selection on variables | **stuck** on transports along constant lines (`Transport` is refused); follows from the transported law | `refl` |
| Agreement of the two | proved for both tags, from the transported laws | |
| Compiled | no | not tried; it uses nothing cubical |

**Its contribution, exactly:** one uniform term in place of a conversion written for each part of the structure, laws included. It didn't supply the equivalence, and it didn't check that it was the intended one. The equivalence that swaps the tags transports just as well, to a lawful selector in which `#0` picks the right branch (`swapped-picks-right`). With two laws the saving is small. It should grow with the size of the structure, which is a hypothesis.

Equal answers do not make derivations equivalent. `0 ⁇ 0` and `0` have the same answers, and their types of derivations are proved not equivalent (`not-equivalent`).

## 7. Benefits to Lean

- **A check that doesn't depend on the host.** Refusing repeated calls that can choose catches a lost binding whatever lost it, as long as both copies survive in one clause. The Lean generator had such a loss once, when Lean beta-reduced a lambda in a recursive definition (PR 321). Whether the check would have caught that case is a hypothesis; a small experiment could settle it.
- **A comparison for the verdict's type.** Here a search that was cut can't be passed off as absence, because the two results have different constructors, and only one holds a proof.
- Nothing found calls for a change in Lean's foundations.

## 8. Decision for Tim before CA2

**May CA2 build on the compatible core, with sharing written as `bind` and not as Agda's `let`?** We recommend yes. The alternative is a front end that reads the source text, which would keep `let` but is a larger piece of work and trusts a parser outside Agda. Full Cubical alone is ruled out by the compiler for now.

If the answer is yes, CA2 should first take up the questions left open here: source semantics independent of the runtime, disjoint identities as a theorem and not a convention, and generated observations and pairings in place of the handwritten ones.
