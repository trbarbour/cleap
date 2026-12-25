# Report: step CA19F (a generated guard, handed over and checked)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19F](../TASK-AGDA-CA19.md#ca19f) · Builds on [CA18B](REPORT-CA18B.md) · Trace [`doc/trace/CA19F.md`](../trace/CA19F.md) · Base `c353322b` · Sources [`agda/clients/CA19F/`](../../agda/clients/CA19F), [`agda/test/refused/CA19F/`](../../agda/test/refused/CA19F), [`agda/ca19f/`](../../agda/ca19f)

## 1. Answer

**Yes. One command now hands over the guard of a query, and its user gets the pruned search without writing anything for that query.** In CA18B, each query needed about thirty lines by hand: its numbers, two equations and the proof that the solver knows every key.

- **The producer** reads the generated source term of a query and offers a package. If it finds no test of a target against a sum, it offers the ordinary search, with a reason.
- **Agda checks the package.** It has two equations, both `refl`: the program that was read has the query's source term, and it has the query's lifted program, for every supply and all lifted arguments. A wrong package doesn't type-check, whoever made it.
- **The user's theorem holds for every offer** (`Right.outcome-right`): the same answers in the same order, the same status, at every fuel and solver budget. It has no hypothesis, not even on the arguments. A target that turns out to be a choice gets the ordinary search.
- **The proof that the solver knows every key is now done once for all packages.** It was work per query in CA18B.

**It works beyond CA18B's two queries.** One new query has three draws, and the second draw depends on the first. Another computes a number with a function of two arguments.

**The two equations do different work.** The theorem uses only the tree equation. The term equation makes sure that the guard is the one in the source: there is a query whose tree fits two targets for all arguments, and only its source term tells them apart.

All of this is in the verified core, except that the producer is reflection code whose results are checked and which nobody needs to trust. It is a study. The runtime and the generator are unchanged, and nothing was timed.

## 2. The smallest examples

`bundle b t c` draws `x` up to `b`, then `y` up to `x`, then `z` up to `c`, and pays `t = x + 2y + 1 + 3z`. With `b = c = 2`:

| `t` | Answers `(x + y , z)` | Nodes, reference | Nodes, pruned |
| ---: | --- | ---: | ---: |
| 7 | `(4 , 0)`, `(2 , 1)`, `(0 , 2)` | 133 | 61 |
| 13 | `(4 , 2)` | not counted | not counted |
| 14 | None. The most is 13 | 116 | **0** |

The producer reads this program from the generated term:

```agda
draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there here)))      -- x, up to b
(draw upToᴱ upToᴸ (εˢ ▹ˢ at here)                     -- y, up to x
(draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there here)))     -- z, up to c
(test ((x ⊕ up (y ⊕ y)) ⊕ (z ⊕ (z ⊕ z))) (x ⊕ y) z)))
```

(The variables of the last line are named here. In the source they are positions.)

## 3. The construction

1. **`Program`** is a small syntax: draws, each a call of a certified function on sums, and then one test with a pair of sums behind it. `exp` gives its source term, and `run` its lifted program, at the generator's places in the supply.
2. **The target's type says that it is a parameter.** A number that the query draws can't be written there.
3. **`Package e f`** holds a program, its target, and the equations `e ≡ exp …` and `f s γ ≡ run …` for all `s` and `γ`. Its type names the generated source term `e` and the generated program `f`.
4. **`Offer e f`** is a package, or `ordinary` with a reason.
5. **`hand-over R (quote f) o`** defines `o : Offer fᴱ fᴸ`. It takes names from the registry and doesn't check the registry again, since a wrong name makes an equation fail.
6. **`ask`** runs an offer. The solver gets the keys of all numbers around the test, each once.

## 4. What is proved

| Statement | Name |
| --- | --- |
| At its test, a program with a known target is CA18B's guard | `Right.at-the-test` |
| **The solver knows every key**, for every program and all arguments | `environment-covered`, `after-covered` |
| **For every offer, the same answers in order and with repetitions** | `answers-right` |
| A status that is told without a second search is right | `told-right` |
| **For every offer, the whole outcome** | `outcome-right` |
| For the landed payment query, the offer has CA18B's guard and numbers, for all targets and bounds | `Controls.same-guard` |
| What it returns has the landed certificate for the generated source term | `offered-certified` |

## 5. What the brief asked to try

| Case | What happens | Where |
| --- | --- | --- |
| A variable that comes twice, and one that comes three times | Read as sums, with the right answers | `bundle-read`, `pays-seven` |
| A wider context: an unused parameter and an unused draw move every reference | A package, with the answers of `change` | `wider-same` |
| A failed tree that hides its target | The tree equation holds for both targets, for all arguments. The term equation holds for one | `both-fit`, `one-term`, refused `HiddenTarget` |
| A changed reference to a binder | Refused | `MovedReference` |
| A swapped target | Refused | `SwappedTarget` |
| **An unsupported product** | The producer offers the ordinary search, which gives the right answer. A package that claims a sum is refused, and a user who insists on a package gets a type error | `not-handed`, `area-pays`, refused `ProductAsSum`, `NoPackage` |
| A registry with a false entry | The producer believes it, and Agda refuses the result | Refused `ForgedRegistry` |
| No test, a drawn target, a draw inside the sum, a subtraction that stops at zero | The ordinary search, with a reason | `not-handed` |
| A target that is a choice when the query is asked | The ordinary search, with the right answers | `open-target` |

Each refused file has an accepted twin.

**Random queries.** A script writes 60 source declarations, and the repository's own generator makes their programs. An account in Python says which of them must have a package, and which answers they have. It evaluates the source on demand and knows nothing of keys, supplies or hints. Agda agrees by `refl` on all 60 offers (37 packages, 23 without) and on four runs of each. The answers are compared as sorted lists, because the account doesn't model their order. The order is what the theorem says.

**Twelve faults** were planted. Eight are in the producer and in the syntax, and the equations of a package refuse all of them. Four are in what the user runs, and the proof refuses those. Two more that I had planned aren't in the list. One gave two arguments of a draw the same place in the supply, and Agda accepted it. It is no fault: an argument is a sum, and generated addition makes no choice, so the programs are equal. The other, a target with a choice that counts as zero, left the proof without a case, and Agda stopped at a warning there and not at a wrong equation. A clearer fault in the same function took its place.

## 6. What still needs work for each query

| Evidence | For each query | Who does it |
| --- | --- | --- |
| The term equation | Yes | The producer writes `refl`, and Agda computes |
| The tree equation | Yes, once for all arguments | The same |
| Coverage of the keys | **No longer** | Proved for all packages |
| The hints are justified | No | CA18B's theorem |
| The target is known | When the query is asked | `numeral?` looks at the argument |
| The lifted program has the meaning of the source term | Yes | Not in the package. The landed query has it (`CA11H.Linked`). For a new query, `Link.Derive` proposes it, and the calls with numerals need a few lines. I didn't do this for the new queries |

**The two equations can't be proved once for all queries here.** They would need a theorem about the generator, which is reflection code that Agda runs and doesn't verify. The random queries are evidence that it always uses the places that `run` has, and no proof.

## 7. Limits

- **One test at the end, against a sum.** The draws must be calls of certified functions on sums. A draw such as `0 ⁇ 1`, a call inside an argument, two tests, or a number as the result give the ordinary search or, for the result, an error.
- **An unused draw has a price.** CA18B's theorem about the status asks for the keys of every number around the test, also those that the test doesn't read. So `wider` gets the status "not known" from the quick way when its unused draw is open (`unused-open`). The outcome is right, after a second search.
- **A draw that depends on a draw copies keys.** The number `y` holds the choices of `x` again. The solver's list has each key once, but finding that out goes through all copies, and so do the hints. With a target and a bound of 11, one random query of this kind was too much for Agda's evaluator, so the random queries stay at 7 and below. CA19G is about this cost.
- **An error in the producer can hide as `ordinary`.** It would lose the saving and never an answer. The random queries test that supported queries do get a package.
- **A compiled `ask-quick` may search more than once.** It names the same report for its answers and for its status, and nothing makes the compiler share it. A measurement must look at that first.
- **Nothing was compiled or timed.** The counts of nodes in section 2 are Agda's own, and there is no second account of them.

## 8. Recommendation

1. **Keep the shape of the package:** a type that names both generated definitions, two equations that the producer leaves to `refl`, and an ordinary offer. It needs no change to the generator and no trust in the producer.
2. **Keep the term equation**, though the theorem doesn't use it. It is what ties the guard to the source.
3. **If this becomes shared, ask only for the keys that the test reads.** That needs a small generalisation of CA18B's theorem about the status.

No decision of Tim's is needed for this step to land.

## 9. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca19f/replay.py compare'` takes about four minutes, and `fault` about fifteen. CI doesn't run them. `agda/ca19f/recorded/` has what they print.
- `agda/caf2/run.sh roots $(cat agda/ca19f/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
