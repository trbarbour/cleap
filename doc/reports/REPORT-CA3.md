# Report: step CA3 (source terms, names and observers from the declarations)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-CA3.md` · [Review that set the scope](../REVIEW-CA2.md) · Trace `doc/trace/CA3.md` · Sources `agda/src/Link/`

## 1. Answer

**The link between a declaration and its meaning is no longer made by hand.** One command, `certify`, reads a declaration and gives its lifted program, its source term and the entry that ties the two together. The nine terms that CA2 wrote by hand come out the same. The observers are generated as well, and every fault the review named is found.

| Question | Verdict |
| --- | --- |
| Are the terms read from the nine declarations the handwritten ones? | **Yes**, by `refl`. One difference is allowed: they keep the call of `coin`, which `unfold` replaces by its body |
| Are two independent recursive calls kept from becoming one? | **Yes.** They are refused, and the clause is named |
| Is a wrong name of the right type refused? | **Yes**, and so is a changed body under the right name |
| Can a fault of the generator itself be missed? | **Yes**, if no example shows it. That is CA4 |

## 2. What can be represented

A declaration is accepted if all of this holds.

- Its types are `Nat`, or types with one constructor of two fields whose types are accepted.
- It matches nothing, or one argument of type `Nat`, with the branches `zero` and `suc`.
- Its terms are variables, numerals, `zero`, `suc`, the pair constructor, `⁇`, `failure`, `bind`, `fresh` on a call, and calls of declarations accepted before.
- Each clause calls the declaration itself at most once, on the immediate predecessor, with the other arguments unchanged and in their places. The result may be used again through `bind`.

The reason for the last rule is the source language's recursor, which gives its step **one** result for the predecessor. `Link.Faults` shows what a careless reader would do:

| Step of the recursion, at input 1 | Answers |
| --- | --- |
| `independent n + fresh (independent n)`, as generated | 0, 1, 1, 2 |
| The one result added to itself | 0, 2 |

The refusal for the first one reads: *clause 2 of independent, `independent (suc n)`, is not in the source language: it calls itself more than once*.

**The rule is stricter than it must be.** Two calls in the two branches of one choice are refused too, although a path runs only one of them. We kept the rule that is easy to state.

**Of the declarations of CA1 and CA2, only `letCoin` is outside.** It is refused for its copied choice. A changing accumulator, exchanged arguments, a match on a pair and a type with two constructors are outside too. Of these, the tests show that the generator alone still accepts the accumulator, the match on a pair and the type.

## 3. How the names are kept

`certify` extends a registry, and nobody writes an entry. A registry is still plain data, so one could be forged. Therefore nothing in it is believed: before each use, every entry is computed again from its declaration, with only the entries before it, and compared. Types, patterns, the types of the variables and bodies are compared. Hidden arguments are not, since the others determine them.

| Fault put in | Found by |
| --- | --- |
| `oneᴸ` for `twice`, in a caller of `twice`; `oneᴱ` for its source term | Comparison |
| A body of `twice` with one constructor less | Comparison, and separately a handwritten answer at input 1 |
| An observer that swaps the fields | Comparison, and separately a handwritten answer |
| A missing, a second, or a shared entry | Three refusals, each with its own message |
| An entry marked as made without the check on copies | Refusal |

Checking all 27 entries takes about 0.3 s, and it is done again at each `certify`. The whole check takes about a minute, and took 45 s before.

## 4. Observers

`certifyType` makes the observer from the type. Three handwritten rows judge it: `pair 0 1`, a pair whose second field fails, and two different choices. An observer that swaps the fields fails the first row. One that reads the first field twice fails all three. One that skips the second field fails the last two.

## 5. The statement for CA4

`Link.Statement` has it as a type, written so that the order of answers doesn't matter:

```agda
Agrees e program observe = ∀ v → (e yields v) ≅ Derivation [] (observe (program [])) v
```

`AgreesFor links f` is this statement for a declaration, with the term, the program and the observer taken from the registry. It is proved for thirteen closed programs, each by a finite check. One of them is `bind x ⇐ coin inn pair (fresh coin) x`, for which the two sides list the same answers in different orders, as the review predicted.

**A finding for CA4: the theorem can't be stated about the generator as it is.** The generator is a command of the host, and not a function on source terms, so Agda can't quantify over what it does. CA4 needs a second lifting, `lower`, that is an ordinary function on `Exp`. The theorem is then about `lower` (`Preserves`), and each declaration needs a check that its generated program observes the same as `lower` of its term. That check can be per declaration, as here.

## 6. What the two readers share

The reader of source terms and the generator don't use each other's traversal. They share how `bind` gets its lambda back, the check on copies, the reading of a type's arguments, and the search for the matched argument. A fault in one of these could affect both sides alike. Only the handwritten terms and answers would show it.

## 7. Limits

- `fresh` belongs to each occurrence that reflection sees. `let x = fresh coin in x + x` becomes `fresh coin + fresh coin` and gives 0, 1, 1, 2. Only `bind` shares. No check on reflected terms can tell the two apart.
- `parts` lists each nonempty part once for the values 2 and (1, 1), by a test and not by a proof.
- The verdict `some`, for a search that was cut, has only a map. A client must not count with it. This is now said where it is defined.
- `check.sh` asks Agda for the import graph, so `Meaning` can't reach the runtime through another module. A copy with such an import is refused with its path.

## 8. For the review

**Stop here, as the brief says.** We propose CA4 next, in this order: the lemmas about `parts` and joint demand, `lower` on open terms, inherited and new identities kept apart, then the theorem. The decision for Tim is whether to accept the split of CA4 into a theorem about `lower` and a check for each declaration (section 5). The alternative is to end the study with the examples, which leaves the generator itself without a proof.
