# Replaying Lean 4.38 proofs without the axiom of choice

Since Lean 4.37, `WellFounded.fix` takes its value from `Classical.choice`. So a proof that uses well-founded
recursion anywhere, such as most proofs by `omega`, reports the axiom. Since 4.38.0-rc2 the kernel also refuses to
eliminate a recursive proposition such as `Acc` into data, so the older definition can't be written there.

This directory takes theorems proved by Lean 4.38.0-rc2, and has other kernels check the same proofs over a
recursion that uses no axiom. It also shows proofs that must be refused, and are. It needs nothing else: no
library, no build cache, no service.

    ./setup.sh       # once: fetches Lean 4.36.0, 4.37.1 and 4.38.0-rc2 (about 1.5 GB), and checks their SHA-256
    ./verify.py      # about a minute, without the network

Needed: Linux on x86-64, `bash`, `curl`, `tar`, `zstd`, Python 3.10 or later (run with 3.13), 11 GB of disk, 4 GB of memory.
`verify.py` ends with `31 cases, 0 not as expected` and exit code 0. Any unexpected acceptance, any refusal for
another reason, and any missing result is an error. `--work DIR` keeps all files and the output of each checker.

## What is done

1. `leanexport`, which comes with Lean, writes a theorem of the source version with everything it depends on.
2. `lean/Translate.lean` runs on Lean 4.37.1. It sends each of these declarations, interpreted as below, to that
   version's kernel, starting from an empty environment, and writes what the theorem now depends on.
3. `judge.py` compares the two files. It trusts nothing that step 2 says and shares no code with it.
4. Five programs check the written file: the kernel of 4.37.1 (the *target*), that of 4.36.0, and the independent
   checkers `nanoda`, `con-leche` and `con-ron`, as they come with 4.37.1.

A theorem is *certified* if the judge has no objection and the checkers accept. Its axioms must then be among those
that the same source uses on Lean 4.36.0, and among `propext` and `Quot.sound`.

## The interpretation

Everything keeps its name, its type and its body, except for four points. The first is the replacement that this is
about. The others are differences between the kernels.

| In 4.38.0-rc2 | On 4.37.1 | Why |
| --- | --- | --- |
| The bodies of `WellFounded.fixF`, `fixGraph_fixF` and `fixF_eq` | Those of `lean/Realisation.lean`, by `Acc.rec`, of the same types | They use `Classical.choice` |
| `Acc.rec.{u}`, into `Prop` only (likewise for every recursive proposition) | `Acc.rec.{0, u}` | The older recursor has a universe for its motive |
| `Quot r : Sort (max 1 u)` | `Realisation.Quot`, the older quotient of boxed elements | The older one is in `Sort u` |
| The recursor of `PSigma` and `PProd`, in `Sort (max u v)`, into any universe | A definition of the same type, by the projections | The older recursor of such a type goes into `Prop` only |

The judge derives the second and fourth row from the two versions' recursors, checks the types of everything
that is replaced, and accepts no body but the reviewed one. A theorem whose *meaning* reaches a replaced constant is
reported as "read over" it. The others mean exactly what they say.

## The cases (`expected.tsv` has them all, with axioms and reasons)

| Case | Stock axioms on 4.38.0-rc2 | Replayed on 4.37.1 |
| --- | --- | --- |
| `and_swap`, which uses no recursion | none | certified, none |
| `half_le`: `n / 2 ≤ n` | `Classical.choice`, `propext` | certified, `propext` |
| `succ_le`: `a < b → a + 1 ≤ b`, by `omega` | `Classical.choice`, `propext`, `Quot.sound` | certified, `propext`, `Quot.sound`; `nanoda` objects |
| `countdown_succ`: the equation of a dependent recursion | `Classical.choice`, `Quot.sound` | certified, none; read over the new `fixF` |
| `exists_length`: only its proof mentions that recursion | `Classical.choice` | certified, none |
| `exists_length_chosen`: the same, with a choice of its own in the proof | `Classical.choice`, by both paths | refused: the second path is left |
| `stock_body`: unfolds the stock `fixF` | `Classical.choice` | refused by the kernel: false of another body |
| Another conclusion under the same name | | refused by the judge, though every checker accepts it |
| A proof replaced by an axiom | | refused by the judge |
| A missing dependency | | refused by all |
| The theorem itself left out | | refused by the judge, though every checker accepts the rest |
| The theorem under the name `«Fixture.half_le»`, of one component | | refused by the judge, though every checker accepts it |
| Another source revision | | refused by the judge |
| The stock proof offered as its own replay | | refused by the judge |

The same theorems compiled by 4.37.1 itself are the control. `ToData` and `ToProp` show the restriction of 4.38 in its
smallest form.

**The objection of `nanoda`.** It refuses to project from a structure whose universe may be 0, such as
`Sort (max u v)`. `lean/MaybeProp.lean` shows that without any replay: a four-line structure that the kernels and the
two other checkers accept. The table therefore says "certified, with an objection" for `succ_le`.

## In Lean 4.38's own kernel

In the two arithmetic theorems, one declaration of core uses the general recursion: `Nat.strongRecOn`. Core also has
`WellFounded.Nat.fix`, which recurses on a counter and uses no axiom. With

    Nat.strongRecOn n ind := WellFounded.Nat.fix (fun n => n) ind n

and no other change, **Lean 4.38 itself accepts both proofs without `Classical.choice`** (the cases "same kernel").
The dependent client calls `WellFounded.fix` directly and still needs the axiom there.

Whether the general `WellFounded.fix` has a realisation without an axiom in that kernel is open.
`lean/SameKernel.lean` shows what one would give: from the bare truth of `∃ n, p n`, a program that finds such an `n`.

## What is trusted

The exporters of the three versions; `judge.py`; the pins; and, for the proofs, the checkers named in each row. The
kernels compute with `Nat` literals natively, and take core's definitions of the arithmetic operations to agree with
that. Nothing here says anything about other versions of Lean, or about compiled code.
