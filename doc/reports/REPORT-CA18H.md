# Report: step CA18H (free extension for counting)

25 December 2026 · Claude for Timothy Barbour · Brief [CA18H](../TASK-AGDA-CA18.md#ca18h) · Review [through #621](../REVIEW-AGDA-THROUGH-621.md) · Trace [`doc/trace/CA18H.md`](../trace/CA18H.md) · Base `e246aad5` · Sources [`agda/clients/CA18H/`](../../agda/clients/CA18H), [`agda/test/refused/CA18H/`](../../agda/test/refused/CA18H)

## 1. Answer

**A fresh unknown multiplies the count by its number of values if extending a row is an equivalence.** Above each parent row, the values must correspond one to one with the child rows, by way of `add`. This is `Extension.Free`. Then the factor holds for every solver that has CA15C's laws (`Counting.fresh-count`).

**CA15C's laws do not give this.** The review's space with one parent, two bit values and three children satisfies all of them. Its solver decides every store, lists it, and counts three children where multiplying gives two.

**No field rules the counterexample out.** So CA15C's claim stays the weaker one: it is about what is possible. The condition is a separate record that a counting client asks for, and CA15C's signature is unchanged.

**A constraint turns the product into a sum.** Each parent contributes the number of values allowed above it. The product returns when that number is the same for every parent.

**Hiding needs no such condition.** It keeps exactly the parents that had an allowed child, however many they had.

## 2. The condition

A child of a row `ρ` is a longer row with a witness that it restricts to `ρ`. **Children are compared by their rows.** `Free` has a map back from children to values, and four things are asked of it:

| Law | Statement |
| --- | --- |
| `value-child` | The value of `add ρ a` is `a` |
| `child-value` | Extending `ρ` by the value of a child gives that child's row |
| `value-row` | Children with the same row have the same value |
| The other direction | It is `add` itself, with CA15C's `restrict-add` |

**An instance can supply less.** `Read` asks for a function that reads the newest entry of a row, and two equations: `newest (add ρ a) ≡ a` and `add (restrict ω) (newest ω) ≡ ω`. The two records give each other (`read-free`, `free-read`).

**Uniqueness of witnesses is needed in one place, and is proved there.** If rows can be compared, the correspondence is also one of the pairs of row and witness (`free-pairs`). There is no assumption about proofs in general.

## 3. What is proved

All of this is for any space and any solver of CA15C's signature. The counting theorems assume finitely many values, listed once each, and rows that can be compared.

| Statement | Name |
| --- | --- |
| Whatever `add` does, the count is the sum of the numbers of children | `sum-count` |
| It is a product if every member has equally many children | `factor` |
| For a single parent, any count is the number of its children | `one-parent` |
| **A free unknown multiplies the count by its number of values** | `fresh-count` |
| **After a constraint, the count is the sum of the numbers of allowed values** | `told-count` |
| It is a product if every member allows equally many | `told-factor` |
| The allowed values correspond to the children that satisfy the constraint, by two inverse maps | `allowed-kept`, `kept-allowed` |
| Hiding keeps the members that have an allowed child | `hide-extends` |
| If every member has one, hiding restores the old count | `hide-count` |
| A store has count zero exactly when it has count zero with its newest unknown hidden | `hide-zero` |

**Rows of bits are free, for any constraints** (`Rows.bits-free`). Both equations hold by computation. So a fresh bit doubles the count in any solver over CA15C's `bits` spaces (`doubles`). CA13H's own count of its store agrees (`aged-doubles`).

## 4. Extensions that are not free

Each case has one parent and a solver with all of CA15C's laws (`Grown`). The number of children is proved, and so is whether the extension is free.

| Case | Values | Children | Free | What fails |
| --- | --- | --- | --- | --- |
| Extra child (the review's) | 2 | 3 | No (`extra-not-free`) | The third row is not rebuilt |
| Collapsed | 2 | 1 | No (`collapsed-not-free`) | The value can't be read back |
| Both faults | 2 | 2 | No (`lucky-not-free`) | Both |
| No values at all | 0 | 0 | Yes (`blank-free`) | Nothing |

**Different values giving different rows is not enough.** The extra child shows it (`extra-apart`).

**The right number does not show that the extension is free.** With both faults the product is right by accident (`lucky-two`). So `Free` is sufficient for the factor and not necessary. What is necessary, with one parent, is the number of children.

**Being free does not make hiding harmless.** With no values the count is right, and the parent is still lost (`blank-lost`). Getting it back needs a value, which is what CA15C's `fresh-hide` asks for. The spaces that aren't free do get it back (`extra-back`, `collapsed-back`).

## 5. Constraints on a free bit

The older unknown `x` has two values, so there are two parents, and `y` is fresh. The first five rows hold in both the store of CA13H and the table (`Cases`). The last one is in the table for the wider language.

| Told | Allowed above `x` false, true | Count | Count after hiding `y` |
| --- | --- | --- | --- |
| Nothing | 2, 2 | 4 | 2 |
| `y` is true | 1, 1 | 2 | 2 |
| `y = x` | 1, 1 | 2 | 2 |
| `y ≠ y` | 0, 0 | 0 | 0 |
| `x` is true | 0, 2 | 2 | 1 |
| `x or y` | 1, 2 | 3 | 2 |

**One forced bit need not be the same bit everywhere.** With `y = x` it follows the parent. The allowed set belongs to the parent, and not to the unknown.

**An unchanged number does not mean that nothing was lost.** `x is true` leaves two rows, as many as there were parents, and yet one parent is gone (`uneven-lost`).

**A product fits some of these and not `x or y`.** Three is no multiple of two.

The counts of the middle column are theorems in `Controls`. So are the last column's for `y = x`, `y ≠ y` and `x or y`. For nothing told and `y` is true they follow from `hide-count`. For `x` is true the control proves that the parent with `x` false is gone, and `hide-extends` that the other stays.

## 6. Rows and proof witnesses

**Counting proofs is another count.** Above `x` true there are two rows with `x or y`. There are three pairs of a row and a proof, because the row with both bits true has two proofs (`three-proved`, `two-proofs`). `told-count` lists values and drops the proof that each is allowed, so it counts rows.

**The length of a solver's table is not a count either.** After hiding `y` from `x or y` the table has three entries for two members (`either-text`, `either-back`). CA15C found this for its own example.

## 7. Refusals and faults put in

Five refused files each have an accepted twin before the refused line: `ExtraRebuilt`, `CollapsedValue`, `MultipliedAnyway`, `ProductForSum`, `ProofsAreRows`.

Four faults were put in on a copy, and Agda refused each: a newest entry that is always read as `true`, a list of the bits without `false`, a sum in place of the product in `factor`, and a solver that adds every kid twice.

## 8. Trust and limits

| Root | Class | Our modules and builtins reached, itself included |
| --- | --- | --- |
| `Extension` | verified core | 16 |
| `Lists` | verified core | 15 |
| `Counting` | verified core | 18 |
| `Grown` | verified core | 19 |
| `Rows` | verified core | 26 |
| `Controls` | verified core | 28 |

- `agda/caf2/run.sh roots` gave its verdict, compatible core, for the six together. There is no postulate, no choice and no executable support.
- **Machine-checked:** all statements named here. **Measured:** nothing.
- **Finitely many values.** An unknown over all numbers can be free, but it has no factor.
- **Counts of rows.** Nothing here speaks of derivations, their order or fuel. CA15A relates paths to rows.
- **One unknown at a time, the newest.** Hiding an older one is not covered, as in CA15C.
- **`told-count` takes the list of parents.** A solver that only knows their number can use it where the allowed number is the same for all of them.

## 9. Reproducing this

- Modules and refusals: `agda/scripts/check.sh modules studies1 studies2`, or the whole check without arguments.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca18h/roots.txt)`. The inventory lines are in `agda/caf3/inventory/CA18H.tsv`.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
- The smallest witness: `Controls.extra-three` with `extra-not-two`.

## 10. Recommendation

1. **Leave CA15C's signature as it is.** Clients that ask what is possible need nothing more.
2. **Let a counting client ask for `Read`** beside the solver, with a list of the values. It is the shorter form, and one line for rows of bits.
3. **Never infer a count from the number of values once a constraint is told.** Sum over the parents, or show that all of them allow equally many.

No decision of Tim's is needed for this step to land.
