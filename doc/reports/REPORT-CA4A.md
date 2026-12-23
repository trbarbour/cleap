# Report: first experiment of CA4 (one reusable proof about a generated function)

23 December 2026 · Claude for Timothy Barbour · Scope: [the review of CA3](../REVIEW-CA3.md), "How I would divide CA4", parts A and B and the fault test of part C · Trace `doc/trace/CA4A.md` · Sources `agda/src/Meaning/`, `agda/src/Link/`, `agda/src/Reuse.agda`

## 1. Answer

**The experiment passes both parts of the review's decision rule.** One open proof about the generated `double` holds for every argument, whether the caller has already decided its choices or not. A fault put inside the generator passes the replay, and the proof is refused for exactly the program that the fault breaks.

| Question | Verdict |
| --- | --- |
| Does the source count anything besides choices? | **No.** With the environment and the requested part fixed, a derivation is determined by its decisions. No counterexample exists |
| Is one proof about `double` enough for its callers? | **Yes.** Thirteen closed programs get their statement by composition, with neither list of answers computed |
| Does it see the caller's choices? | **Yes.** `bind x ⇐ coin inn pair x (f x)` is proved for an `f` that returns `x` and for one that makes a new coin |
| Does it find a fault that the generator makes twice? | **Yes**, and Agda also proves that the statement is false for two programs of the faulty generator |

**We recommend continuing CA4 with a typed translation relation, and not with a second lifting `lower`** (section 6). This report asks for Tim's decision. Nothing beyond the experiment has been started.

## 2. What is counted

All of this is proved for the whole source language, not for the examples.

- **Parts.** What it means to be a part of a value is now defined by structure. `parts` lists each nonempty part exactly once, for partial values as well. Looking at a pair and at neither field is a part, and is different from not looking.
- **Demands.** A derivation never demands more than its environment holds. The joint demand of two uses is the least one above both. Nothing is claimed for parts of two different values.
- **Uniqueness.** `Same` compares two derivations and says that no choice that both demand is decided differently. Two derivations of one result with `Same` decisions are equal. The two ways to the answer of `0 ⁇ 0` stay two.
- **Narrowing.** A derivation is unchanged if its environment is cut down to what it demands, or holds more. This was not on the review's list. Without it, a proof about a function can't be used where the caller has evaluated more of the argument than the function needs.

## 3. The interface of a generated function

`Link.Component` states what a lifted function `f` owes to its callers. For any argument, any earlier decisions and any requested part `p` of the result:

> to demand `p` of `f x` is to demand some part `q` of `x`, once, and to take a source derivation from `q` to `p`.

This is a one-to-one correspondence. Two more fields say that `f` decides the choices in `x` as that one demand does, and that every other choice in its result belongs to its own supply. The caller owes two premises: the supply is unused, and none of its identities is in the argument.

The key fact behind it is `shared-demand` in `Link.Runs`: **two demands on one shared value, one after the other, are one demand for the joint part**, whatever has been decided before. That is what sharing means on the lifted side.

| Rule | Program shape | Used for |
| --- | --- | --- |
| `double-component` | the generated `double`, through the generated `_+_` | everything below |
| `called`, `bound` | `f a` and `bind x ⇐ a inn f x` | `sharedByCall`, `sharedCoin`, `contracted`, `boundFresh`, `double (double coin)` |
| `caller` | `bind x ⇐ a inn pair (f₁ x) (f₂ x)`, observed as a pair | `withAgain`, `withOther`, `withDouble`, `twoOthers`, `sharedPair`, `orderedPair` |

The rules hold for any supplies that share no identity, so they don't depend on where the generator puts them. The generator's places appear only in `Reuse`, where a rule is applied to a program. The source meaning has learnt nothing about the runtime, and the check on its imports is unchanged.

## 4. The controls

| Control | Result |
| --- | --- |
| Undecided coin, coin decided left, coin decided right | `double` gives 0, 2; then 0; then 2 |
| `failure`, and `suc failure` | No part is reached; the first constructor is reached and nothing further |
| Inherited choice | On a coin alone, `again` and `other` have equal bags. Agda proves that `other` can't satisfy the interface with the source term of `again` |
| Partial demand | `suc failure` and `failure` both have no answers, and `isZero` gives 0 for one and nothing for the other. Agda proves that no rule about whole answers alone can allow the exchange |
| Collision | With one identity for the caller's coin and the callee's, two of four pairs are lost. The premise is proved false there, and true with the supplies apart |

## 5. A fault inside the generator

`check.sh` makes a copy in which all arguments of a call get the same supply.

1. The faulty generator generates all 39 declarations, and `certify` accepts them, since the replay makes the same bodies.
2. `SharedSupply.agda` is then accepted. It proves that the statement is **false** for `freshCoins`, which loses the answer 1, and for `twoOthers`, which loses the pairs off the diagonal. With the real generator the same file must be refused.
3. `Reuse.agda` is refused at `twoOthers`. None of the programs before it in the file passes two arguments that both choose, so the fault doesn't harm them, and their proofs still pass.

The existing fixture for a body changed after generation is kept.

## 6. Which route for the rest

The review leaves two routes open. **We recommend the translation relation**: a type whose elements say that a lifted body is a correct translation of a source term, with a rule for each construct. Reflection proposes an element for each declaration, and Agda checks it.

| | Translation relation | A second lifting, `lower` |
| --- | --- | --- |
| Theorem | By induction on the relation | By induction on the source term |
| Tie to the code that runs | The element is about the generated body itself | A second proof for each declaration, that both bodies observe the same |
| Supplies | Any that share no identity | Must match the generator's, or be renamed |
| From this experiment | `called`, `bound`, `constant`, `suc-closed` and `choice-closed` are already such rules | The same lemmas are needed, and the comparison as well |

What this experiment does **not** show, and the next step has to:

- **Recursion.** The proof for `_+_` is its own induction on the lifted number. A general rule for recursion is missing, and so is any recursive function that chooses at each step, such as `upTo`.
- **Environments.** A component here has one variable, a number. Several variables, and pairs as arguments, need the general form.
- **Order of demands.** `caller` covers two components in a pair. A relation needs one rule for any body.

We propose a second bounded step: the relation with environments and one recursion rule, tried on `upTo` and `shared`. If the recursion rule needs more than the interface of section 3, stop and report. The alternative is to stop here and keep the closed checks, with the three reusable functions as the evidence.

## 7. Coverage

`Coverage.agda` has a line for each entry of the registry, and Agda refuses the file when one is missing. The kind of evidence is written by hand.

| Kind | Entries |
| --- | --- |
| Open, with a reusable proof | 4: `_+_`, `double`, `again`, `other` |
| Closed, by composition | 13 |
| Closed, by computing both bags | 15 |
| Open, compared by `certify` only | 7: `one`, `upTo`, `twice`, `differentBinders`, `shared`, `weigh`, `isZero` |

Every closed entry now has the statement of CA4. The proof for `_+_` is a lemma with two arguments, `add-to` and `add-from`, since the interface has one.

## 8. Cost

The new proofs are about 2,500 lines: 1,000 on the source side, 1,500 on the lifted side. The largest part is general and is paid once. What is specific to `double` and `_+_` is 230 lines. The whole check takes about three and a half minutes, and took one minute before. Most of the increase is checking the new modules in three modes and again under the faulty generator.
