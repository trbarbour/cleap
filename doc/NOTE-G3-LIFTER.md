# Design note: occurrences written by the lifter

22 December 2026 · Step V22.4 (`doc/TASK-V22.md` W5, W6), revised by step V23 (`doc/TASK-V23.md`) · For the class of `List.filter` · Sections 2 to 4 are built, beside the lifter and in comparison with it. The lifter is unchanged

## 1. The requirement

A change of production must rest on a statement about what the unit runs. The theorems of step V21 are about supplied occurrences, and a reader ties those to the unit (`doc/BOUNDARY-G3.md`). A reader works from the finished body. If something was discarded or merged before that body was written, no reader finds it, and reading twice doesn't help.

So the direction is reversed. The lifter writes the occurrences first, as a typed term, and the unit is generated from the term. Then the question "does the data describe the unit?" becomes "does the generator write what the term says?", which is smaller, and is the same question for every unit.

## 2. The representation

`Tm Γ Δ a` (`Cleap/Bridge/V23Term.lean`) is a term of type `a`, a list or a Boolean, over bound results `Γ` and bound delayed computations `Δ`. The two contexts are separate, so a term can't read a delayed computation as a result, or run a result.

| Form | Meaning | Type |
| --- | --- | --- |
| `call d` | Invoke the recursion on the tail, giving it the supply at site `d` | list |
| `ask d` | Invoke the predicate on the head, giving it the supply at site `d` | Boolean |
| `bind c e` | Compute `c` once, and name its **result** in `e` | that of `e` |
| `delay c e` | Name the **computation** `c` in `e`, without computing it | that of `e` |
| `read i` | The bound result at place `i` | that of the result |
| `run i` | Compute the delayed computation at place `i`, now, once more | that of the computation |
| `select c e₁ e₂` | Compute `c`, then the one continuation it selects on each path | list |
| `op0 f`, `op1 f x`, `op2 f x y` | A pure operation, over the head only, on that many results | list |

Places are typed indices, so every term is well scoped by its type. Three things differ from the proposal:

- `select` gives a list only. No unit of the class selects between Booleans, and the lifter's matcher for it returns the recursion's result.
- An operation takes lists. A Boolean is only selected on or bound. Operations are numbered by the place where they are written, in reading order, and a table beside the term gives them.
- `select` may stand anywhere a list may, and not only in tail position. Step V21's data couldn't say that.

There is no form for a call inside a function handed to an unknown callee, for a supply that isn't a literal site, or for an application that has a supply and lacks its value. What can't be written is refused, by name.

Sites are allocated where the term writes `call` and `ask`. One written call has one site.

## 3. Its interpretations

There are two, both total functions on the term.

- **Its value** `den`, given what the calls, the selection and the operations stand for. `bind` and `delay` have one value.
- **Its runs** `runs`: one entry for each execution of a call. It holds the arms taken to reach it, each with the address of its selection, and the address of the execution **through the runs of the delayed computations it is inside**. `bind` contributes its computation's runs once, `delay` none, and `run i` all of its own, each time. Two runs with one address are one run (`runs_addr`). `Live` picks the runs whose arms are selected by the values.

| # | Statement | Where |
| --- | --- | --- |
| S1 | If the check `once` passes, then two runs that no selection separates have two sites, whether they call the recursion or the predicate | `once_sound` |
| S2 | Then independent calls have disjoint supplies, for every fuel, supply, predicate and list | `Made.disjoint` |
| S3 | The recursion depends on the predicate only at the runs made | `den_congr`, `covers` |
| S4 | The unit's `cons` equation is the term's value | `IsUnitG.cons`, by `rfl` for each unit |
| S5 | Reading the arm written gives the term back | `Frame.roundTrip`, computed for each unit |

S1 to S3 hold for every term, so a new unit of the class needs no proof of its own. `obl_of` puts S1 to S4 together as the obligation `Obl`, whose type names the unit's levels, its matcher, its operations and its term.

**S1 describes allocation and sharing in the body before inlining.** It isn't a count of what compiled code evaluates.

## 4. Generating the unit

`emit` (`Cleap/Bridge/V23Arm.lean`) writes the arm: a `let` for `bind`, a `let` of a function of `()` for `delay`, the matcher's application for `select`, and the site of the step's supply for each number. It reduces nothing, shares nothing and drops nothing: an unused `bind` is written as an unused `let`. In step V23 the arm written is compared with the one the lifter has made. After a switch it would be the unit's arm, and nothing else would write it.

**The second reading.** `readArm` in the same module is written apart from `emit`: a syntactic reader, which reduces nothing and accepts only the forms above. S5 compares terms by decidable equality and tables by equality of expressions. Bindings keep their order, and an unused binding stays, strict or delayed. Metadata and the names of binders are ignored. Instances and universe levels are not. A difference withholds the exception, and shows both terms. Step V21's reader, on the finished declaration, is compared too where it can read the unit.

**Where the term comes from.** `sourceTerm` (`Cleap/Bridge/V23Source.lean`) translates the source's own `cons` step, and never sees the unit. So the comparison of its arm with production's is of two accounts.

**The lifter's record** (`SiteRec`, `LiftSummary`) should be computed from the term for these units after a switch, not kept beside it. Otherwise there would be two accounts of one lift.

## 5. What stays trusted

1. **That the term `e` is the source's meaning.** The lifter reads the source and writes `e`. A lifter that wrote one `call` for two source calls would give a well-behaved unit of the wrong program. This is the trust that translation has everywhere (D34), and paired theorems are the check on it. The source read is Lean's pre-definition of it, which isn't always what was written: step V23 found a redex that Lean had reduced before anyone read it, with a call copied (`doc/reports/REPORT-V23.md`, finding 2; mended since in the front end of `@[logic]`).
2. **That `emit` writes what `e` says**, as far as the second reader doesn't show it.
3. **The run count of what `e` names:** the matcher and the fuel level. Their equations are compared as written (`V21Exact.exactly`). Those of a matcher could be generated the same way later.
4. **That Lean's declaration and its compiled code keep the bindings written.**

An omission before the body is written is no longer in the list, except through 1.

## 6. Conditions for a change of production (W6)

1. **One procedure decides.** It returns either evidence for the exact unit or a typed refusal, and production and the comparison both call it. The evidence holds the unit's name, `e`, and the proof of the obligation on `e`; its type names all three.
2. **It discharges G3 only.** Every other check runs, whether or not G3 is discharged, and reports. A test has a body that fails G3 and another check: with the exception granted, the other refusal is still the outcome and is still printed.
3. **It fails closed.** A limit of the analysis, an operation it doesn't know, an unexpected instance, a second reading that differs, or a missing record leaves the refusal as it is, with its reason.
4. **The evidence is made for the unit as it is now.** Evidence from another module is accepted only by its type and the unit's own current term, never by name.
5. **The regressions stay:** a discarded argument, a call hidden in a digit, a matcher and a fuel level that run twice, another unit's theorem, and a table of operations changed under the same occurrences.
6. **Order.** First the representation in comparison mode, with S5 checked on every unit of the class. Then the switch, in a change of its own.

## 7. Decisions

Decided on 22 December, after `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` section 2, and carried out for `List.filter`'s class in step V23 except where it says otherwise.

1. **The unit's arm is written by `emit`,** and isn't the interpreter applied to the term. The bodies stay as they are for the present readers. The interpreter stays small and independent, and S4 is proved against it for each unit.
2. **A difference between the two readings refuses the exception to G3 and not the lift.** Both terms are shown, and the unit stands as it does today. A failed proof of S4 and a declaration that Lean rejects still fail the generation.
3. **`List.filter` comes first.** The encoding for `List.zipWith` is written down in section 8, before the interface is fixed, and isn't built.
4. **The lifter's record names a returned function by its call,** and keeps the origin of an argument that is returned unchanged. `doc/TASK-P22.md` does this.
5. **The change to the lifter is a later step,** first in its round, and rests on step V23's comparison. Decided further on 22 December (`doc/TASK-V24.md` S7, S8): the exception is granted first, by a checker that production asks; the lifter writes the arm itself only when a rule for recursion over lists needs it, since the shape test refuses every such recursion before G3 is asked.
6. **A run has an address through the delayed computations it is inside,** and S1 is stated on runs.

## 8. Room for `List.zipWith`

`List.zipWith` needs a call with two supplies, given in order, and a selection that binds two fields. Both fit the term's type without a change to the forms of section 2. This is checked in Lean, and nothing uses it yet.

**The change is in one form.** A selection has one continuation for each constructor of its scrutinee's type, and each stands under the types which that constructor binds, added to the results. A Boolean's two bind nothing, and `[] ++ Γ` is `Γ` by definition, so the `select` of section 2 is the Boolean's case.

```lean
inductive TyZ | bool | list | elem           -- `elem`: the result of the head's function

/-- What each continuation of a selection on a value of a type binds. -/
def TyZ.arms : TyZ → List CxZ
  | .bool => [[], []]
  | .list => [[], [.elem, .list]]
  | .elem => []

  -- in the inductive type `TmZ`, beside the other forms of section 2 with their types unchanged:
  | select {Γ Δ a} : TmZ Γ Δ a → ((i : Fin a.arms.length) → TmZ (a.arms[i] ++ Γ) Δ .list) → TmZ Γ Δ .list
  | ask2 {Γ Δ} (d₁ d₂ : Nat) : IxZ Γ .elem → TmZ Γ Δ .elem    -- the head's function, two supplies in order
  | callOn {Γ Δ} (d : Nat) : IxZ Γ .list → TmZ Γ Δ .list      -- the recursion, on a bound second list
  | opE {Γ Δ} (f : Nat) : TmZ Γ Δ .elem → TmZ Γ Δ .list → TmZ Γ Δ .list
  | second {Γ Δ} : TmZ Γ Δ .list                              -- the step's second list
```

Every term of section 2 is one of these, form by form (`embed`, a total function with no cast). The case that changes is:

```lean
  | _, _, _, .select c e₁ e₂ => .select (embed c) fun
    | ⟨0, _⟩ => embed e₁
    | ⟨1, _⟩ => embed e₂
```

`List.zipWith`'s step is then:

```lean
def zipStep : TmZ [] [] .list :=
  .select (a := .list) .second fun
    | ⟨0, _⟩ => .op0 0
    | ⟨1, _⟩ => .opE 0 (.ask2 0 1 .here) (.callOn 2 (.there .here))
```

What its construction still has to settle:

- **Runs of `ask2`.** One application takes two supplies, so it gives two entries, one for each arrow, each with its own address. S1 then says also that the two arrows get two sites. This is `V22Zip.Calls`.
- **Arms.** A run's path holds the number of the continuation in place of a Boolean.
- **What the scrutinee binds** is known only on a path, so `den` hands each continuation the fields its matcher selects, and `den_congr` needs `V21ListCase.ListCase` where `List.filter` needs the Boolean matcher's equations.
- **Derived equality.** A family of continuations indexed by `Fin` has decidable equality, but Lean doesn't derive it. S5 needs it, so it is written by hand, or the continuations are a typed list.
- **Bindings of values.** The lifter's arm for `List.zipWith` also binds the list it has taken apart (`let x := cons h t`), and doesn't use it. The term must be able to write that binding, or the arm written differs from production's.
