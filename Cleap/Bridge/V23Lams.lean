import Cleap.Tests.RegressCore

/-!
# Cleap.Bridge.V23Lams: units of `List.filter`'s class (step V23.4, T4)

doc/TASK-V23.md T4. Recursions on a list with a predicate, each lifted by the library's lifter. Their
steps differ in what is bound and where: the term made from each source is compared with the arm the
lifter wrote (`Cleap.Bridge.V23Tests`).
-/

namespace Cleap.Bridge.V23Lams

/-- The recursion bound before the match, and read in each arm: one run. -/
@[logic] def early {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => let r := early p as; match p a with
    | true => a :: r
    | false => r

/-- `List.filter` with its arms exchanged. -/
@[logic] def reject {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => match p a with
    | true => reject p as
    | false => a :: reject p as

/-- The recursion bound and not used: one run all the same. -/
@[logic] def unused {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => let _r := unused p as; match p a with
    | true => [a]
    | false => []

/-- One recursive call, in an operation of two constructors, and an arm without one. -/
@[logic] def takeOrStop {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => match p a with
    | true => a :: a :: takeOrStop p as
    | false => []

/-- Two matches on one bound result, one inside the other. In the first's arm the lifter knows the
result, and writes the constant: the arm written from the source's term is another. -/
@[logic] def nested {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => let b := p a; match b with
    | true => a :: (match b with
      | true => nested p as
      | false => [])
    | false => nested p as

/-- A selection inside an operation. -/
@[logic] def inside {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => a :: match p a with
    | true => inside p as
    | false => []

/-- A redex of the source, which the lifter binds. -/
@[logic] def redex {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => (fun b => match b with
    | true => a :: redex p as
    | false => redex p as) (p a)

/-- The list first, also in the unit's fuel level: outside the class. -/
@[logic] def listFirst {α : Type} : List α → (α → Bool) → List α
  | [], _ => []
  | a :: as, p => match p a with
    | true => a :: listFirst as p
    | false => listFirst as p

end Cleap.Bridge.V23Lams
