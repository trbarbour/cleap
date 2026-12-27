import Cleap.Bridge.REP120Pack

/-!
# Cleap.Bridge.REP120Make: the tables of step REP120, made from its coded weights while Lean reads the file (step REP120)

doc/TASK-LEAN-AFTER-1147.md; doc/DESIGN.md D24, D33, Q22. Nothing here is proved and nothing relies on it: `books_of` in
`Cleap.Bridge.REP120Pack` checks the two tables themselves. As in step REP74 they are written into the proof as terms, because
the kernel takes 50 seconds to read the coded weights.

* `decode`: a number for each demand in alphabetic order, with a digit for each set of weights.
* `build`: the first table. `tails`: the second one, with what each tail weighs.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Make

open Cleap.Trace.Obs.FieldsEnv.Absent (Word Upto era)
open Lean Elab Term

/-- A table as a term. Its numbers are literals without an instance around them, which the kernel would unfold each time. -/
def quote : Trie → Expr
  | .nil => .const ``Trie.nil []
  | .node x n kids next => mkApp4 (.const ``Trie.node []) (mkRawNatLit x) (mkRawNatLit n) (quote kids) (quote next)

instance : ToExpr Trie := ⟨quote, .const ``Trie []⟩

/-- The same digit for the sets `0` to `c - 1`. -/
def digits (c digit : Nat) : Nat := (List.range c).foldl (fun a j => a + digit * base ^ j) 0

/-- The numbers from their code, lowest hexadecimal digit first. `0` ends a demand. Another digit `j + 1` comes before the
four digits of its weight in the set `j`. Weights that aren't there are `0`, which is the digit `zero`. -/
partial def decode (c : Nat) (code : List Nat) : List Nat := go code 1 (digits c zero) [] where
  go : List Nat → Nat → Nat → List Nat → List Nat
  | [], 1, _, acc => acc.reverse
  | n :: code, 1, a, acc => go code n a acc
  | code, n, a, acc => match n % 16 with
    | 0 => go code (n / 16) (digits c zero) (a :: acc)
    | j + 1 => go code (n / 16 ^ 5) (a + n / 16 % 65536 * base ^ j - zero * base ^ j) acc

/-- The words that begin with a letter of the second list, with the numbers in turn, and the numbers that are left. -/
partial def build (xs : Word) : Word → List Nat → Trie × List Nat
  | [], vs => (.nil, vs)
  | _, [] => (.nil, [])
  | x :: R, v :: vs =>
    let (kids, vs) := build (era x xs) (era x xs) vs
    let (next, vs) := build xs R vs
    (.node x v kids next, vs)

/-- What the tails weigh that begin with `p` and then a letter of `R`. -/
partial def tails (t : Trie) (p : Word) : Word → Trie
  | [] => .nil
  | x :: R =>
    let q := p ++ [x]
    .node x (pay (t.find 0) q) (tails t q ((Upto 6).filter fun y => !q.contains y)) (tails t p R)

/-- The weights of the demands, for `c` sets, from the code in a constant. -/
def weights (c : Nat) (code : List Nat) : Trie := (build (Upto 6) (Upto 6) (decode c code)).1

end Cleap.Trace.Obs.FieldsEnv.Rest.Pack.Make
