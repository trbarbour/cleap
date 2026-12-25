import Cleap.Bridge.I26Flat

/-!
# Cleap.Bridge.I31Walk: a flat typing context, by one walk along the generated tests (step I31)

doc/TASK-LEAN-PARALLEL-501.md, I31; results in doc/reports/REPORT-I31.md. **An experiment: no generator uses this.**

Lean compiles the `match` of a generated `q.ctxR` to a chain: is the number the first site's? If not, is it the second's? And so on to the
default. The proofs of step I26 evaluate the function at every number below a bound, and each evaluation goes along the chain from its start.

Here the number stays unknown, and the proof follows the chain once. Each test has two outcomes. Where it holds, the function has that
site's value. Where it fails, the rest of the chain is left, and at the end the default. The premises of `flat_of_walk` are about every
path, so no bound on the numbers is needed, and no list of sites.

* `walk_test` is one step along the chain, `walk_site` the value at a site, `walk_rest` the end of the path or more of it;
* `flat_of_walk` gives `FlatCtx` from the empty path and from every other;
* `not_flat_of_site` is the opposite answer: a site with a product type **proves** that the context isn't flat.
-/

open KicsLean (Path Site TypeCode FlatCtx)
open Cleap.Bridge.I26Flat (flatRead flatRead_iff flatCtx_of)

namespace Cleap.Bridge.I31Walk

/-- What the function reads isn't a product. -/
def Flat (r : Option Site) : Prop := flatRead r = true

/-- One test of the chain. The kernel checks it for a test that it can't decide, and sees the rest of the chain once. -/
theorem walk_test {c : Prop} [d : Decidable c] {t : c → Option Site} {e : ¬c → Option Site}
    (yes : ∀ h, Flat (t h)) (no : ∀ h, Flat (e h)) : Flat (dite c t e) :=
  match d with
  | .isTrue h => yes h
  | .isFalse h => no h

/-- Where the test holds, Lean's compiled match carries the value along the equation of the numbers. -/
theorem walk_site {m k : Nat} {r : Option Site} (flat : Flat r) :
    ∀ h : m = k, Flat (Eq.ndrec_symm (motive := fun _ => Option Site) r h) := by
  intro h
  subst h
  exact flat

/-- The path ends at the site, or goes on below it. -/
theorem walk_rest {g : List Nat → Option Site} (nil : Flat (g [])) (more : ∀ x r, Flat (g (x :: r))) : ∀ r, Flat (g r)
  | [] => nil
  | x :: r => more x r

/-- **The context is flat** if nothing read from `f` is a product: the empty path, and every path that starts with a number. -/
theorem flat_of_walk {f : List Nat → Option Site} (nil : Flat (f [])) (cons : ∀ m r, Flat (f (m :: r))) :
    FlatCtx (fun p => f p.reverse) :=
  flatCtx_of fun
    | [] => nil
    | m :: r => cons m r

/-- **The context isn't flat**: a path at which it has a product. -/
theorem not_flat_of_site {S : Path → Option Site} (p : Path) (a b : TypeCode) (h : S p = some (.data (.prod a b))) : ¬ FlatCtx S :=
  fun flat => flat p a b h

end Cleap.Bridge.I31Walk
