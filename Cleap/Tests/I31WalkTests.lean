import Cleap.Bridge.I31Emit
import Cleap.Std.Add
import Cleap.Std.Bool
import Cleap.Std.Prod

/-!
# Cleap.Tests.I31WalkTests: the walk along the generated tests, and what it doesn't prove (step I31)

doc/TASK-LEAN-PARALLEL-501.md, I31, items 2 and 3; results in doc/reports/REPORT-I31.md. Generated queries, hand-written tables with a
product at either end, proofs written for another function, a wrong path, a limit, and rollback. Every theorem that the trial declares
here is undone.
-/

open Lean Meta Elab Command
open KicsLean (Site TypeCode)
open Cleap.Std (N)
open Cleap.Meta.Atomic (atomically restoringEnv dryRun)
open Cleap.Bridge.I26Emit Cleap.Bridge.I31Walk Cleap.Bridge.I31Emit

namespace Cleap.Tests.I31WalkTests

/-- info: 'Cleap.Bridge.I31Walk.flat_of_walk' does not depend on any axioms -/
#guard_msgs in #print axioms flat_of_walk
/-- info: 'Cleap.Bridge.I31Walk.not_flat_of_site' does not depend on any axioms -/
#guard_msgs in #print axioms not_flat_of_site
/-- info: 'Cleap.Bridge.I31Walk.walk_test' does not depend on any axioms -/
#guard_msgs in #print axioms walk_test
/-- info: 'Cleap.Bridge.I31Walk.walk_site' does not depend on any axioms -/
#guard_msgs in #print axioms walk_site

/-! ## Generated queries -/

section
set_option cleap.typing false
/-- For `calls1`. -/
@[logic] def callee (x : N) : Bool := atom!(x ≤ 2)
/-- No site. -/
@[logic] def none0 : Bool := true
@[logic] def choice1 : Bool := false <|> true
/-- Boolean data, which is flat. -/
@[logic] def free1 : Bool := let x : Bool := free; x
/-- A number, a Boolean and choices: three different values. -/
@[logic] def mixed : N := let x : N := free; let _b : Bool := free; x <|> (N.zero <|> N.succ x)
@[logic] def eight : Bool := ((false <|> true) <|> (true <|> false)) <|> ((true <|> true) <|> (false <|> (false <|> true)))
@[logic] def product1 : N := let _p : N × N := free; let y : N := free; y
@[logic] def calls1 : N := let x : N := free; callee x &> x
end

/-! ## Hand-written tables, of the generator's shape -/

abbrev number : Site := .data .nat
abbrev truth : Site := .data .bool
abbrev pair : Site := .data (.prod .nat .bool)

scoped macro "table " n:ident " := " t:term : command => do
  let ctxR := mkIdent (n.getId ++ `ctxR)
  `(def $ctxR : List Nat → Option Site := $t
    def $(mkIdent (n.getId ++ `ctx)) : KicsLean.TypingCtx := fun p => $ctxR (List.reverse p))

table flat3 := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, [] => some .branch | 2, [] => some truth | _, _ => none
table permuted := fun | [] => none | m :: rest => match m, rest with
  | 2, [] => some truth | 0, [] => some number | 1, [] => some .branch | _, _ => none
-- The walk takes three steps here. The proofs of step I26 look at 100,001 numbers.
table sparse := fun | [] => none | m :: rest => match m, rest with
  | 7, [] => some truth | 100000, [] => some number | 500, [] => some .branch | _, _ => none
-- Lean's own default compiles the match to another form, on `propext`. This project's `lakefile.toml` turns it off. The walk reads both.
set_option backward.match.sparseCases true in
def otherForm.ctxR : List Nat → Option Site := fun | [] => none | m :: rest => match m, rest with
  | 4, [] => some number | 1, [] => some .branch | 2, [] => some truth | _, _ => none
def otherForm.ctx : KicsLean.TypingCtx := fun p => otherForm.ctxR (List.reverse p)
table first := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some pair | 1, [] => some .branch | 2, [] => some truth | _, _ => none
table last := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, [] => some .branch | 2, [] => some pair | _, _ => none
table calls := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, r => flat3.ctxR r | _, _ => none
-- Not the generator's shape: a default that is a product, for every path that has no site.
table badDefault := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, [] => some .branch | _, _ => some pair
-- Another: a product below a site. Its path is `[1, 0]`, last step first, so the function sees `[0, 1]`.
table deep := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 0, [1] => some pair | _, _ => none

def here (n : Name) : Name := `Cleap.Tests.I31WalkTests ++ n

def showLines (lines : List String) : CommandElabM Unit := logInfo ("\n".intercalate lines)

/-- The answer for a query, and its axioms if it is a proof. -/
def answer (n : Name) : CommandElabM String := do
  let a ← liftTermElabM (decideFlat (here n ++ `ctxR) (here n ++ `ctx))
  let axioms ← match a with
    | .flat proof | .notFlat _ proof => restoringEnv do
      liftCoreM do
        addDecl (.thmDecl { name := `answered, levelParams := [], type := ← (inferType proof).run', value := proof })
        return s!"; axioms {← collectAxioms `answered}"
    | _ => pure ""
  return s!"{n}: {a.kind}{axioms}"

-- `badDefault` and `deep` aren't flat either. Neither has the generator's shape, and neither answer claims a proof. (The reader of step I26
-- takes any value below a path of more than one step for a call, hence the words about `deep`.)
/--
info: none0: flat, proved; axioms #[]
choice1: flat, proved; axioms #[]
free1: flat, proved; axioms #[]
mixed: flat, proved; axioms #[]
eight: flat, proved; axioms #[]
product1: not flat, proved by site 0; axioms #[]
calls1: no proof, not read: site 1 calls `Cleap.Tests.I31WalkTests.callee.ctxR`, whose sites are not in this table
flat3: flat, proved; axioms #[]
permuted: flat, proved; axioms #[]
sparse: flat, proved; axioms #[]
otherForm: flat, proved; axioms #[propext]
first: not flat, proved by site 0; axioms #[]
last: not flat, proved by site 2; axioms #[]
calls: no proof, not read: site 1 calls `Cleap.Tests.I31WalkTests.flat3.ctxR`, whose sites are not in this table
badDefault: no proof, refused by the kernel
deep: no proof, not read: site 0 calls `@some`, whose sites are not in this table
-/
#guard_msgs in
run_cmd showLines (← [`none0, `choice1, `free1, `mixed, `eight, `product1, `calls1, `flat3, `permuted, `sparse, `otherForm, `first, `last, `calls,
  `badDefault, `deep].mapM answer)

theorem badDefault_not_flat : ¬ KicsLean.FlatCtx badDefault.ctx := not_flat_of_site [2] _ _ rfl
/-- The witness is a path of the context, whose last step comes first. -/
theorem deep_not_flat : ¬ KicsLean.FlatCtx deep.ctx := not_flat_of_site [1, 0] _ _ rfl
/-- The same numbers the wrong way round are no witness: the context has nothing there. -/
theorem deep_wrong_path : deep.ctx [0, 1] = none := rfl

/-! ## The proof is about this function

A proof is written for one function and offered for the context of another. The two agree on most paths. -/

-- `flat3` without its final site, and with another value there.
table omitted := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, [] => some .branch | _, _ => none
-- `last` without its final site, which is the product.
table omittedProduct := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 1, [] => some .branch | _, _ => none

/-- Without the reversal: another context. For paths of one step it is the same. -/
def flat3.unreversed : KicsLean.TypingCtx := flat3.ctxR

/-- What the kernel says of `proof` as a proof that `ctx` is flat. -/
def offer (ctx : Name) (proof : MetaM Expr) : CommandElabM String := liftTermElabM do
  match ← askKernel (mkApp (mkConst ``KicsLean.FlatCtx) (mkConst (here ctx))) (← proof) with
  | .ok () => return "accepted"
  | .error a => return a.kind

/-- The proof written for `f`, with the function `g` named in it instead. -/
def renamed (f g : Name) : MetaM Expr :=
  return (← proofByWalk (here f)).replace fun e => if e.isConstOf (here f) then some (mkConst (here g)) else none

/--
info: flat3 for itself: accepted
the final site omitted: no proof, refused by the kernel
the same, under the right name: no proof, refused by the kernel
a product omitted: no proof, refused by the kernel
the same, under the right name: no proof, refused by the kernel
a product walked over: no proof, refused by the kernel
another order: no proof, refused by the kernel
not reversed: no proof, refused by the kernel
by values, the bound leaves out the final site: no proof, refused by the kernel
by values, the bound leaves out the product: no proof, refused by the kernel
-/
#guard_msgs in
run_cmd do
  let walk (f : Name) := proofByWalk (here f)
  let requests : List (String × CommandElabM String) := [
    ("flat3 for itself", offer `flat3.ctx (walk `flat3.ctxR)),
    ("the final site omitted", offer `flat3.ctx (walk `omitted.ctxR)),
    ("the same, under the right name", offer `flat3.ctx (renamed `omitted.ctxR `flat3.ctxR)),
    ("a product omitted", offer `last.ctx (walk `omittedProduct.ctxR)),
    ("the same, under the right name", offer `last.ctx (renamed `omittedProduct.ctxR `last.ctxR)),
    ("a product walked over", offer `last.ctx (walk `last.ctxR)),
    ("another order", offer `flat3.ctx (renamed `permuted.ctxR `flat3.ctxR)),
    ("not reversed", offer `flat3.unreversed (walk `flat3.ctxR)),
    ("by values, the bound leaves out the final site", offer `flat3.ctx (pure (proofByValues (here `flat3.ctxR) 2))),
    ("by values, the bound leaves out the product", offer `last.ctx (pure (proofByValues (here `last.ctxR) 2)))]
  showLines (← requests.mapM fun (what, x) => return s!"{what}: {← x}")

-- A function can't have two alternatives for one number, so a conflicting duplicate can't reach the walk.
/--
error: Redundant alternative: Any expression matching
  0, []
will match one of the preceding alternatives
-/
#guard_msgs in
example : List Nat → Option Site := fun | [] => none | m :: rest => match m, rest with
  | 0, [] => some number | 0, [] => some pair | _, _ => none

/-! ## A limit is no answer

The same proof, with a limit of 1 (a thousand heartbeats) and with none (0). -/

/--
info: limit 1: no proof, stopped by a limit
limit 0: accepted
-/
#guard_msgs in
run_cmd do
  let answers ← liftTermElabM do
    let type := mkApp (mkConst ``KicsLean.FlatCtx) (mkConst (here `eight.ctx))
    let proof ← proofByWalk (here `eight.ctxR)
    [1, 0].mapM fun limit => withOptions (maxHeartbeats.set · limit) do
      match ← askKernel type proof with
      | .ok () => return s!"limit {limit}: accepted"
      | .error a => return s!"limit {limit}: {a.kind}"
  showLines answers

/-! ## Declaration, failure, rollback and retry -/

/-- info: 'Cleap.Tests.I31WalkTests.flat3.ctxR' does not depend on any axioms -/
#guard_msgs in #print axioms flat3.ctxR

/-- The new constants that declaring `q.ctx_flat` leaves, by the walk and by the values, with statement and axioms compared. -/
def declared (n : Name) : CommandElabM (List Name) := do
  let q := here n
  let left (x : CommandElabM (Option String)) : CommandElabM (List Name × Expr × List Name) := dryRun do
    let before ← getEnv
    if let some why ← x then throwError why
    let env ← getEnv
    let some t := env.find? (q ++ `ctx_flat) | throwError "not declared"
    return (env.constants.map₂.foldl (fun acc n _ => if before.contains n then acc else n :: acc) [], t.type,
      (← liftCoreM (collectAxioms (q ++ `ctx_flat))).toList)
  let walk ← left (emitFlatByWalk q)
  unless walk == (← left (emitFlat .values q)) do throwError "{n}: the two leave something else"
  let (_, type, axioms) ← left (emitFlat .cases q)
  unless type == walk.2.1 && axioms == walk.2.2 do throwError "{n}: not production's statement and axioms"
  return walk.1

/--
info: [[`Cleap.Tests.I31WalkTests.none0.ctx_flat], [`Cleap.Tests.I31WalkTests.choice1.ctx_flat],
  [`Cleap.Tests.I31WalkTests.free1.ctx_flat], [`Cleap.Tests.I31WalkTests.mixed.ctx_flat],
  [`Cleap.Tests.I31WalkTests.eight.ctx_flat], [`Cleap.Tests.I31WalkTests.flat3.ctx_flat],
  [`Cleap.Tests.I31WalkTests.permuted.ctx_flat]]
-/
#guard_msgs in
#eval show CommandElabM _ from [`none0, `choice1, `free1, `mixed, `eight, `flat3, `permuted].mapM declared

/-- A failure after the declaration, and a refusal: each leaves nothing. Then the theorem is declared under the same name. -/
def failThenRetry : CommandElabM (List Bool) := restoringEnv do
  let name := here `eight.ctx_flat
  let injected ← try
      atomically do
        if let some why ← emitFlatByWalk (here `eight) then throwError why
        unless (← getEnv).contains name do throwError "not declared"
        throwError "injected"
    catch e => pure ((← e.toMessageData.toString) == "injected" && !(← getEnv).contains name)
  let refused ← declare (← `(command| theorem $(mkIdent name):ident : KicsLean.FlatCtx $(mkCIdent (here `eight.ctx)) :=
    flat_by_walk% $(mkCIdent (here `last.ctxR))))
  let refusedLeavesNothing := refused.isSome && !(← getEnv).contains name
  let retried := (← emitFlatByWalk (here `eight)).isNone && (← getEnv).contains name
  let product := (← emitFlatByWalk (here `last)).isSome && !(← getEnv).contains (here `last.ctx_flat)
  return [injected, refusedLeavesNothing, retried, product]

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval failThenRetry

end Cleap.Tests.I31WalkTests
