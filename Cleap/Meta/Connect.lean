import Cleap.Meta.Types
import KicsLean.Transport

/-!
# Cleap.Meta.Connect: generated types on the verified runtime (TASK-3i I1, decision J1)

Metaprogram module (exempt from the text check by name).

`deriving Lifted` makes `T.L` in the user's namespace. To search it with `KicsLean`'s verified
search, `T.L` needs `Normalize`, `Semantics`, `ApproxOrder`, `Unify`, `Agrees`, `Completes` and
`LawfulProbe`. Decision J1 gets them by **transport** (`KicsLean/Transport.lean`) across an
isomorphism to a hand-written reference type with the same shape. For a connected type the
generator emits, at the root namespace:

* `T.L.toRef`, `T.L.ofRef`: structural maps to and from the reference (plain definitions);
* `T.L.ofRef_toRef`, `T.L.toRef_ofRef`: the round trips (theorems);
* `T.L.toVal`, `T.L.ofVal` and their round trips: the same for ground values, so that `sem`
  decodes into the user's type `T`, not into the reference's (`Nat`);
* `T.L.refMaps` (plain), `T.L.refIso`, `T.L.valIso` (bundles);
* instances `Normalize`, `Semantics T.L T`, `ApproxOrder`, `Unify` (plain, axiom-free, built
  from `refMaps` alone) and `Agrees`, `Completes`, `LawfulProbe` (bundles);
* `T.L.narrow_eq` and `T.L.toRef_narrow`: the generated `narrow` agrees with the reference's
  (REPORT-3y section 5). Both hold by `rfl`.

Plain definitions are recorded for the axiom-free audit (G1–G3); theorems and bundles for
rule P (J7).

**Which types connect.** A type connects when it is alone in its mutual group, has no
parameters or indices, every constructor field has the type itself, and its constructor
arities match a reference in `refShapes` in order. Today: Peano shape `(0, 1)` ↦ `KicsLean.N.L`
over `Nat`, and two constants `(0, 0)` ↦ `KicsLean.Bool.L` over `Bool`. Every other type is
lifted as before and gets no runtime instances (it can still be enumerated by the tests).
Matching by shape is safe: the round-trip theorems are checked, so a match that isn't an
isomorphism can't elaborate. A type whose lifted namespace already holds one of the generated
names (a constructor `toRef`) is left unconnected rather than rejected.
-/

open Lean Elab Command Meta

namespace Cleap.Meta

/-- A hand-written reference type that generated types of the same shape are connected to. -/
structure RefShape where
  /-- The reference lifted type. -/
  ref : Name
  /-- Its constructors other than the extra ones, in order. -/
  refCtors : List Name
  /-- The number of fields of each (every field has the type itself). -/
  arities : List Nat
  /-- The reference's ground values and their constructors, in the same order. -/
  val : Name
  valCtors : List Name

/-- The references (J1). Small and reversible: a new reference needs its instances and laws in
`KicsLean`, and an entry here. -/
def refShapes : List RefShape := [
  { ref := ``KicsLean.N.L, refCtors := [``KicsLean.N.L.zero, ``KicsLean.N.L.succ],
    arities := [0, 1], val := ``Nat, valCtors := [``Nat.zero, ``Nat.succ] },
  { ref := ``KicsLean.Bool.L, refCtors := [``KicsLean.Bool.L.false, ``KicsLean.Bool.L.true],
    arities := [0, 0], val := ``Bool, valCtors := [``Bool.false, ``Bool.true] }]

/-- The constructors and arities of `t` when `t` has a connectable shape: alone in its group,
no parameters or indices, every field of type `t`. -/
def connectableCtors (t : Name) : MetaM (Option (List (Name × Nat))) := do
  let iv ← getConstInfoInduct t
  unless iv.all == [t] && iv.numParams == 0 && iv.numIndices == 0 do return none
  let mut out : List (Name × Nat) := []
  for c in iv.ctors do
    let cv ← getConstInfoCtor c
    let selfOnly ← forallTelescopeReducing cv.type fun xs _ =>
      xs.allM fun x => do return (← instantiateMVars (← inferType x)) == .const t []
    unless selfOnly do return none
    out := out ++ [(c, cv.numFields)]
  return some out

/-- The reference that `t` connects to, if any. -/
def findReference (t : Name) : MetaM (Option (RefShape × List (Name × Nat))) := do
  let some cs ← connectableCtors t | return none
  return (refShapes.find? (·.arities == cs.map (·.2))).map (·, cs)

/-- Fresh-looking pattern variables `a0 … a(n-1)`. -/
def patVars (n : Nat) : Array Ident := (List.range n).toArray.map fun k => mkIdent (Name.mkSimple s!"a{k}")

/-- An explicit application `@f a…`, or `f` alone. Explicit, so that a constructor whose
field is implicit (`succ {pred : Peano}`) still takes its field positionally. -/
def appOrConst (f : Ident) (args : Array Term) : CommandElabM Term :=
  if args.isEmpty then `($f) else `(@$f $args*)

/-- A structural map between two types with the same constructors, given as pairs
(source constructor, target constructor, arity). With `extras = some (src, tgt)`, the extra
constructors of the lifted types `src` and `tgt` are mapped too. -/
def mapCommand (name : Name) (dom cod : Name) (pairs : List (Name × Name × Nat))
    (extras : Option (Name × Name)) : CommandElabM (TSyntax `command) := do
  let f := mkIdent name
  let x : Ident ← `(x)
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for (c, c', n) in pairs do
    let vs := patVars n
    let pat ← appOrConst (mkCIdent c) (vs.map (⟨·.raw⟩))
    let rhs ← appOrConst (mkCIdent c') (← vs.mapM fun v => `($f $v))
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $pat => $rhs))
  if let some (src, tgt) := extras then
    let s (n : Name) : Ident := mkCIdent (src ++ n)
    let t (n : Name) : Ident := mkCIdent (tgt ++ n)
    let i : Ident ← `(i)
    let ars : Ident ← `(ars)
    let as : Ident ← `(alts)
    let j : Ident ← `(j)
    let g : Ident ← `(g)
    let c : Ident ← `(c)
    let y : Ident ← `(y)
    alts := alts ++ #[
      ← `(Parser.Term.matchAltExpr| | $(s `choice) $i $ars $as => $(t `choice) $i $ars (fun $j => $f ($as $j))),
      ← `(Parser.Term.matchAltExpr| | $(s `fail) => $(t `fail)),
      ← `(Parser.Term.matchAltExpr| | $(s `hole) $i => $(t `hole) $i),
      ← `(Parser.Term.matchAltExpr| | $(s `guard) $g $c $y => $(t `guard) $g $c ($f $y)),
      ← `(Parser.Term.matchAltExpr| | $(s `cut) => $(t `cut))]
  `(command| def $f:ident ($x : $(mkCIdent dom)) : $(mkCIdent cod) := match $x:ident with $alts:matchAlt*)

/-- A round-trip theorem `back (there x) = x`, by induction. -/
def roundTripCommand (name : Name) (dom there back : Name) : CommandElabM (TSyntax `command) := do
  let x : Ident ← `(x)
  `(command| theorem $(mkIdent name):ident ($x : $(mkCIdent dom)) :
      $(mkCIdent back) ($(mkCIdent there) $x) = $x := by
    induction $x:ident <;> simp_all only [$(mkCIdent there):ident, $(mkCIdent back):ident])

/-- Connects the lifted type of `t` to the reference `r` (see the module doc). -/
def connectType (t : Name) (r : RefShape) (ctors : List (Name × Nat)) : CommandElabM Unit :=
  atRoot do
  let L := liftedTypeName t
  let n (s : Name) : Name := L ++ s
  let lifted := ctors.map fun (c, k) => (L ++ c.replacePrefix t .anonymous, k)
  let toRefPairs := (lifted.zip r.refCtors).map fun ((c, k), c') => (c, c', k)
  let ofRefPairs := (lifted.zip r.refCtors).map fun ((c, k), c') => (c', c, k)
  let toValPairs := (ctors.zip r.valCtors).map fun ((c, k), c') => (c, c', k)
  let ofValPairs := (ctors.zip r.valCtors).map fun ((c, k), c') => (c', c, k)
  elabCommand (← mapCommand (n `toRef) L r.ref toRefPairs (some (L, r.ref)))
  elabCommand (← mapCommand (n `ofRef) r.ref L ofRefPairs (some (r.ref, L)))
  elabCommand (← mapCommand (n `toVal) t r.val toValPairs none)
  elabCommand (← mapCommand (n `ofVal) r.val t ofValPairs none)
  if (← MonadLog.hasErrors) then return
  elabCommand (← roundTripCommand (n `ofRef_toRef) L (n `toRef) (n `ofRef))
  elabCommand (← roundTripCommand (n `toRef_ofRef) r.ref (n `ofRef) (n `toRef))
  elabCommand (← roundTripCommand (n `ofVal_toVal) t (n `toVal) (n `ofVal))
  elabCommand (← roundTripCommand (n `toVal_ofVal) r.val (n `ofVal) (n `toVal))
  if (← MonadLog.hasErrors) then return
  let id (s : Name) : Ident := mkCIdent (n s)
  let LT := mkCIdent L
  let RT := mkCIdent r.ref
  let TT := mkCIdent t
  let VT := mkCIdent r.val
  elabCommand (← `(command| def $(mkIdent (n `refMaps)):ident : KicsLean.RefMaps $LT $RT :=
    ⟨$(id `toRef), $(id `ofRef)⟩))
  elabCommand (← `(command| def $(mkIdent (n `refIso)):ident : KicsLean.RefIso $LT $RT :=
    ⟨$(id `refMaps), $(id `ofRef_toRef), $(id `toRef_ofRef)⟩))
  elabCommand (← `(command| def $(mkIdent (n `valIso)):ident : KicsLean.ValIso $TT $VT :=
    ⟨$(id `ofVal), $(id `toVal), $(id `ofVal_toVal), $(id `toVal_ofVal)⟩))
  elabCommand (← `(command| instance $(mkIdent (n `instNormalize)):ident : KicsLean.Normalize $LT :=
    KicsLean.Transport.normalize $(id `refMaps)))
  elabCommand (← `(command| instance $(mkIdent (n `instSemantics)):ident : KicsLean.Semantics $LT $TT :=
    KicsLean.Transport.semantics $(id `refMaps) $(id `ofVal)))
  elabCommand (← `(command| instance $(mkIdent (n `instApproxOrder)):ident : KicsLean.ApproxOrder $LT :=
    KicsLean.Transport.approxOrder $(id `refMaps)))
  elabCommand (← `(command| instance $(mkIdent (n `instUnify)):ident : KicsLean.Unify $LT :=
    KicsLean.Transport.unify $(id `refMaps)))
  elabCommand (← `(command| instance $(mkIdent (n `instAgrees)):ident : KicsLean.Agrees $LT $TT :=
    KicsLean.Transport.agrees $(id `refIso) $(id `valIso)))
  elabCommand (← `(command| instance $(mkIdent (n `instCompletes)):ident : KicsLean.Completes $LT $TT :=
    KicsLean.Transport.completes $(id `refIso) $(id `valIso)))
  elabCommand (← `(command| instance $(mkIdent (n `instLawfulProbe)):ident : KicsLean.LawfulProbe $LT :=
    KicsLean.Transport.lawfulProbe $(id `refIso)))
  let β : Ident ← `(β)
  let i : Ident ← `(i)
  let k : Ident ← `(k)
  let r' : Ident ← `(r)
  let z : Ident ← `(z)
  let narrowRef := mkCIdent (r.ref ++ `narrow)
  elabCommand (← `(command| theorem $(mkIdent (n `narrow_eq)):ident {$β : Type} [KicsLean.NonDet $β]
      ($i : KicsLean.ID) ($k : $LT → $β) :
      $(id `narrow) $i $k = $narrowRef $i (fun $r' => $k ($(id `ofRef) $r')) := rfl))
  elabCommand (← `(command| theorem $(mkIdent (n `toRef_narrow)):ident {$β : Type} [KicsLean.NonDet $β]
      ($i : KicsLean.ID) ($k : $RT → $β) :
      $(id `narrow) $i (fun $z => $k ($(id `toRef) $z)) = $narrowRef $i $k := rfl))
  if (← MonadLog.hasErrors) then return
  recordGenerated (#[`toRef, `ofRef, `toVal, `ofVal, `refMaps, `instNormalize, `instSemantics,
    `instApproxOrder, `instUnify].map n)
  recordGeneratedProofs (#[`ofRef_toRef, `toRef_ofRef, `ofVal_toVal, `toVal_ofVal, `refIso,
    `valIso, `instAgrees, `instCompletes, `instLawfulProbe, `narrow_eq, `toRef_narrow].map n)
  modifyEnv fun env => connectionExt.addEntry env (t, {
    ref := r.ref, val := r.val, toRef := n `toRef, ofRef := n `ofRef, refIso := n `refIso,
    valIso := n `valIso })

/-- The suffixes of every declaration `connectType` adds under `T.L`. -/
def connectionSuffixes : List Name :=
  [`toRef, `ofRef, `toVal, `ofVal, `ofRef_toRef, `toRef_ofRef, `ofVal_toVal, `toVal_ofVal,
   `refMaps, `refIso, `valIso, `instNormalize, `instSemantics, `instApproxOrder, `instUnify,
   `instAgrees, `instCompletes, `instLawfulProbe, `narrow_eq, `toRef_narrow]

/-- Connects every type of `t`'s group that has a reference shape. A type for which one of
the generated names is already taken (a constructor named `toRef`, say) is left unconnected,
so that connecting never makes `deriving Lifted` fail. -/
def connectGroup (t : Name) : CommandElabM Unit := do
  let iv ← liftTermElabM <| getConstInfoInduct t
  for g in iv.all do
    if let some (r, cs) ← liftTermElabM <| findReference g then
      let env ← getEnv
      let L := liftedTypeName g
      unless connectionSuffixes.any (fun s => env.contains (L ++ s)) do
        connectType g r cs

/-- The deriving handler of `Lifted`: generates the lifted types of each named type's mutual
group, once per group (`Cleap.Meta.Types`), then connects those with a reference shape. -/
def derivingLifted (types : Array Name) : CommandElabM Bool := do
  let mut done : NameSet := {}
  for t in types do
    unless (← getEnv).find? t matches some (.inductInfo _) do
      throwError "logic: `deriving Lifted` needs an inductive type or structure; `{t}` is not one"
    if done.contains t then continue
    let iv ← liftTermElabM <| getConstInfoInduct t
    liftTypeGroup t
    unless (← MonadLog.hasErrors) do connectGroup t
    done := iv.all.foldl (·.insert ·) done
  return true

initialize registerDerivingHandler ``Cleap.Lifted derivingLifted

/-- `#logic_connection T`: shows the reference that `T.L` was connected to, or that it has
none. -/
elab "#logic_connection " id:ident : command => do
  let t ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  match findIn connectionExt (← getEnv) t with
  | some c => logInfo m!"{t}.L is connected to {c.ref} over {c.val}"
  | none => logInfo m!"{t}.L is not connected to the runtime"

end Cleap.Meta
