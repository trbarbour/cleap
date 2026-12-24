import Cleap.Meta.Types
import KicsLean.Capability
import Cleap.Std.HoleSW
import KicsLean.ScopedRepair
import KicsLean.MonoGeneric
import KicsLean.RigidMono
import KicsLean.GoodGeneric
import KicsLean.Goodness
import KicsLean.RigidGood
import KicsLean.AtomGuard
import KicsLean.BranchTransport
import KicsLean.MonoSem
import KicsLean.SortedGeneric
import KicsLean.SortedAnswers
import KicsLean.AltBound
import KicsLean.Legal
import KicsLean.LegalHole
import KicsLean.BoolUnifyMono
import KicsLean.KeyShape
import KicsLean.Derive
library_module generator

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
over `Nat`, and two constants `(0, 0)` ↦ `KicsLean.Bool.L` over `Bool`. Every other type alone
in its group gets only a generated `Normalize` (search without proofs, TASK-3i I6; see
"Search without proofs" below).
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
  /-- The reference's approximation order (an inductive), for the order-preservation lemmas. -/
  refApprox : Name
  /-- The reference's `=:=` monotonicity lemma, if it has one. -/
  unifyMono : Option Name
  /-- The reference's embedding of ground values (its `KicsLean.Embed` function). -/
  refEmbed : Name

/-- The references (J1). Small and reversible: a new reference needs its instances and laws in
`KicsLean`, and an entry here. -/
def refShapes : List RefShape := [
  { ref := ``KicsLean.N.L, refCtors := [``KicsLean.N.L.zero, ``KicsLean.N.L.succ],
    arities := [0, 1], val := ``Nat, valCtors := [``Nat.zero, ``Nat.succ],
    refApprox := ``KicsLean.N.L.Approx, unifyMono := some ``KicsLean.unify_mono,
    refEmbed := ``KicsLean.N.L.ofNat },
  { ref := ``KicsLean.Bool.L, refCtors := [``KicsLean.Bool.L.false, ``KicsLean.Bool.L.true],
    arities := [0, 0], val := ``Bool, valCtors := [``Bool.false, ``Bool.true],
    refApprox := ``KicsLean.Bool.L.Approx, unifyMono := some ``KicsLean.Bool.L.unify_mono,
    refEmbed := ``KicsLean.Bool.L.ofBool }]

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

/-- The native approximation order of a connected lifted type `L` (J1, J2): `cut` below
everything, and congruence for every constructor. `ctors` are the lifted constructors other
than the extra ones, with their arities (every field has type `L`). -/
def approxCommand (L : Name) (ctors : List (Name × Nat)) : CommandElabM (TSyntax `command) := do
  let A := mkIdent (L ++ `Approx)
  let LT := mkCIdent L
  let c (s : Name) : Ident := mkCIdent (L ++ s)
  let mut cs : Array (TSyntax ``Parser.Command.ctor) := #[]
  cs := cs.push (← `(Parser.Command.ctor| | $(mkIdent `cut):ident (t : $LT) : $A $(c `cut) t))
  for (lc, k) in ctors do
    let short := mkIdent (Name.mkSimple (lc.getString!))
    let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
    let bs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"b{j}")
    let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
    let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) $(bs[j]!) : $LT}))
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : $A $(as[j]!) $(bs[j]!))))
    let lhs ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
    let rhs ← appOrConst (mkCIdent lc) (bs.map (⟨·.raw⟩))
    cs := cs.push (← `(Parser.Command.ctor| | $short:ident $binders:bracketedBinder* : $A $lhs $rhs))
  cs := cs ++ #[
    ← `(Parser.Command.ctor| | $(mkIdent `choice):ident {i : KicsLean.ID} {ars : List Nat} {alts alts' : Nat → $LT}
          (h : ∀ k, $A (alts k) (alts' k)) : $A ($(c `choice) i ars alts) ($(c `choice) i ars alts')),
    ← `(Parser.Command.ctor| | $(mkIdent `fail):ident : $A $(c `fail) $(c `fail)),
    ← `(Parser.Command.ctor| | $(mkIdent `hole):ident (i : KicsLean.ID) : $A ($(c `hole) i) ($(c `hole) i)),
    ← `(Parser.Command.ctor| | $(mkIdent `guard):ident {g : KicsLean.ID} {c : KicsLean.Constraint} {x x' : $LT}
          (h : $A x x') : $A ($(c `guard) g c x) ($(c `guard) g c x'))]
  `(command| inductive $A:ident : $LT → $LT → Prop where $cs:ctor*)

/-- The scope predicate of a connected lifted type `L` (TASK-E1, E1.3, decision K5):
`L.SW Gc Γ t` when every hole and choice ID of `t` is in scope and every guard satisfies `Gc`,
with the same rules as the reference's `SW` (`KicsLean/RigidProofs.lean`). An inductive of its
own, not a definition through `toRef`, so that the generated goodness proofs go by induction
on it. -/
def swCommand (L : Name) (ctors : List (Name × Nat)) : CommandElabM (TSyntax `command) := do
  let S := mkIdent (L ++ `SW)
  let LT := mkCIdent L
  let c (s : Name) : Ident := mkCIdent (L ++ s)
  let Gc := mkIdent `Gc
  let mut cs : Array (TSyntax ``Parser.Command.ctor) := #[]
  for (lc, k) in ctors do
    let short := mkIdent (Name.mkSimple (lc.getString!))
    let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
    let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
    let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    binders := binders.push (← `(Parser.Term.bracketedBinderF| {Γ : KicsLean.Scope}))
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : $S $Gc Γ $(as[j]!))))
    let t ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
    cs := cs.push (← `(Parser.Command.ctor| | $short:ident $binders:bracketedBinder* : $S $Gc Γ $t))
  cs := cs ++ #[
    ← `(Parser.Command.ctor| | $(mkIdent `choice):ident {Γ : KicsLean.Scope} {i : KicsLean.ID}
          {ars : List Nat} {alts : Nat → $LT} (hi : KicsLean.InScope Γ i)
          (h : ∀ k a, KicsLean.nth ars k = some a → $S $Gc ((i, a) :: Γ) (alts k)) :
          $S $Gc Γ ($(c `choice) i ars alts)),
    ← `(Parser.Command.ctor| | $(mkIdent `fail):ident {Γ : KicsLean.Scope} : $S $Gc Γ $(c `fail)),
    ← `(Parser.Command.ctor| | $(mkIdent `hole):ident {Γ : KicsLean.Scope} {i : KicsLean.ID}
          (hi : KicsLean.InScope Γ i) : $S $Gc Γ ($(c `hole) i)),
    ← `(Parser.Command.ctor| | $(mkIdent `guard):ident {Γ : KicsLean.Scope} {g : KicsLean.ID}
          {c : KicsLean.Constraint} {x : $LT} (hc : $Gc Γ c) (h : $S $Gc Γ x) :
          $S $Gc Γ ($(c `guard) g c x)),
    ← `(Parser.Command.ctor| | $(mkIdent `cut):ident {Γ : KicsLean.Scope} : $S $Gc Γ $(c `cut))]
  `(command| inductive $S:ident ($Gc : KicsLean.Scope → KicsLean.Constraint → Prop) :
      KicsLean.Scope → $LT → Prop where $cs:ctor*)

/-- The suffixes of the goodness declarations `connectGoodness` adds under `T.L`. They are not
part of `connectionSuffixes`: a collision with one of them (a constructor named `SW`, say) costs
the type its goodness only, never its runtime connection. -/
def goodnessSuffixes : List Name :=
  [`SW, `instScopeShape, `toRef_sw, `ofRef_sw, `toRef_good, `ofRef_good, `unify_good,
   `hole_good, `narrow_good, `instKnownSW, `embed_sw, `instEmbedSW, `instHoleSW]

/-- The goodness lemmas of a connected type (TASK-E1, E1.3): its scope predicate, `ScopeShape`
instance, `toRef`/`ofRef` in both directions, `=:=`, and one lemma per constructor in the
generic form `KicsLean.GoodS`. Returns the lemmas for the walker; empty if any failed, in which
case the environment is left as it was (goodness is then unsupported for the type, and nothing
else changes, K11). -/
def connectGoodness (t L : Name) (r : RefShape) (lifted : List (Name × Nat)) :
    CommandElabM (Array Name) := do
  let env0 ← getEnv
  -- A name already taken (a constructor named `SW`, say): no goodness, nothing else changes.
  if goodnessSuffixes.any (fun s => env0.contains (L ++ s)) then return #[]
  let msgs0 := (← get).messages
  let errors0 := msgs0.toList.filter (·.severity == .error) |>.length
  let n (s : Name) : Name := L ++ s
  let id (s : Name) : Ident := mkCIdent (n s)
  let LT := mkCIdent L
  let RT := mkCIdent r.ref
  let refSW := mkCIdent (r.ref ++ `SW)
  -- Synchronous, so that a proof that fails is seen here and not after the command.
  -- One unit of partial work (doc/TASK-E8.md H3), synchronous: a failure is undone.
  let r ← Atomic.attempt .anonymous do
    elabCommand (← swCommand L lifted)
    elabCommand (← `(command| theorem $(mkIdent (n `SW.weaken)):ident
        {Gc : KicsLean.Scope → KicsLean.Constraint → Prop} (hG : KicsLean.GcMono Gc)
        {Γ Γ' : KicsLean.Scope} {t : $LT} (hs : KicsLean.Scope.Sub Γ Γ') (h : $(id `SW) Gc Γ t) :
        $(id `SW) Gc Γ' t := by
      induction h generalizing Γ' with
      | choice hi _ ih => exact .choice (KicsLean.InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
      | hole hi => exact .hole (KicsLean.InScope.mono hs hi)
      | guard hc _ ih => exact .guard (hG _ _ _ hs hc) (ih hs)
      | _ => constructor <;> (first | assumption | (apply_assumption; assumption))))
    elabCommand (← `(command| instance $(mkIdent (n `instScopeShape)):ident : KicsLean.ScopeShape $LT :=
      ⟨$(id `SW), $(id `SW.weaken), $(mkCIdent (n `SW.choice)), $(mkCIdent (n `SW.fail)),
        $(mkCIdent (n `SW.cut)), $(mkCIdent (n `SW.guard))⟩))
    elabCommand (← `(command| theorem $(mkIdent (n `toRef_sw)):ident
        {Gc : KicsLean.Scope → KicsLean.Constraint → Prop} {Γ : KicsLean.Scope} {t : $LT}
        (h : $(id `SW) Gc Γ t) : $refSW Gc Γ ($(id `toRef) t) := by
      induction h <;> simp only [$(id `toRef):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_sw)):ident
        {Gc : KicsLean.Scope → KicsLean.Constraint → Prop} {Γ : KicsLean.Scope} {t : $RT}
        (h : $refSW Gc Γ t) : $(id `SW) Gc Γ ($(id `ofRef) t) := by
      induction h <;> simp only [$(id `ofRef):ident] <;> constructor <;> assumption))
    -- The walker's forms, over `GoodS` (scoped, `GuardOK` guards).
    elabCommand (← `(command| theorem $(mkIdent (n `toRef_good)):ident {Γ : KicsLean.Scope} {t : $LT}
        (h : KicsLean.GoodS Γ t) : KicsLean.GoodS Γ ($(id `toRef) t) := $(id `toRef_sw) h))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_good)):ident {Γ : KicsLean.Scope} {t : $RT}
        (h : KicsLean.GoodS Γ t) : KicsLean.GoodS Γ ($(id `ofRef) t) := $(id `ofRef_sw) h))
    elabCommand (← `(command| theorem $(mkIdent (n `unify_good)):ident (s : KicsLean.Supply)
        {Γ : KicsLean.Scope} {a b : $LT} (ha : KicsLean.GoodS Γ a) (hb : KicsLean.GoodS Γ b) :
        KicsLean.GoodS Γ (KicsLean.unify s a b : KicsLean.Bool.L) :=
      KicsLean.Bool.L.good_iff.1 ($(mkCIdent (r.ref ++ `unify_good)) s
        ($(mkCIdent (r.ref ++ `good_iff)).2 ($(id `toRef_sw) ha))
        ($(mkCIdent (r.ref ++ `good_iff)).2 ($(id `toRef_sw) hb)))))
    elabCommand (← `(command| theorem $(mkIdent (n `hole_good)):ident {Γ : KicsLean.Scope}
        {i : KicsLean.ID} (hi : KicsLean.InScope Γ i) :
        KicsLean.GoodS Γ (KicsLean.NonDet.hole i : $LT) := $(mkCIdent (n `SW.hole)) hi))
    elabCommand (← `(command| theorem $(mkIdent (n `narrow_good)):ident {β : Type} [KicsLean.NonDet β]
        [KicsLean.ScopeShape β] {Γ : KicsLean.Scope} {i : KicsLean.ID} (hi : KicsLean.InScope Γ i)
        {k : $LT → β} (hk : ∀ a t, KicsLean.GoodS ((i, a) :: Γ) t → KicsLean.GoodS ((i, a) :: Γ) (k t)) :
        KicsLean.GoodS Γ ($(id `narrow) i k) :=
      $(mkCIdent (r.ref ++ `narrow_sw)) (k := fun r => k ($(id `ofRef) r)) hi
        fun a _ ht => hk a _ ($(id `ofRef_sw) ht)))
    -- Tier 2 (E1.3): law A3 by transport through `toRef_sw`, and embedded values scoped.
    elabCommand (← `(command| instance $(mkIdent (n `instKnownSW)):ident :
        KicsLean.KnownSW $LT $(mkCIdent t) :=
      ⟨@fun _ hG _ _ _ _ _ _ _ hx hk => KicsLean.KnownSW.known_sw (L := $RT) hG ($(id `toRef_sw) hx)
        (fun Γ' hs _ => hk Γ' hs _)⟩))
    elabCommand (← `(command| theorem $(mkIdent (n `embed_sw)):ident
        (Gc : KicsLean.Scope → KicsLean.Constraint → Prop) (Γ : KicsLean.Scope) (b : $(mkCIdent t)) :
        $(id `SW) Gc Γ ($(id `embed) b) := by
      induction b <;> simp only [$(id `embed):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| instance $(mkIdent (n `instEmbedSW)):ident :
        KicsLean.EmbedSW $(mkCIdent t) $LT := ⟨$(id `embed_sw)⟩))
    -- Step P2.2: a hole is scoped, for the product table's narrowing of a pair of these.
    elabCommand (← `(command| instance $(mkIdent (n `instHoleSW)):ident : Cleap.HoleSW $LT :=
      ⟨fun hi => $(mkCIdent (n `SW.hole)) hi⟩))
    let mut lemmas : Array Name := #[n `toRef_good, n `ofRef_good, n `unify_good, n `hole_good,
      n `narrow_good]
    for (lc, k) in lifted do
      let short := Name.mkSimple (lc.getString!)
      let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
      let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
      let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {Γ : KicsLean.Scope}))
      for j in [:k] do
        binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
      for j in [:k] do
        binders := binders.push (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : KicsLean.GoodS Γ $(as[j]!))))
      let t ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
      let pf ← appOrConst (mkCIdent (n (`SW ++ short))) (#[(← `(_)), (← `(_))] ++ as.map (⟨·.raw⟩) ++ hs.map (⟨·.raw⟩))
      let nm := n (short.appendAfter "_good")
      elabCommand (← `(command| theorem $(mkIdent nm):ident $binders:bracketedBinder* :
          KicsLean.GoodS Γ $t := $pf))
      lemmas := lemmas.push nm
    let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
    if errors > errors0 then throwError "the goodness lemmas did not elaborate"
    recordGeneratedProofs (#[`SW.weaken, `instScopeShape, `toRef_sw, `ofRef_sw, `instKnownSW,
      `embed_sw, `instEmbedSW, `instHoleSW].map n ++ lemmas)
    recordGeneratedTypes #[n `SW]  -- step E6.2: the inductive predicate itself
    return lemmas
  match r with
  | .ok lemmas => return lemmas
  | .error _ => return #[]

/-- The typing predicate of a connected lifted type `L` (step N2d, stage 2): `L.TY Γ t` with the
same rules as the reference's `Typed`, an inductive of its own so that typing proofs of match
sites go by induction on it (as `L.SW` for goodness). -/
def tyCommand (L R : Name) (ctors : List (Name × Nat)) : CommandElabM (TSyntax `command) := do
  let S := mkIdent (L ++ `TY)
  let LT := mkCIdent L
  let RT := mkCIdent R
  let c (s : Name) : Ident := mkCIdent (L ++ s)
  let Γ := mkIdent `Γ
  let mut cs : Array (TSyntax ``Parser.Command.ctor) := #[]
  for (lc, k) in ctors do
    let short := mkIdent (Name.mkSimple (lc.getString!))
    let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
    let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
    let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : $S $Γ $(as[j]!))))
    let t ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
    cs := cs.push (← `(Parser.Command.ctor| | $short:ident $binders:bracketedBinder* : $S $Γ $t))
  cs := cs ++ #[
    ← `(Parser.Command.ctor| | $(mkIdent `choice):ident {i : KicsLean.ID}
          {ars : List Nat} {alts : Nat → $LT} (hc : KicsLean.ChoiceOK $Γ i ars)
          (h : ∀ k, $S $Γ (alts k)) : $S $Γ ($(c `choice) i ars alts)),
    ← `(Parser.Command.ctor| | $(mkIdent `fail):ident : $S $Γ $(c `fail)),
    ← `(Parser.Command.ctor| | $(mkIdent `hole):ident {i : KicsLean.ID}
          (hi : KicsLean.typeCodeOf $Γ i = some (KicsLean.TermTyping.typeCode $RT)) : $S $Γ ($(c `hole) i)),
    ← `(Parser.Command.ctor| | $(mkIdent `guard):ident {g : KicsLean.ID}
          {c : KicsLean.Constraint} {x : $LT} (hc : KicsLean.ConstraintOK $Γ c) (h : $S $Γ x) :
          $S $Γ ($(c `guard) g c x)),
    ← `(Parser.Command.ctor| | $(mkIdent `cut):ident : $S $Γ $(c `cut))]
  `(command| inductive $S:ident ($Γ : KicsLean.TypingCtx) : $LT → Prop where $cs:ctor*)

/-- The suffixes of the typing declarations `connectTyping` adds under `T.L` (step N2d). -/
def typingSuffixes : List Name :=
  [`refHomC, `instTypedShape, `toRef_typed, `ofRef_typed, `unify_typed, `instConserves,
   `instConservesScoped, `TY,
   `TY.toRef, `TY.typed, `ofRef_TY, `TY_of_typed, `narrow_typed]

/-- The typing lemmas of a connected type (step N2d): a typing shape by transport, `toRef` and
`ofRef`, `=:=` (when the reference has `unify_typed`), and one lemma per constructor, from the
reference's typing constructors. Also a `Conserves` instance when the reference conserves
(numbers and Booleans; products are skipped). Returns the lemmas for the walker; empty when the
reference has no typing shape or anything failed, in which case the environment is left as it
was (K11). -/
def connectTyping (t L : Name) (r : RefShape) (lifted : List (Name × Nat)) :
    CommandElabM (Array Name) := do
  let env0 ← getEnv
  if typingSuffixes.any (fun s => env0.contains (L ++ s)) then return #[]
  let refTyped := r.ref ++ `Typed
  unless env0.contains refTyped do return #[]
  let msgs0 := (← get).messages
  let errors0 := msgs0.toList.filter (·.severity == .error) |>.length
  let n (s : Name) : Name := L ++ s
  let id (s : Name) : Ident := mkCIdent (n s)
  let LT := mkCIdent L
  let RT := mkCIdent r.ref
  let TT := mkCIdent t
  -- One unit of partial work (doc/TASK-E8.md H3), synchronous: a failure is undone.
  let r ← Atomic.attempt .anonymous do
    elabCommand (← `(command| theorem $(mkIdent (n `refHomC)):ident :
        KicsLean.RefHomC $LT $RT $(id `refMaps) := ⟨rfl, rfl, fun _ _ _ => rfl⟩))
    elabCommand (← `(command| instance $(mkIdent (n `instTypedShape)):ident :
        KicsLean.TypedShape $LT $TT :=
      KicsLean.Transport.typedShape $(id `refIso) $(id `valIso) $(id `refHom) $(id `refHomC)))
    elabCommand (← `(command| theorem $(mkIdent (n `toRef_typed)):ident {Γ : KicsLean.TypingCtx}
        {t : $LT} (h : KicsLean.TermTyping.Typed Γ t) :
        KicsLean.TermTyping.Typed Γ ($(id `toRef) t) := h))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_typed)):ident {Γ : KicsLean.TypingCtx}
        {t : $RT} (h : KicsLean.TermTyping.Typed Γ t) :
        KicsLean.TermTyping.Typed Γ ($(id `ofRef) t) :=
      show KicsLean.TermTyping.Typed Γ ($(id `toRef) ($(id `ofRef) t)) by
        rw [$(id `toRef_ofRef):ident]; exact h))
    let mut lemmas : Array Name := #[n `toRef_typed, n `ofRef_typed]
    if env0.contains (r.ref ++ `unify_typed) then
      elabCommand (← `(command| theorem $(mkIdent (n `unify_typed)):ident (s : KicsLean.Supply)
          {Γ : KicsLean.TypingCtx} {a b : $LT} (ha : KicsLean.TermTyping.Typed Γ a)
          (hb : KicsLean.TermTyping.Typed Γ b) :
          KicsLean.TermTyping.Typed Γ (KicsLean.unify s a b : KicsLean.Bool.L) :=
        $(mkCIdent (r.ref ++ `unify_typed)) s ha hb))
      lemmas := lemmas.push (n `unify_typed)
    for ((lc, k), rc) in lifted.zip r.refCtors do
      let short := Name.mkSimple (lc.getString!)
      let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
      let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
      let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {Γ : KicsLean.TypingCtx}))
      for j in [:k] do
        binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
      for j in [:k] do
        binders := binders.push
          (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : KicsLean.TermTyping.Typed Γ $(as[j]!))))
      let tm ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
      let holes ← (List.range (k + 1)).toArray.mapM fun _ => `(_)
      let pf ← appOrConst (mkCIdent (refTyped ++ Name.mkSimple rc.getString!))
        (holes ++ hs.map (⟨·.raw⟩))
      let nm := n (short.appendAfter "_typed")
      elabCommand (← `(command| theorem $(mkIdent nm):ident $binders:bracketedBinder* :
          KicsLean.TermTyping.Typed Γ $tm := $pf))
      lemmas := lemmas.push nm
    -- Stage 2: the typing predicate for induction, both ways, and narrowing.
    elabCommand (← tyCommand L r.ref lifted)
    elabCommand (← `(command| theorem $(mkIdent (n `TY.toRef)):ident {Γ : KicsLean.TypingCtx}
        {t : $LT} (h : $(id `TY) Γ t) : $(mkCIdent refTyped) Γ ($(id `toRef) t) := by
      induction h <;> simp only [$(id `toRef):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| theorem $(mkIdent (n `TY.typed)):ident {Γ : KicsLean.TypingCtx}
        {t : $LT} (h : $(id `TY) Γ t) : KicsLean.TermTyping.Typed Γ t := $(id `TY.toRef) h))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_TY)):ident {Γ : KicsLean.TypingCtx}
        {t : $RT} (h : $(mkCIdent refTyped) Γ t) : $(id `TY) Γ ($(id `ofRef) t) := by
      induction h <;> simp only [$(id `ofRef):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| theorem $(mkIdent (n `TY_of_typed)):ident {Γ : KicsLean.TypingCtx}
        {t : $LT} (h : KicsLean.TermTyping.Typed Γ t) : $(id `TY) Γ t := by
      have h' : $(id `TY) Γ ($(id `ofRef) ($(id `toRef) t)) := $(id `ofRef_TY) h
      rwa [$(id `ofRef_toRef):ident] at h'))
    if env0.contains (r.ref ++ `narrow_typed) then
      elabCommand (← `(command| theorem $(mkIdent (n `narrow_typed)):ident {β γ : Type}
          [KicsLean.NonDet β] [KicsLean.Normalize β] [KicsLean.Semantics β γ]
          [KicsLean.TermTyping β γ] [KicsLean.TypedShape β γ] {Γ : KicsLean.TypingCtx}
          {i : KicsLean.ID} (hi : KicsLean.typeCodeOf Γ i = some (KicsLean.TermTyping.typeCode $RT))
          {k : $LT → β} (hk : ∀ t, KicsLean.TermTyping.Typed Γ t → KicsLean.TermTyping.Typed Γ (k t)) :
          KicsLean.TermTyping.Typed Γ ($(id `narrow) i k) :=
        $(mkCIdent (r.ref ++ `narrow_typed)) (k := fun r => k ($(id `ofRef) r)) hi
          fun _ ht => hk _ ($(id `ofRef_typed) ht)))
      lemmas := lemmas.push (n `narrow_typed)
    let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
    if errors > errors0 then throwError "the typing lemmas did not elaborate"
    let mut extra : Array Name := #[n `refHomC, n `instTypedShape, n `TY.toRef, n `TY.typed, n `ofRef_TY,
      n `TY_of_typed]
    -- `Conserves` only where the reference conserves (numbers and Booleans): an attempt that
    -- fails (a product reference) is undone and leaves the rest.
    if let .ok () ← Atomic.attempt .anonymous (elabCommand (← `(command|
        instance $(mkIdent (n `instConserves)):ident : KicsLean.Conserves $LT $TT :=
          KicsLean.Transport.conserves $(id `refIso) $(id `valIso) $(id `refHom)))) then
      extra := extra.push (n `instConserves)
    -- Scoped conservation (step P2.2, O4), likewise by transport where the reference has it.
    if let .ok () ← Atomic.attempt .anonymous (elabCommand (← `(command|
        instance $(mkIdent (n `instConservesScoped)):ident : KicsLean.ConservesScoped $LT $TT :=
          KicsLean.Transport.conservesScoped $(id `refIso) $(id `valIso) $(id `refHom)))) then
      extra := extra.push (n `instConservesScoped)
    let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
    if errors > errors0 then throwError "the typing lemmas did not elaborate"
    recordGeneratedProofs (extra ++ lemmas)
    recordGeneratedTypes #[n `TY]  -- step E6.2: the inductive predicate itself
    return lemmas
  match r with
  | .ok lemmas => return lemmas
  | .error _ => return #[]

/-- Alternatives-bound lemmas of connected types (step S4, A3): original type ↦ the lemmas
the `cleap_alts` walker may use. Empty or absent: the type has none. -/
initialize altsLemmasExt : MapExt (Array Name) ← registerMapExt `Cleap.Meta.altsLemmasExt

/-- The bound on alternatives of a connected lifted type `L` (step S4, A3): `L.AW A t` with the
same rules as the reference's (`KicsLean/AltBound.lean`), an inductive of its own so that the
bound of a match site goes by induction on it (as `L.SW` for goodness). -/
def awCommand (L : Name) (ctors : List (Name × Nat)) : CommandElabM (TSyntax `command) := do
  let S := mkIdent (L ++ `AW)
  let LT := mkCIdent L
  let c (s : Name) : Ident := mkCIdent (L ++ s)
  let A := mkIdent `A
  let mut cs : Array (TSyntax ``Parser.Command.ctor) := #[]
  for (lc, k) in ctors do
    let short := mkIdent (Name.mkSimple (lc.getString!))
    let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
    let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
    let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : $S $A $(as[j]!))))
    let t ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
    cs := cs.push (← `(Parser.Command.ctor| | $short:ident $binders:bracketedBinder* : $S $A $t))
  cs := cs ++ #[
    ← `(Parser.Command.ctor| | $(mkIdent `choice):ident {i : KicsLean.ID} {ars : List Nat}
          {alts : Nat → $LT} (hl : ars.length ≤ $A) (h : ∀ k, k < ars.length → $S $A (alts k)) :
          $S $A ($(c `choice) i ars alts)),
    ← `(Parser.Command.ctor| | $(mkIdent `fail):ident : $S $A $(c `fail)),
    ← `(Parser.Command.ctor| | $(mkIdent `hole):ident {i : KicsLean.ID} : $S $A ($(c `hole) i)),
    ← `(Parser.Command.ctor| | $(mkIdent `guard):ident {g : KicsLean.ID} {c : KicsLean.Constraint}
          {x : $LT} (h : $S $A x) : $S $A ($(c `guard) g c x)),
    ← `(Parser.Command.ctor| | $(mkIdent `cut):ident : $S $A $(c `cut))]
  `(command| inductive $S:ident ($A : Nat) : $LT → Prop where $cs:ctor*)

/-- The suffixes of the declarations `connectAlts` adds under `T.L`. -/
def altsSuffixes : List Name :=
  [`AW, `AW.mono, `instAltShape, `toRef_aw, `ofRef_aw, `instLawfulAlts, `unify_aw, `hole_aw,
   `narrow_aw, `instLawfulBProbe]

/-- The alternatives-bound lemmas of a connected type (step S4, A3 and A4): its bound `AW`, the
`AltShape` and `LawfulAlts` instances (the latter by transport through `toRef_aw`), `toRef` and
`ofRef`, `=:=`, narrowing, one lemma per constructor, and `LawfulBProbe` by transport through
`toRef_mono` (A4, E7). Returns the walker's lemmas; empty if anything failed, in which case the
environment is left as it was (K11). -/
def connectAlts (L : Name) (r : RefShape) (lifted : List (Name × Nat)) :
    CommandElabM (Array Name) := do
  let env0 ← getEnv
  if altsSuffixes.any (fun s => env0.contains (L ++ s)) then return #[]
  unless env0.contains (r.ref ++ `AW) do return #[]
  let msgs0 := (← get).messages
  let errors0 := msgs0.toList.filter (·.severity == .error) |>.length
  let n (s : Name) : Name := L ++ s
  let id (s : Name) : Ident := mkCIdent (n s)
  let LT := mkCIdent L
  let RT := mkCIdent r.ref
  let VT := mkCIdent r.val
  -- One unit of partial work (doc/TASK-E8.md H3), synchronous: a failure is undone.
  let r ← Atomic.attempt .anonymous do
    elabCommand (← awCommand L lifted)
    elabCommand (← `(command| theorem $(mkIdent (n `AW.mono)):ident {A A' : Nat} (hA : A ≤ A')
        {t : $LT} (h : $(id `AW) A t) : $(id `AW) A' t := by
      induction h with
      | choice hl _ ih => exact .choice (Nat.le_trans hl hA) fun k hk => ih k hk
      | _ => constructor <;> assumption))
    elabCommand (← `(command| instance $(mkIdent (n `instAltShape)):ident : KicsLean.AltShape $LT :=
      ⟨$(id `AW), fun h t => $(id `AW.mono) h t, fun hl h => $(mkCIdent (n `AW.choice)) hl h,
        $(mkCIdent (n `AW.fail)), $(mkCIdent (n `AW.cut)), $(mkCIdent (n `AW.hole)),
        fun h => $(mkCIdent (n `AW.guard)) h⟩))
    elabCommand (← `(command| theorem $(mkIdent (n `toRef_aw)):ident {A : Nat} {t : $LT}
        (h : KicsLean.AltShape.AW A t) : KicsLean.AltShape.AW A ($(id `toRef) t) := by
      change $(id `AW) A t at h
      change $(mkCIdent (r.ref ++ `AW)) A ($(id `toRef) t)
      induction h <;> simp only [$(id `toRef):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_aw)):ident {A : Nat} {t : $RT}
        (h : KicsLean.AltShape.AW A t) : KicsLean.AltShape.AW A ($(id `ofRef) t) := by
      change $(mkCIdent (r.ref ++ `AW)) A t at h
      change $(id `AW) A ($(id `ofRef) t)
      induction h <;> simp only [$(id `ofRef):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| instance $(mkIdent (n `instLawfulAlts)):ident :
        KicsLean.LawfulAlts $LT :=
      ⟨@fun _ b _ _ _ h hp => KicsLean.LawfulAlts.need_le_map b ($(id `toRef_aw) h)
        $(id `ofRef) hp⟩))
    elabCommand (← `(command| theorem $(mkIdent (n `unify_aw)):ident (s : KicsLean.Supply)
        {A : Nat} {a b : $LT} (ha : KicsLean.AltShape.AW A a) (hb : KicsLean.AltShape.AW A b) :
        KicsLean.AltShape.AW A (KicsLean.unify s a b : KicsLean.Bool.L) :=
      $(mkCIdent (r.ref ++ `unify_aw)) s ($(id `toRef_aw) ha) ($(id `toRef_aw) hb)))
    elabCommand (← `(command| theorem $(mkIdent (n `hole_aw)):ident {A : Nat} {i : KicsLean.ID} :
        KicsLean.AltShape.AW A (KicsLean.NonDet.hole i : $LT) := $(mkCIdent (n `AW.hole))))
    elabCommand (← `(command| theorem $(mkIdent (n `narrow_aw)):ident {β : Type}
        [KicsLean.NonDet β] [KicsLean.AltShape β] {A : Nat} (hA : 2 ≤ A) {i : KicsLean.ID}
        {k : $LT → β} (hk : ∀ t, KicsLean.AltShape.AW A t → KicsLean.AltShape.AW A (k t)) :
        KicsLean.AltShape.AW A ($(id `narrow) i k) :=
      $(mkCIdent (r.ref ++ `narrow_aw)) (k := fun r => k ($(id `ofRef) r)) hA
        fun _ ht => hk _ ($(id `ofRef_aw) ht)))
    -- A4 (E7): monotone branch probes, by transport through `toRef_mono`.
    elabCommand (← `(command| instance $(mkIdent (n `instLawfulBProbe)):ident :
        KicsLean.LawfulBProbe $LT := ⟨fun b {t t'} h => by
      rcases KicsLean.LawfulBProbe.bprobe_approx (α := $RT) (β := $VT) b ($(id `toRef_mono) h)
        with hc | he
      · left; show (KicsLean.BranchProbe.bprobe b ($(id `toRef) t)).map _ = _; rw [hc]; rfl
      · right
        show (KicsLean.BranchProbe.bprobe b ($(id `toRef) t')).map _ =
          (KicsLean.BranchProbe.bprobe b ($(id `toRef) t)).map _
        rw [he]⟩))
    let mut lemmas : Array Name := #[n `toRef_aw, n `ofRef_aw, n `unify_aw, n `hole_aw,
      n `narrow_aw]
    for (lc, k) in lifted do
      let short := Name.mkSimple (lc.getString!)
      let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
      let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
      let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {A : Nat}))
      for j in [:k] do
        binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
      for j in [:k] do
        binders := binders.push
          (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : KicsLean.AltShape.AW A $(as[j]!))))
      let tm ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
      let holes ← (List.range (k + 1)).toArray.mapM fun _ => `(_)
      let pf ← appOrConst (mkCIdent (n (`AW ++ short))) (holes ++ hs.map (⟨·.raw⟩))
      let nm := n (short.appendAfter "_aw")
      elabCommand (← `(command| theorem $(mkIdent nm):ident $binders:bracketedBinder* :
          KicsLean.AltShape.AW A $tm := $pf))
      lemmas := lemmas.push nm
    let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
    if errors > errors0 then throwError "the alternatives-bound lemmas did not elaborate"
    recordGeneratedProofs (#[`AW.mono, `instAltShape, `instLawfulAlts, `instLawfulBProbe].map n ++
      lemmas)
    recordGeneratedTypes #[n `AW]  -- step E6.2: the inductive predicate itself
    return lemmas
  match r with
  | .ok lemmas => return lemmas
  | .error _ => return #[]

/-- Legality lemmas of connected types (step S5.1, C2): original type ↦ the lemmas the
`cleap_legal` walker may use. Empty or absent: the type has none. -/
initialize legalLemmasExt : MapExt (Array Name) ← registerMapExt `Cleap.Meta.legalLemmasExt

/-- The legality predicate of a connected lifted type `L` (step S5.1, C2): `L.Legal S Γ t`, with
the reference's rules (`KicsLean/Legal.lean`): choices and holes in scope, a hole with the type
code of the reference, atom guards with legal references, and binding guards in the same scope
(step S7, X6). An inductive of its own, so that the generated legality proofs of match sites go by
induction on it. -/
def legalCommand (L R : Name) (ctors : List (Name × Nat)) : CommandElabM (TSyntax `command) := do
  let P := mkIdent (L ++ `Legal)
  let LT := mkCIdent L
  let RT := mkCIdent R
  let c (s : Name) : Ident := mkCIdent (L ++ s)
  let S := mkIdent `S
  let mut cs : Array (TSyntax ``Parser.Command.ctor) := #[]
  for (lc, k) in ctors do
    let short := mkIdent (Name.mkSimple (lc.getString!))
    let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
    let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
    let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    binders := binders.push (← `(Parser.Term.bracketedBinderF| {Γ : KicsLean.Scope}))
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
    for j in [:k] do
      binders := binders.push (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : $P $S Γ $(as[j]!))))
    let t ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
    cs := cs.push (← `(Parser.Command.ctor| | $short:ident $binders:bracketedBinder* : $P $S Γ $t))
  cs := cs ++ #[
    ← `(Parser.Command.ctor| | $(mkIdent `choice):ident {Γ : KicsLean.Scope} {i : KicsLean.ID}
          {ars : List Nat} {alts : Nat → $LT} (hi : KicsLean.InScope Γ i)
          (h : ∀ k a, KicsLean.nth ars k = some a → $P $S ((i, a) :: Γ) (alts k)) :
          $P $S Γ ($(c `choice) i ars alts)),
    ← `(Parser.Command.ctor| | $(mkIdent `fail):ident {Γ : KicsLean.Scope} : $P $S Γ $(c `fail)),
    ← `(Parser.Command.ctor| | $(mkIdent `hole):ident {Γ : KicsLean.Scope} {i : KicsLean.ID}
          (hi : KicsLean.InScope Γ i)
          (hc : KicsLean.typeCodeOf $S i = some (KicsLean.TermTyping.typeCode $RT)) :
          $P $S Γ ($(c `hole) i)),
    ← `(Parser.Command.ctor| | $(mkIdent `guard):ident {Γ : KicsLean.Scope} {g : KicsLean.ID}
          {a : KicsLean.LinAtom} {x : $LT} (ha : KicsLean.AtomLegal $S Γ a) (h : $P $S Γ x) :
          $P $S Γ ($(c `guard) g (.atom a) x)),
    ← `(Parser.Command.ctor| | $(mkIdent `bind):ident {Γ : KicsLean.Scope} {g : KicsLean.ID}
          {bs : KicsLean.Binds} {x : $LT} (h : $P $S Γ x) :
          $P $S Γ ($(c `guard) g (.bind bs) x)),
    ← `(Parser.Command.ctor| | $(mkIdent `cut):ident {Γ : KicsLean.Scope} : $P $S Γ $(c `cut))]
  `(command| inductive $P:ident ($S : KicsLean.TypingCtx) : KicsLean.Scope → $LT → Prop where
      $cs:ctor*)

/-- The suffixes of the legality declarations `connectLegal` adds under `T.L`. A collision costs
the type its legality only (K11). -/
def legalSuffixes : List Name :=
  [`Legal, `instLegalShape, `toRef_legal, `ofRef_legal, `toRef_lg, `ofRef_lg, `hole_lg,
   `narrow_lg, `unify_lg, `instLegalProbe, `instLegalHole]

/-- The legality lemmas of a connected type (step S5.1, C2, Fable's design): its predicate,
`LegalShape` instance, `toRef`/`ofRef` both ways, a hole, narrowing, one lemma per constructor in
the walker's form `KicsLean.LegalS`, and the bridge's `LegalProbe` by transport. Only for the
references with a legality predicate (numbers and Booleans). Returns the walker's lemmas; empty
if any failed, leaving the environment as it was (legality unsupported, nothing else changes,
K11). -/
def connectLegal (t L : Name) (r : RefShape) (lifted : List (Name × Nat)) :
    CommandElabM (Array Name) := do
  let env0 ← getEnv
  if legalSuffixes.any (fun s => env0.contains (L ++ s)) then return #[]
  unless env0.contains (r.ref ++ `Legal) do return #[]
  let isNum := r.ref == ``KicsLean.N.L
  let msgs0 := (← get).messages
  let errors0 := msgs0.toList.filter (·.severity == .error) |>.length
  let n (s : Name) : Name := L ++ s
  let id (s : Name) : Ident := mkCIdent (n s)
  let LT := mkCIdent L
  let RT := mkCIdent r.ref
  let refLegal := mkCIdent (r.ref ++ `Legal)
  -- One unit of partial work (doc/TASK-E8.md H3), synchronous: a failure is undone.
  let r ← Atomic.attempt .anonymous do
    elabCommand (← legalCommand L r.ref lifted)
    elabCommand (← `(command| theorem $(mkIdent (n `Legal.weaken)):ident {S : KicsLean.TypingCtx}
        {Γ Γ' : KicsLean.Scope} {t : $LT} (hs : KicsLean.Scope.Sub Γ Γ') (h : $(id `Legal) S Γ t) :
        $(id `Legal) S Γ' t := by
      induction h generalizing Γ' with
      | choice hi _ ih => exact .choice (KicsLean.InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
      | hole hi hc => exact .hole (KicsLean.InScope.mono hs hi) hc
      | guard ha _ ih => exact .guard (ha.mono hs) (ih hs)
      | bind _ ih => exact .bind (ih hs)
      | _ => constructor <;> (first | assumption | (apply_assumption; assumption))))
    elabCommand (← `(command| instance $(mkIdent (n `instLegalShape)):ident :
        KicsLean.LegalShape $LT :=
      ⟨$(id `Legal), $(id `Legal.weaken), $(mkCIdent (n `Legal.choice)), $(mkCIdent (n `Legal.fail)),
        $(mkCIdent (n `Legal.cut)), $(mkCIdent (n `Legal.guard)), $(mkCIdent (n `Legal.bind))⟩))
    elabCommand (← `(command| theorem $(mkIdent (n `toRef_legal)):ident {S : KicsLean.TypingCtx}
        {Γ : KicsLean.Scope} {t : $LT} (h : $(id `Legal) S Γ t) : $refLegal S Γ ($(id `toRef) t) := by
      induction h <;> simp only [$(id `toRef):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_legal)):ident {S : KicsLean.TypingCtx}
        {Γ : KicsLean.Scope} {t : $RT} (h : $refLegal S Γ t) : $(id `Legal) S Γ ($(id `ofRef) t) := by
      induction h <;> simp only [$(id `ofRef):ident] <;> constructor <;> assumption))
    elabCommand (← `(command| theorem $(mkIdent (n `toRef_lg)):ident {S : KicsLean.TypingCtx}
        {Γ : KicsLean.Scope} {t : $LT} (h : KicsLean.LegalS S Γ t) :
        KicsLean.LegalS S Γ ($(id `toRef) t) := $(id `toRef_legal) h))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_lg)):ident {S : KicsLean.TypingCtx}
        {Γ : KicsLean.Scope} {t : $RT} (h : KicsLean.LegalS S Γ t) :
        KicsLean.LegalS S Γ ($(id `ofRef) t) := $(id `ofRef_legal) h))
    elabCommand (← `(command| theorem $(mkIdent (n `hole_lg)):ident {S : KicsLean.TypingCtx}
        {Γ : KicsLean.Scope} {i : KicsLean.ID} (hi : KicsLean.InScope Γ i)
        (hc : KicsLean.typeCodeOf S i = some (KicsLean.TermTyping.typeCode $RT)) :
        KicsLean.LegalS S Γ (KicsLean.NonDet.hole i : $LT) := $(mkCIdent (n `Legal.hole)) hi hc))
    -- The hole rule as a class (step P12.4, `KicsLean.LegalHole`), so the type can be a field of a
    -- matched pair (`Prod.L.narrow_lg`).
    elabCommand (← `(command| instance $(mkIdent (n `instLegalHole)):ident :
        KicsLean.LegalHole $LT (β := $(mkCIdent t)) := ⟨fun hi hc => $(id `hole_lg) hi hc⟩))
    -- Narrowing: through the reference's, whose number form needs the hole's type code.
    if isNum then
      elabCommand (← `(command| theorem $(mkIdent (n `narrow_lg)):ident {β : Type}
          [KicsLean.NonDet β] [KicsLean.LegalShape β] {S : KicsLean.TypingCtx} {Γ : KicsLean.Scope}
          {i : KicsLean.ID} (hi : KicsLean.InScope Γ i)
          (hc : KicsLean.typeCodeOf S i = some (KicsLean.TermTyping.typeCode $RT)) {k : $LT → β}
          (hk : ∀ a t, KicsLean.LegalS S ((i, a) :: Γ) t → KicsLean.LegalS S ((i, a) :: Γ) (k t)) :
          KicsLean.LegalS S Γ ($(id `narrow) i k) :=
        KicsLean.N.L.narrow_lg (k := fun r => k ($(id `ofRef) r)) hi hc
          fun a _ ht => hk a _ ($(id `ofRef_legal) ht)))
    else
      elabCommand (← `(command| theorem $(mkIdent (n `narrow_lg)):ident {β : Type}
          [KicsLean.NonDet β] [KicsLean.LegalShape β] {S : KicsLean.TypingCtx} {Γ : KicsLean.Scope}
          {i : KicsLean.ID} (hi : KicsLean.InScope Γ i) {k : $LT → β}
          (hk : ∀ a t, KicsLean.LegalS S ((i, a) :: Γ) t → KicsLean.LegalS S ((i, a) :: Γ) (k t)) :
          KicsLean.LegalS S Γ ($(id `narrow) i k) :=
        $(mkCIdent (r.ref ++ `narrow_lg)) (k := fun r => k ($(id `ofRef) r)) hi
          fun a _ ht => hk a _ ($(id `ofRef_legal) ht)))
    elabCommand (← `(command| instance $(mkIdent (n `instLegalProbe)):ident :
        KicsLean.LegalProbe $LT (β := $(mkCIdent t)) :=
      KicsLean.LegalProbe.ofRef $(id `toRef) $(id `ofRef) (fun _ _ => rfl) $(id `toRef_legal)))
    -- `=:=` (step S7, X6): through the reference's, on the images of the operands.
    elabCommand (← `(command| theorem $(mkIdent (n `unify_lg)):ident (s : KicsLean.Supply)
        {S : KicsLean.TypingCtx} {Γ : KicsLean.Scope} {a b : $LT} (ha : KicsLean.LegalS S Γ a)
        (hb : KicsLean.LegalS S Γ b) :
        KicsLean.LegalS S Γ (KicsLean.unify s a b : KicsLean.Bool.L) :=
      $(mkCIdent (r.ref ++ `unify_lg)) s ($(id `toRef_legal) ha) ($(id `toRef_legal) hb)))
    let mut lemmas : Array Name := #[n `toRef_lg, n `ofRef_lg, n `hole_lg, n `narrow_lg, n `unify_lg]
    for (lc, k) in lifted do
      let short := Name.mkSimple (lc.getString!)
      let as := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"a{j}")
      let hs := (List.range k).toArray.map fun j => mkIdent (Name.mkSimple s!"h{j}")
      let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {S : KicsLean.TypingCtx}))
      binders := binders.push (← `(Parser.Term.bracketedBinderF| {Γ : KicsLean.Scope}))
      for j in [:k] do
        binders := binders.push (← `(Parser.Term.bracketedBinderF| {$(as[j]!) : $LT}))
      for j in [:k] do
        binders := binders.push
          (← `(Parser.Term.bracketedBinderF| ($(hs[j]!) : KicsLean.LegalS S Γ $(as[j]!))))
      let t ← appOrConst (mkCIdent lc) (as.map (⟨·.raw⟩))
      let pf ← appOrConst (mkCIdent (n (`Legal ++ short)))
        (#[(← `(_)), (← `(_))] ++ as.map (⟨·.raw⟩) ++ hs.map (⟨·.raw⟩))
      let nm := n (short.appendAfter "_lg")
      elabCommand (← `(command| theorem $(mkIdent nm):ident $binders:bracketedBinder* :
          KicsLean.LegalS S Γ $t := $pf))
      lemmas := lemmas.push nm
    let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
    if errors > errors0 then throwError "the legality lemmas did not elaborate"
    recordGeneratedProofs (#[`Legal.weaken, `instLegalShape, `toRef_legal, `ofRef_legal,
      `instLegalProbe, `instLegalHole].map n ++ lemmas)
    recordGeneratedTypes #[n `Legal]  -- step E6.2: the inductive predicate itself
    return lemmas
  match r with
  | .ok lemmas => return lemmas
  | .error _ => return #[]

/-- Key-consistency lemmas of connected types (step S5.2): `T ↦` the walker's lemmas, and the
inversions (suffix `_keys_inv`) a match site applies to its scrutinee. -/
initialize keysLemmasExt : MapExt (Array Name) ← registerMapExt `Cleap.Meta.keysLemmasExt

/-- The suffixes of the key-consistency declarations `connectKeys` adds under `T.L`. -/
def keysSuffixes : List Name :=
  [`instKeyShape, `instDemandBound, `instKnownPosts, `instEmbedPosts, `toRef_keys, `ofRef_keys, `unify_keys,
   `hole_keys, `narrow_keys]

/-- The key-consistency lemmas of a connected type (step S5.2, Fable's design): the `KeyShape`
instance by transport through `toRef` (posts are the reference's), `toRef`/`ofRef`, `=:=`, a
hole, narrowing, and per constructor a lemma and (with an argument) its inversion: a
constructor posts what its argument posts (numbers: `N.L.posts` follows `succ`). Only for the
references with posts (numbers and Booleans). Returns the lemmas; empty if any failed, leaving
the environment as it was (K11). -/
def connectKeys (t L : Name) (r : RefShape) (lifted : List (Name × Nat)) :
    CommandElabM (Array Name) := do
  let env0 ← getEnv
  if keysSuffixes.any (fun s => env0.contains (L ++ s)) then return #[]
  let refEmbedPosts := r.refEmbed.appendAfter "_posts"
  unless env0.contains (r.ref ++ `unify_keys) && env0.contains (r.ref ++ `narrow_keys) do
    return #[]
  let msgs0 := (← get).messages
  let errors0 := msgs0.toList.filter (·.severity == .error) |>.length
  let n (s : Name) : Name := L ++ s
  let id (s : Name) : Ident := mkCIdent (n s)
  let LT := mkCIdent L
  let RT := mkCIdent r.ref
  -- One unit of partial work (doc/TASK-E8.md H3), synchronous: a failure is undone.
  let r ← Atomic.attempt .anonymous do
    elabCommand (← `(command| instance $(mkIdent (n `instKeyShape)):ident : KicsLean.KeyShape $LT :=
      KicsLean.KeyShape.ofRef $(id `toRef) (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl
        (fun _ => rfl)))
    elabCommand (← `(command| theorem $(mkIdent (n `toRef_keys)):ident {σ : KicsLean.Valuation}
        {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {t : $LT}
        (h : KicsLean.KeyS σ K U t) : KicsLean.KeyS σ K U ($(id `toRef) t) :=
      KicsLean.KeyS.ofPosts (r := t) rfl h))
    elabCommand (← `(command| theorem $(mkIdent (n `ofRef_keys)):ident {σ : KicsLean.Valuation}
        {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {t : $RT}
        (h : KicsLean.KeyS σ K U t) : KicsLean.KeyS σ K U ($(id `ofRef) t) :=
      KicsLean.KeyS.ofPosts (r := t) (show KicsLean.KeyShape.posts σ ($(id `toRef) ($(id `ofRef) t)) = _ by
        rw [$(id `toRef_ofRef):ident]) h))
    elabCommand (← `(command| theorem $(mkIdent (n `unify_keys)):ident (s : KicsLean.Supply)
        {σ : KicsLean.Valuation} {K : KicsLean.ID → Option KicsLean.LinAtom}
        {Ua Ub : KicsLean.Region} {a b : $LT} (ha : KicsLean.KeyS σ K Ua a)
        (hb : KicsLean.KeyS σ K Ub b) (hd : KicsLean.Disj Ua Ub) :
        KicsLean.KeyS σ K (KicsLean.Region.union Ua Ub) (KicsLean.unify s a b : KicsLean.Bool.L) :=
      $(mkCIdent (r.ref ++ `unify_keys)) s ($(id `toRef_keys) ha) ($(id `toRef_keys) hb) hd))
    elabCommand (← `(command| theorem $(mkIdent (n `hole_keys)):ident {σ : KicsLean.Valuation}
        {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {i : KicsLean.ID} :
        KicsLean.KeyS σ K U (KicsLean.NonDet.hole i : $LT) := KicsLean.KeyS.hole))
    elabCommand (← `(command| theorem $(mkIdent (n `narrow_keys)):ident {β : Type}
        [KicsLean.NonDet β] [KicsLean.KeyShape β] {σ : KicsLean.Valuation}
        {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {i : KicsLean.ID}
        {k : $LT → β}
        (hk : ∀ x, KicsLean.KeyS σ K KicsLean.Region.bot x → KicsLean.KeyS σ K U (k x)) :
        KicsLean.KeyS σ K U ($(id `narrow) i k) := by
      rw [$(id `narrow_eq):ident]
      exact $(mkCIdent (r.ref ++ `narrow_keys)) fun x hx => hk _ ($(id `ofRef_keys) hx)))
    -- The derivation's demand bound, by transport (step S5.3, C5): posts are the reference's
    -- (numbers and Booleans).
    elabCommand (← `(command| instance $(mkIdent (n `instDemandBound)):ident :
        KicsLean.DemandBound $LT (β := $(mkCIdent t)) :=
      KicsLean.DemandBound.ofRef $(id `toRef) $(id `ofRef) (fun _ _ => rfl) id))
    let mut lemmas : Array Name := #[n `toRef_keys, n `ofRef_keys, n `unify_keys, n `hole_keys,
      n `narrow_keys]
    for (lc, k) in lifted do
      let short := Name.mkSimple (lc.getString!)
      let nm := n (short.appendAfter "_keys")
      if k == 0 then
        elabCommand (← `(command| theorem $(mkIdent nm):ident {σ : KicsLean.Valuation}
            {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} :
            KicsLean.KeyS σ K U $(mkCIdent lc) := KicsLean.KeyS.nil rfl))
        lemmas := lemmas.push nm
      else if k == 1 then
        elabCommand (← `(command| theorem $(mkIdent nm):ident {σ : KicsLean.Valuation}
            {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {a : $LT}
            (h : KicsLean.KeyS σ K U a) : KicsLean.KeyS σ K U ($(mkCIdent lc) a) :=
          KicsLean.KeyS.ofPosts (r := a) rfl h))
        let inv := n (short.appendAfter "_keys_inv")
        elabCommand (← `(command| theorem $(mkIdent inv):ident {σ : KicsLean.Valuation}
            {K : KicsLean.ID → Option KicsLean.LinAtom} {U : KicsLean.Region} {a : $LT}
            (h : KicsLean.KeyS σ K U ($(mkCIdent lc) a)) : KicsLean.KeyS σ K U a :=
          KicsLean.KeyS.ofPosts (r := $(mkCIdent lc) a) rfl h))
        lemmas := lemmas ++ #[nm, inv]
      else throwError "key consistency: constructor `{lc}` has {k} arguments"
    let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
    if errors > errors0 then throwError "the key-consistency lemmas did not elaborate"
    recordGeneratedProofs (#[n `instKeyShape, n `instDemandBound] ++ lemmas)
    return lemmas
  match r with
  | .ok lemmas =>
    -- Tier 2 (step P15.3), a unit of its own: a failure costs only the rigid combinators' keys.
    -- Making a value known re-posts a part of its reference's posts, then one continuation's
    -- (`KnownPosts`); an embedded value posts nothing (`EmbedPosts`). By transport: `known` and
    -- `posts` go through `toRef`, `embed` through `embed_toRef` and the reference's embedding
    -- (named directly: `Embed`'s lifted type is an `outParam`, and the generated instance has high
    -- priority).
    let kσ : Ident ← `(σ)
    let kb : Ident ← `(b)
    let embedPosts := mkCIdent refEmbedPosts
    let r2 ← Atomic.attempt .anonymous do
      elabCommand (← `(command| instance $(mkIdent (n `instKnownPosts)):ident :
          KicsLean.KnownPosts $LT $(mkCIdent t) :=
        ⟨fun $kσ _ _ _ n x κ => (KicsLean.KnownPosts.known_posts (L := $RT) $kσ n ($(id `toRef) x)
          (fun v => κ ($(id `ofVal) v))).map $(id `ofVal) (fun _ => rfl)⟩))
      elabCommand (← `(command| instance $(mkIdent (n `instEmbedPosts)):ident :
          KicsLean.EmbedPosts $(mkCIdent t) $LT :=
        ⟨fun $kσ $kb => by
          show KicsLean.KeyShape.posts $kσ ($(id `toRef) ($(id `embed) $kb)) = []
          rw [$(id `embed_toRef):ident]
          exact $embedPosts $kσ ($(id `toVal) $kb)⟩))
      let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
      if errors > errors0 then throwError "the tier 2 key lemmas did not elaborate"
      recordGeneratedProofs #[n `instKnownPosts, n `instEmbedPosts]
    match r2 with
    | .ok () => return lemmas
    | .error _ => return lemmas
  | .error _ => return #[]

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
  -- The native order (J1, J2): its induction principle drives the per-unit proofs.
  elabCommand (← approxCommand L lifted)
  elabCommand (← `(command| instance $(mkIdent (n `instApproxOrder)):ident : KicsLean.ApproxOrder $LT :=
    ⟨$(id `Approx)⟩))
  elabCommand (← `(command| instance $(mkIdent (n `instUnify)):ident : KicsLean.Unify $LT :=
    KicsLean.Transport.unify $(id `refMaps)))
  elabCommand (← `(command| instance $(mkIdent (n `instAgrees)):ident : KicsLean.Agrees $LT $TT :=
    KicsLean.Transport.agrees $(id `refIso) $(id `valIso)))
  elabCommand (← `(command| instance $(mkIdent (n `instCompletes)):ident : KicsLean.Completes $LT $TT :=
    KicsLean.Transport.completes $(id `refIso) $(id `valIso)))
  -- The well-typed and branch searches (step N1): by transport, `toRef` commuting with holes and
  -- guards by definition.
  elabCommand (← `(command| theorem $(mkIdent (n `refHom)):ident :
      KicsLean.RefHom $LT $RT $(id `refMaps) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩))
  elabCommand (← `(command| instance $(mkIdent (n `instTermTyping)):ident :
      KicsLean.TermTyping $LT $TT :=
    KicsLean.Transport.termTyping $(id `refIso) $(id `valIso) $(id `refHom)))
  -- Scoped simulation (step P6, J1): the branch search's assumption, by transport.
  elabCommand (← `(command| instance $(mkIdent (n `instSimulates)):ident :
      KicsLean.Simulates $LT $TT :=
    KicsLean.Transport.simulates $(id `refIso) $(id `valIso) $(id `refHom)))
  -- The bridge to the untyped goodness (step B7, Y4, H5): a stated lemma through the reference's,
  -- so that no claim relies on the two transported goodness instances unfolding alike.
  let gt : Ident ← `(t)
  elabCommand (← `(command| theorem $(mkIdent (n `good_untyped)):ident ($gt : $LT) :
      KicsLean.Simulates.Good [] $gt ↔ KicsLean.Completes.Good $gt :=
    $(mkCIdent (r.ref ++ `good_untyped)) ($(id `toRef) $gt)))
  elabCommand (← `(command| instance $(mkIdent (n `instBranchTerm)):ident :
      KicsLean.BranchTerm $LT $TT :=
    KicsLean.Transport.branchTerm $(id `refIso) $(id `valIso) $(id `refHom)))
  -- The joint meaning without the search classes, and its agreement with the search's (R6 of
  -- doc/TASK-B1.md).
  elabCommand (← `(command| instance $(mkIdent (n `instJointSem)):ident :
      KicsLean.JointSem $LT $TT :=
    KicsLean.Transport.jointSem $(id `toRef) $(id `ofVal)))
  elabCommand (← `(command| instance $(mkIdent (n `instLawfulJoint)):ident :
      KicsLean.LawfulJoint $LT $TT :=
    KicsLean.Transport.lawfulJoint $(id `refIso) $(id `valIso) $(id `refHom)))
  -- Tier 2 (J5): `Known` by transport, `Embed` from the generated `T.L.embed` (one embedding:
  -- `KicsLean.Embed` is `Cleap.Lifted`'s), with `embed_toRef` linking it to the reference's.
  let kR : Ident ← `(R)
  let kn : Ident ← `(n)
  let kx : Ident ← `(x)
  let kk : Ident ← `(κ)
  let ka : Ident ← `(a)
  elabCommand (← `(command| instance $(mkIdent (n `instKnown)):ident : KicsLean.Known $LT $TT :=
    ⟨fun {$kR} _ $kn $kx $kk => KicsLean.known $kn ($(id `toRef) $kx) (fun $ka => $kk ($(id `ofVal) $ka))⟩))
  -- High priority: `Embed`'s lifted type is an `outParam`, so inside Cleap a rigid result of
  -- type `T` must find the generated `T.L` before the reference's (`Embed Nat KicsLean.N.L`).
  elabCommand (← `(command| instance (priority := high) $(mkIdent (n `instEmbed)):ident :
      KicsLean.Embed $TT $LT := ⟨$(id `embed)⟩))
  let eb : Ident ← `(b)
  elabCommand (← `(command| theorem $(mkIdent (n `embed_toRef)):ident ($eb : $TT) :
      $(id `toRef) ($(id `embed) $eb) = $(mkCIdent r.refEmbed) ($(id `toVal) $eb) := by
    induction $eb:ident <;> simp_all [$(id `embed):ident, $(id `toRef):ident, $(id `toVal):ident,
      $(mkCIdent r.refEmbed):ident]))
  let x : Ident ← `(x)
  let h : Ident ← `(h)
  let rA := mkCIdent r.refApprox
  elabCommand (← `(command| theorem $(mkIdent (n `approx_refl)):ident ($x : $LT) : $(id `Approx) $x $x := by
    induction $x:ident <;> constructor <;> assumption))
  elabCommand (← `(command| theorem $(mkIdent (n `toRef_mono)):ident {a b : $LT} ($h : $(id `Approx) a b) :
      $rA ($(id `toRef) a) ($(id `toRef) b) := by
    induction $h:ident <;> simp only [$(id `toRef):ident] <;> constructor <;> assumption))
  elabCommand (← `(command| theorem $(mkIdent (n `ofRef_mono)):ident {a b : $RT} ($h : $rA a b) :
      $(id `Approx) ($(id `ofRef) a) ($(id `ofRef) b) := by
    induction $h:ident <;> simp only [$(id `ofRef):ident] <;> constructor <;> assumption))
  -- Monotonicity of tier 2 calls (TASK-E1, E1.1): reflexivity of the order, and law A2 of
  -- `known` by transport from the reference's, through `toRef_mono`.
  elabCommand (← `(command| instance $(mkIdent (n `instApproxRefl)):ident : KicsLean.ApproxRefl $LT :=
    ⟨$(id `approx_refl)⟩))
  elabCommand (← `(command| instance $(mkIdent (n `instKnownMono)):ident : KicsLean.KnownMono $LT $TT :=
    ⟨fun hnm hx hk => KicsLean.KnownMono.known_mono (L := $RT) hnm ($(id `toRef_mono) hx)
      (fun _ => hk _)⟩))
  elabCommand (← `(command| instance $(mkIdent (n `instLawfulProbe)):ident : KicsLean.LawfulProbe $LT :=
    KicsLean.Transport.lawfulProbeOf $(id `refIso) $(id `Approx) $(id `toRef_mono)))
  elabCommand (← `(command| instance $(mkIdent (n `instMonoTarget)):ident : KicsLean.MonoTarget $LT :=
    ⟨$(mkCIdent (n `Approx.cut)), $(mkCIdent (n `Approx.fail)), $(mkCIdent (n `Approx.choice)),
      $(mkCIdent (n `Approx.guard))⟩))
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
  let hn : Ident ← `(h)
  elabCommand (← `(command| theorem $(mkIdent (n `narrow_mono)):ident {$β : Type} [KicsLean.NonDet $β]
      [KicsLean.ApproxOrder $β] [KicsLean.MonoTarget $β] {$i : KicsLean.ID} {k k' : $LT → $β}
      ($hn : ∀ z, KicsLean.ApproxOrder.le (k z) (k' z)) :
      KicsLean.ApproxOrder.le ($(id `narrow) $i k) ($(id `narrow) $i k') := by
    unfold $(id `narrow):ident
    exact KicsLean.MonoTarget.choice_le fun j => by
      split <;> first | exact $hn:ident _ | exact KicsLean.MonoTarget.fail_le))
  -- Values survive refinement (TASK-E1, E1.4, K7), by transport.
  elabCommand (← `(command| instance $(mkIdent (n `instMonoSem)):ident : KicsLean.MonoSem $LT $TT :=
    KicsLean.MonoSem.transport $(id `toRef) (fun h => $(id `toRef_mono) h) $(id `ofVal)
      (fun _ _ => rfl)))
  let mut monoLemmas : Array Name := #[n `approx_refl, n `toRef_mono, n `ofRef_mono, n `narrow_mono]
  if let some um := r.unifyMono then
    elabCommand (← `(command| theorem $(mkIdent (n `unify_mono)):ident (s : KicsLean.Supply)
        {a a' b b' : $LT} (ha : KicsLean.ApproxOrder.le a a') (hb : KicsLean.ApproxOrder.le b b') :
        KicsLean.Bool.L.Approx (KicsLean.unify s a b) (KicsLean.unify s a' b') :=
      $(mkCIdent um) s ($(id `toRef_mono) ha) ($(id `toRef_mono) hb)))
    monoLemmas := monoLemmas.push (n `unify_mono)
  if (← MonadLog.hasErrors) then return
  let goodLemmas ← connectGoodness t L r lifted
  let typedLemmas ← connectTyping t L r lifted
  let altsLemmas ← connectAlts L r lifted
  modifyEnv fun env => altsLemmasExt.addEntry env (t, altsLemmas)
  let legalLemmas ← connectLegal t L r lifted
  modifyEnv fun env => legalLemmasExt.addEntry env (t, legalLemmas)
  let keysLemmas ← connectKeys t L r lifted
  modifyEnv fun env => keysLemmasExt.addEntry env (t, keysLemmas)
  recordGenerated (#[`toRef, `ofRef, `toVal, `ofVal, `refMaps, `instNormalize, `instSemantics,
    `instApproxOrder, `instUnify, `instKnown, `instEmbed, `instJointSem].map n)
  recordGeneratedTypes #[n `Approx]  -- step E6.2: the native order, an inductive predicate
  recordGeneratedProofs (#[`ofRef_toRef, `toRef_ofRef, `ofVal_toVal, `toVal_ofVal, `refIso,
    `valIso, `instAgrees, `instCompletes, `instLawfulProbe, `narrow_eq, `toRef_narrow,
    `instMonoTarget, `embed_toRef, `instApproxRefl, `instKnownMono, `instMonoSem, `refHom,
    `instTermTyping, `instSimulates, `good_untyped, `instBranchTerm, `instLawfulJoint].map n ++ monoLemmas)
  modifyEnv fun env => connectionExt.addEntry env (t, {
    ref := r.ref, val := r.val, toRef := n `toRef, ofRef := n `ofRef, refIso := n `refIso,
    valIso := n `valIso, approx := n `Approx, monoLemmas, goodLemmas, typedLemmas })

/-- The suffixes of every declaration `connectType` adds under `T.L`. -/
def connectionSuffixes : List Name :=
  [`toRef, `ofRef, `toVal, `ofVal, `ofRef_toRef, `toRef_ofRef, `ofVal_toVal, `toVal_ofVal,
   `refMaps, `refIso, `valIso, `instNormalize, `instSemantics, `instApproxOrder, `instUnify,
   `instAgrees, `instCompletes, `instLawfulProbe, `narrow_eq, `toRef_narrow, `Approx,
   `approx_refl, `toRef_mono, `ofRef_mono, `instMonoTarget, `narrow_mono, `unify_mono,
   `instKnown, `instEmbed, `embed_toRef, `instApproxRefl, `instKnownMono, `instMonoSem, `refHom,
   `instTermTyping, `instSimulates, `good_untyped, `instBranchTerm, `instJointSem, `instLawfulJoint]


/-! ## Search without proofs: a generated `Normalize` for unconnected types (TASK-3i I6)

A type with no reference shape (`Prod`, `List`, `Option`, user records) gets no laws, but
`KicsLean.searchAt` needs only `Normalize`. For such a type the generator emits the probe that
the hand-written `List.L`/`Pair.L` probes follow:

* `T.L.resolve D f i`: a hole through the map, building a decided constructor with argument
  holes `i.child j` (fuel `f`, as in the reference);
* `T.L.probe D t`: structural on `t`; fields of type `T.L` recurse, other fields use their own
  `Normalize`;
* `instance T.L.instNormalize`, needing `NonDet` and `Normalize` for each parameter.

These are plain definitions (audited axiom-free) and carry **no proofs**: a search over an
unconnected type is the real `searchAt`, but its soundness and completeness theorems don't
apply, because `Semantics`, `Agrees` and `Completes` are absent. The I6 differential tests use
it to check the test enumerator against the search. Only a type alone in its group, with no
indices, gets it; a field whose `Normalize` doesn't exist (a nested occurrence such as
`List.L T.L`) leaves the type without one, silently. -/

/-- The fields of each lifted constructor other than the extra ones: for each, whether its type
is the lifted type itself (with the same parameters). -/
def probeShape (L : Name) (srcCtors : List Name) : MetaM (Option (Nat × List (Name × List Bool))) := do
  let iv ← getConstInfoInduct L
  unless iv.all == [L] && iv.numIndices == 0 do return none
  let mut out := []
  for c in srcCtors do
    let lc := L ++ c.componentsRev.head!
    let cv ← getConstInfoCtor lc
    let selfs ← forallTelescopeReducing cv.type fun xs _ => do
      let ps := xs[:iv.numParams].toArray
      let self := mkAppN (.const L (iv.levelParams.map Level.param)) ps
      (xs[iv.numParams:].toArray).toList.mapM fun x => do
        return (← instantiateMVars (← inferType x)) == self
    out := out ++ [(lc, selfs)]
  return some (iv.numParams, out)

/-- The suffixes of every declaration `probeType` adds under `T.L`. -/
def probeSuffixes : List Name := [`resolve, `probe, `instNormalize]

/-- Emits `T.L.resolve`, `T.L.probe` and the `Normalize` instance for the unconnected type `t`
(see above). Restores the environment and the messages if they fail to elaborate. -/
def probeType (t : Name) : CommandElabM Unit := do
  let L := liftedTypeName t
  let srcCtors := (← liftTermElabM <| getConstInfoInduct t).ctors
  let some (np, ctors) ← liftTermElabM <| probeShape L srcCtors | return
  -- One unit of partial work (doc/TASK-E8.md H3): a failure is undone, the type left unconnected.
  discard <| Atomic.attempt .anonymous do
    atRoot do
      let n (s : Name) : Name := L ++ s
      let id (s : Name) : Ident := mkCIdent (n s)
      let ps : Array Ident := (List.range np).toArray.map fun k => mkIdent (Name.mkSimple s!"p{k}")
      let LT ← `($(mkCIdent L) $ps*)
      let mut binders : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
      for p in ps do
        binders := binders.push (← `(Parser.Term.bracketedBinderF| {$p : Type}))
        binders := binders.push (← `(Parser.Term.bracketedBinderF| [KicsLean.NonDet $p]))
        binders := binders.push (← `(Parser.Term.bracketedBinderF| [KicsLean.Normalize $p]))
      let D : Ident ← `(D)
      let i : Ident ← `(i)
      let c : Ident ← `(c)
      let f : Ident ← `(f)
      -- `resolve`: build a decided constructor from probes of its argument holes.
      let mut ralts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
      for (k, (lc, selfs)) in ctors.zipIdx.map (fun (x, k) => (k, x)) do
        let mut acc ← `(KicsLean.Probe.value (@$(mkCIdent lc) $ps*))
        for (self, j) in selfs.zipIdx do
          let hole ← if self then `($(mkIdent (n `resolve)) $D $f (($i).child $(quote j)))
            else `(KicsLean.Normalize.probe $D (KicsLean.NonDet.hole (($i).child $(quote j))))
          acc ← `(KicsLean.Probe.seq2 id $acc $hole)
        ralts := ralts.push (← `(Parser.Term.matchAltExpr|
          | some (.ctor $(quote k) $(quote selfs.length)) => $acc))
      ralts := ralts.push (← `(Parser.Term.matchAltExpr| | none => .value (@$(id `hole) $ps* $c)))
      ralts := ralts.push (← `(Parser.Term.matchAltExpr| | some _ => .fail))
      elabCommand (← `(command|
        def $(mkIdent (n `resolve)):ident $binders:bracketedBinder* ($D : KicsLean.DecisionMap) :
            Nat → KicsLean.ID → KicsLean.Probe $LT
          | 0, _ => .fail
          | $f + 1, $i =>
            let $c := ($D).canon $i
            match ($D).lookup $c with $ralts:matchAlt*))
      -- `probe`: structural on the term.
      let x : Ident ← `(x)
      let mut palts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
      for (lc, selfs) in ctors do
        let vs := patVars selfs.length
        let mut acc ← `(KicsLean.Probe.value (@$(mkCIdent lc) $ps*))
        for (self, v) in selfs.zip vs.toList do
          let sub ← if self then `($(mkIdent (n `probe)) $D $v) else `(KicsLean.Normalize.probe $D $v)
          acc ← `(KicsLean.Probe.seq2 id $acc $sub)
        let pat ← `(@$(mkCIdent lc) $(← ps.mapM fun _ => `(_))* $(vs.map (⟨·.raw⟩))*)
        palts := palts.push (← `(Parser.Term.matchAltExpr| | $pat => $acc))
      let ars : Ident ← `(ars)
      let as : Ident ← `(alts)
      let d : Ident ← `(d)
      let k : Ident ← `(k)
      let j : Ident ← `(j)
      let D' : Ident ← `(D')
      let cc : Ident ← `(cc)
      let y : Ident ← `(y)
      let w (s : Name) : Ident := mkCIdent (L ++ s)
      palts := palts ++ #[
        ← `(Parser.Term.matchAltExpr| | @$(w `choice) $(← ps.mapM fun _ => `(_))* $i $ars $as =>
            let $c := ($D).canon $i
            match ($D).lookup $c with
            | none => .need $c $ars
            | some $d => match ($d).pick $ars with
              | some $k => $(mkIdent (n `probe)) $D ($as $k)
              | none => .fail),
        ← `(Parser.Term.matchAltExpr| | @$(w `fail) $(← ps.mapM fun _ => `(_))* => .fail),
        ← `(Parser.Term.matchAltExpr| | @$(w `hole) $(← ps.mapM fun _ => `(_))* $i =>
            $(id `resolve) $D (($D).length + 1) $i),
        ← `(Parser.Term.matchAltExpr| | @$(w `guard) $(← ps.mapM fun _ => `(_))* _ $cc $y =>
            match KicsLean.checkConstraint $D $cc with
            | .ok => $(mkIdent (n `probe)) $D $y
            | .bad => .fail
            | .missing $j $D' => .assume $j $D'
            | .atom => .cut),
        ← `(Parser.Term.matchAltExpr| | @$(w `cut) $(← ps.mapM fun _ => `(_))* => .cut)]
      elabCommand (← `(command|
        def $(mkIdent (n `probe)):ident $binders:bracketedBinder* ($D : KicsLean.DecisionMap)
            ($x : $LT) : KicsLean.Probe $LT := match $x:ident with $palts:matchAlt*))
      elabCommand (← `(command|
        instance $(mkIdent (n `instNormalize)):ident $binders:bracketedBinder* :
            KicsLean.Normalize $LT := ⟨$(id `probe)⟩))
      recordGenerated (probeSuffixes.toArray.map n)

/-- Connects every type of `t`'s group that has a reference shape. A type for which one of
the generated names is already taken (a constructor named `toRef`, say) is left unconnected,
so that connecting never makes `deriving Lifted` fail. -/
def connectGroup (t : Name) : CommandElabM Unit := do
  let iv ← liftTermElabM <| getConstInfoInduct t
  for g in iv.all do
    let env ← getEnv
    let L := liftedTypeName g
    if let some (r, cs) ← liftTermElabM <| findReference g then
      unless connectionSuffixes.any (fun s => env.contains (L ++ s)) do
        connectType g r cs
    let env ← getEnv
    if (findIn connectionExt env g).isNone && !(← MonadLog.hasErrors) &&
        !probeSuffixes.any (fun s => env.contains (L ++ s)) then
      probeType g

/-! ## The owner of the product lift (step P2.1, step P6.5)

`Prod` is defined in Lean's core, so its lift has no natural home beside its definition. One
owner has it: the public module `Cleap.Std.Prod`, which exports the lift with its typing table
(`Cleap.Std.ProdCore`, internal, where it is derived) and the owner's instances
(`Cleap.Std.ProdInst`) together (doc/TASK-P2.md O1; doc/TASK-P6.md J8). `deriving Lifted` for
`Prod` anywhere but the deriving module is refused, naming the public module (O2): two independent
derivations could not then meet at an import, where Lean reports only a bare clash of
declarations ("environment already contains 'Prod.L.ctorElimType'", pinned in P2.0). -/

/-- The owner of a type's lift: the public module clients import, the module that derives the
lift, and every module of the owner (the lift, its table and its instances). -/
structure LiftOwner where
  type : Name
  publicModule : Name
  derivingModule : Name
  modules : List Name
  /-- Projections the lift reads in an `atom!` operand as the owner's structural projections of
  an unopened value (step P11.0, Fable's ruling 1): `(Prod.fst, Prod.L.fstP)`. -/
  projections : List (Name × Name) := []
  /-- Projections the lift reads **wherever a value stands**, as the owner's open projections (steps G8.1,
  G17.1; Fable's ruling on G8):
  `(Prod.fst, Prod.L.fstO)`. An open projection narrows the sole constructor and returns the
  field hole inside the choice, so it is good in every scope where its argument is; the structural
  `fstP` of `projections` is not (P11's ruling 1). The two lists are never rewritten into each
  other. -/
  resultProjections : List (Name × Name) := []
  /-- **The owner's bridge part** (step G6.3, Fable's ruling on the owner scan): reusable-bridge
  modules that may export instances of *bridge-declared* classes on the lift (the pair's
  `HoleScalar`, whose class the owner's generator-category modules cannot import under H3). Not
  part of `modules`: Y7's check and the owner's messages read only those. An instance of a runtime
  or generator class here is still outside the owner. -/
  bridgeModules : List Name := []

/-- Types whose lift one library owner has (step P2.1; public and internal modules, step P6.5). -/
def liftOwners : List LiftOwner :=
  [{ type := ``Prod, publicModule := `Cleap.Std.Prod, derivingModule := `Cleap.Std.ProdCore,
     modules := [`Cleap.Std.Prod, `Cleap.Std.ProdCore, `Cleap.Std.ProdJoint, `Cleap.Std.ProdStep,
       `Cleap.Std.ProdModel, `Cleap.Std.ProdInst, `Cleap.Std.ProdBranch,
       `Cleap.Std.ProdDemand, `Cleap.Std.ProdGen, `Cleap.Std.ProdProj,
       `Cleap.Std.ProdLegal, `Cleap.Std.ProdProjSem],
     projections := [(``Prod.fst, `Prod.L.fstP), (``Prod.snd, `Prod.L.sndP)],
     resultProjections := [(``Prod.fst, `Prod.L.fstO), (``Prod.snd, `Prod.L.sndO)],
     bridgeModules := [`Cleap.Bridge.PairEnvKit] },
   -- Step E3 (doc/TASK-E3.md H8): the lifted bits have one owner.
   { type := ``Bool, publicModule := `Cleap.Std.Bool, derivingModule := `Cleap.Std.Bool,
     modules := [`Cleap.Std.Bool] },
   -- Step E11.1 (doc/TASK-E11.md D1): the lifted numbers have one owner. The name is written
   -- unresolved: `Cleap.Std.Peano` imports this module. Its bridge part (step E11.2, D2) holds the
   -- instances of bridge classes on `N.L`.
   { type := `Cleap.Std.N, publicModule := `Cleap.Std.Peano, derivingModule := `Cleap.Std.Peano,
     modules := [`Cleap.Std.Peano], bridgeModules := [`Cleap.Bridge.PeanoBridge] }]

/-- The rewrite of an owner's projection of a hole (`Prod.L.fstP_hole`: the field hole at
`.arg k i`), for every projection of `liftOwners` whose lemma is in the environment (step P11.0).
The generator's walks rewrite with these before they take a lifted body apart, so a projection
operand of `atom!` meets the field type's hole lemmas. -/
def projectionLemmas (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[]
  for o in liftOwners do
    for (_, proj) in o.projections do
      let l := proj.appendAfter "_hole"
      if env.contains l then out := out.push (mkCIdent l)
  return out

/-- The lemmas a walk unfolds a lifted body with: the lift's own equation, then the owners'
projection rewrites (`projectionLemmas`, step P11.0). -/
def liftUnfold {m : Type → Type} [Monad m] [MonadQuotation m] (env : Environment) (lift : Name) :
    m (Array (TSyntax ``Parser.Tactic.simpLemma)) := do
  let mut out := #[← `(Parser.Tactic.simpLemma| $(mkCIdent lift):ident)]
  for i in projectionLemmas env do
    out := out.push (← `(Parser.Tactic.simpLemma| $i:ident))
  return out

/-- The module of the environment that declares `n`, if imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.bind fun i => env.header.moduleNames[i.toNat]?

/-- Refuses `deriving Lifted` for an owned type outside its owner (O2). -/
def checkLiftOwner (t : Name) : CommandElabM Unit := do
  let some o := liftOwners.find? (·.type == t) | return
  let env ← getEnv
  let L := liftedTypeName t
  if env.contains L then
    let whence := match moduleOf? env L with
      | some m => m!"module `{m}`"
      | none => m!"this module"
    throwError "logic: `{t}` is already lifted: `{L}` comes from {whence}; its lift has one owner, `{o.publicModule}`, which every client imports instead of deriving it again (doc/TASK-P2.md O2)"
  unless env.mainModule == o.derivingModule do
    throwError "logic: `{t}` is lifted only by its owner `{o.publicModule}`: import it instead of deriving `{L}` here; two modules that each derived it could not be imported together (doc/TASK-P2.md O2)"

/-- The names the product table declares that the walker uses (`Cleap.Std.Prod`). -/
def prodTableLemmas : List Name :=
  [`Prod.L.TY.mk, `Prod.L.TY.choice, `Prod.L.TY.fail, `Prod.L.TY.hole, `Prod.L.TY.guard,
   `Prod.L.TY.cut, `Prod.L.narrow_typed, `Prod.L.hole_TY,
   -- The open projections in a result (step G8.1).
   `Prod.L.fstO_hole_typed, `Prod.L.sndO_hole_typed, `Prod.L.fstO_typed, `Prod.L.sndO_typed]

/-- The deriving handler of `Lifted`: generates the lifted types of each named type's mutual
group, once per group (`Cleap.Meta.Types`), then connects those with a reference shape. -/
def derivingLifted (types : Array Name) : CommandElabM Bool := do
  let mut done : NameSet := {}
  for t in types do
    unless (← getEnv).find? t matches some (.inductInfo _) do
      throwError "logic: `deriving Lifted` needs an inductive type or structure; `{t}` is not one"
    if done.contains t then continue
    checkLiftOwner t
    let iv ← liftTermElabM <| getConstInfoInduct t
    liftTypeGroup t
    unless (← MonadLog.hasErrors) do connectGroup t
    done := iv.all.foldl (·.insert ·) done
  return true

initialize registerDerivingHandler ``Cleap.Lifted fun ts => Atomic.atomically (derivingLifted ts)

/-- `#logic_connection T`: shows the reference that `T.L` was connected to, or that it has
none, and then whether it has a generated probe. -/
elab "#logic_connection " id:ident : command => do
  let t ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
  match findIn connectionExt (← getEnv) t with
  | some c => logInfo m!"{t}.L is connected to {c.ref} over {c.val}"
  | none =>
    if (← getEnv).contains (liftedTypeName t ++ `instNormalize) then
      logInfo m!"{t}.L is not connected to the runtime; it has a generated probe (search without proofs)"
    else logInfo m!"{t}.L is not connected to the runtime"

end Cleap.Meta
