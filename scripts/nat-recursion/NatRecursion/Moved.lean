import NatRecursion.Records

/-!
# A type that has moved to another universe

4.38 puts `PProd α β` in `Sort (max u v)`, where 4.36 and 4.37 have `Sort (max 1 u v)`; `PSigma` and `Quot` have moved, too.
Everything else about them is the same. Where a statement uses such a type at levels that give both versions the same sort,
the type is the same there, whatever it is elsewhere. Every definition by structural recursion uses `PProd`, nearly
always so.

So for each constant this collects what must hold of its universe levels: the two sorts of each moved type that it
reaches, by whatever definitions, at the levels of that use. An equation that holds for all levels is dropped. A
statement with one left over rests on a type that may not be the same.
-/

open Lean

namespace NatRecursion

def paramsOf (levels : Nat) : List Name := (List.range levels).map (.num `u ·)

/-- The sorts of a type in the two versions, if everything else in the records is the same. -/
def movedSorts (old new : Record) : Option (Level × Level) :=
  if !["type", "quotient"].contains old.kind || !(old.same { new with terms := old.terms }) then none else
  let rec go : Expr → Expr → Option (Level × Level)
    | .forallE _ d b _, .forallE _ d' b' _ => if d == d' then go b b' else none
    | .sort a, .sort b => some (a, b)
    | _, _ => none
  match old.terms, new.terms with
  | [a], [b] => go a b
  | _, _ => none

/-- What must hold: the moved type, and its two sorts at the levels of a use. -/
abbrev Need := Name × Level × Level

/-- The constants of some terms with their levels, without repetition. -/
partial def usesIn (terms : List Expr) : Array (Name × List Level) :=
  let rec go (e : Expr) : StateM (Std.HashSet Expr × Array (Name × List Level)) Unit := do
    if (← get).1.contains e then return
    modify fun (s, a) => (s.insert e, a)
    match e with
    | .const n us => modify fun (s, a) => (s, a.push (n, us))
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj n _ b => modify (fun (s, a) => (s, a.push (n, []))); go b
    | _ => return
  ((terms.forM go).run ({}, #[])).2.2

structure Needing where
  /-- A constant of the candidate, or with `true` of the baseline. -/
  record : Bool → Name → Option Record
  changed : NameSet
  moved : NameMap (Level × Level)

abbrev NeedM := StateM (Std.HashMap (Bool × Name) (List Need))

/-- What the uses of some constants need, over what is found by `of` for a constant itself. -/
def needsOf {m : Type → Type} [Monad m] (levelsOf : Name → Option Nat) (of : Name → m (List Need))
    (uses : Array (Name × List Level)) : m (List Need) := do
  let mut out := []
  for (n, us) in uses do
    let some k := levelsOf n | continue
    for (t, a, b) in ← of n do
      -- A projection doesn't show the levels of its structure, but the term that it is applied to does.
      if us.length != k then continue
      let at_ (l : Level) := (l.instantiateParams (paramsOf k) us).normalize
      let need := (t, at_ a, at_ b)
      unless need.2.1.isEquiv need.2.2 || out.contains need do out := need :: out
  return out

/-- What must hold of the levels of `n`, for it to be the same with either version of the moved types. -/
partial def Needing.of (g : Needing) (old : Bool) (n : Name) : NeedM (List Need) := do
  if let some r := (← get)[(old, n)]? then return r
  -- A recursor's rule mentions the recursor. What that one needs is what is being collected.
  modify (·.insert (old, n) [])
  let some r := g.record old n | return []
  let own := (g.moved.find? n).toList.map fun (a, b) => (n, a, b)
  -- The types of a group and their constructors are one unit. They mention one another at their own levels.
  let family := if r.kind == "type" then groupOf (g.record old) n else []
  let terms := r.terms ++ family.flatMap fun k => if k == n then [] else ((g.record old k).map (·.terms)).getD []
  let uses := (usesIn terms).filter fun (m, _) => m != n && !family.contains m
  let theirs ← needsOf (fun m => (g.record old m).map (·.levels)) (g.of old) uses
  -- For a changed definition the baseline's text counts as well, since it was compared over these types.
  let before ← if !old && g.changed.contains n then g.of true n else pure []
  let all := (own ++ theirs ++ before).eraseDups
  modify (·.insert (old, n) all)
  return all

end NatRecursion
