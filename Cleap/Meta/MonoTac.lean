import Lean
import KicsLean.GoodGeneric
import KicsLean.Legal
import KicsLean.KeyShape
import Cleap.Category
library_module generator

/-!
# Cleap.Meta.MonoTac: syntax-directed monotonicity proofs (step E1, E1.2; decision K4)

Metaprogram module. doc/TASK-E1.md.

`cleap_mono [l₁, …]` proves a goal `R a b`, where `R` is an approximation order (or `≤` on
fuel), by walking `a`: it applies exactly one congruence lemma for the head symbol of `a`, and
recurses on the subgoals. Candidates for a head are the local hypotheses and the given lemmas
whose conclusion's left side has that head; the first that applies and whose subgoals all close
wins. Lemmas whose left side is a variable (reflexivity, `cut ⊑ _`) are tried after them. A goal
`∀ x, …` is introduced first.

The generator used `solve_by_elim (maxDepth := 40)` over every lemma at every node, which
backtracks across the whole lemma set and exhausted the default heartbeats on `e2b` and,
once tier 2 lemmas were added, on `c5`. Here the search is indexed by the head symbol, so a
node tries the few lemmas that can match, and the depth bound only guards against loops.
-/

open Lean Meta Elab Tactic

namespace Cleap.Meta.MonoTac

/-- The key of a term's head: a constant or a local. `none` for anything else (a variable of
a lemma, a literal, a lambda). -/
def headKey? (e : Expr) : Option Name :=
  match e.getAppFn.consumeMData with
  | .const c _ => some c
  | .fvar f => some f.name
  | _ => none

/-- The keys of a term: its head, and its head after `whnfR`. -/
def keysOf (e : Expr) : MetaM (Array Name) := do
  let k₁ := headKey? e
  let k₂ := headKey? (← whnfR e)
  return (#[k₁, k₂].filterMap id).toList.eraseDups.toArray

/-- Which argument of a goal the walk follows. Monotonicity goals `R … a b` follow the left
side `a` (the second-to-last argument); goodness goals `GoodS Γ t` (step E1.3) follow the
subject `t` (the last). -/
inductive Mode | mono | good | typed | alts | legal | keys
  deriving BEq, Inhabited

/-- The followed argument of a goal (see `Mode`). -/
def subject? (m : Mode) (e : Expr) : Option Expr :=
  let args := e.getAppArgs
  match m with
  | .mono => if args.size ≥ 2 then some args[args.size - 2]! else none
  | .good => args.back?
  | .typed => args.back?
  | .alts => args.back?
  | .legal => args.back?
  | .keys => args.back?

/-- The left side of a relation `R … a b`: the second-to-last explicit argument. -/
def lhs? (e : Expr) : Option Expr := subject? .mono e

/-- A candidate: the term to apply and the key of its conclusion's left side (`none` for a
lemma whose left side is a variable: tried as a fallback). -/
structure Cand where
  term : Expr
  /-- The keys of the left side: its head, and the head after unfolding reducible instances
  (`NonDet.choice` at a lifted type is that type's `choice`). Empty: matches anything. -/
  keys : Array Name

/-- The candidate of a lemma or hypothesis of type `ty`. -/
def candOf (m : Mode) (term ty : Expr) : MetaM Cand := do
  forallTelescopeReducing ty fun xs concl => do
    let some l := subject? m (← whnfR concl) | return { term, keys := #[] }
    -- A left side headed by one of the lemma's own variables matches anything.
    if l.getAppFn.isFVar && xs.contains l.getAppFn then return { term, keys := #[] }
    return { term, keys := ← keysOf l }

/-- Tries to close `g` by applying `e` with no subgoals left. -/
def tryClose (g : MVarId) (e : Expr) : MetaM Bool := do
  let s ← saveState
  try
    let gs ← g.apply e
    if gs.isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

/-- Closes a scope inclusion `Scope.Sub Γ Γ'` (goodness, E1.3): reflexivity, a hypothesis, a
choice extension, a cons on both sides, or a hypothesis followed by more of these. A leaf
closer with a small depth (K4). -/
partial def subClose (fuel : Nat) (g : MVarId) : MetaM Bool := do
  if fuel == 0 then return false
  if ← g.isAssigned then return true
  if ← tryClose g (← mkConstWithFreshMVarLevels ``KicsLean.Scope.Sub.refl) then return true
  if ← tryClose g (← mkConstWithFreshMVarLevels ``KicsLean.Scope.Sub.choice) then return true
  -- Only hypotheses that are inclusions: unifying an inclusion with anything else unfolds
  -- `Sub` and membership, which can exhaust the recursion depth.
  let hyps ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail || !d.type.isAppOfArity ``KicsLean.Scope.Sub 2 then acc
      else acc.push d.toExpr
  for h in hyps do
    if ← tryClose g h then return true
  -- A hypothesis `Sub A Γ'` closes `Sub Γ Γ'` after `Sub Γ A`.
  for h in hyps do
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``KicsLean.Scope.Sub.trans)
      -- `gs` = `h₁ : Sub Γ ?A`, `h₂ : Sub ?A Γ'`: `h₂` from the hypothesis, then `h₁`.
      match gs with
      | h₁ :: h₂ :: _ =>
        if ← h₂.withContext (isDefEq (.mvar h₂) h) then
          if ← subClose (fuel - 1) h₁ then return true
        s.restore
      | _ => s.restore
    catch _ => s.restore
  -- `Sub (e :: Γ) (e :: Γ')` from `Sub Γ Γ'`.
  let s ← saveState
  try
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``KicsLean.Scope.Sub.cons)
    let mut ok := true
    for sg in gs do
      unless ← subClose (fuel - 1) sg do ok := false; break
    if ok then return true
    s.restore
  catch _ => s.restore
  return false

/-- Closes a side condition by a fixed set of rules (step S5.2: region inclusion and
disjointness): a hypothesis of the same predicate, or a rule whose premises close the same way;
an equation (a literal comparison of sites) by computation. A leaf closer with a small depth (K4). -/
partial def ruleClose (rules : Array Name) (fuel : Nat) (g : MVarId) : MetaM Bool := do
  if fuel == 0 then return false
  if ← g.isAssigned then return true
  let ty ← whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``Eq 3 then
    let s ← saveState
    try g.refl; return true
    catch _ => s.restore; return false
  let head := ty.getAppFn.constName?
  let hyps ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail || d.type.getAppFn.constName? != head then acc
      else acc.push d.toExpr
  for h in hyps do
    if ← tryClose g h then return true
  for r in rules do
    let s ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels r)
      let mut ok := true
      for sg in gs do
        unless ← ruleClose rules (fuel - 1) sg do ok := false; break
      if ok then return true
      s.restore
    catch _ => s.restore
  return false

/-- Region inclusion (step S5.2). -/
def subRules : Array Name :=
  #[``KicsLean.Region.Sub.refl, ``KicsLean.Region.Sub.bot, ``KicsLean.Region.Sub.union_left,
    ``KicsLean.Region.Sub.under_cons, ``KicsLean.Region.Sub.inl, ``KicsLean.Region.Sub.inr]

/-- Region disjointness (step S5.2): two sites of one supply by their literals first. -/
def disjRules : Array Name :=
  #[``KicsLean.Disj.bot_left, ``KicsLean.Disj.bot_right, ``KicsLean.Disj.sites',
    ``KicsLean.Disj.only_only, ``KicsLean.Disj.union_left, ``KicsLean.Disj.union_right,
    ``KicsLean.Disj.under_left, ``KicsLean.Disj.under_right]

/-- **The legality walk's diagnostics** (step S10, X4): each atom premise `atomCheck S Γ a = none`
that failed, with the refusal `atomCheck` computes (a dead field or a wrong type, and the
reference). The walk backtracks over failed attempts, so they are collected here and reported
when no lemma closes the goal (`runWalk`). -/
initialize atomDiagRef : IO.Ref (Array MessageData) ← IO.mkRef #[]

/-- Records why an atom premise `atomCheck S Γ a = none` failed: the computed refusal. -/
def recordAtomRefusal (ty : Expr) : MetaM Unit := do
  let some (_, lhs, _) := ty.eq? | return
  unless lhs.isAppOfArity ``KicsLean.atomCheck 3 do return
  let r ← withTransparency .all <| reduce lhs (skipTypes := true)
  let msg := m!"legality: atom {lhs.appArg!} refused: {r}"
  let ds ← atomDiagRef.get
  atomDiagRef.set (ds.push msg)

/-- **A binder's identity** (step P19.4, R5; Fable's rulings D14–D16): a coordinate in the lifted
form, never a name. `stmt pos` is the `pos`-th leading binder of the statement under proof;
`intro case phase k` is the `k`-th local that phase `phase` of a generated proof script introduced
anonymously, in the goal tagged `case`. Each is carried by a reserved name given at introduction
(`introName`, `carrierName`), which no source binder and none of Lean's own names can spell (a
numeric name component); a printed name is presentation only. There is no unknown value: a local
without a carrier is a generator fault. -/
inductive BinderRef where
  | stmt (pos : Nat)
  | intro (case : Name) (phase k : Nat)
  /-- The `k`-th local the walk itself introduced, going under a binder of a goal (a lambda of
  the lifted body, such as a function the source binds and applies; Fable's ruling D20). -/
  | walk (k : Nat)
  deriving DecidableEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The reserved name of the statement's `i`-th leading binder, as a generated script introduces
it (`_b.i`, the last component numeric). -/
def introName (i : Nat) : Name := .num `_b i

/-- The reserved name of the `k`-th local introduced anonymously by phase `p` of a generated
script, in the goal tagged `case` (`case._i.p.k`). -/
def carrierName (case : Name) (p k : Nat) : Name := .num (.num (.str case "_i") p) k

/-- The reserved name of the `k`-th local the current walk introduced (`_w.k`). -/
def walkName (k : Nat) : Name := .num `_w k

/-- The identity a reserved name carries; `none` for any other name. -/
def binderOfIntro? : Name → Option BinderRef
  | .num (.str .anonymous "_b") i => some (.stmt i)
  | .num (.str .anonymous "_w") k => some (.walk k)
  | .num (.num (.str c "_i") p) k => some (.intro c p k)
  | _ => none

/-- A short presentation of a binder's identity. -/
def BinderRef.render : BinderRef → String
  | .stmt i => s!"the statement's binder {i}"
  | .intro c p k => s!"local {k} introduced in phase {p}" ++
      (if c.isAnonymous then "" else s!" of case {c}")
  | .walk k => s!"local {k} introduced by the walk"

example : binderOfIntro? (introName 3) = some (.stmt 3) := by decide
example : binderOfIntro? (carrierName `succ 1 2) = some (.intro `succ 1 2) := by decide
example : binderOfIntro? (carrierName .anonymous 0 0) = some (.intro .anonymous 0 0) := by decide
example : binderOfIntro? (walkName 4) = some (.walk 4) := by decide
example : binderOfIntro? `b0 = none := by decide
example : binderOfIntro? `_b = none := by decide

/-- `cleap_carry p` (step P19.4, D16): introduces every leading binder of the goal, then gives each
inaccessible local of the context (the binders just introduced and the fields and hypotheses an
`induction` or `cases` introduced anonymously) the reserved carrier `carrierName tag p k`, `k`
counting them in context order and `tag` the goal's tag. Locals with accessible names (the
statement's, by `introName`) keep them. -/
elab "cleap_carry " p:num : tactic => do
  let g ← getMainGoal
  let (_, g) ← g.intros
  let tag ← g.getTag
  let mut g := g
  let mut k := 0
  let decls := (← g.getDecl).lctx.decls.toList.filterMap id
  for d in decls do
    if d.isImplementationDetail || !d.userName.hasMacroScopes then continue
    g ← g.rename d.fvarId (carrierName tag p.getNat k)
    k := k + 1
  replaceMainGoal [g]

/-- **Where a walk got stuck** (step P18.1, Fable's ruling D3; every mode since step P19.1, D5):
the head of the subject of a goal that no candidate closed. Diagnostics only: it names the construct
in a missing proof's reason (`Cleap.Meta.KeysReason.walk`, and the other connections' `walk`) and
changes nothing the walk does. -/
inductive WalkStuck where
  /-- An application of a local: a parameter, a continuation or a bound function, by its identity
  (step P19.4). -/
  | localApp (b : BinderRef)
  /-- An application of a constant (a combinator, a constructor, a lifted function). -/
  | const (head : Name)
  /-- Any other head (a lambda applied, a projection, a literal). -/
  | other
  deriving DecidableEq, Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The stuck goal of the current walk: the remaining fuel and the construct. Reset by the caller
before a walk and read only after it failed (steps P18.1, P19.1). One reference for every mode: a
walk runs to its end before another starts. -/
initialize stuckRef : IO.Ref (Option (Nat × Except String WalkStuck)) ← IO.mkRef none

/-- The tag prefix of a stuck walk's message (step P19.1): `walkStuckTag ++ json` of the
construct, decoded by each connection's classifier (`Cleap.Meta.ConnReason.decode?`). -/
def walkStuckTag : Name := `cleap.walkStuck

/-- The construct at the head of a subject, in the goal's context; an error naming the local when
the head is a local without a carrier (step P19.4, D20: a generator fault, never a name). -/
def WalkStuck.of (t : Expr) : MetaM (Except String WalkStuck) := do
  match t.getAppFn with
  | .fvar id =>
    let n ← id.getUserName
    return match binderOfIntro? n with
      | some b => .ok (.localApp b)
      | none => .error s!"a walk is stuck at a local `{n.eraseMacroScopes}` that carries no identity"
  | .const n _ => return .ok (.const n)
  | _ => return .ok .other

/-- The construct where the last walk got stuck (`.other` if none was recorded); throws an
untagged error, classified as a generator fault, for a local without a carrier. -/
def takeStuck : MetaM WalkStuck := do
  match (← stuckRef.get) with
  | none => return .other
  | some (_, Except.ok c) => return c
  | some (_, Except.error e) => throwError "{e}"

/-- Records a failed goal with subject `t`: the first at the least remaining fuel wins
(deterministic). -/
def recordStuck (fuel : Nat) (g : MVarId) (t : Expr) : MetaM Unit := do
  if let some (f, _) ← stuckRef.get then
    if f ≤ fuel then return
  let c ← g.withContext do WalkStuck.of (← instantiateMVars t)
  stuckRef.set (some (fuel, c))

/-- Whether a failed goal is one of the walk's own (a predicate on a subject), not a side condition
(a fuel bound, an equation, a scope inclusion): where a non-keys walk records that it got stuck. -/
def isSubjectGoal (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const c _ => !(c == ``LE.le || c == ``Eq || c == ``KicsLean.Scope.Sub ||
      c == ``KicsLean.InScope || c == ``True)
  | _ => false

/-- The number of locals the current walk introduced (step P19.4, D20): reset with `stuckRef`. -/
initialize walkIntroRef : IO.Ref Nat ← IO.mkRef 0

/-- `g.intros`, each new local named by its carrier `walkName k` (step P19.4, D20). -/
def introsCarried (g : MVarId) : MetaM MVarId := do
  let (xs, g) ← g.intros
  let mut g := g
  for x in xs do
    let k ← walkIntroRef.modifyGet fun k => (k, k + 1)
    g ← g.rename x (walkName k)
  return g

/-- One step of the walk on `g`, within the depth bound `fuel`. Returns `true` if `g` closed. -/
partial def walk (m : Mode) (lemmas : Array Cand) (fuel : Nat) (g : MVarId) : MetaM Bool := do
  if fuel == 0 then return false
  if ← g.isAssigned then return true
  -- Key consistency (step S5.2): a region a lemma leaves open is fixed by a later subgoal (a
  -- disjointness or the inclusion of `KeyS.weak`), so it is not a goal of its own (and is not
  -- introduced: `Region` is a predicate).
  if m == .keys && (← instantiateMVars (← g.getType)).isConstOf ``KicsLean.Region then return true
  let g ← introsCarried g
  let ty ← whnfR (← instantiateMVars (← g.getType))
  -- Fuel side conditions.
  if ty.isAppOfArity ``LE.le 4 then
    for c in [``Nat.le_refl, ``Nat.zero_le] do
      if ← tryClose g (mkConst c) then return true
  -- Goodness side conditions: scopes, and the trivial argument condition of `Unit` arguments.
  if ty.isAppOfArity ``KicsLean.Scope.Sub 2 then return ← subClose 6 g
  if ty.isConstOf ``True then return ← tryClose g (mkConst ``True.intro)
  if ty.isAppOfArity ``KicsLean.InScope 2 then
    if ← tryClose g (mkConst ``True.intro) then return true
  -- Typing side conditions (step N2d): the type code of an ID of the root supply and the site of
  -- a choice, read off the generated context by computation.
  -- Legality (step S5.1) has the same side conditions: a hole's type code.
  -- Key consistency (step S5.2): regions.
  if m == .keys then
    if ty.isAppOfArity ``KicsLean.Region.Sub 2 then return ← ruleClose subRules 10 g
    if ty.isAppOfArity ``KicsLean.Disj 2 then return ← ruleClose disjRules 14 g
  if (m == .typed || m == .legal || m == .keys) && ty.isAppOfArity ``Eq 3 then
    let s ← saveState
    try g.refl; return true
    catch _ =>
      s.restore
      if m == .legal then recordAtomRefusal (← instantiateMVars ty)
    -- Or a hypothesis: the type code of a typed hole, in a match site's narrowing.
    try g.assumption; return true
    catch _ => s.restore; return false
  -- Key consistency (step S5.2): a hypothesis that is the goal (a match site's scrutinee, whose
  -- copied choice or guard the lemma states at a type it leaves open).
  if m == .keys && ty.isAppOfArity ``KicsLean.KeyS 7 then
    let hs ← g.withContext do
      return (← getLCtx).foldl (init := #[]) fun acc d =>
        if !d.isImplementationDetail && d.type.isAppOfArity ``KicsLean.KeyS 7 then
          acc.push d.toExpr
        else acc
    for h in hs do
      if ← tryClose g h then return true
  -- Hypotheses first: they are the arguments' own monotonicity.
  let hyps ← g.withContext do
    let mut out := #[]
    for d in (← getLCtx) do
      unless d.isImplementationDetail do out := out.push (← candOf m d.toExpr d.type)
    return out
  let keys ← g.withContext do match subject? m ty with
    | some l => keysOf l
    | none => pure #[]
  let matching := (hyps ++ lemmas).filter fun c => c.keys.any keys.contains
  let fallback := (hyps ++ lemmas).filter fun c => c.keys.isEmpty
  for c in matching ++ fallback do
    let s ← saveState
    try
      let subgoals ← g.apply c.term { synthAssignedInstances := true, allowSynthFailures := false }
      let mut ok := true
      for sg in subgoals do
        unless ← walk m lemmas (fuel - 1) sg do ok := false; break
      if ok then return true
      s.restore
    catch _ => s.restore
  -- Key consistency (step S5.2): the term's lemma gives its own region; the goal's contains it.
  -- Only for a goal whose region is known (a premise's region is the lemma's to choose).
  if m == .keys && ty.isAppOfArity ``KicsLean.KeyS 7 then
    let U ← instantiateMVars ty.getAppArgs[5]!
    unless U.isMVar do
      let s ← saveState
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels ``KicsLean.KeyS.weak)
        -- `gs` = `h : KeyS ?U t`, `hs : Sub ?U V`: the term first, then the inclusion.
        match gs with
        | h :: hs :: _ =>
          if ← walk m lemmas (fuel - 1) h then
            if ← ruleClose subRules 10 hs then return true
          s.restore
        | _ => s.restore
      catch _ => s.restore
  -- Goodness: a hypothesis about the same subject in a smaller scope, weakened (scopes grow
  -- under a choice and in a continuation).
  -- Legality (step S5.1) weakens the same way, by `LegalS.weaken` (same argument order).
  if m == .good || m == .legal then
    let weakenC := if m == .good then ``KicsLean.GoodS.weaken else ``KicsLean.LegalS.weaken
    let decls ← g.withContext do return (← getLCtx).decls.toList.filterMap id
    for d in decls do
      if d.isImplementationDetail then continue
      -- Only a hypothesis about the goal's subject (by key): unifying with others can unfold
      -- far.
      let dKeys ← g.withContext do
        let dty ← whnfR (← instantiateMVars d.type)
        match subject? .good dty with
        | some l => if dty.getAppFn.isConst then keysOf l else pure #[]
        | none => pure #[]
      unless dKeys.any keys.contains do continue
      let s ← saveState
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels weakenC)
        -- `gs` = `h : Sub ?Γ Γ'`, `ht : GoodS ?Γ t`: `ht` from the hypothesis, then `h`.
        match gs with
        | h :: ht :: _ =>
          if ← ht.withContext (isDefEq (.mvar ht) d.toExpr) then
            if ← subClose 6 h then return true
          s.restore
        | _ => s.restore
      catch _ => s.restore
  -- Step P18.1 (D3): where a key-consistency walk gives up on a `KeyS` goal; step P19.1 (D5):
  -- where any other walk gives up on a goal of its own.
  if m == .keys then
    if ty.isAppOfArity ``KicsLean.KeyS 7 then recordStuck fuel g ty.appArg!
  else if isSubjectGoal ty then
    if let some t := subject? m ty then recordStuck fuel g t
  return false

/-- The walk in mode `m` over the named lemmas, on the main goal. -/
def runWalk (m : Mode) (tac : String) (ls : Array Ident) : TacticM Unit := do
  let lemmas ← ls.mapM fun l => do
    let c ← realizeGlobalConstNoOverloadWithInfo l
    let e ← mkConstWithFreshMVarLevels c
    candOf m e (← inferType e)
  let g ← getMainGoal
  atomDiagRef.set #[]
  stuckRef.set none
  walkIntroRef.set 0
  unless ← walk m lemmas 400 g do
    -- Step S10 (X4): name the refused atoms and why, deduplicated, before the goal.
    let ds ← atomDiagRef.get
    let mut seen : Array String := #[]
    let mut out : MessageData := m!""
    for d in ds do
      let str ← d.toString
      unless seen.contains str do
        seen := seen.push str
        out := out ++ m!"\n{d}"
    -- Step P19.1: tagged with the construct where the walk got stuck, for the classifier.
    let c ← takeStuck
    throwError (.tagged (walkStuckTag ++ Name.mkSimple (toJson c).compress)
      m!"{tac}: no congruence lemma closes the goal{indentExpr (← g.getType)}{out}")
  replaceMainGoal []

/-- `cleap_mono [l₁, …]`: see the module doc. -/
elab "cleap_mono " "[" ls:ident,* "]" : tactic => runWalk .mono "cleap_mono" ls.getElems

/-- `cleap_good [l₁, …]`: the same walk on goodness goals `GoodS Γ t`, following `t`
(step E1.3). -/
elab "cleap_good " "[" ls:ident,* "]" : tactic => runWalk .good "cleap_good" ls.getElems

/-- `cleap_alts [l₁, …]`: the same walk on bounds on alternatives `AltShape.AW A t`, following
`t` (step S4, A3); the side conditions `2 ≤ A` close as fuel conditions do, or from a hypothesis. -/
elab "cleap_alts " "[" ls:ident,* "]" : tactic => runWalk .alts "cleap_alts" ls.getElems

/-- `cleap_legal [l₁, …]`: the same walk on legality goals `LegalS S Γ t`, following `t`
(step S5.1, C2); scopes weaken by `LegalS.weaken`, and a hole's type code closes as in typing. -/
elab "cleap_legal " "[" ls:ident,* "]" : tactic => runWalk .legal "cleap_legal" ls.getElems

/-- `cleap_keys [l₁, …]`: the same walk on key-consistency goals `KeyS σ K U t`, following `t`
(step S5.2); a lemma's region is weakened to the goal's (`KeyS.weak`), and region inclusions and
disjointness close by their rules. -/
elab "cleap_keys " "[" ls:ident,* "]" : tactic => runWalk .keys "cleap_keys" ls.getElems

/-- `cleap_typed [l₁, …]`: the same walk on typing goals `TermTyping.Typed Γ t`, following
`t` (step N2d); equations (the type code of an ID, a branch site) close by computation. -/
elab "cleap_typed " "[" ls:ident,* "]" : tactic => runWalk .typed "cleap_typed" ls.getElems

end Cleap.Meta.MonoTac
