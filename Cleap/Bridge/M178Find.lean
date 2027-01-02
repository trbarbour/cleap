import Cleap.Bridge.M194Stops
import Cleap.Bridge.M178Ways
import Cleap.Bridge.M186Policy

/-!
# Cleap.Bridge.M178Find: how `#logic_neg_find` answers a query with choices (steps M178, M178A, M179A, M186A, M190A, M193A, M194A, M197A, M202A, M211A and M220A)

doc/reports/REPORT-M178.md, doc/reports/REPORT-M178A.md; doc/reports/REPORT-M190A.md; doc/trace/M178A.md, doc/trace/M190A.md. For a request for any result, where step M163 reads at least one alternative of the query. `Cleap.Bridge.M179Find` asks for one value by the same search:

* **Each alternative has a search of its own**, with the command's limits, a second one after a missed division (step M182A). It may use all that the others
  left of the heartbeats of the fast way, and never less than an equal part (`M186Policy.remaining`, step M186A). So no alternative can take the equal part of another.
* **What a search finds is checked in a part of its own** (step M197A). A search can't be stopped, so one that uses up its part would leave nothing for the check, and the result would be thrown away. The check has the same rule, and up to a second equal part while the alternatives after it can still have both of theirs (`M186Policy.late`, step M220A).
* The first alternative with a result is the reply, and the kernel checks it on the whole query (`M178Ways.shows`). An alternative before it that had no answer doesn't matter then.
* **"No result" is said only with evidence against every alternative**, which the kernel checks at once (`M178Ways.excludes`). This check is one more part and has the same rule for its heartbeats (step M193A), so searches that were too long don't take it away.
* Otherwise nothing is said of the query. The message has what became of each alternative: one without a result is checked by itself (`M178Ways.lacks`), and for one that is open the limits that stopped its
  searches are named (step M194A). Then the query's table is asked.
* **An alternative that isn't read**, such as one with a `match`, is open, and the others are searched all the same (step M190A). A result of one of them is the query's (`M190Ways.into`), and no evidence is accepted for "no result" then
  (`M190Ways.unread_any`). It takes no part of the time.
* **Only if the query is still undecided then**, it is read once more with the unknowns and guards of its names in front (`more`, step M202A), and the alternatives that this adds are searched.

The command is in `Cleap.Bridge.NegFind`.
-/

namespace Cleap.Bridge.M178Find

open Lean Meta
open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.NegShow (Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.NegFind (Target Known Why Choice Lacking alternativeText read? confirms?)
open Cleap.Bridge.M144Stops (First Watch within)
open Cleap.Bridge.M194Stops (look)
open Cleap.Bridge.M178Ways (ways count)
open Cleap.Bridge.M186Policy (Policy remaining late)

/-! ## The request -/

/-- The unknowns and rows of each alternative, or `none` for one that step M163 doesn't read. -/
def rows {Γ : Ctx} {a : Ty} (ns : Nums Γ) (e : Tm Γ a) : List (Option (Nat × List Con)) := (ways e).map (M163Any.anyRows ns)

/-- The result of alternative `i` at the private numbers, the outermost first. -/
def numberOf {Γ : Ctx} {a : Ty} (us : List Nat) (i : Nat) (ns : Nums Γ) (e : Tm Γ a) : Option Nat := (ways e)[i]?.bind fun b => M163Any.numberOf us ns b

/-- More alternatives than this aren't written out. The table is asked for such a query. -/
def maxWays : Nat := 8

/-- **The unknowns that each alternative binds**, outermost first, in the order of `ways`, from the definition as it is written. -/
def unknowns : Expr → List (List Name)
  | .mdata _ e => unknowns e
  | .letE x _ val body _ =>
    if val.getAppFn.isConstOf ``Logic.free then (unknowns body).map (x.eraseMacroScopes :: ·)
    else if val.getAppFn.isConstOf ``Logic.choice then (unknowns val).flatMap fun xs => (unknowns body).map (xs ++ ·)
    else unknowns body
  -- The second alternative stands under a binder.
  | .app (.app f l) (.lam _ _ r _) => if f.getAppFn.isConstOf ``Logic.choice then unknowns l ++ unknowns r else [[]]
  | .app f e => if f.getAppFn.isConstOf ``Logic.ensure then unknowns e else [[]]
  | _ => [[]]

/-- **The unknowns of each alternative with what its names have in front** (steps M202 and M211A), with the outer variables that it mentions, as positions. The unknowns of a name count only where the alternative mentions the name. -/
def usedUnknowns : Expr → List (List Name × List Nat)
  | .mdata _ e => usedUnknowns e
  | .letE x _ val body _ =>
    if val.getAppFn.isConstOf ``Logic.free then (usedUnknowns body).map fun (xs, us) => (x.eraseMacroScopes :: xs, outer us)
    else (usedUnknowns val).flatMap fun (ys, vs) => (usedUnknowns body).map fun (xs, us) => if 0 ∈ us then (ys ++ xs, vs ++ outer us) else (xs, outer us)
  | e@(.app (.app f l) (.lam _ _ r _)) => if f.getAppFn.isConstOf ``Logic.choice then usedUnknowns l ++ (usedUnknowns r).map (fun (xs, us) => (xs, outer us)) else [([], loose e)]
  | e@(.app f b) => if f.getAppFn.isConstOf ``Logic.ensure then (usedUnknowns b).map fun (xs, us) => (xs, loose f ++ us) else [([], loose e)]
  | e => [([], loose e)]
where
  loose (e : Expr) : List Nat := (List.range e.looseBVarRange).filter e.hasLooseBVar
  outer (us : List Nat) : List Nat := (us.filter (0 < ·)).map (· - 1)

/-- **The names of the private unknowns of each alternative**, innermost first. `sizes` says how many the rows of each have, or `none` for an alternative that isn't read. An alternative whose rows have as many as `unknowns` or `usedUnknowns` gets those names. Every name that is needed is mentioned, so with as many they are the same. Otherwise its unknowns are
numbered, so no name is given to the wrong one. -/
def names (sizes : List (Option Nat)) (args : Array Expr) : MetaM (List (List String)) := do
  let numbered := sizes.map fun n => NegFind.privateNames (n.getD 0) []
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let pick (named : List (List Name)) (otherwise : List (List String)) : List (List String) :=
      if named.length ≠ sizes.length then otherwise
      else (named.zip (sizes.zip otherwise)).map fun (xs, n, ys) =>
        let own := (NegFind.apart xs).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x
        if n = some own.length then own.reverse else ys
    return pick (unknowns body) (pick ((usedUnknowns body).map (·.1)) numbered)
  return numbered

/-- One alternative, to be searched. -/
structure Way where
  names : List String
  rows : List Con

/-- **The alternatives in their order, with `none` for one that isn't read**, or why none is searched. `rows` is what the reader says of each. -/
def readWays (rows : Expr) (args : Array Expr) : MetaM (Except Why (List (Option Way))) := do
  let some rs ← read? (List (Option (Nat × List Con))) rows | return .error (.unread "guards")
  if rs.all Option.isNone then return .error (.outside .form)
  return .ok ((← names (rs.map (·.map (·.1))) args).zipWith (fun xs r => r.map fun (_, gs) => ⟨xs, gs⟩) rs)

/-- **The alternatives of a query with choices** (`readWays`). For a query that step M163 doesn't read as it stands. -/
def alternatives (k : Known) (body : Expr) (args : Array Expr) : MetaM (Except Why (List (Option Way))) := do
  let some n ← read? Nat (← mkAppM ``count #[body]) | return .error (.unread "query")
  if n ≤ 1 then return .error (.outside .form)
  if n > maxWays then return .error (.many n)
  readWays (← mkAppM ``rows #[k.nums, body]) args

/-! ## What the kernel is asked -/

def claimYes (t : Target) (k : Known) (i : Nat) (us : List Nat) (r : Nat) : MetaM Claim := do
  let args := #[mkRawNatLit i, toExpr us, mkRawNatLit r]
  t.prove k ``M178Ways.shows_sound (← mkAppM ``M178Ways.shows (#[k.nums, t.body] ++ args)) (← mkAppM ``M178Ways.Shown (#[t.input, t.body] ++ args))

/-- About alternative `i` only. -/
def claimPart (t : Target) (k : Known) (i : Nat) (l : Lacking) : MetaM Claim := do
  let args := #[mkRawNatLit i, mkRawNatLit l.names.length, toExpr l.rows]
  t.prove k ``M178Ways.lacks_sound (← mkAppM ``M178Ways.lacks (#[k.nums, t.body] ++ args.push (toExpr l.why))) (← mkAppM ``M178Ways.Without (#[t.input, t.body] ++ args))

def claimNo (t : Target) (k : Known) (ls : List Lacking) : MetaM Claim := do
  let parts := toExpr (ls.map fun l => (l.names.length, l.rows))
  t.prove k ``M178Ways.excludes_sound (← mkAppM ``M178Ways.excludes #[k.nums, ← mkAppM ``ways #[t.body], parts, toExpr (ls.map (·.why))]) (← mkAppM ``M178Ways.Excluded #[t.input, t.body, parts])

/-! ## The search -/

/-- **What is asked of the alternatives**: any result, or one value (step M179). The search is the same for both. `μ` is always `MetaM`. It is a parameter so that the theorems which Lean makes for this type don't speak of `MetaM`. -/
structure Question (μ : Type → Type) where
  /-- The result at these private numbers of an alternative, or `none` if it can't be computed. -/
  result : List Nat → Nat → μ (Option Nat)
  claimYes : Nat → List Nat → Nat → μ Claim
  claimPart : Nat → Lacking → μ Claim
  claimNo : List Lacking → μ Claim
  /-- The answer where every alternative lacks what is asked for. -/
  no : List Lacking → Choice
  /-- "has no result", said of one alternative, and its contradiction. -/
  lacks : String
  text : Lacking → String
  /-- How the alternatives came about, if they are the cases of a `match` (step M226A). -/
  cases : List String := []

/-- Any result. -/
def anyResult (t : Target) (k : Known) : Question MetaM where
  result us i := do return (← read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, mkRawNatLit i, k.nums, t.body])).join
  claimYes := claimYes t k
  claimPart := claimPart t k
  claimNo := claimNo t k
  no := .no
  lacks := "has no result"
  text := NegFind.Lacking.text

/-- **What became of an alternative that hasn't shown what is asked for.** Nothing is known of one that is `open` or `unread`. -/
inductive Part where
  | no (l : Lacking)
  | open (why : First)
  | unread

/-- Of an alternative without rows. -/
def unreadText (i k : Nat) : String := s!"{alternativeText i k} is open, since it isn't a plain list of guards with a sum as its result"

def Part.text {μ : Type → Type} (q : Question μ) (i k : Nat) : Part → String
  | .no l => s!"{alternativeText i k} {q.lacks}, since these can't hold together (checked by the kernel):\n{q.text l}"
  | .open f => s!"{alternativeText i k} is open, since {f.text}"
  | .unread => unreadText i k

/-- `x` with the heartbeats that the policy gives alternative `i` of `all`, or a check after them where `i` is `all`, counted from now. What has been used is what the context's own count says. -/
def withPart {α : Type} (p : Policy) (all i : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := if c.maxHeartbeats = 0 then 0 else max 1 (p c.maxHeartbeats (now - c.initHeartbeats) all (all - i - 1)) }) x

/-- What has been used beyond the part that the context gives, added to `over`. -/
def noteOver (over : IO.Ref Nat) : MetaM Unit := do
  let c ← readThe Core.Context
  if c.maxHeartbeats ≠ 0 then over.modify (· + ((← IO.getNumHeartbeats) - c.initHeartbeats - c.maxHeartbeats))

/-- `withPart` for a piece of work that can be over: a search can't be stopped, and a check notices only at its next step. -/
def withNoted {α : Type} (over : IO.Ref Nat) (p : Policy) (all i : Nat) (x : MetaM α) : MetaM α := withPart p all i do
  let a ← x
  noteOver over
  return a

/-- Alternative `i`, by itself: a contradiction that the kernel hasn't seen, or numbers with their result. It is searched after `before` others of `all`, and **the check of what is found is a part of its own** (step M197A), counted from the end of the search, with the rule `late` (step M220A). `over` keeps what the pieces were over. -/
def one (over : IO.Ref Nat) (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (all before i : Nat) (w : Way) : ExceptT First MetaM (Lacking ⊕ List Nat × Nat) := do
  let part {α : Type} (p : Policy) (x : ExceptT First MetaM α) : ExceptT First MetaM α := ExceptT.mk (withNoted over p all before x.run)
  let found ← part remaining <| within (fun r => return ⟨.spent r, .search, []⟩) do
    watch .search
    let r := look w.names.length w.rows lim ()
    return r
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, .check, []⟩) x
  match found with
  | .error s => throwThe First ⟨.searches s, .search, []⟩
  | .ok (.no D) => return .inl ⟨w.names, w.rows, D⟩
  | .ok (.yes y) => part (late (← over.get)) do
    let us := y.reverse
    let some r ← check do watch .check; q.result us i
      | throwThe First ⟨.unread "result", .check, []⟩
    if let some w ← check do confirms? (← q.claimYes i us r) then throwThe First ⟨w, .check, []⟩
    return .inr (us, r)

/-- What is known of an alternative, kept for a later reading if one there has the same rows. The names are the new ones. Any other alternative that is read now is searched. -/
def again (known : List (Option Way × Part)) : Option Way → Part ⊕ Way
  | none => .inl .unread
  | some w => match known.find? fun (v, _) => v.any fun v => v.names.length = w.names.length && v.rows == w.rows with
    | some (_, .no l) => .inl (.no { l with names := w.names })
    | some (_, p) => .inl p
    | none => .inr w

/-- **The alternatives in their order**, up to the first one that has what is asked for. One that isn't read is passed over, and then "no result" is never said.

If no alternative has it and one isn't read, `more` is asked for other readings, one after the other, with what is asked then (steps M202A and M226A). So this costs nothing where the first reading was enough. A later reading may have other alternatives (`Question.cases`). Each one that is
new is searched, with the same rule for its heartbeats. The last reading is given too. -/
def search (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (ws : List (Option Way)) (more : List (List (Option Way) → MetaM (Option (Question MetaM × List (Option Way)))) := []) : ExceptT First MetaM (List String × Choice) := do
  let over ← IO.mkRef 0
  let round (q : Question MetaM) (todo : List (Part ⊕ Way)) : ExceptT First MetaM (Choice ⊕ List Part) := do
    let all := todo.countP Sum.isRight
    let mut parts : List Part := []
    let mut before := 0
    for (x, i) in todo.zipIdx do
      match x with
      | .inl p => parts := parts ++ [p]
      | .inr w =>
        let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := (one over watch q lim all before i w).run
        before := before + 1
        match ← (liftM tried : ExceptT First MetaM _) with
        | .ok (.inr (us, r)) => return .inl (.yes i todo.length w.names us r)
        | .ok (.inl l) => parts := parts ++ [.no l]
        | .error f => parts := parts ++ [.open f]
    return .inr parts
  let mut q := q
  let mut ws := ws
  let mut parts : List Part := []
  match ← round q (ws.map fun w => w.elim (.inl .unread) .inr) with
  | .inl c => return (q.cases, c)
  | .inr ps => parts := ps
  for next in more do if ws.any Option.isNone then
    -- If Lean's limits stop this reading, the one before it stays.
    let read : MetaM (Except First (Option (Question MetaM × List (Option Way)))) := withNoted over remaining ws.length ws.length (within (fun r => return ⟨.spent r, .request, []⟩) (next ws)).run
    if let .ok (some (q', ws')) ← (liftM read : ExceptT First MetaM _) then
      q := q'
      let known := ws.zip parts
      ws := ws'
      match ← round q (ws.map (again known)) with
      | .inl c => return (q.cases, c)
      | .inr ps => parts := ps
  let checked (c : MetaM Claim) : MetaM (Option First) := do
    match ← (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? (← c)).run with
    | .ok w => return w.map (⟨·, .check, []⟩)
    | .error f => return some f
  -- Contradictions are checked together if there is one for each alternative, and one by one otherwise.
  let nos := parts.filterMap fun | .no l => some l | .open _ | .unread => none
  if nos.length = ws.length then
    -- One more part, after all the others (step M193A).
    if let some f ← (liftM (withPart remaining ws.length ws.length (checked (q.claimNo nos))) : ExceptT First MetaM _) then throwThe First f
    return (q.cases, q.no nos)
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text q i ws.length
    return ((← checked (q.claimPart i l)).elim p .open).text q i ws.length
  throwThe First ⟨.alternatives ((if q.cases.isEmpty then [] else [NegFind.casesText q.cases]) ++ told), .search, []⟩

end Cleap.Bridge.M178Find
