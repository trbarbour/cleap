import Cleap.Bridge.M182Retry
import Cleap.Bridge.M178Ways
import Cleap.Bridge.M186Policy

/-!
# Cleap.Bridge.M178Find: how `#logic_neg_find` answers a query with choices (steps M178, M178A, M179A, M186A and M193A)

doc/reports/REPORT-M178.md, doc/reports/REPORT-M178A.md; doc/trace/M178A.md. For a request for any result, where each alternative of the query is one that step M163 reads. `Cleap.Bridge.M179Find` asks for one value by the same search:

* **Each alternative has a search of its own**, with the command's limits, a second one after a missed division (step M182A). It may use all that the others
  left of the heartbeats of the fast way, and never less than an equal part (`M186Policy.remaining`, step M186A). So no alternative can take the equal part of another.
* The first alternative with a result is the reply, and the kernel checks it on the whole query (`M178Ways.shows`). An alternative before it that had no answer doesn't matter then.
* **"No result" is said only with evidence against every alternative**, which the kernel checks at once (`M178Ways.excludes`). This check is one more part and has the same rule for its heartbeats (step M193A), so searches that were too long don't take it away.
* Otherwise nothing is said of the query. The message has what became of each alternative: one without a result is checked by itself (`M178Ways.lacks`), and for one that is open the limits that stopped its
  search are named, as in step M144. Then the query's table is asked.

The command is in `Cleap.Bridge.NegFind`.
-/

namespace Cleap.Bridge.M178Find

open Lean Meta
open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.NegShow (Claim)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.NegFind (Target Known Why Choice Lacking alternativeText read? confirms?)
open Cleap.Bridge.M144Stops (First Watch within over)
open Cleap.Bridge.M182Retry (look)
open Cleap.Bridge.M178Ways (ways count)
open Cleap.Bridge.M186Policy (Policy remaining)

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

/-- The names of the private unknowns of each alternative, innermost first. As in step M163, they are numbered where the definition doesn't have as many as the rows. -/
def names (sizes : List Nat) (args : Array Expr) : MetaM (List (List String)) := do
  let numbered := sizes.map fun n => NegFind.privateNames n []
  for x in args do
    let some (.str q "negQuery") := x.getAppFn.constName? | continue
    unless (← getEnv).contains (q ++ `pubs) do break
    let inputs := (← GraphGen.readPubs q).map (·.pos)
    let some body := Cleap.Meta.valueOrProof? (← getConstInfo (`LogicSkel ++ q)) | break
    let found := (unknowns body).map fun xs => ((NegFind.apart xs).zipIdx.filterMap fun (x, j) => if j ∈ inputs then none else some x).reverse
    if found.map List.length = sizes then return found
  return numbered

/-- One alternative, to be searched. -/
structure Way where
  names : List String
  rows : List Con

/-- **The alternatives of a query with choices**, or why they aren't searched. For a query that step M163 doesn't read as it stands. -/
def alternatives (k : Known) (body : Expr) (args : Array Expr) : MetaM (Except Why (List Way)) := do
  let some n ← read? Nat (← mkAppM ``count #[body]) | return .error (.unread "query")
  if n ≤ 1 then return .error (.outside .form)
  if n > maxWays then return .error (.many n)
  let some rs ← read? (List (Option (Nat × List Con))) (← mkAppM ``rows #[k.nums, body]) | return .error (.unread "guards")
  let some rs := rs.mapM id | return .error (.outside .form)
  return .ok ((← names (rs.map (·.1)) args).zipWith (fun xs (_, gs) => ⟨xs, gs⟩) rs)

/-! ## What the kernel is asked -/

def prove (k : Known) (thm : Name) (test statement : Expr) : MetaM Claim := do
  let yes := mkConst ``true
  return { statement, proof := ← mkAppM thm #[k.proof, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)] }

def claimYes (t : Target) (k : Known) (i : Nat) (us : List Nat) (r : Nat) : MetaM Claim := do
  let args := #[mkRawNatLit i, toExpr us, mkRawNatLit r]
  prove k ``M178Ways.shows_sound (← mkAppM ``M178Ways.shows (#[k.nums, t.body] ++ args)) (← mkAppM ``M178Ways.Shown (#[t.input, t.body] ++ args))

/-- About alternative `i` only. -/
def claimPart (t : Target) (k : Known) (i : Nat) (l : Lacking) : MetaM Claim := do
  let args := #[mkRawNatLit i, mkRawNatLit l.names.length, toExpr l.rows]
  prove k ``M178Ways.lacks_sound (← mkAppM ``M178Ways.lacks (#[k.nums, t.body] ++ args.push (toExpr l.why))) (← mkAppM ``M178Ways.Without (#[t.input, t.body] ++ args))

def claimNo (t : Target) (k : Known) (ls : List Lacking) : MetaM Claim := do
  let parts := toExpr (ls.map fun l => (l.names.length, l.rows))
  prove k ``M178Ways.excludes_sound (← mkAppM ``M178Ways.excludes #[k.nums, ← mkAppM ``ways #[t.body], parts, toExpr (ls.map (·.why))]) (← mkAppM ``M178Ways.Excluded #[t.input, t.body, parts])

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

/-- Any result. -/
def anyResult (t : Target) (k : Known) : Question MetaM where
  result us i := do return (← read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, mkRawNatLit i, k.nums, t.body])).join
  claimYes := claimYes t k
  claimPart := claimPart t k
  claimNo := claimNo t k
  no := .no
  lacks := "has no result"
  text := NegFind.Lacking.text

/-- **What became of an alternative that hasn't shown what is asked for.** `open` is one of which nothing is known. -/
inductive Part where
  | no (l : Lacking)
  | open (why : First)

def Part.text {μ : Type → Type} (q : Question μ) (i k : Nat) : Part → String
  | .no l => s!"{alternativeText i k} {q.lacks}, since these can't hold together (checked by the kernel):\n{q.text l}"
  | .open f => s!"{alternativeText i k} is open, since {f.text}"

/-- `x` with the heartbeats that the policy gives alternative `i` of `all`, or the joint check after them where `i` is `all`, counted from now. What has been used is what the context's own count says. -/
def withPart {α : Type} (p : Policy) (all i : Nat) (x : MetaM α) : MetaM α := do
  let now ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := if c.maxHeartbeats = 0 then 0 else max 1 (p c.maxHeartbeats (now - c.initHeartbeats) all (all - i - 1)) }) x

/-- One alternative, by itself: a contradiction that the kernel hasn't seen, or numbers with their result. -/
def one (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (i : Nat) (w : Way) : ExceptT First MetaM (Lacking ⊕ List Nat × Nat) := do
  let ((found, barriers), spent) ← within (fun r => return ⟨.spent r, .search, []⟩) do
    watch .search
    let r := look w.names.length w.rows lim ()
    return (r, ← over)
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  match found with
  | .stopped why => throwThe First ⟨.stopped why, .search, barriers⟩
  | .no D => return .inl ⟨w.names, w.rows, D⟩
  | .yes y =>
    let us := y.reverse
    let some r ← check do watch .check; q.result us i
      | throwThe First ⟨.unread "result", .check, []⟩
    if let some w ← check do confirms? (← q.claimYes i us r) then throwThe First ⟨w, .check, []⟩
    return .inr (us, r)

/-- **The alternatives in their order**, up to the first one that has what is asked for. -/
def search (watch : Watch) (q : Question MetaM) (lim : M92Joint.Limits) (ws : List Way) : ExceptT First MetaM Choice := do
  let mut parts : List Part := []
  for (w, i) in ws.zipIdx do
    let tried : MetaM (Except First (Lacking ⊕ List Nat × Nat)) := withPart remaining ws.length i (one watch q lim i w).run
    match ← (liftM tried : ExceptT First MetaM _) with
    | .ok (.inr (us, r)) => return .yes i ws.length w.names us r
    | .ok (.inl l) => parts := parts ++ [.no l]
    | .error f => parts := parts ++ [.open f]
  let checked (c : MetaM Claim) : MetaM (Option First) := do
    match ← (within (ε := First) (fun r => return ⟨.spent r, .check, []⟩) do watch .check; confirms? (← c)).run with
    | .ok w => return w.map (⟨·, .check, []⟩)
    | .error f => return some f
  -- Contradictions are checked together if there is one for each alternative, and one by one otherwise.
  let nos := parts.filterMap fun | .no l => some l | .open _ => none
  if nos.length = ws.length then
    -- One more part, after all the others (step M193A).
    if let some f ← (liftM (withPart remaining ws.length ws.length (checked (q.claimNo nos))) : ExceptT First MetaM _) then throwThe First f
    return q.no nos
  let told ← parts.zipIdx.mapM fun (p, i) => do
    let .no l := p | return p.text q i ws.length
    return ((← checked (q.claimPart i l)).elim p .open).text q i ws.length
  throwThe First ⟨.alternatives told, .search, []⟩

end Cleap.Bridge.M178Find
