import Cleap.Bridge.M177Adapt

/-!
# Cleap.Bridge.M191Parts: how much a table's evidence excludes where the query has a choice (step M191)

doc/TASK-LEAN-AFTER-1440.md M191; doc/reports/REPORT-M191.md. For a query with a choice the table has one piece of evidence for each alternative. Step M184 explains one piece. Here every alternative gets its own tree of splits, and what they exclude is put together.

* `explainParts`: **one tree for each alternative, in their order**, no more and no less. Each is checked on its own alternative (`Part.Right`).
* `joined`, `joined_iff`: **the query excludes exactly what every alternative excludes.** An alternative without any result takes nothing away. One that excludes only what is below and one that excludes only what is above leave the requested value alone.
* `parts_ok`: that much is excluded for the query itself. `explainNone`, `none_ok`: the same for a request for any result.
* `placesOf`, `places_alts`: **the place in the query of each guard of an alternative.** The evidence counts the guards of its own alternative from 1, so guard 1 of the first alternative and guard 1 of the second are different guards, and a guard before the choice is one guard with a number in each.
* `adaptPart`: the tree of one piece of evidence. Two kinds that step M177 refuses are read too, where they come down to one sum: a cycle of guards as they are written, and a value that the result can't have whatever its unknowns are. In a clash with the value, the value comes first (`clashTree`). Nothing else is searched for.

**Nothing here is trusted but the check.** `#logic_neg_show (explaining)` uses this (step M191A).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M191Parts

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AbsRules (Excl leadAtoms)
open Cleap.Bridge.ValRule (LineCert)
open Cleap.Bridge.Alts (alts line lines lines_iff elim Sb image?)
open Cleap.Bridge.M122Source (guardCount)
open Cleap.Bridge.M108Support (Support)
open Cleap.Bridge.M13Sum (sumOk)
open Cleap.Bridge.M168Split (Joint)
open Cleap.Bridge.M177Tree

/-! ## Which guard of the query it is -/

/-- **The guards of a query, in the order of its text**, those of all alternatives. -/
def guardsOf : {Γ : Ctx} → {a : Ty} → Tm Γ a → List ((Δ : Ctx) × Tm Δ .bit)
  | _, _, .choice l r => guardsOf l ++ guardsOf r
  | _, _, .guard c e => ⟨_, c⟩ :: guardsOf e
  | _, _, .let_ e body => guardsOf e ++ guardsOf body
  | _, _, .succ e => guardsOf e
  | _, _, _ => []

/-- **For each alternative the places of its guards in the query**, where the next guard of the text has the place `g`. -/
def placesOf : {Γ : Ctx} → {a : Ty} → Nat → Tm Γ a → List (List Nat)
  | _, _, g, .choice l r => placesOf g l ++ placesOf (g + (guardsOf l).length) r
  | _, _, g, .guard _ e => (placesOf (g + 1) e).map (g :: ·)
  | _, _, g, .let_ e body => (placesOf g e).flatMap fun p => (placesOf (g + (guardsOf e).length) body).map (p ++ ·)
  | _, _, g, .succ e => placesOf g e
  | _, _, _, _ => [[]]

/-- The guards at these places. -/
def at_ (gs : List ((Δ : Ctx) × Tm Δ .bit)) (ps : List Nat) : List (Option ((Δ : Ctx) × Tm Δ .bit)) := ps.map (gs[·]?)

theorem places_from {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ (pre post : List ((Δ : Ctx) × Tm Δ .bit)),
    (alts e).map (fun p => (guardsOf p.2).map some) = (placesOf pre.length e).map (at_ (pre ++ guardsOf e ++ post)) := by
  induction e with
  | choice l r hl hr =>
    intro pre post
    have h1 := hl pre (guardsOf r ++ post)
    have h2 := hr (pre ++ guardsOf l) post
    simp only [alts, placesOf, guardsOf, List.map_append, List.map_map, Function.comp_def, List.length_append, List.append_assoc] at h1 h2 ⊢
    rw [h1, h2]
  | guard c e _ h =>
    intro pre post
    have h := h (pre ++ [⟨_, c⟩]) post
    simp only [alts, placesOf, guardsOf, List.map_map, Function.comp_def, List.length_append, List.length_singleton, List.append_assoc, List.map_cons, List.cons_append] at h ⊢
    have := congrArg (List.map (some (⟨_, c⟩ : (Δ : Ctx) × Tm Δ .bit) :: ·)) h
    simp only [List.map_map, Function.comp_def] at this
    rw [this]
    refine List.map_congr_left fun p _ => ?_
    simp [at_]
  | let_ e body h1 h2 =>
    intro pre post
    have h1 := h1 pre (guardsOf body ++ post)
    have h2 := h2 (pre ++ guardsOf e) post
    simp only [alts, placesOf, guardsOf, List.map_flatMap, List.map_map, Function.comp_def, List.length_append, List.append_assoc, List.map_append] at h1 h2 ⊢
    have (x : List (Option ((Δ : Ctx) × Tm Δ .bit))) := congrArg (List.map (x ++ ·)) h2
    simp only [List.map_map, Function.comp_def] at this
    simp only [this]
    have := congrArg (List.flatMap fun x => (placesOf (pre.length + (guardsOf e).length) body).map fun q => x ++ at_ (pre ++ (guardsOf e ++ (guardsOf body ++ post))) q) h1
    simp only [List.flatMap_map] at this
    rw [this]
    simp only [at_, List.map_append]
  | succ e h =>
    intro pre post
    have h := h pre post
    simpa only [alts, placesOf, guardsOf, List.map_map, Function.comp_def] using h
  | _ => intro pre post; rfl

/-- **Each guard of an alternative is the guard of the query at its place.** -/
theorem places_alts {Γ : Ctx} {a : Ty} (e : Tm Γ a) : (alts e).map (fun p => (guardsOf p.2).map some) = (placesOf 0 e).map (at_ (guardsOf e)) := by
  simpa using places_from e [] []

theorem image_guards {Δ : Ctx} : ∀ {a : Ty} {e : Tm Δ a}, (image? e).isSome = true → guardsOf e = [] := by
  intro a e
  fun_induction image? e <;> first | (intro h; cases h; done) | (intro _; rfl) | skip
  all_goals (intro h; simp_all [guardsOf])

theorem ups_guards {Δ : Ctx} : ∀ (k : Nat) (e : Tm Δ .nat), guardsOf (Alts.ups k e) = guardsOf e
  | 0, _ => rfl
  | k + 1, e => ups_guards k e

theorem tm_guards {Δ : Ctx} : ∀ {a : Ty} (i : Alts.Im Δ a), guardsOf i.tm = []
  | _, .var _ => rfl
  | _, .up k (some _) => ups_guards k _
  | _, .up k none => ups_guards k _

/-- **What the check reads of an alternative has the alternative's guards, one by one.** Only named values are put in. -/
theorem elim_guards {Γ Δ : Ctx} {a : Ty} {s : Sb Γ Δ} {e : Tm Γ a} : ∀ {e' : Tm Δ a}, elim s e = some e' → (guardsOf e').length = (guardsOf e).length := by
  fun_induction elim s e with
  | case1 => intro e' h; cases h; rw [tm_guards]; rfl
  | case2 => intro e' h; cases h; rfl
  | case3 _ _ _ ih => intro e' h; obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h; simpa only [guardsOf] using ih ht
  | case4 => intro e' h; cases h; rfl
  | case6 => rename_i ih; intro e' h; obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h; exact congrArg (· + 1) (ih ht)
  | case7 => rename_i ih; intro e' h; obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h; simpa [guardsOf] using ih ht
  | case8 =>
    rename_i h1 i hi ih₁ ih₂
    intro e' h
    have := ih₁ h1
    rw [image_guards (by rw [hi]; rfl)] at this
    rw [ih₂ h, guardsOf, List.length_append, ← this]; simp
  | _ => intro e' h; cases h

theorem line_guards {Γ : Ctx} {a : Ty} (e : Tm Γ a) : (guardsOf (line e)).length = (guardsOf e).length := by
  unfold line
  cases h : elim Alts.Sb.id e with
  | none => rfl
  | some e' => exact elim_guards h

theorem lead_le : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a), (leadAtoms e).length ≤ (guardsOf e).length
  | _, _, e => by
    fun_induction leadAtoms e with
    | case1 => rename_i ih; exact Nat.succ_le_succ ih
    | case2 => exact Nat.zero_le _

theorem count_le : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a), guardCount e ≤ (guardsOf e).length := by
  intro Γ a e
  fun_induction guardCount e with
  | case1 => rename_i ih; simpa [guardsOf] using ih
  | case2 => exact lead_le _

/-- **Every guard that the evidence can name has a place.** -/
theorem place_there {Γ : Ctx} {a : Ty} {e : Tm Γ a} {w : Nat} {p : List Bool × Tm Γ a} (hp : (lines e)[w]? = some p) {g : Nat} (hg : g < guardCount p.2) :
    ∃ ps j, (placesOf 0 e)[w]? = some ps ∧ ps[g]? = some j ∧ j < (guardsOf e).length := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ hp)
  have hg : g < (guardsOf q.2).length := line_guards q.2 ▸ Nat.lt_of_lt_of_le hg (count_le _)
  have h := congrArg (·[w]?) (places_alts e)
  simp only [List.getElem?_map, hq, Option.map_some] at h
  obtain ⟨ps, hps, h⟩ := Option.map_eq_some_iff.mp h.symm
  have h := congrArg (·[g]?) h
  simp only [at_, List.getElem?_map, List.getElem?_eq_getElem hg, Option.map_some] at h
  obtain ⟨j, hj, h⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ps, j, hps, hj, (List.getElem?_eq_some_iff.mp h).1⟩

/-! ## One tree for each alternative -/

/-- What one alternative's tree shows: about the value, or that this alternative has no result at all. **Its guards are counted in this alternative.** -/
inductive Part where
  | value (x : Finding)
  | nothing (x : Nothing)
  deriving DecidableEq, Repr

/-- What the alternative excludes. -/
def Part.scope : Part → Joint
  | .value x => x.scope
  | .nothing _ => .every

/-- The guards behind it, by their numbers in the alternative. -/
def Part.shown : Part → List Nat
  | .value x => x.shown.guards
  | .nothing x => x.shown

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- What is established for one alternative. -/
def Part.Right (ρ : Env Γ) (b : Tm Γ a) (v : Val a) : Part → Prop
  | .value x => x.Right ρ b v
  | .nothing x => x.Right ρ b

/-- **An alternative's part excludes what it says**, of this alternative. -/
theorem Part.Right.means {b : Tm Γ a} : ∀ {x : Part}, x.Right ρ b v → x.scope.Means ρ b v
  | .value _, h => h.original
  | .nothing _, h => fun ht _ _ _ => h.original _ ht

/-- Why nothing is said: an alternative whose tree is refused, or not one tree for each. -/
inductive Miss where
  | refused (way : Nat) (why : Refused)
  | count
  deriving DecidableEq, Repr

/-- One tree, checked on its own alternative. The mark says whether it is about the value. -/
def explainPart (ρ : Env Γ) (b : Tm Γ a) (v : Val a) : Bool × Tree → Except Refused Part
  | (true, t) => match explain ρ b v t with
    | .ok x => .ok (.value x)
    | .error w => .error w
  | (false, t) => match explainAll ρ b t with
    | some x => .ok (.nothing x)
    | none => .error .wrong

theorem explainPart_ok {b : Tm Γ a} {t : Bool × Tree} {x : Part} (h : explainPart ρ b v t = .ok x) : x.Right ρ b v := by
  obtain ⟨m, t⟩ := t
  cases m <;> dsimp only [explainPart] at h <;> split at h
  · next h1 => cases h; exact explainAll_ok h1
  · cases h
  · next h1 => cases h; exact explain_ok h1
  · cases h

/-- **Tree by tree, alternative by alternative.** `i` is the number of alternatives before. -/
def explainFrom (ρ : Env Γ) (v : Val a) : Nat → List (List Bool × Tm Γ a) → List (Bool × Tree) → Except Miss (List Part)
  | _, [], [] => .ok []
  | i, p :: ps, t :: ts => match explainPart ρ p.2 v t with
    | .error w => .error (.refused i w)
    | .ok x => match explainFrom ρ v (i + 1) ps ts with
      | .ok xs => .ok (x :: xs)
      | .error m => .error m
  | _, _, _ => .error .count

/-- **The check.** The alternatives are computed from the query, so evidence can't leave one out. -/
def explainParts (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (ts : List (Bool × Tree)) : Except Miss (List Part) := explainFrom ρ v 0 (lines e) ts

theorem explainFrom_ok : ∀ {i : Nat} {ps : List (List Bool × Tm Γ a)} {ts : List (Bool × Tree)} {xs : List Part}, explainFrom ρ v i ps ts = .ok xs →
    xs.length = ps.length ∧ ∀ (w : Nat) (p : List Bool × Tm Γ a), ps[w]? = some p → ∃ x, xs[w]? = some x ∧ x.Right ρ p.2 v
  | _, [], [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | i, p :: ps, t :: ts, xs, h => by
    unfold explainFrom at h
    split at h; · cases h
    next x h1 =>
    split at h
    · next ys h2 =>
      cases h
      obtain ⟨hl, hr⟩ := explainFrom_ok h2
      refine ⟨congrArg (· + 1) hl, fun w q hq => ?_⟩
      cases w with
      | zero => cases hq; exact ⟨x, rfl, explainPart_ok h1⟩
      | succ w => exact hr w q hq
    · cases h
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by cases h

/-- **What all alternatives exclude together.** -/
def joined (xs : List Part) : Joint := xs.foldr (fun x s => both x.scope s) .every

/-- **Exactly what each of them excludes**, no more and no less. -/
theorem joined_iff {m m' : Nat} : ∀ {xs : List Part}, (joined xs).Out m m' ↔ ∀ x ∈ xs, x.scope.Out m m'
  | [] => iff_of_true trivial nofun
  | x :: xs => by
    show (both x.scope (joined xs)).Out m m' ↔ _
    rw [both_iff, joined_iff, List.forall_mem_cons]

/-- An alternative without any result takes nothing away, wherever it stands. -/
theorem joined_empty {xs ys : List Part} {x : Nothing} : joined (xs ++ .nothing x :: ys) = joined (xs ++ ys) := by
  have h (s : Joint) : both .every s = s := by cases s <;> rfl
  unfold joined
  rw [List.foldr_append, List.foldr_append, List.foldr_cons, show (Part.nothing x).scope = .every from rfl, h]

/-- **What an accepted list establishes**: every part for its own alternative, and for the query what they have in common. -/
structure Right (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (xs : List Part) : Prop where
  all : xs.length = (lines e).length
  each : ∀ (w : Nat) (p : List Bool × Tm Γ a), (lines e)[w]? = some p → ∃ x, xs[w]? = some x ∧ x.Right ρ p.2 v
  query : (joined xs).Means ρ e v

/-- **It is right**, whatever made the trees. -/
theorem parts_ok {ts : List (Bool × Tree)} {xs : List Part} (h : explainParts ρ e v ts = .ok xs) : Right ρ e v xs := by
  obtain ⟨hl, hr⟩ := explainFrom_ok h
  refine ⟨hl, hr, fun ht hm hm' ho hd => ?_⟩
  obtain ⟨p, hp, hd⟩ := (lines_iff e _).mp hd
  obtain ⟨w, hw⟩ := List.getElem?_of_mem hp
  obtain ⟨x, hx, hr⟩ := hr w p hw
  exact hr.means ht hm hm' (joined_iff.mp ho x (List.mem_of_getElem? hx)) hd

/-! ## A request for any result -/

/-- One tree of guards for each alternative. -/
def explainNoneFrom (ρ : Env Γ) : Nat → List (List Bool × Tm Γ a) → List Tree → Except Miss (List Nothing)
  | _, [], [] => .ok []
  | i, p :: ps, t :: ts => match explainAll ρ p.2 t with
    | none => .error (.refused i .wrong)
    | some x => match explainNoneFrom ρ (i + 1) ps ts with
      | .ok xs => .ok (x :: xs)
      | .error m => .error m
  | _, _, _ => .error .count

def explainNone (ρ : Env Γ) (e : Tm Γ a) (ts : List Tree) : Except Miss (List Nothing) := explainNoneFrom ρ 0 (lines e) ts

theorem explainNoneFrom_ok : ∀ {i : Nat} {ps : List (List Bool × Tm Γ a)} {ts : List Tree} {xs : List Nothing}, explainNoneFrom ρ i ps ts = .ok xs →
    xs.length = ps.length ∧ ∀ (w : Nat) (p : List Bool × Tm Γ a), ps[w]? = some p → ∃ x, xs[w]? = some x ∧ x.Right ρ p.2
  | _, [], [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | i, p :: ps, t :: ts, xs, h => by
    unfold explainNoneFrom at h
    split at h; · cases h
    next x h1 =>
    split at h
    · next ys h2 =>
      cases h
      obtain ⟨hl, hr⟩ := explainNoneFrom_ok h2
      refine ⟨congrArg (· + 1) hl, fun w q hq => ?_⟩
      cases w with
      | zero => cases hq; exact ⟨x, rfl, explainAll_ok h1⟩
      | succ w => exact hr w q hq
    · cases h
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by cases h

/-- What is established where every alternative is without a result. -/
structure NoneRight (ρ : Env Γ) (e : Tm Γ a) (xs : List Nothing) : Prop where
  all : xs.length = (lines e).length
  each : ∀ (w : Nat) (p : List Bool × Tm Γ a), (lines e)[w]? = some p → ∃ x, xs[w]? = some x ∧ x.Right ρ p.2
  query : Excl ρ e

theorem none_ok {ts : List Tree} {xs : List Nothing} (h : explainNone ρ e ts = .ok xs) : NoneRight ρ e xs := by
  obtain ⟨hl, hr⟩ := explainNoneFrom_ok h
  refine ⟨hl, hr, fun v hv hd => ?_⟩
  obtain ⟨p, hp, hd⟩ := (lines_iff e _).mp hd
  obtain ⟨w, hw⟩ := List.getElem?_of_mem hp
  obtain ⟨x, _, hr⟩ := hr w p hw
  exact hr.original v hv hd

/-! ## The trees, from the table's evidence -/

/-- The unknowns, the guards' rows and the value's rows of each alternative. -/
def rowsOf (ρ : Env Γ) (e : Tm Γ a) (v? : Option (Val a)) : List (Nat × List Con × List Con) :=
  (lines e).map fun p => let s := system (numIx ρ) 0 p.2; (s.1, s.2, (v?.map (valueCons ρ p.2)).getD [])

/-- The edges that the table's cycles count (`Diff.guardEdges`), from the rows. -/
def edgesOf (n : Nat) (gs : List Con) : List Diff.Edge := let o := List.replicate n 0; Diff.edges n gs ++ Diff.lowered gs o ++ Diff.extra gs o

theorem edgesOf_eq : Diff.guardEdges ρ e = edgesOf (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 := rfl

/-- **A cycle of guards as they are written is one sum**: each guard as often as the walk uses it. A guard that was divided or had numbers put in isn't one. -/
def cycleTree (n : Nat) (gs : List Con) (is : List Nat) : Except Why Tree :=
  let walk := Diff.walkEdges (edgesOf n gs) is
  if walk.all fun e => e.origin matches .guard _ || e.origin matches .natural then
    let edges := gs.map Diff.edge?
    let x : Leaf := ⟨edges.zipIdx.map fun (e, i) => if e.isSome && edges.idxOf e == i then walk.countP (some · == e) else 0, []⟩
    if leafOk n gs [] x then .ok (.leaf x) else .error .cycle
  else .error .cycle

/-- **A value that the result can't have, whatever its unknowns are**: one row of the value contradicts itself. -/
def outsideTree (n : Nat) (guards value : List Con) : Except Why Tree :=
  let rows (l u : Int) : Leaf := ⟨guards.map (fun _ => 0) ++ [l, u], []⟩
  match [rows 1 0, rows 0 1].find? (leafOk n (guards ++ value) []) with
  | some x => .ok (.leaf x)
  | none => .error .otherRule

/-- **A clash with the number in place**: the climb of step M177, but with the value's rows before the guards'. The table puts the value in before it looks at a guard. Two guards that push each other up without an end would never let the climb come to the value. -/
def clashTree (n : Nat) (guards value : List Con) : Except Why Tree :=
  if value.isEmpty then .error .value else
  let rows := (guards ++ value).zipIdx
  let first := rows.drop guards.length ++ rows.take guards.length
  match climb rows.length (first.filter fun r => oneNeg r.1.cs) fuel (List.replicate n 0) with
  | some ((x, some (c, i)), w) => .ok ((w (leafAt rows.length i c x []) []).prune 0)
  | _ => .error .malformed

/-- **The tree of one alternative's evidence**, and whether it is about the value. -/
def adaptPart (n : Nat) (guards value : List Con) : LineCert → Except Why (Bool × Tree)
  | .guardsCycle _ is => (cycleTree n guards is).map (false, ·)
  | .valueClash .. | .valueGuard => (clashTree n guards value).map (true, ·)
  | .outsideImage => (outsideTree n guards value).map (true, ·)
  | c => adapt n guards value (.inr c.cert)

end Request

end Cleap.Bridge.M191Parts
