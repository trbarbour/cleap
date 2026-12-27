import Cleap.Bridge.REP13Rename
import Cleap.Bridge.REP77Source

/-!
# Cleap.Bridge.REP97Move: a typed count at another place (step REP97, an experiment)

doc/TASK-LEAN-AFTER-976.md, "REP97"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP97.md. The unknowns of step REP77 are
called `[0]`, `[1]` and so on, as at the root of the supply. A query that starts elsewhere has the same names with a path behind
them. This module moves every name of a term, a world and a search in the same way.

* `mv f`: an ID with its name moved by `f`. An argument stays an argument. `mvM`, `mvL`, `mvW` move paths, terms and worlds.
* **`extend`**: any injective `f` agrees with one of step REP13's bijections on the names in use. So their theorems about paths
  apply, although `p ↦ p ++ s` isn't a bijection (`not_onto`).
* **`lookup_mv`, `root_mv`, `size_mv`**: an entry of a path, an entry of the world and the number of assignments stay.
* **`count_mv`**: for every term, injective `f`, fuel and budget the client of step REP69 returns the same numbers, flags, nodes
  and costs, and the same answers with moved names.
* `Src.termAt s`, `worldAt s`, `countedAt s`: the client of step REP77 for the place `s`. **`countedAt_exact`**: its exact counts
  are those of the source. **`lift_probe`**: `Src.lift` calls every guard by the root, wherever its unknowns are. That is its only
  operation for the root alone, and the search doesn't read the name of a guard.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP97

open KicsLean Cleap.REP24 Cleap.REP51 Cleap.REP59 Cleap.REP69 Cleap.REP77
open Cleap.REP13 (Renaming ren renD renE renM renCheck swap swap_fixes ren_inj)
open Cleap.REP31 (bit)
open Cleap.REP41 (Ty Kind)

/-! ## Moving names -/

section Move

variable (f : Supply → Supply)

def mv : ID → ID
  | .prog p => .prog (f p)
  | .arg t i => .arg t (mv i)

def mvD : Decision → Decision
  | .ctor k a => .ctor k a
  | .alias j => .alias (mv f j)

/-- A path, or the bindings of a guard. -/
def mvM (D : List (ID × Decision)) : List (ID × Decision) := D.map fun e => (mv f e.1, mvD f e.2)

def mvC : Constraint → Constraint
  | .bind bs => .bind (mvM f bs)
  | .atom a => .atom ⟨a.terms.map fun e => (mv f e.1, e.2), a.const, a.rel⟩

/-- **Every name of a term**: choices, unknowns, guards and bindings. -/
def mvL : Bool.L → Bool.L
  | .false => .false
  | .true => .true
  | .choice i ars alts => .choice (mv f i) ars fun k => mvL (alts k)
  | .fail => .fail
  | .hole i => .hole (mv f i)
  | .guard g c x => .guard (mv f g) (mvC f c) (mvL x)
  | .cut => .cut

def mvW (W : REP51.World) : REP51.World := W.map fun e => (f e.1, e.2)

def mvAnswer (a : Answer Bool.L) : Answer Bool.L := ⟨mvL f a.value, mvM f a.map⟩
def mvResult (r : Result Bool.L) : Result Bool.L := { r with answers := r.answers.map (mvAnswer f) }

/-- **A client's result with moved names.** Every number stays. -/
def mvCount (c : Count) : Count := { c with reply := mvResult f c.reply }

def mvP : Probe Bool.L → Probe Bool.L
  | .value v => .value (mvL f v)
  | .need i ars => .need (mv f i) ars
  | .assume i D => .assume (mv f i) (mvM f D)
  | .fail => .fail
  | .cut => .cut

end Move

/-- The move is injective on names. -/
def Inj (f : Supply → Supply) : Prop := ∀ p q, f p = f q → p = q

variable {f : Supply → Supply}

theorem mv_inj (hf : Inj f) : ∀ {i j : ID}, mv f i = mv f j → i = j
  | .prog _, .prog _, h => congrArg _ (hf _ _ (ID.prog.inj h))
  | .arg t i, .arg u j, h => by
    obtain ⟨rfl, h'⟩ := ID.arg.inj (show ID.arg t (mv f i) = .arg u (mv f j) from h)
    exact congrArg _ (mv_inj hf h')
  | .prog _, .arg _ _, h | .arg _ _, .prog _, h => nomatch h

/-! ## A bijection for the names in use -/

/-- **Finitely many names are moved by a bijection**, put together from swaps. -/
theorem extend (hf : Inj f) : ∀ l : List Supply, ∃ ρ : Renaming, ∀ p ∈ l, ρ.to p = f p
  | [] => ⟨.id, fun _ h => absurd h List.not_mem_nil⟩
  | q :: l => by
    obtain ⟨ρ, h⟩ := extend hf l
    refine ⟨ρ.trans (swap (ρ.to q) (f q)), fun p hp => ?_⟩
    show (swap (ρ.to q) (f q)).to (ρ.to p) = f p
    by_cases e : p = q
    · subst e; exact ite_eq_left rfl
    · have hp := h p ((List.mem_cons.mp hp).resolve_left e)
      exact (swap_fixes (fun h' => e (ρ.inj h')) fun h' => e (hf _ _ (hp.symm.trans h'))).trans hp

/-- The names in a path. -/
def names (D : List (ID × Decision)) : List Supply := D.flatMap fun e => e.1.root :: match e.2 with
  | .ctor .. => []
  | .alias j => [j.root]

theorem ren_mv {ρ : Renaming} : ∀ {i : ID}, ρ.to i.root = f i.root → ren ρ i = mv f i
  | .prog _, h => congrArg ID.prog h
  | .arg t i, h => congrArg (ID.arg t) (ren_mv (i := i) h)

theorem renM_mv {ρ : Renaming} {D : List (ID × Decision)} (h : ∀ p ∈ names D, ρ.to p = f p) : renM ρ D = mvM f D := by
  refine List.map_congr_left fun e he => ?_
  have h : ∀ p ∈ e.1.root :: (match e.2 with | .ctor .. => [] | .alias j => [j.root]), ρ.to p = f p :=
    fun p hp => h p (List.mem_flatMap.mpr ⟨e, he, hp⟩)
  obtain ⟨i, d⟩ := e
  refine Prod.ext (ren_mv (h _ List.mem_cons_self)) ?_
  cases d with
  | ctor => rfl
  | alias j => exact congrArg Decision.alias (ren_mv (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-! ## Lookups -/

/-- **An entry of a path stays**, under its moved name. -/
theorem lookup_mv (hf : Inj f) (i : ID) : ∀ D : DecisionMap, DecisionMap.lookup (mvM f D) (mv f i) = (D.lookup i).map (mvD f)
  | [] => rfl
  | (j, d) :: D => by
    show List.lookup _ ((mv f j, mvD f d) :: mvM f D) = _
    have e : (mv f i == mv f j) = (i == j) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨mv_inj hf, congrArg _⟩
    simp only [DecisionMap.lookup, List.lookup, e]
    split
    · rfl
    · exact lookup_mv hf i D

/-- **An entry of the world stays.** -/
theorem root_mv (hf : Inj f) (p : Supply) : ∀ W : REP51.World, root (mvW f W) (f p) = root W p
  | [] => rfl
  | (q, t) :: W => by
    show (if f p = f q then some t else root (mvW f W) (f p)) = if p = q then some t else root W p
    rw [root_mv hf p W]
    by_cases h : p = q
    · rw [ite_eq_left h, ite_eq_left (congrArg f h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hf _ _ h')]

/-- **A name that nothing is moved to isn't in the moved world.** -/
theorem root_stale {q : Supply} (h : ∀ p, f p ≠ q) : ∀ W : REP51.World, root (mvW f W) q = none
  | [] => rfl
  | (p, _) :: W => (ite_eq_right fun e => h p e.symm).trans (root_stale h W)

theorem typeAt_mv (hf : Inj f) (W : REP51.World) (D : DecisionMap) : ∀ i, typeAt (mvW f W) (mvM f D) (mv f i) = typeAt W D i
  | .prog p => root_mv hf p W
  | .arg q i => by
    show (match typeAt (mvW f W) (mvM f D) (mv f i), DecisionMap.lookup (mvM f D) (mv f i) with
      | some t, some (.ctor k _) => (altAt (alts t) k).bind (fieldAt · q)
      | _, _ => none) = match typeAt W D i, D.lookup i with
      | some t, some (.ctor k _) => (altAt (alts t) k).bind (fieldAt · q)
      | _, _ => none
    rw [typeAt_mv hf W D i, lookup_mv hf]
    cases typeAt W D i <;> cases D.lookup i with
      | none => rfl
      | some d => cases d <;> rfl

/-- Names stay apart. -/
theorem nodup_mv (hf : Inj f) {W : REP51.World} (h : (W.map Prod.fst).Nodup) : ((mvW f W).map Prod.fst).Nodup := by
  unfold mvW
  rw [List.map_map]
  exact List.pairwise_map.mpr ((List.pairwise_map.mp h).imp fun h e => h (hf _ _ e))

/-! ## Weights -/

def mvLoc (f : Supply → Supply) : {k : Kind} → Loc k → Loc k
  | .type, i => mv f i
  | .alts, (i, k) => (mv f i, k)
  | .fields, (i, k) => (mv f i, k)

theorem leavesAt_mv (hf : Inj f) (D : DecisionMap) : ∀ {k : Kind} (t : Ty k) (l : Loc k),
    leavesAt (mvM f D) t (mvLoc f l) = (leavesAt D t l).map fun e => (mv f e.1, e.2)
  | _, .data cs, i => by
    suffices h : ∀ i : ID, (match DecisionMap.lookup (mvM f D) (mv f i) with
        | none => [(mv f i, Ty.data cs)]
        | some (.alias _) => []
        | some (.ctor k _) => leavesAt (mvM f D) cs (mv f i, k)) = (match D.lookup i with
        | none => [(i, Ty.data cs)]
        | some (.alias _) => []
        | some (.ctor k _) => leavesAt D cs (i, k)).map fun e : ID × Ty .type => (mv f e.1, e.2) from h i
    intro i
    rw [lookup_mv hf]
    cases D.lookup i with
    | none => rfl
    | some d => cases d with
      | alias => rfl
      | ctor k a => exact leavesAt_mv hf D cs (i, k)
  | _, .none, _ => rfl
  | _, .alt fs _, (i, 0) => leavesAt_mv hf D fs (i, 0)
  | _, .alt _ cs, (i, k + 1) => leavesAt_mv hf D cs (i, k)
  | _, .nil, _ => rfl
  | _, .field t fs, (i, q) => by
    show leavesAt (mvM f D) t (.arg q (mv f i)) ++ leavesAt (mvM f D) fs (mv f i, q + 1) =
      (leavesAt D t (.arg q i) ++ leavesAt D fs (i, q + 1)).map _
    rw [List.map_append]
    exact congr (congrArg _ (leavesAt_mv hf D t (.arg q i))) (leavesAt_mv hf D fs (i, q + 1))

/-- **A path stands for as many assignments as before.** -/
theorem size_mv (hf : Inj f) (W : REP51.World) (D : DecisionMap) : REP51.size (mvW f W) (mvM f D) = REP51.size W D := by
  have : leaves (mvM f D) (mvW f W) = (leaves D W).map fun e => (mv f e.1, e.2) := by
    induction W with
    | nil => rfl
    | cons e W ih =>
      show leavesAt (mvM f D) e.2 (.prog (f e.1)) ++ leaves (mvM f D) (mvW f W) =
        (leavesAt D e.2 (.prog e.1) ++ leaves D W).map _
      rw [List.map_append, ih]
      exact congrArg (· ++ _) (leavesAt_mv hf D e.2 (.prog e.1))
  unfold REP51.size types
  rw [this, List.map_map]; rfl

theorem plus {a b c d : Nat} (h : a = b) (h' : c = d) : a + c = b + d := by rw [h, h']

theorem looksAt_mv (hf : Inj f) (D : DecisionMap) : ∀ {k : Kind} (t : Ty k) (l : Loc k),
    looksAt (mvM f D) t (mvLoc f l) = looksAt D t l
  | _, .data cs, i => by
    suffices h : ∀ i : ID, 1 + (match DecisionMap.lookup (mvM f D) (mv f i) with
        | none => 0
        | some (.alias _) => 0
        | some (.ctor k _) => looksAt (mvM f D) cs (mv f i, k)) = 1 + (match D.lookup i with
        | none => 0
        | some (.alias _) => 0
        | some (.ctor k _) => looksAt D cs (i, k)) from h i
    intro i
    rw [lookup_mv hf]
    cases D.lookup i with
    | none => rfl
    | some d => cases d with
      | alias => rfl
      | ctor k a => exact congrArg (1 + ·) (looksAt_mv hf D cs (i, k))
  | _, .none, _ => rfl
  | _, .alt fs _, (i, 0) => looksAt_mv hf D fs (i, 0)
  | _, .alt _ cs, (i, k + 1) => looksAt_mv hf D cs (i, k)
  | _, .nil, _ => rfl
  | _, .field t fs, (i, q) => plus (looksAt_mv hf D t (.arg q i)) (looksAt_mv hf D fs (i, q + 1))

theorem looks_mv (hf : Inj f) (D : DecisionMap) : ∀ W : REP51.World, looks (mvM f D) (mvW f W) = looks D W
  | [] => rfl
  | (p, t) :: W => plus (looksAt_mv hf D t (.prog p)) (looks_mv hf D W)

/-! ## The search -/

theorem canon_mv (hf : Inj f) (D : DecisionMap) (i : ID) : DecisionMap.canon (mvM f D) (mv f i) = mv f (D.canon i) := by
  obtain ⟨ρ, h⟩ := extend hf (i.root :: (D.canon i).root :: names D)
  rw [← renM_mv fun p hp => h p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)), ← ren_mv (h _ List.mem_cons_self),
    ← ren_mv (h _ (List.mem_cons_of_mem _ List.mem_cons_self))]
  exact REP13.canon_ren D i

theorem check_mv (hf : Inj f) (D : DecisionMap) (bs : Binds) :
    checkConstraint (mvM f D) (.bind (mvM f bs)) = match checkConstraint D (.bind bs) with
      | .missing i D' => .missing (mv f i) (mvM f D')
      | c => c := by
  obtain ⟨ρ, h⟩ := extend hf (names D ++ names bs ++ match checkConstraint D (.bind bs) with
    | .missing i D' => i.root :: names D'
    | _ => [])
  rw [← renM_mv fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp)),
    ← renM_mv (D := bs) fun p hp => h p (List.mem_append_left _ (List.mem_append_right _ hp)), REP13.check_ren]
  cases e : checkConstraint D (.bind bs) with
  | missing i D' =>
    rw [e] at h
    have h := fun p hp => h p (List.mem_append_right _ hp)
    exact congr (congrArg Check.missing (ren_mv (h _ List.mem_cons_self))) (renM_mv fun p hp => h p (List.mem_cons_of_mem _ hp))
  | _ => rfl

theorem probe_mv (hf : Inj f) (D : DecisionMap) (t : Bool.L) : Bool.L.probe (mvM f D) (mvL f t) = mvP f (Bool.L.probe D t) := by
  induction t with
  | false | true | fail | cut => rfl
  | choice i ars alts ih =>
    simp only [mvL, Bool.L.probe, canon_mv hf, lookup_mv hf]
    cases D.lookup (D.canon i) with
    | none => rfl
    | some d =>
      have hp : (mvD f d).pick ars = d.pick ars := by cases d <;> rfl
      simp only [Option.map_some, hp]
      cases d.pick ars with
      | none => rfl
      | some k => exact ih k
  | hole i =>
    simp only [mvL, Bool.L.probe, Bool.L.resolve, canon_mv hf, lookup_mv hf]
    cases D.lookup (D.canon i) with
    | none => rfl
    | some d => cases d with
      | alias => rfl
      | ctor k a => match k, a with
        | 0, 0 | 1, 0 | 0, _ + 1 | 1, _ + 1 | _ + 2, _ => rfl
  | guard g c x ih =>
    simp only [mvL, Bool.L.probe]
    cases c with
    | atom => rfl
    | bind bs =>
      show (match checkConstraint (mvM f D) (.bind (mvM f bs)) with
        | .ok => Bool.L.probe (mvM f D) (mvL f x)
        | .bad => .fail
        | .atom => .cut
        | .missing j D' => .assume j D') = _
      rw [check_mv hf]
      cases checkConstraint D (.bind bs) with
      | ok => exact ih
      | _ => rfl

theorem visit_mv (hf : Inj f) (t : Bool.L) (D : DecisionMap) (r : Result Bool.L) :
    visit (mvL f t) (mvM f D) (mvResult f r) = ((visit t D r).1.map (mvM f), mvResult f (visit t D r).2) := by
  have p : Normalize.probe (mvM f D) (mvL f t) = mvP f (Normalize.probe D t) := probe_mv hf D t
  have maps : ∀ (i : ID) (ars : List Nat) (k : Nat),
      branchMaps (mv f i) (mvM f D) k ars = (branchMaps i D k ars).map (mvM f) := by
    intro i ars
    induction ars with
    | nil => exact fun _ => rfl
    | cons a ars ih => exact fun k => congrArg (_ :: ·) (ih (k + 1))
  unfold visit
  rw [p]
  cases Normalize.probe D t with
  | need i ars => exact Prod.ext (maps i ars 0) rfl
  | _ => rfl

/-! ## The client -/

def mvQ (f : Supply → Supply) (l : List Weighed) : List Weighed := l.map fun x => (x.1, mvM f x.2)
def mvState (f : Supply → Supply) (s : State) : State :=
  { s with front := mvQ f s.front, back := mvQ f s.back, raw := mvResult f s.raw }

theorem weigh_mv (hf : Inj f) (W : REP51.World) (l : List DecisionMap) :
    (l.map (mvM f)).map (weigh (mvW f W)) = mvQ f (l.map (weigh W)) := by
  unfold mvQ
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun D _ => Prod.ext (size_mv hf W D) rfl

theorem move_mv (hf : Inj f) (W : REP51.World) (t : Bool.L) (s : State) (x : Weighed) (front back : List Weighed) :
    (mvState f s).move (mvW f W) (mvL f t) (x.1, mvM f x.2) (mvQ f front) (mvQ f back) =
      mvState f (s.move W t x front back) := by
  have hv := visit_mv hf t x.2 s.raw
  have h₁ : (mvQ f ((visit t x.2 s.raw).1.map (weigh W))).map Prod.fst = ((visit t x.2 s.raw).1.map (weigh W)).map Prod.fst := by
    unfold mvQ; rw [List.map_map]; rfl
  have h₂ : ((visit t x.2 s.raw).1.map (mvM f)).map (looks · (mvW f W)) = (visit t x.2 s.raw).1.map (looks · W) := by
    rw [List.map_map]; exact List.map_congr_left fun D _ => looks_mv hf D W
  unfold State.move
  simp only [show (mvState f s).raw = mvResult f s.raw from rfl, hv, weigh_mv hf, h₁, h₂, List.length_map]
  unfold mvState
  simp only [mvQ, List.map_append, List.map_reverse]

theorem go_mv (hf : Inj f) (W : REP51.World) (t : Bool.L) : ∀ (b : Nat) (s : State),
    go (mvW f W) (mvL f t) b (mvState f s) = mvState f (go W t b s)
  | 0, _ => rfl
  | b + 1, s => by
    rw [go, go]
    show (if s.wait = 0 then _ else _) = _
    by_cases hw : s.wait = 0
    · rw [ite_eq_left hw, ite_eq_left hw]
    · rw [ite_eq_right hw, ite_eq_right hw]
      show (match mvQ f s.front with
        | x :: front => _
        | [] => match (mvQ f s.back).reverse with
          | [] => mvState f s
          | x :: front => _) = _
      cases s.front with
      | cons x front => exact (congrArg (go _ _ b) (move_mv hf W t s x front s.back)).trans (go_mv hf W t b _)
      | nil =>
        rw [show (mvQ f s.back).reverse = mvQ f s.back.reverse from List.map_reverse.symm]
        dsimp only [mvQ, List.map_nil]
        cases s.back.reverse with
        | nil => rfl
        | cons x front => exact (congrArg (go _ _ b) (move_mv hf W t s x front [])).trans (go_mv hf W t b _)

theorem shares_mv (hf : Inj f) (W : REP51.World) {g g' : Answer Bool.L → Bool} (hg : ∀ a, g' (mvAnswer f a) = g a) (v : Bool)
    (l : List (Answer Bool.L)) :
    REP51.shares (mvW f W) (occurrences g' v (l.map (mvAnswer f))) = REP51.shares W (occurrences g v l) := by
  unfold REP51.shares occurrences
  rw [List.filter_map, List.map_map, show (fun a => decide (g' a = v)) ∘ mvAnswer f = fun a => decide (g a = v) from
    funext fun a => by show decide (g' (mvAnswer f a) = v) = _; rw [hg]]
  exact congrArg List.sum (List.map_congr_left fun a _ => size_mv hf W a.map)

/-- **The client doesn't see which names the unknowns have.** Every injective move of all names, any term, fuel and budget. -/
theorem count_mv (hf : Inj f) (W : REP51.World) {g g' : Answer Bool.L → Bool} (hg : ∀ a, g' (mvAnswer f a) = g a)
    {P Q : Program Bool.L} {n : Nat} (h : Q n Supply.root = mvL f (P n Supply.root)) (budget : Nat) :
    count (mvW f W) g' Q n budget = mvCount f (count W g P n budget) := by
  have hs : start (mvW f W) = mvState f (start W) := by
    unfold start mvState mvQ weigh
    simp only [List.map_cons, List.map_nil]
    rw [show REP51.size (mvW f W) [] = REP51.size W [] from size_mv hf W [],
      show looks [] (mvW f W) = looks [] W from looks_mv hf [] W]; rfl
  have hr : ∀ s : State, (mvState f s).reply = mvResult f s.reply := fun s => by
    unfold State.reply
    rw [show (mvState f s).queue.isEmpty = s.queue.isEmpty by
      unfold State.queue mvState mvQ
      rw [← List.map_reverse, ← List.map_append]
      cases s.front ++ s.back.reverse <;> rfl]
    split <;> rfl
  have ha : (State.reply (mvState f (go W (P n Supply.root) budget (start W)))).answers.reverse =
      (State.reply (go W (P n Supply.root) budget (start W))).answers.reverse.map (mvAnswer f) := by
    rw [hr]; exact List.map_reverse.symm
  unfold count
  rw [h, hs, go_mv hf]
  dsimp only
  rw [ha]
  simp only [shares_mv hf W hg, hr]
  rfl

theorem bit_mv (a : Answer Bool.L) : bit (mvAnswer f a) = bit a := by
  obtain ⟨v, D⟩ := a
  cases v <;> rfl

/-! ## A source of step REP77 at a place -/

/-- **The same path behind every name.** -/
def behind (s p : Supply) : Supply := p ++ s

theorem behind_inj (s : Supply) : Inj (behind s) := fun _ _ => List.append_cancel_right

theorem behind_nil : behind [] = id := funext List.append_nil

/-- **It isn't a bijection**, except for the empty path: the root is nobody's image. -/
theorem not_onto {s : Supply} (hs : s ≠ []) (ρ : Renaming) : ρ.to ≠ behind s := fun h => by
  have := (congrFun h (ρ.inv [])).symm.trans (ρ.right [])
  exact hs (List.append_eq_nil_iff.mp this).2

/-- Moves add up: first to `s`, and then `t` behind it. -/
theorem behind_append (s t p : Supply) : behind t (behind s p) = behind (s ++ t) p := List.append_assoc p s t

def worldAt (s : Supply) (Γ : Ctx) : REP51.World := mvW (behind s) (world 0 Γ)

section Source

variable {Γ : Ctx} (p : Src Γ none) (s : Supply)

/-- The text's term with all names moved, and its program. -/
def _root_.Cleap.REP77.Src.termAt : Bool.L := mvL (behind s) p.term
def _root_.Cleap.REP77.Src.programAt : Program Bool.L := fun _ _ => p.termAt s

/-- **The only operation of `Src.lift` that is for the root alone** is the name of its guards. It translates names by the places
that it is given, and calls each guard by the root. No probe reads that, so the text at the moved places does the same. -/
theorem lift_probe {f : Supply → Supply} : ∀ {Γ : Ctx} {g : Option (Ty .alts)} (p : Src Γ g) (L : Locs Γ),
    match g, p.lift L, p.lift (fun x => mv f (L x)) with
    | none, t, t' => ∀ D, Bool.L.probe D (mvL f t) = Bool.L.probe D t'
    | some _, t, t' => ∀ i k D, Bool.L.probe D (mvL f (t i k)) = Bool.L.probe D (t' (mv f i) k)
  | _, _, .ret false, _ => fun _ => rfl
  | _, _, .ret true, _ => fun _ => rfl
  | _, _, .fail, _ => fun _ => rfl
  | _, _, .same x y p, L => fun D => by
    show Bool.L.probe D (.guard _ (.bind [(mv f (L x), .alias (mv f (L y)))]) (mvL f (p.lift L))) =
      Bool.L.probe D (.guard _ (.bind [(mv f (L x), .alias (mv f (L y)))]) (p.lift fun x => mv f (L x)))
    simp only [Bool.L.probe, lift_probe p L D]
  | _, _, .case (cs := cs) x arms, L => fun D => by
    show Bool.L.probe D (.choice (mv f (L x)) (arities cs) fun k => mvL f (arms.lift L (L x) k)) =
      Bool.L.probe D (.choice (mv f (L x)) (arities cs) (arms.lift (fun x => mv f (L x)) (mv f (L x))))
    simp only [Bool.L.probe, lift_probe arms L (L x) _ D]
  | _, _, .done, _ => fun _ _ _ => rfl
  | _, _, .arm (fs := fs) p arms, L => fun i k D => match k with
    | 0 => by
      have e : ∀ {k : Kind} (fs : Ty k) (q : Nat) {Γ : Ctx} (L : Locs Γ) {t : Ty .type} (x : REP41.Var (inside fs Γ) t),
          mv f (below i fs q L x) = below (mv f i) fs q (fun x => mv f (L x)) x := by
        intro k fs
        induction fs with
        | field t fs _ ih => exact fun q Γ L _ x => match (x : REP41.Var (t :: inside fs Γ) _) with
          | .z => rfl
          | .s x => ih (q + 1) L x
        | _ => exact fun _ _ _ _ _ => rfl
      have h := lift_probe (f := f) p (below i fs 0 L) D
      rw [show (fun {t} (x : REP41.Var (inside fs _) t) => mv f (below i fs 0 L x)) =
        @below (mv f i) _ fs 0 _ (fun x => mv f (L x)) from funext fun _ => funext fun x => e fs 0 L x] at h
      exact h
    | k + 1 => lift_probe arms L i k D

/-- **The count at a place is the count at the root**: every number, flag and answer, up to the names. -/
theorem count_at (budget : Nat) :
    count (worldAt s Γ) bit (p.programAt s) 0 budget = mvCount (behind s) (count (world 0 Γ) bit p.program 0 budget) :=
  count_mv (behind_inj s) _ bit_mv rfl budget

/-- The first difference between two lists of unknowns. For `world 0 Γ` it is the check of step REP77. -/
def compare (V W : REP51.World) : Option Fault :=
  match V.find? fun e => !W.contains e with
  | some (p, t) => some (.missing p t)
  | none => match W.find? fun e => !V.contains e with
    | some (p, t) => some (.extra p t)
    | none => if W = V then none else some .order

theorem compare_root (W : REP51.World) : audit p W = compare (world 0 Γ) W := rfl

theorem compare_none {V W : REP51.World} (h : compare V W = none) : W = V := by
  unfold compare at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · next e => exact e
      · cases h

/-- **The client for a place.** The world is compared with that of the text at `s`. -/
def countedAt (W : REP51.World) (budget : Nat) : Except Fault Count :=
  match compare (worldAt s Γ) W with
  | some e => .error e
  | none => .ok (count W bit (p.programAt s) 0 budget)

theorem countedAt_ok {W : REP51.World} {budget : Nat} {c : Count} (h : countedAt p s W budget = .ok c) :
    W = worldAt s Γ ∧ c = mvCount (behind s) (count (world 0 Γ) bit p.program 0 budget) := by
  unfold countedAt at h
  split at h
  · cases h
  · next e =>
    cases compare_none e
    cases h; exact ⟨rfl, count_at p s budget⟩

/-- **An exact count at any place is that of the source.** No premise is left. -/
theorem countedAt_exact {W : REP51.World} {budget : Nat} {c : Count} (h : countedAt p s W budget = .ok c)
    (he : c.exact = true) (v : Bool) : c.low v = p.ways v := by
  obtain ⟨-, rfl⟩ := countedAt_ok p s h
  have ha : audit p (world 0 Γ) = none := (audit_iff p _).mpr rfl
  exact (counted_exact p (c := count (world 0 Γ) bit p.program 0 budget) (by unfold counted; rw [ha]) he v).1

/-- A name that doesn't end in `s` is refused, whatever its type and the budget. -/
theorem stale_refused {W : REP51.World} {q : Supply} {t : Ty .type} (hq : ∀ p, behind s p ≠ q) (hm : (q, t) ∈ W) (budget : Nat) :
    ∃ e, countedAt p s W budget = .error e := by
  cases h : countedAt p s W budget with
  | error e => exact ⟨e, rfl⟩
  | ok c =>
    obtain ⟨rfl, -⟩ := countedAt_ok p s h
    obtain ⟨e, _, he⟩ := List.mem_map.mp hm
    exact absurd (Prod.mk.inj he).1 (hq _)

end Source

/-! ## Next to other unknowns -/

/-- **When a moved world can stand next to an unrelated one**: no unknown of the other has a moved name. Moved names never collide
with each other. -/
theorem beside_nodup (hf : Inj f) {W U : REP51.World} (hW : (W.map Prod.fst).Nodup) :
    ((mvW f W ++ U).map Prod.fst).Nodup ↔ (U.map Prod.fst).Nodup ∧ ∀ e ∈ W, ∀ u ∈ U, f e.1 ≠ u.1 := by
  rw [List.map_append, List.nodup_append]
  constructor
  · exact fun h => ⟨h.2.1, fun e he u hu => h.2.2 _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _ (List.mem_map_of_mem hu)⟩
  · refine fun h => ⟨nodup_mv hf hW, h.1, fun a ha b hb => ?_⟩
    obtain ⟨_, hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    exact h.2 e he u hu

/-- Two sources at different places never collide. -/
theorem places_apart {s s' : Supply} (h : s ≠ s') (Γ Γ' : Ctx) : ((worldAt s Γ ++ worldAt s' Γ').map Prod.fst).Nodup := by
  refine (beside_nodup (behind_inj s) (world_nodup Γ 0)).mpr ⟨nodup_mv (behind_inj s') (world_nodup Γ' 0), fun e he u hu hh => ?_⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, _, hj⟩ := world_names Γ 0 e he
  obtain ⟨j', _, hj'⟩ := world_names Γ' 0 e' he'
  have hh : behind s e.1 = behind s' e'.1 := hh
  rw [hj, hj'] at hh
  exact h (List.cons.inj hh).2

end Cleap.REP97
