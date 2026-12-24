import Cleap.Bridge.REP10Exact

/-!
# Cleap.Bridge.REP13Rename: the search doesn't notice a renaming of roots (step REP13)

doc/TASK-LEAN-PARALLEL-478.md, "REP13". Nothing of the runtime changes: this module renames what the search is given and
proves what the search gives back.

A `Renaming` is a bijection of root paths, given with its inverse. The one that the brief asks for is `swap p q`, which
exchanges two roots and fixes every other. An ID keeps its argument suffix: `arg t (prog p)` becomes `arg t (prog q)`. A
renaming acts on maps (keys and alias targets), logs (keys and references), terms, typing contexts and valuations.

* **Meaning.** The renamed valuation satisfies the renamed branch exactly when the valuation satisfies the branch
  (`joint_ren`, `holds_ren`).
* **Steps.** Probing, preparing a post, deciding and visiting commute with the renaming, **as equations** and for every
  `N.L` term, good or not (`bprobe_ren`, `bdecide_ren`, `bvisit_ren`), and so does a round (`bbfs_ren`). This needs no
  freshness: a bijection that is applied to *everything* can't make names collide.
* **Two branches with different private names** are compared by `SameUpTo ρ b c`: rename `b`, then ask for REP10's
  `SameBranch`. A step keeps it, with the same `ρ` for every child, **if the waiting term is renamed as well**
  (`step_upTo`, `round_upTo`).
* **Freshness** enters when the term isn't renamed. Then it must be one that the renaming fixes (`renT_fixed`: every root
  that it mentions, now or later, is fixed), and then each waiting branch may even have a renaming of its own
  (`round_hidden`).
-/

namespace Cleap.REP13

open KicsLean KicsLean.DecisionMap
open Cleap.Tests.REP4Map (SameModels)
open Cleap.REP10

/-! ## Renamings -/

/-- A bijection of root paths. -/
structure Renaming where
  to : Path → Path
  inv : Path → Path
  left : ∀ r, inv (to r) = r
  right : ∀ r, to (inv r) = r

namespace Renaming

def id : Renaming := ⟨fun r => r, fun r => r, fun _ => rfl, fun _ => rfl⟩
def symm (ρ : Renaming) : Renaming := ⟨ρ.inv, ρ.to, ρ.right, ρ.left⟩
/-- First `ρ`, then `τ`. So a finite list of swaps is a renaming. -/
def trans (ρ τ : Renaming) : Renaming :=
  ⟨fun r => τ.to (ρ.to r), fun r => ρ.inv (τ.inv r), fun r => by rw [τ.left, ρ.left], fun r => by rw [ρ.right, τ.right]⟩

theorem inj (ρ : Renaming) {r s : Path} (h : ρ.to r = ρ.to s) : r = s := by rw [← ρ.left r, h, ρ.left]

/-- The renaming leaves this root alone. -/
def Fixes (ρ : Renaming) (r : Path) : Prop := ρ.to r = r

instance (ρ : Renaming) (r : Path) : Decidable (ρ.Fixes r) := inferInstanceAs (Decidable (_ = _))

theorem Fixes.symm {ρ : Renaming} {r : Path} (h : ρ.Fixes r) : ρ.symm.Fixes r := by
  show ρ.inv r = r; exact (congrArg ρ.inv h).symm.trans (ρ.left r)

end Renaming

def swapTo (p q r : Path) : Path := if r = p then q else if r = q then p else r

theorem swapTo_swapTo (p q r : Path) : swapTo p q (swapTo p q r) = r := by
  simp only [swapTo]
  by_cases h : r = p
  · subst h
    by_cases k : q = r
    · simp only [k, ite_true]
    · simp only [k, ite_true, ite_false]
  · by_cases k : r = q
    · subst k; simp only [h, ite_true, ite_false]
    · simp only [h, k, ite_false]

/-- **The finite swap**: it exchanges two roots, and it is its own inverse. -/
def swap (p q : Path) : Renaming := ⟨swapTo p q, swapTo p q, swapTo_swapTo p q, swapTo_swapTo p q⟩

/-- **Disjointness**: the swap fixes exactly the roots other than the two. So visible roots are fixed when neither private root
is visible, and a root made later is fixed when it is fresh for **both** sides. -/
theorem swap_fixes {p q r : Path} (h : r ≠ p) (k : r ≠ q) : (swap p q).Fixes r := by
  simp only [Renaming.Fixes, swap, swapTo, h, k, ite_false]
theorem swap_moves {p q : Path} (h : p ≠ q) : ¬ (swap p q).Fixes p ∧ ¬ (swap p q).Fixes q := by
  have k : q ≠ p := fun e => h e.symm
  simp only [Renaming.Fixes, swap, swapTo, k, ite_true, ite_false]
  exact ⟨fun e => e, h⟩

/-! ## What is renamed -/

variable (ρ : Renaming)

/-- The root is renamed, and the argument suffix is kept. -/
def ren : ID → ID
  | .prog p => .prog (ρ.to p)
  | .arg t i => .arg t (ren i)

def renD : Decision → Decision
  | .ctor k a => .ctor k a
  | .alias j => .alias (ren ρ j)

def renE (e : ID × Decision) : ID × Decision := (ren ρ e.1, renD ρ e.2)

/-- Keys and alias targets. For maps and for the bindings of a guard. -/
def renM (D : List (ID × Decision)) : List (ID × Decision) := D.map (renE ρ)

/-- The references of an atom. Coefficients and the constant stay. -/
def renA (a : LinAtom) : LinAtom := ⟨a.terms.map fun e => (ren ρ e.1, e.2), a.const, a.rel⟩

/-- Keys and references. -/
def renL (A : AtomLog) : AtomLog := A.map fun e => (ren ρ e.1, renA ρ e.2)

def renB (b : Branch) : Branch := ⟨renM ρ b.map, renL ρ b.log⟩

def renC : Constraint → Constraint
  | .bind bs => .bind (renM ρ bs)
  | .atom a => .atom (renA ρ a)

/-- **The pending term**: every choice, hole, guard key, binding and atom, under every alternative. -/
def renT : N.L → N.L
  | .zero => .zero
  | .succ x => .succ (renT x)
  | .choice i ars alts => .choice (ren ρ i) ars fun k => renT (alts k)
  | .fail => .fail
  | .hole i => .hole (ren ρ i)
  | .guard g c x => .guard (ren ρ g) (renC ρ c) (renT x)
  | .cut => .cut

/-- The typing context of the renamed roots. -/
def renS (S : TypingCtx) : TypingCtx := fun r => S (ρ.inv r)

/-- The valuation that reads a renamed ID where the old one was. -/
def renV (σ : Valuation) : Valuation := fun i => σ (ren ρ.symm i)

/-! ## There and back -/

@[simp] theorem ren_back : ∀ i, ren ρ.symm (ren ρ i) = i
  | .prog p => congrArg ID.prog (ρ.left p)
  | .arg t i => congrArg (ID.arg t) (ren_back i)

theorem ren_forth (i : ID) : ren ρ (ren ρ.symm i) = i := ren_back ρ.symm i

theorem ren_inj {i j : ID} : ren ρ i = ren ρ j ↔ i = j :=
  ⟨fun h => by rw [← ren_back ρ i, h, ren_back], fun h => h ▸ rfl⟩

@[simp] theorem root_ren : ∀ i : ID, (ren ρ i).root = ρ.to i.root
  | .prog _ => rfl
  | .arg _ i => root_ren i

theorem renE_back (e : ID × Decision) : renE ρ.symm (renE ρ e) = e := by
  obtain ⟨i, d⟩ := e
  cases d <;> simp only [renE, renD, ren_back]

theorem renM_back (D : List (ID × Decision)) : renM ρ.symm (renM ρ D) = D := by
  simp only [renM, List.map_map]
  exact (List.map_congr_left fun e _ => renE_back ρ e).trans (List.map_id _)

theorem renA_back (a : LinAtom) : renA ρ.symm (renA ρ a) = a := by
  obtain ⟨t, c, r⟩ := a
  simp only [renA, List.map_map]
  congr 1
  exact (List.map_congr_left fun e _ => by simp only [Function.comp, ren_back]; rfl).trans (List.map_id _)

theorem renL_back (A : AtomLog) : renL ρ.symm (renL ρ A) = A := by
  simp only [renL, List.map_map]
  exact (List.map_congr_left fun e _ => by simp only [Function.comp, ren_back, renA_back]; rfl).trans (List.map_id _)

/-- **The inverse on a branch.** -/
theorem renB_back (b : Branch) : renB ρ.symm (renB ρ b) = b := by simp only [renB, renM_back, renL_back]
theorem renB_forth (b : Branch) : renB ρ (renB ρ.symm b) = b := renB_back ρ.symm b

theorem renT_back : ∀ t : N.L, renT ρ.symm (renT ρ t) = t
  | .zero => rfl
  | .succ x => congrArg N.L.succ (renT_back x)
  | .choice i ars alts => by
    simp only [renT, ren_back]; exact congrArg _ (funext fun k => renT_back (alts k))
  | .fail => rfl
  | .hole i => by simp only [renT, ren_back]
  | .guard g c x => by
    cases c <;> simp only [renT, renC, ren_back, renM_back, renA_back, renT_back x]
  | .cut => rfl

/-! ## Meaning: valuations are reindexed -/

variable {ρ}

@[simp] theorem renV_ren (σ : Valuation) (i : ID) : renV ρ σ (ren ρ i) = σ i := by simp only [renV, ren_back]

theorem renV_back (σ : Valuation) : renV ρ.symm (renV ρ σ) = σ := funext fun i => renV_ren σ i

theorem coherent_ren {σ : Valuation} (h : Coherent σ) : Coherent (renV ρ σ) := fun i t l => h (ren ρ.symm i) t l

theorem holds_ren_decision (σ : Valuation) (i : ID) (d : Decision) :
    (renD ρ d).holds (renV ρ σ) (ren ρ i) = d.holds σ i := by
  cases d with
  | ctor k a => simp only [renD, Decision.holds, renV_ren]
  | alias j =>
    rw [Bool.eq_iff_iff]; simp only [renD, Decision.holds_alias_iff, renV_ren]

theorem sat_ren {σ : Valuation} {D : List (ID × Decision)} : (renV ρ σ ⊨ renM ρ D) ↔ (σ ⊨ D) := by
  simp only [Sat, renM, List.mem_map]
  constructor
  · intro h e m; have := h _ ⟨e, m, rfl⟩; rwa [renE, holds_ren_decision] at this
  · rintro h _ ⟨e, m, rfl⟩; rw [renE, holds_ren_decision]; exact h e m

theorem truth_ren (σ : Valuation) (a : LinAtom) : (renA ρ a).truth (renV ρ σ) = a.truth σ := by
  have sum : ∀ ts : List (ID × Int), LinAtom.sumRead (fun x => N.L.decode (renV ρ σ x)) (ts.map fun e => (ren ρ e.1, e.2)) =
      LinAtom.sumRead (fun x => N.L.decode (σ x)) ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons e ts ih => simp only [List.map_cons, LinAtom.sumRead, renV_ren, ih]
  simp only [LinAtom.truth, LinAtom.truthR, renA, sum]

theorem allTrue_ren {σ : Valuation} {A : AtomLog} : (renL ρ A).AllTrue (renV ρ σ) ↔ A.AllTrue σ := by
  simp only [AtomLog.AllTrue, renL, List.mem_map]
  constructor
  · intro h e m; have := h _ ⟨e, m, rfl⟩; rwa [truth_ren] at this
  · rintro h _ ⟨e, m, rfl⟩; rw [truth_ren]; exact h e m

/-- **Transport of joint satisfaction.** -/
theorem joint_ren {σ : Valuation} {b : Branch} : Joint (renV ρ σ) (renB ρ b) ↔ Joint σ b := and_congr sat_ren allTrue_ren

theorem typeCodeOf_ren (S : TypingCtx) : ∀ i, typeCodeOf (renS ρ S) (ren ρ i) = typeCodeOf S i
  | .prog p => by simp only [ren, typeCodeOf, renS, ρ.left]
  | .arg t i => by simp only [ren, typeCodeOf, typeCodeOf_ren S i]

/-- The same for the meaning that the search's theorems use, with the typing context renamed too. -/
theorem holds_ren {S : TypingCtx} {σ : Valuation} {b : Branch} : (renB ρ b).Holds (renS ρ S) (renV ρ σ) ↔ b.Holds S σ := by
  constructor
  · rintro ⟨c, w, s, t⟩
    refine ⟨renV_back (ρ := ρ) σ ▸ coherent_ren (ρ := ρ.symm) c, fun i s e => ?_, sat_ren.mp s, allTrue_ren.mp t⟩
    have := w (ren ρ i) s ((typeCodeOf_ren S i).trans e)
    rwa [renV_ren] at this
  · rintro ⟨c, w, s, t⟩
    refine ⟨coherent_ren c, fun i s e => ?_, sat_ren.mpr s, allTrue_ren.mpr t⟩
    exact w (ren ρ.symm i) s ((typeCodeOf_ren (ρ := ρ) S _).symm.trans (by rw [ren_forth]; exact e))

/-! ## The map's operations -/

section Map

variable (D : DecisionMap)

@[simp] theorem length_ren : (renM ρ D).length = D.length := List.length_map _

theorem beq_ren (i j : ID) : (ren ρ i == ren ρ j) = (i == j) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ren_inj]

theorem look_ren {β γ : Type} (f : β → γ) (i : ID) : ∀ L : List (ID × β),
    (L.map fun e => (ren ρ e.1, f e.2)).lookup (ren ρ i) = (L.lookup i).map f
  | [] => rfl
  | (j, d) :: L => by
    simp only [List.map_cons, List.lookup, beq_ren]
    split
    · rfl
    · exact look_ren f i L

@[simp] theorem lookup_ren (i : ID) : DecisionMap.lookup (renM ρ D) (ren ρ i) = (D.lookup i).map (renD ρ) := look_ren _ i D

theorem hasAlias_ren : DecisionMap.hasAlias (renM ρ D) = D.hasAlias := by
  simp only [DecisionMap.hasAlias, renM, List.any_map]
  congr 1; funext e; obtain ⟨i, d⟩ := e; cases d <;> rfl

theorem canonF_ren : ∀ f i, DecisionMap.canonF (renM ρ D) f (ren ρ i) = ren ρ (D.canonF f i)
  | 0, _ => rfl
  | f + 1, i => by
    have look : ∀ r, canonLook (renM ρ D) (canonF (renM ρ D) f) (ren ρ r) = ren ρ (D.canonLook (D.canonF f) r) := by
      intro r
      simp only [canonLook, lookup_ren]
      cases D.lookup r with
      | none => rfl
      | some d => cases d with
        | ctor _ _ => rfl
        | alias j => exact canonF_ren f j
    show canonStep (renM ρ D) (canonF (renM ρ D) f) (ren ρ i) = ren ρ (D.canonStep (D.canonF f) i)
    induction i with
    | prog p => exact look (.prog p)
    | arg t i ih => simp only [ren, canonStep, ih]; exact look (.arg t _)

/-- The representative is renamed: a bijection doesn't change which name a class is known by. -/
@[simp] theorem canon_ren (i : ID) : DecisionMap.canon (renM ρ D) (ren ρ i) = ren ρ (D.canon i) := by
  simp only [DecisionMap.canon, hasAlias_ren, length_ren, canonF_ren]
  split <;> rfl

@[simp] theorem decision_ren (i : ID) : DecisionMap.decision (renM ρ D) (ren ρ i) = (D.decision i).map (renD ρ) := by
  simp only [DecisionMap.decision, canon_ren, lookup_ren]

theorem occursF_ren (c : ID) : ∀ f j, DecisionMap.occursF (renM ρ D) (ren ρ c) f (ren ρ j) = D.occursF c f j
  | 0, _ => rfl
  | f + 1, j => by
    simp only [DecisionMap.occursF, canon_ren, lookup_ren, ren_inj]
    split
    · rfl
    · cases D.lookup (D.canon j) with
      | none => rfl
      | some d => cases d with
        | alias _ => rfl
        | ctor k a =>
          exact congrArg (anyBelow · a) (funext fun t => occursF_ren c f ((D.canon j).child t))

theorem occurs_ren (c j : ID) : DecisionMap.occurs (renM ρ D) (ren ρ c) (ren ρ j) = D.occurs c j := by
  simp only [DecisionMap.occurs, length_ren, occursF_ren]

end Map

theorem aliasArgs_ren {rec : DecisionMap → ID → ID → Option DecisionMap}
    (h : ∀ D i j, rec (renM ρ D) (ren ρ i) (ren ρ j) = (rec D i j).map (renM ρ)) (ci cj : ID) : ∀ (ts : List Nat) (D : DecisionMap),
    aliasArgs rec (ren ρ ci) (ren ρ cj) ts (renM ρ D) = (aliasArgs rec ci cj ts D).map (renM ρ)
  | [], _ => rfl
  | t :: ts, D => by
    have := h D (ci.child t) (cj.child t)
    simp only [aliasArgs]
    rw [show (ren ρ ci).child t = ren ρ (ci.child t) from rfl, show (ren ρ cj).child t = ren ρ (cj.child t) from rfl, this]
    cases rec D (ci.child t) (cj.child t) with
    | none => rfl
    | some D' => exact aliasArgs_ren h ci cj ts D'

theorem addAliasF_ren : ∀ f (D : DecisionMap) i j,
    addAliasF f (renM ρ D) (ren ρ i) (ren ρ j) = (addAliasF f D i j).map (renM ρ)
  | 0, _, _, _ => rfl
  | f + 1, D, i, j => by
    simp only [addAliasF, canon_ren, lookup_ren, ren_inj, occurs_ren]
    split
    · rfl
    · cases D.lookup (D.canon i) with
      | none => simp only [Option.map_none]; split <;> rfl
      | some d => cases D.lookup (D.canon j) with
        | none => cases d <;> simp only [Option.map_none, Option.map_some, renD] <;> split <;> rfl
        | some d' => cases d <;> cases d' <;> simp only [Option.map_some, renD]
                     · split
                       · exact aliasArgs_ren (addAliasF_ren f) _ _ _ _
                       · rfl
                     all_goals rfl

theorem addBind_ren (D : DecisionMap) (b : ID × Decision) : addBind (renM ρ D) (renE ρ b) = (D.addBind b).map (renM ρ) := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a =>
    simp only [renE, renD, addBind, canon_ren, lookup_ren]
    cases D.lookup (D.canon i) with
    | none => rfl
    | some d => cases d with
      | alias _ => rfl
      | ctor _ _ => simp only [Option.map_some, renD]; split <;> rfl
  | alias j => simp only [renE, renD, addBind, length_ren]; exact addAliasF_ren _ D i j

/-- **Adding bindings commutes with the renaming**: a refusal is a refusal, and the new map is the renamed one, entry by
entry. -/
theorem addBinds_ren : ∀ (bs : Binds) (D : DecisionMap), addBinds (renM ρ D) (renM ρ bs) = (D.addBinds bs).map (renM ρ)
  | [], _ => rfl
  | b :: bs, D => by
    show (match addBind (renM ρ D) (renE ρ b) with | some D' => addBinds D' (renM ρ bs) | none => none) = _
    rw [addBind_ren]
    simp only [addBinds]
    cases D.addBind b with
    | none => rfl
    | some D' => exact addBinds_ren bs D'

/-! ## A probe -/

def renCheck : Check → Check
  | .ok => .ok
  | .bad => .bad
  | .atom => .atom
  | .missing i D => .missing (ren ρ i) (renM ρ D)

theorem check_ren (D : DecisionMap) (bs : Binds) :
    checkConstraint (renM ρ D) (.bind (renM ρ bs)) = renCheck (ρ := ρ) (checkConstraint D (.bind bs)) := by
  simp only [checkConstraint, addBinds_ren]
  cases D.addBinds bs with
  | none => rfl
  | some D' =>
    simp only [Option.map_some, length_ren]
    split
    · rfl
    · cases D' <;> rfl

/-- What a probe says, renamed. Its kind, the arities and the atoms' numbers stay. -/
def renP : BProbe N.L → BProbe N.L
  | .value v => .value (renT ρ v)
  | .fail => .fail
  | .cut => .cut
  | .need i ars => .need (ren ρ i) ars
  | .assume i D => .assume (ren ρ i) (renM ρ D)
  | .post g a => .post (ren ρ g) (renA ρ a)
  | .clash g a => .clash (ren ρ g) (renA ρ a)

theorem renP_succ (p : BProbe N.L) : renP (ρ := ρ) (p.map .succ) = (renP (ρ := ρ) p).map .succ := by cases p <;> rfl

theorem renA_inj {a b : LinAtom} : renA ρ a = renA ρ b ↔ a = b :=
  ⟨fun h => by rw [← renA_back ρ a, h, renA_back], fun h => h ▸ rfl⟩

theorem resolve_ren (D : DecisionMap) : ∀ f i,
    BProbe.lift (N.L.resolve (renM ρ D) f (ren ρ i)) = renP (ρ := ρ) (.lift (N.L.resolve D f i))
  | 0, _ => rfl
  | f + 1, i => by
    simp only [N.L.resolve, canon_ren, lookup_ren]
    cases D.lookup (D.canon i) with
    | none => rfl
    | some d => cases d with
      | alias _ => rfl
      | ctor k a =>
        simp only [Option.map_some, renD]
        split
        · rename_i e; cases e
        · rfl
        · rw [show (ren ρ i).child 0 = ren ρ (i.child 0) from rfl, ← BProbe.lift_map, resolve_ren D f (i.child 0),
            ← BProbe.lift_map, renP_succ]
        · rfl

/-- **A probe commutes with the renaming**, for every term. -/
theorem bprobe_ren (b : Branch) : ∀ t : N.L, N.L.bprobe (renB ρ b) (renT ρ t) = renP (ρ := ρ) (N.L.bprobe b t)
  | .zero => rfl
  | .succ x => by simp only [renT, N.L.bprobe, bprobe_ren b x, renP_succ]
  | .choice i ars alts => by
    simp only [renT, N.L.bprobe, renB, canon_ren, lookup_ren]
    cases b.map.lookup (b.map.canon i) with
    | none => rfl
    | some d =>
      simp only [Option.map_some]
      have : (renD ρ d).pick ars = d.pick ars := by cases d <;> rfl
      rw [this]
      cases d.pick ars with
      | none => rfl
      | some k => exact bprobe_ren b (alts k)
  | .fail => rfl
  | .hole i => by simp only [renT, N.L.bprobe, renB, length_ren]; exact resolve_ren _ _ _
  | .guard g (.bind bs) x => by
    simp only [renT, renC, N.L.bprobe]
    show (match checkConstraint (renM ρ b.map) (.bind (renM ρ bs)) with
      | .ok => N.L.bprobe (renB ρ b) (renT ρ x) | .bad => .fail | .atom => .cut | .missing j D' => .assume j D') = _
    rw [check_ren]
    cases checkConstraint b.map (.bind bs) with
    | ok => exact bprobe_ren b x
    | _ => rfl
  | .guard g (.atom a) x => by
    simp only [renT, renC, N.L.bprobe]
    have : (renB ρ b).log.lookup (ren ρ g) = (b.log.lookup g).map (renA ρ) := look_ren _ g b.log
    rw [this]
    cases b.log.lookup g with
    | none => rfl
    | some a' =>
      simp only [Option.map_some, renA_inj]
      split
      · exact bprobe_ren b x
      · rfl
  | .cut => rfl

/-! ## A step and a round -/

section Step

variable (S : TypingCtx)

def renPrep : Prep → Prep
  | .ok D => .ok (renM ρ D)
  | .refused r => .refused r

theorem prepareID_ren : ∀ (x : ID) (D : DecisionMap),
    prepareID (renS ρ S) (ren ρ x) (renM ρ D) = renPrep (ρ := ρ) (prepareID S x D)
  | .prog _, _ => rfl
  | .arg t p, D => by
    simp only [ren, prepareID, prepareID_ren p D]
    cases prepareID S p D with
    | refused _ => rfl
    | ok D₁ =>
      simp only [renPrep, decision_ren, canon_ren, typeCodeOf_ren]
      cases D₁.decision p with
      | some d => cases d with
        | alias _ => rfl
        | ctor k a => simp only [Option.map_some, renD]; split <;> rfl
      | none =>
        simp only [Option.map_none]
        cases (typeCodeOf S p).bind TypeCode.sole with
        | none => rfl
        | some a => dsimp only; split <;> rfl

theorem prepareRefs_ren : ∀ (xs : List ID) (D : DecisionMap),
    prepareRefs (renS ρ S) (xs.map (ren ρ)) (renM ρ D) = renPrep (ρ := ρ) (prepareRefs S xs D)
  | [], _ => rfl
  | x :: xs, D => by
    simp only [List.map_cons, prepareRefs, prepareID_ren]
    cases prepareID S x D with
    | refused _ => rfl
    | ok D₁ => exact prepareRefs_ren xs D₁

theorem refs_ren (a : LinAtom) : (renA ρ a).refs = a.refs.map (ren ρ) := by
  simp only [LinAtom.refs, renA, List.map_map]; rfl

/-- **Preparing a post commutes**, with the typing context renamed too: the same refusal, or the renamed map. -/
theorem preparePost_ren (D : DecisionMap) (a : LinAtom) :
    preparePost (renS ρ S) (renM ρ D) (renA ρ a) = renPrep (ρ := ρ) (preparePost S D a) := by
  simp only [preparePost, refs_ren, prepareRefs_ren, List.all_map, Function.comp_def, typeCodeOf_ren]
  cases prepareRefs S a.refs D with
  | refused _ => rfl
  | ok D₁ => simp only [renPrep]; split <;> rfl

theorem branchMaps_ren (A : AtomLog) (i : ID) (D : DecisionMap) : ∀ (ars : List Nat) (k : Nat),
    (branchMaps (ren ρ i) (renM ρ D) k ars).map (fun D => (⟨D, renL ρ A⟩ : Branch)) =
      ((branchMaps i D k ars).map fun D => (⟨D, A⟩ : Branch)).map (renB ρ)
  | [], _ => rfl
  | _ :: ars, k => congrArg (_ :: ·) (branchMaps_ren A i D ars (k + 1))

/-- A refusal names a guard's key, which is renamed. The reason stays. -/
def renR (r : Refusal) : Refusal := ⟨ren ρ r.key, r.reason⟩

/-- **The decision commutes**: the children are the renamed children, in the same order, and the refusal is the renamed one. -/
theorem bdecide_ren (b : Branch) (p : BProbe N.L) : bdecide (renS ρ S) (renB ρ b) (renP (ρ := ρ) p) =
    ((bdecide S b p).1.map (renB ρ), (bdecide S b p).2.map (renR (ρ := ρ))) := by
  cases p with
  | need i ars => exact Prod.ext (branchMaps_ren b.log i b.map ars 0) rfl
  | post g a =>
    simp only [renP, bdecide, renB, preparePost_ren]
    cases preparePost S b.map a <;> rfl
  | _ => rfl

def renAns (x : BAnswer N.L) : BAnswer N.L := ⟨renT ρ x.value, renB ρ x.branch⟩

/-- The result of a round, renamed. Flags and the node count stay. -/
def renRes (r : BResult N.L) : BResult N.L :=
  ⟨r.answers.map (renAns (ρ := ρ)), r.flags, r.refused.map (renR (ρ := ρ)), r.nodes⟩

theorem bvisit_ren (t : N.L) (b : Branch) (r : BResult N.L) :
    bvisit (renS ρ S) (renT ρ t) (renB ρ b) (renRes (ρ := ρ) r) =
      ((bvisit S t b r).1.map (renB ρ), renRes (ρ := ρ) (bvisit S t b r).2) := by
  have p : BranchProbe.bprobe (renB ρ b) (renT ρ t) = renP (ρ := ρ) (BranchProbe.bprobe b t) := bprobe_ren b t
  simp only [bvisit, p, bdecide_ren]
  refine Prod.ext rfl ?_
  generalize (bdecide S b (BranchProbe.bprobe b t)).2 = o
  generalize BranchProbe.bprobe b t = u
  cases u <;> cases o <;> rfl

/-- **A round commutes**, as an equation: the same answers in the same order, the same flags and node count, and the same
refusals, each with its renamed names. For every term, and with no premise on names. -/
theorem bbfs_ren (t : N.L) : ∀ (k : Nat) (F B : List Branch) (r : BResult N.L),
    bbfs (renS ρ S) (renT ρ t) k (F.map (renB ρ)) (B.map (renB ρ)) (renRes (ρ := ρ) r) = renRes (ρ := ρ) (bbfs S t k F B r)
  | 0, F, B, r => by cases F <;> cases B <;> rfl
  | k + 1, b :: F, B, r => by
    simp only [List.map_cons, bbfs, bvisit_ren]
    rw [← List.map_reverse, ← List.map_append]
    exact bbfs_ren t k _ _ _
  | k + 1, [], B, r => by
    simp only [List.map_nil, bbfs, ← List.map_reverse]
    cases B.reverse with
    | nil => rfl
    | cons b F =>
      simp only [List.map_cons, bvisit_ren, ← List.map_reverse]
      exact bbfs_ren t k _ _ _

end Step

/-! ## Scoping is kept -/

section Scope

variable {D E : DecisionMap}

theorem mem_ren {i : ID} {d : Decision} (h : (i, d) ∈ D) : (ren ρ i, renD ρ d) ∈ renM ρ D := List.mem_map.mpr ⟨_, h, rfl⟩

theorem scopedIn_ren : ∀ {i : ID}, D.ScopedIn i → DecisionMap.ScopedIn (renM ρ D) (ren ρ i)
  | .prog _, _ => trivial
  | .arg _ _, ⟨h, k, a, m, l⟩ => ⟨scopedIn_ren h, k, a, mem_ren m, l⟩

theorem nodup_ren {β γ : Type} {f : β → γ} {L : List (ID × β)} (h : (L.map Prod.fst).Nodup) :
    ((L.map fun e => (ren ρ e.1, f e.2)).map Prod.fst).Nodup := by
  simp only [List.Nodup, List.pairwise_map] at h ⊢
  exact h.imp fun n e => n ((ren_inj ρ).mp e)

/-- **A renamed well-scoped map is well-scoped.** -/
theorem wellScoped_ren (h : D.WellScoped) : DecisionMap.WellScoped (renM ρ D) := by
  obtain ⟨r, a, c⟩ := h.acyclic
  refine ⟨nodup_ren h.nodup, ?_, ?_, fun i => r (ren ρ.symm i), ?_, ?_⟩
  · intro e m
    obtain ⟨⟨i, d⟩, m', rfl⟩ := List.mem_map.mp m
    exact scopedIn_ren (h.keys _ m')
  · intro i j m
    obtain ⟨⟨i', d⟩, m', e⟩ := List.mem_map.mp m
    cases d with
    | ctor _ _ => cases e
    | alias j' => cases e; exact scopedIn_ren (h.targets _ _ m')
  · intro i j m
    obtain ⟨⟨i', d⟩, m', e⟩ := List.mem_map.mp m
    cases d with
    | ctor _ _ => cases e
    | alias j' => cases e; simp only [ren_back]; exact a _ _ m'
  · intro i k n m t l
    obtain ⟨⟨i', d⟩, m', e⟩ := List.mem_map.mp m
    cases d with
    | alias _ => cases e
    | ctor _ _ => cases e; simp only [ren, ren_back]; exact c _ _ _ m' t l

/-- Two maps with the same models still have the same models when both are renamed. -/
theorem sameModels_ren (h : SameModels D E) : SameModels (renM ρ D) (renM ρ E) :=
  ⟨wellScoped_ren h.left, wellScoped_ren h.right, fun σ c => by
    have := h.models (renV ρ.symm σ) (coherent_ren c)
    rw [← sat_ren (ρ := ρ), ← sat_ren (ρ := ρ) (D := E), show renV ρ (renV ρ.symm σ) = σ from renV_back (ρ := ρ.symm) σ] at this
    exact this⟩

theorem sameBranch_ren {b c : Branch} (h : SameBranch b c) : SameBranch (renB ρ b) (renB ρ c) :=
  ⟨sameModels_ren h.maps, nodup_ren h.left, nodup_ren h.right, fun g => by
    have x := look_ren (ρ := ρ) (renA ρ) (ren ρ.symm g) b.log
    have y := look_ren (ρ := ρ) (renA ρ) (ren ρ.symm g) c.log
    rw [ren_forth] at x y
    exact x.trans ((congrArg _ (h.look _)).trans y.symm)⟩

theorem inScope_ren {Γ : Scope} : ∀ {i : ID}, InScope Γ i → InScope (Γ.map fun e => (ren ρ e.1, e.2)) (ren ρ i)
  | .prog _, _ => trivial
  | .arg _ _, ⟨h, a, m, l⟩ => ⟨inScope_ren h, a, List.mem_map.mpr ⟨_, m, rfl⟩, l⟩

theorem bindsScoped_ren : ∀ (bs : Binds) {Γ : Scope}, BindsScoped Γ bs →
    BindsScoped (Γ.map fun e => (ren ρ e.1, e.2)) (renM ρ bs)
  | [], _, _ => trivial
  | (i, d) :: bs, Γ, ⟨h, j, r⟩ => by
    refine ⟨inScope_ren h, fun k e => ?_, ?_⟩
    · cases d with
      | ctor _ _ => cases e
      | alias k' => cases e; exact inScope_ren (j k' rfl)
    · have := bindsScoped_ren bs r
      cases d <;> exact this

theorem reach_ren : ∀ {i : ID}, D.Reach [] i → DecisionMap.Reach (renM ρ D) [] (ren ρ i)
  | .prog _, _ => trivial
  | .arg _ p, ⟨h, r⟩ => by
    refine ⟨reach_ren h, ?_⟩
    rcases r with ⟨k, a, e, l⟩ | ⟨_, m, _⟩
    · exact .inl ⟨k, a, by rw [decision_ren, e]; rfl, l⟩
    · exact absurd m List.not_mem_nil

theorem bindsWS_ren : ∀ (bs : Binds) {D : DecisionMap}, BindsWS' D bs → BindsWS' (renM ρ D) (renM ρ bs)
  | [], _, _ => trivial
  | (i, d) :: bs, D, ⟨⟨h, j⟩, r⟩ => by
    refine ⟨⟨reach_ren h, fun k e => ?_⟩, fun D' e => ?_⟩
    · cases d with
      | ctor _ _ => cases e
      | alias k' => cases e; exact reach_ren (j k' rfl)
    · have q := addBind_ren (ρ := ρ) D (i, d)
      cases x : D.addBind (i, d) with
      | none => rw [x] at q; rw [show addBind _ _ = _ from q] at e; cases e
      | some D₁ =>
        rw [x] at q; rw [show addBind _ _ = _ from q] at e
        cases e
        exact bindsWS_ren bs (r _ x)

theorem guardOK_ren {Γ : Scope} {c : Constraint} (h : GuardOK Γ c) : GuardOK (Γ.map fun e => (ren ρ e.1, e.2)) (renC ρ c) := by
  cases c with
  | atom a => exact ⟨trivial, fun _ e => nomatch e⟩
  | bind bs =>
    refine ⟨bindsScoped_ren bs h.1, fun bs' e D w s => ?_⟩
    cases e
    have := h.2 bs rfl (renM ρ.symm D) (wellScoped_ren w) fun p a m => by
      obtain ⟨k, x⟩ := s (ren ρ p) a (List.mem_map.mpr ⟨_, m, rfl⟩)
      have y := decision_ren (ρ := ρ.symm) D (ren ρ p)
      rw [ren_back, x] at y
      exact ⟨k, y⟩
    have := bindsWS_ren (ρ := ρ) bs this
    rwa [show renM ρ (renM ρ.symm D) = D from renM_back ρ.symm D] at this

/-- **A renamed good term is good**, so REP10's theorems apply to it. -/
theorem good_ren {Γ : Scope} {t : N.L} (h : N.L.Good Γ t) : N.L.Good (Γ.map fun e => (ren ρ e.1, e.2)) (renT ρ t) := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | choice i _ ih => exact .choice (inScope_ren i) fun k a n => ih k a n
  | fail => exact .fail
  | hole i => exact .hole (inScope_ren i)
  | guard g _ ih => exact .guard (guardOK_ren g) ih
  | cut => exact .cut

end Scope

/-! ## Two branches with different private names -/

/-- **Bring the first branch into the second one's names, then compare them with `SameBranch`.** -/
def SameUpTo (ρ : Renaming) (b c : Branch) : Prop := SameBranch (renB ρ b) c

theorem SameUpTo.symm {b c : Branch} (h : SameUpTo ρ b c) : SameUpTo ρ.symm c b := by
  have := sameBranch_ren (ρ := ρ.symm) (SameBranch.symm h)
  rwa [renB_back] at this

/-- Reindexing relates the joint models: `σ` for the first is `renV ρ σ` for the second. -/
theorem SameUpTo.joint {b c : Branch} (h : SameUpTo ρ b c) {σ : Valuation} (k : Coherent σ) :
    Joint σ b ↔ Joint (renV ρ σ) c := joint_ren.symm.trans ((SameBranch.joint h).joint _ (coherent_ren k))

namespace Places

theorem of_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} : ∀ {l : List α} {m : List γ},
    Pointwise R (l.map f) m → Pointwise (fun x y => R (f x) y) l m
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by cases h with | cons r h => exact .cons r (of_map h)

theorem to_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {l : List α} {m : List γ}
    (h : Pointwise (fun x y => R (f x) y) l m) : Pointwise R (l.map f) m := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons r ih

end Places

section UpTo

variable (S : TypingCtx)

/-- **One step, with the term renamed on the second side.** The probes correspond, the refusals name corresponding keys for one
reason, and the children are related place by place **by the same renaming**: this is what an induction needs. -/
theorem step_upTo {b c : Branch} (h : SameUpTo ρ b c) {t : N.L} (ht : N.L.Good [] t) :
    SameProbe (renM ρ b.map) c.map (renP (ρ := ρ) (N.L.bprobe b t)) (N.L.bprobe c (renT ρ t)) ∧
    Pointwise (SameUpTo ρ) (bdecide S b (N.L.bprobe b t)).1 (bdecide (renS ρ S) c (N.L.bprobe c (renT ρ t))).1 ∧
    (bdecide S b (N.L.bprobe b t)).2.map (renR (ρ := ρ)) = (bdecide (renS ρ S) c (N.L.bprobe c (renT ρ t))).2 := by
  have ⟨p, d⟩ := step_same (renS ρ S) h (good_ren (ρ := ρ) ht)
  have p : SameProbe (renM ρ b.map) c.map (N.L.bprobe (renB ρ b) (renT ρ t)) (N.L.bprobe c (renT ρ t)) := p
  have d : SameDecision (bdecide (renS ρ S) (renB ρ b) (N.L.bprobe (renB ρ b) (renT ρ t)))
    (bdecide (renS ρ S) c (N.L.bprobe c (renT ρ t))) := d
  rw [bprobe_ren] at p d
  rw [bdecide_ren] at d
  exact ⟨p, Places.of_map (R := SameBranch) (f := renB ρ) d.children, d.refusal⟩

/-- **A round, with one renaming for the queue and the term.** Everything in the result corresponds: answers in order, flags,
refusals and node counts. -/
theorem round_upTo {t : N.L} (ht : N.L.Good [] t) (k : Nat) {F F' B B' : List Branch} (f : Pointwise (SameUpTo ρ) F F')
    (b : Pointwise (SameUpTo ρ) B B') {r s : BResult N.L} (q : SameResult (renRes (ρ := ρ) r) s) :
    SameResult (renRes (ρ := ρ) (bbfs S t k F B r)) (bbfs (renS ρ S) (renT ρ t) k F' B' s) := by
  rw [← bbfs_ren]
  exact bbfs_same _ (good_ren (ρ := ρ) ht) k (Places.to_map f) (Places.to_map b) q

end UpTo

/-- **No weaker comparison would do**: the branches are related up to `ρ` exactly when every good closed term and its renaming
give them probes of one kind. -/
theorem upTo_iff {b c : Branch} (hb : b.map.WellScoped) (hc : c.map.WellScoped) (nb : (b.log.map Prod.fst).Nodup)
    (nc : (c.log.map Prod.fst).Nodup) :
    SameUpTo ρ b c ↔ ∀ t, N.L.Good [] t → kind (N.L.bprobe b t) = kind (N.L.bprobe c (renT ρ t)) := by
  have kinds : ∀ p : BProbe N.L, kind (renP (ρ := ρ) p) = kind p := fun p => by cases p <;> rfl
  refine (sameBranch_iff (wellScoped_ren hb) hc (nodup_ren nb) nc).trans ⟨fun h t g => ?_, fun h t g => ?_⟩
  · have := h _ (good_ren (ρ := ρ) g)
    rwa [bprobe_ren, kinds] at this
  · have := h _ (good_ren (ρ := ρ.symm) g)
    rw [← kinds, ← bprobe_ren, show renT ρ (renT ρ.symm t) = t from renT_back ρ.symm t] at this
    exact this

/-! ## Freshness: a term that needn't be renamed -/

/-- Every root that the binding, atom or term mentions satisfies `P`. For a term this ranges over **every alternative**, so it
covers the names that a branch meets only later. -/
def AllE (P : Path → Prop) (e : ID × Decision) : Prop := P e.1.root ∧ ∀ j, e.2 = .alias j → P j.root
def AllC (P : Path → Prop) : Constraint → Prop
  | .bind bs => ∀ e ∈ bs, AllE P e
  | .atom a => ∀ x ∈ a.refs, P x.root
def AllT (P : Path → Prop) : N.L → Prop
  | .zero => True
  | .succ x => AllT P x
  | .choice i _ alts => P i.root ∧ ∀ k, AllT P (alts k)
  | .fail => True
  | .hole i => P i.root
  | .guard g c x => P g.root ∧ AllC P c ∧ AllT P x
  | .cut => True

theorem ren_fixed : ∀ {i : ID}, ρ.Fixes i.root → ren ρ i = i
  | .prog _, h => congrArg ID.prog h
  | .arg t i, h => congrArg (ID.arg t) (ren_fixed (i := i) h)

/-- A valuation and its reindexing agree at every ID with a fixed root, so branches related by `SameUpTo` allow the same
values for the visible names. -/
theorem renV_visible (σ : Valuation) {i : ID} (h : ρ.Fixes i.root) : renV ρ σ i = σ i := congrArg σ (ren_fixed h.symm)

theorem renC_fixed {c : Constraint} (h : AllC ρ.Fixes c) : renC ρ c = c := by
  cases c with
  | bind bs =>
    refine congrArg Constraint.bind ((List.map_congr_left fun e m => ?_).trans (List.map_id _))
    obtain ⟨i, d⟩ := e
    have ⟨x, y⟩ := h _ m
    cases d with
    | ctor k a => simp only [renE, renD, ren_fixed x]; rfl
    | alias j => simp only [renE, renD, ren_fixed x, ren_fixed (y j rfl)]; rfl
  | atom a =>
    obtain ⟨ts, k, r⟩ := a
    refine congrArg Constraint.atom ?_
    simp only [renA]
    congr 1
    refine (List.map_congr_left fun e m => ?_).trans (List.map_id _)
    rw [ren_fixed (h _ (List.mem_map_of_mem m))]; rfl

/-- **A term that mentions only fixed roots needn't be renamed.** For `swap p q` this says that neither `p` nor `q` occurs in it,
now or under any alternative (`swap_fixes`). -/
theorem renT_fixed : ∀ {t : N.L}, AllT ρ.Fixes t → renT ρ t = t
  | .zero, _ => rfl
  | .succ _, h => congrArg N.L.succ (renT_fixed h)
  | .choice _ _ alts, ⟨h, k⟩ => by
    simp only [renT, ren_fixed h]; exact congrArg _ (funext fun j => renT_fixed (k j))
  | .fail, _ => rfl
  | .hole _, h => congrArg N.L.hole (ren_fixed h)
  | .guard _ _ _, ⟨g, c, x⟩ => by simp only [renT, ren_fixed g, renC_fixed c, renT_fixed x]
  | .cut, _ => rfl

/-- The key of a post or a clash comes from the term, so a fixed term's keys are fixed. -/
theorem key_fixed (b : Branch) : ∀ {t : N.L}, AllT ρ.Fixes t → ∀ {g : ID} {a : LinAtom},
    N.L.bprobe b t = .post g a ∨ N.L.bprobe b t = .clash g a → ren ρ g = g := by
  intro t
  induction t with
  | zero => intro _ _ _ h; rcases h with h | h <;> cases h
  | succ x ih =>
    intro f g a h
    simp only [N.L.bprobe] at h
    exact ih f (h.imp BProbe.map_eq_post BProbe.map_eq_clash)
  | choice i ars alts ih =>
    intro f g a h
    simp only [N.L.bprobe] at h
    split at h
    · rcases h with h | h <;> cases h
    · split at h
      · exact ih _ (f.2 _) h
      · rcases h with h | h <;> cases h
  | fail => intro _ _ _ h; rcases h with h | h <;> cases h
  | hole i =>
    intro _ _ _ h
    exact (h.elim BProbe.lift_ne_post BProbe.lift_ne_clash).elim
  | guard g' c x ih =>
    intro f g a h
    cases c with
    | bind bs =>
      simp only [N.L.bprobe] at h
      split at h
      · exact ih f.2.2 h
      all_goals rcases h with h | h <;> cases h
    | atom a' =>
      simp only [N.L.bprobe] at h
      split at h
      · rcases h with h | h <;> cases h; exact ren_fixed f.1
      · split at h
        · exact ih f.2.2 h
        · rcases h with h | h <;> cases h; exact ren_fixed f.1
  | cut => intro _ _ _ h; rcases h with h | h <;> cases h

/-- **Hidden names.** Some renaming relates the two branches, fixes every root that the pending term mentions, and keeps the
typing context. -/
def Hidden (S : TypingCtx) (t : N.L) (b c : Branch) : Prop :=
  ∃ ρ : Renaming, AllT ρ.Fixes t ∧ renS ρ S = S ∧ SameUpTo ρ b c

/-- Answers at hidden-related branches, with values that agree after the same renaming. -/
def HiddenAnswer (S : TypingCtx) (t : N.L) (x y : BAnswer N.L) : Prop :=
  ∃ ρ : Renaming, AllT ρ.Fixes t ∧ renS ρ S = S ∧ SameAnswer (renAns (ρ := ρ) x) y

structure HiddenResult (S : TypingCtx) (t : N.L) (r s : BResult N.L) : Prop where
  answers : Pointwise (HiddenAnswer S t) r.answers s.answers
  flags : r.flags = s.flags
  /-- Equal, not only up to names: the keys come from the term. -/
  refused : r.refused = s.refused
  nodes : r.nodes = s.nodes

section HiddenRound

variable (S : TypingCtx)

theorem visit_hidden {b c : Branch} {t : N.L} (h : Hidden S t b c) (ht : N.L.Good [] t) {r s : BResult N.L}
    (q : HiddenResult S t r s) : Pointwise (Hidden S t) (bvisit S t b r).1 (bvisit S t c s).1 ∧
      HiddenResult S t (bvisit S t b r).2 (bvisit S t c s).2 := by
  obtain ⟨ρ, f, e, h⟩ := h
  have ⟨p, d, x⟩ := step_upTo S h ht
  rw [renT_fixed f] at p
  rw [renT_fixed f, e] at d x
  have same : (bdecide S b (N.L.bprobe b t)).2 = (bdecide S c (N.L.bprobe c t)).2 := by
    rw [← x]
    have key := @key_fixed ρ b t f
    generalize N.L.bprobe b t = u at key
    cases u with
    | post g a =>
      simp only [bdecide]
      cases preparePost S b.map a with
      | ok _ => rfl
      | refused r => simp only [Option.map_some, renR, key (.inl rfl)]
    | clash g a => exact congrArg some (congrArg (Refusal.mk · _) (key (.inr rfl)).symm)
    | _ => rfl
  have kids : Pointwise (Hidden S t) (bdecide S b (N.L.bprobe b t)).1 (bdecide S c (N.L.bprobe c t)).1 := by
    generalize (bdecide S b (N.L.bprobe b t)).1 = l at d
    generalize (bdecide S c (N.L.bprobe c t)).1 = m at d
    induction d with
    | nil => exact .nil
    | cons r _ ih => exact .cons ⟨ρ, f, e, r⟩ ih
  refine ⟨kids, ?_⟩
  show HiddenResult S t (bnote b r (N.L.bprobe b t) (bdecide S b (N.L.bprobe b t)).2)
    (bnote c s (N.L.bprobe c t) (bdecide S c (N.L.bprobe c t)).2)
  rw [same]
  generalize (bdecide S c (N.L.bprobe c t)).2 = o
  generalize N.L.bprobe b t = u at p
  generalize N.L.bprobe c t = v at p
  obtain ⟨a, g, w, n⟩ := q
  cases u <;> cases p <;> simp only [bnote, g, w, n]
  case value v _ x => exact ⟨.cons ⟨ρ, f, e, x, h⟩ a, rfl, rfl, rfl⟩
  all_goals exact ⟨a, rfl, rfl, rfl⟩

/-- **A round, with a renaming for each waiting branch.** The one pending term is shared by the whole queue, so it can't follow
several renamings; it must be fixed by all of them. -/
theorem round_hidden {t : N.L} (ht : N.L.Good [] t) : ∀ (k : Nat) {F F' B B' : List Branch} {r s : BResult N.L},
    Pointwise (Hidden S t) F F' → Pointwise (Hidden S t) B B' → HiddenResult S t r s →
      HiddenResult S t (bbfs S t k F B r) (bbfs S t k F' B' s)
  | 0, _, _, _, _, _, _, f, b, q => by
    cases f <;> cases b <;> simp only [bbfs]
    · exact q
    all_goals exact ⟨q.answers, by rw [q.flags], q.refused, q.nodes⟩
  | k + 1, _, _, _, _, _, _, f, b, q => by
    cases f with
    | cons h f =>
      have v := visit_hidden S h ht q
      exact round_hidden ht k f (v.1.reverse.append b) v.2
    | nil =>
      have b := b.reverse
      simp only [bbfs]
      revert b
      generalize List.reverse _ = B
      generalize List.reverse _ = B'
      intro b
      cases b with
      | nil => exact q
      | cons h f =>
        have v := visit_hidden S h ht q
        exact round_hidden ht k f v.1.reverse v.2

end HiddenRound

end Cleap.REP13
