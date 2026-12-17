import Cleap.Bridge.AtomPaired
import Cleap.Bridge.PairSound
import Cleap.Bridge.PairComplete
import Cleap.Meta.Audit

/-!
# Cleap.Bridge.AtomPairedGen: atom pairings from the lemma library (step N4)

doc/reports/REPORT-N4.md. The pairings of step C3d were proved by computing each program's joint
meaning (`AtomPaired.twoP_semA`). Here the soundness half of every pairing over the fragment
(`let`, `choice`, `match` on a number, `free`, constructors, guards with `atom!` over bound
variables) is assembled from the rules of `Cleap.Bridge.PairSound`, one per source former,
with no computation of the program's meaning:

* `twoGuards` (Astra's two branches), `between` (one operand shared by two atoms), `rep1` and
  `rep2` (repeated operands, `x + x`, `2x + 3x`), `gt` (nested guards), `evens` (two unknowns,
  an infinite answer set), `predAtom` (a `match`, an atom over the predecessor), and the new
  `letChoice` (a let-bound choice read by an atom, a `match` and the result).
* For each, `X_snd`: every run of `X.L`, read through `toRef`, is `Snd`-related to `source% X`
  under every coherent valuation; and `X_sound`: every joint answer is a source observation.

The generated matchers (`q.M1.L`, `q.M1.G`) reach the reference case function `PVal.caseL`
through one generic lemma (`IsCaseG.toRef`), given the matcher's defining equations, each by
`rfl`.
-/

namespace Cleap.Bridge.AtomPairedGen

open Cleap.Source (Obs Val Tm Total Derives Env)
open KicsLean (Valuation Coherent ID)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface
open PVal PairSound

/-! ## Generic transport lemmas -/

theorem toRef_choice2 (i : ID) (a b : Unit → N.L) :
    (Cleap.choice2 i a b).toRef = Cleap.choice2 i (fun u => (a u).toRef) (fun u => (b u).toRef) := by
  unfold Cleap.choice2
  rw [Cleap.Tests.Milestone.toRef_hom.choice]
  congr 1; funext q
  rcases q with _ | _ | q
  · rfl
  · rfl
  · exact Cleap.Tests.Milestone.toRef_hom.fail

/-- The defining equations of a generated one-level matcher on a number (`q.M1.G`). -/
structure IsCaseG (G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L) : Prop where
  zero : ∀ k n c c₁, G k n c c₁ .zero = c ()
  succ : ∀ k n c c₁ x, G k n c c₁ (.succ x) = c₁ x
  choice : ∀ k n c c₁ i ars alts,
    G k n c c₁ (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => G k n c c₁ (alts j)
  fail : ∀ k n c c₁, G k n c c₁ .fail = KicsLean.NonDet.fail
  hole : ∀ k n c c₁ i, G k n c c₁ (.hole i) = N.L.narrow i k
  guard : ∀ k n c c₁ g cn x, G k n c c₁ (.guard g cn x) = KicsLean.NonDet.guard g cn (G k n c c₁ x)
  cut : ∀ k n c c₁, G k n c c₁ .cut = KicsLean.NonDet.cut

/-- The fuel levels of a generated matcher (`q.M1.L`). -/
structure IsCaseL (L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L)
    (G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L) : Prop where
  zero : ∀ c c₁ x, L 0 c c₁ x = G (fun _ => KicsLean.NonDet.cut) 0 c c₁ x
  succ : ∀ n c c₁ x, L (n + 1) c c₁ x = G (fun t => L n c c₁ t) (n + 1) c c₁ x

theorem IsCaseG.toRef {G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
    (hG : IsCaseG G) (k : N.L → N.L) (k' : KicsLean.N.L → KicsLean.N.L)
    (hk : ∀ t, (k t).toRef = k' t.toRef) (n : Nat) (c : Unit → N.L) (c₁ : N.L → N.L) :
    ∀ x : N.L, (G k n c c₁ x).toRef =
      caseG k' (c ()).toRef (fun p => (c₁ (N.L.ofRef p)).toRef) x.toRef
  | .zero => by rw [hG.zero]; rfl
  | .succ x => by
    rw [hG.succ]
    show (c₁ x).toRef = (c₁ (N.L.ofRef x.toRef)).toRef
    rw [N.L.ofRef_toRef]
  | .choice i ars alts => by
    rw [hG.choice, Cleap.Tests.Milestone.toRef_hom.choice]
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact IsCaseG.toRef hG k k' hk n c c₁ (alts j)
  | .fail => by rw [hG.fail]; exact Cleap.Tests.Milestone.toRef_hom.fail
  | .hole i => by
    rw [hG.hole]
    show (N.L.narrow i k).toRef = KicsLean.N.L.narrow i k'
    unfold N.L.narrow KicsLean.N.L.narrow
    rw [Cleap.Tests.Milestone.toRef_hom.choice]
    congr 1; funext q
    rcases q with _ | _ | q
    · exact hk _
    · exact hk _
    · exact Cleap.Tests.Milestone.toRef_hom.fail
  | .guard g cn x => by
    rw [hG.guard, Cleap.Tests.Milestone.toRef_hom.guard, IsCaseG.toRef hG k k' hk n c c₁ x]; rfl
  | .cut => by rw [hG.cut]; exact Cleap.Tests.Milestone.toRef_hom.cut

/-- **A generated matcher is the reference case function** through `toRef`. -/
theorem IsCaseL.toRef {L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
    {G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
    (hL : IsCaseL L G) (hG : IsCaseG G) (c : Unit → N.L) (c₁ : N.L → N.L) :
    ∀ (n : Nat) (x : N.L),
      (L n c c₁ x).toRef = caseL n (c ()).toRef (fun p => (c₁ (N.L.ofRef p)).toRef) x.toRef
  | 0, x => by
    rw [hL.zero]
    exact hG.toRef _ _ (fun _ => Cleap.Tests.Milestone.toRef_hom.cut) 0 c c₁ x
  | n + 1, x => by
    rw [hL.succ]
    exact hG.toRef _ _ (fun t => IsCaseL.toRef hL hG c c₁ n t) (n + 1) c c₁ x

/-! ## Examples -/

/-- The root of the supply. -/
abbrev s₀ : KicsLean.Supply := KicsLean.Supply.root

/-- A root hole. -/
abbrev hl (k : Nat) : KicsLean.N.L := .hole (Cleap.Supply.idAt k s₀)

/-- One operand with coefficient `c` over the innermost variable. -/
theorem ops1 {Γ : Cleap.Source.Ctx} {σ : Valuation} {u : Val .nat} {ρ : Env Γ} {t : KicsLean.N.L}
    (c : Int) (h : u = pval σ t) :
    OpsRel σ (.cons u ρ) [(c, .here)] [(c, t)] := .cons ⟨rfl, h⟩ .nil

/-! ### Astra's two branches -/

theorem two_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% twoGuards) (twoGuards.L n s₀).toRef := by
  simp only [twoGuards.L, toRef_choice2, Cleap.Tests.Milestone.toRef_hom.ensure_L,
    _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.choice (Snd.atom (rel := .le) (ops1 1 (by rfl)) (Snd.var (by rfl)))
      (Snd.atom (rel := .eq) (ops1 1 (by rfl)) (Snd.succ (Snd.succ (Snd.var (by rfl))))))

/-! ### One operand shared by two atoms -/

theorem between_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% between) (between.L n s₀).toRef := by
  simp only [between.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.atom (rel := .le) (ops1 1 (by rfl)) (Snd.atom (rel := .le) (ops1 (-1) (by rfl)) (Snd.var (by rfl))))

/-! ### Repeated operands -/

theorem rep1_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% rep1) (rep1.L n s₀).toRef := by
  simp only [rep1.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.atom (rel := .le) (.cons ⟨rfl, by rfl⟩ (.cons ⟨rfl, by rfl⟩ .nil)) (Snd.var (by rfl)))

theorem rep2_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% rep2) (rep2.L n s₀).toRef := by
  simp only [rep2.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.atom (rel := .le) (.cons ⟨rfl, by rfl⟩ (.cons ⟨rfl, by rfl⟩ .nil)) (Snd.var (by rfl)))

/-! ### Nested guards -/

theorem gt_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% gt) (gt.L n s₀).toRef := by
  simp only [gt.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.atom (rel := .le) (ops1 (-1) (by rfl)) (Snd.atom (rel := .le) (ops1 1 (by rfl)) (Snd.var (by rfl))))

/-! ### Two unknowns -/

theorem evens_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% evens) (evens.L n s₀).toRef := by
  simp only [evens.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free (Snd.let_ (t₁ := hl 1) Snd.free
    (Snd.atom (rel := .eq) (.cons ⟨rfl, by rfl⟩ (.cons ⟨rfl, by rfl⟩ .nil)) (Snd.var (by rfl))))

/-! ### A `match` -/

theorem predAtom_case : IsCaseG predAtom.M1.G :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem predAtom_caseL : IsCaseL predAtom.M1.L predAtom.M1.G :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem predAtom_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% predAtom) (predAtom.L n s₀).toRef := by
  simp only [predAtom.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef,
    predAtom_caseL.toRef predAtom_case, N.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.let_ (Snd.case hσ (Snd.var (by rfl)) Snd.nzero
        (fun _ => Snd.var (by rfl)))
      (Snd.atom (rel := .eq) (ops1 1 (by rfl)) (Snd.var (by rfl))))

/-! ### A let-bound choice, read by an atom, a `match` and the result -/

/-- `c` is 0 or 1; `d` is 2 when `c` is 0, else `c`'s predecessor 0; `c + d ≥ 2` holds only for `c = 0`. -/
@[logic] def letChoice : N :=
  let c : N := N.zero <|> N.succ N.zero
  let d : N := match c with
    | .zero => N.succ (N.succ N.zero)
    | .succ p => p
  atom!(c + d ≥ 2) &> c

theorem letChoice_case : IsCaseG letChoice.M1.G :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem letChoice_caseL : IsCaseL letChoice.M1.L letChoice.M1.G :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem letChoice_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% letChoice) (letChoice.L n s₀).toRef := by
  simp only [letChoice.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef,
    letChoice_caseL.toRef letChoice_case, toRef_choice2, N.L.toRef_ofRef]
  let c : KicsLean.N.L := Cleap.choice2 (Cleap.Supply.idAt 0 s₀) (fun _ => .zero) (fun _ => .succ .zero)
  exact Snd.let_ (t₁ := c) (Snd.choice Snd.nzero (Snd.succ Snd.nzero))
    (Snd.let_ (t₁ := caseL n (.succ (.succ .zero)) (fun p => p) c)
      (Snd.case hσ (Snd.var (by rfl)) (Snd.succ (Snd.succ Snd.nzero)) (fun _ => Snd.var (by rfl)))
      (Snd.atom (rel := .le) (.cons ⟨rfl, by rfl⟩ (.cons ⟨rfl, by rfl⟩ .nil)) (Snd.var (by rfl))))

/-! ## Soundness of the joint answers -/

theorem two_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (twoGuards.L n s).toRef) b) :
    Obs (source% twoGuards) (Val.ofNat b) :=
  answersA_sound (fun n σ _ => two_snd n σ) S h

theorem between_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (between.L n s).toRef) b) :
    Obs (source% between) (Val.ofNat b) :=
  answersA_sound (fun n σ _ => between_snd n σ) S h

theorem rep1_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (rep1.L n s).toRef) b) :
    Obs (source% rep1) (Val.ofNat b) :=
  answersA_sound (fun n σ _ => rep1_snd n σ) S h

theorem rep2_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (rep2.L n s).toRef) b) :
    Obs (source% rep2) (Val.ofNat b) :=
  answersA_sound (fun n σ _ => rep2_snd n σ) S h

theorem gt_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (gt.L n s).toRef) b) :
    Obs (source% gt) (Val.ofNat b) :=
  answersA_sound (fun n σ _ => gt_snd n σ) S h

theorem evens_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (evens.L n s).toRef) b) :
    Obs (source% evens) (Val.ofNat b) :=
  answersA_sound (fun n σ _ => evens_snd n σ) S h

theorem predAtom_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (predAtom.L n s).toRef) b) :
    Obs (source% predAtom) (Val.ofNat b) :=
  answersA_sound (fun n σ hσ => predAtom_snd n σ hσ) S h

theorem letChoice_sound (S : KicsLean.TypingCtx) {b : Nat}
    (h : KicsLean.answersA S (fun n s => (letChoice.L n s).toRef) b) :
    Obs (source% letChoice) (Val.ofNat b) :=
  answersA_sound (fun n σ hσ => letChoice_snd n σ hσ) S h

/-! ## Mutant: a dropped operand cannot be related -/

/-- `x + x` against a runtime atom with one operand: no `OpsRel` (the rule needs the lists
pairwise, so a lifter that drops a repeated operand fails the proof). -/
theorem dropped_operand (σ : Valuation) (u : Val .nat) (t : KicsLean.N.L) :
    ¬ OpsRel σ (Env.cons u .nil) [(1, .here), (1, .here)] [(1, t)] := by
  intro h
  cases h with
  | cons _ h => cases h

/-! ## Completeness, and the pairings (step N4b)

For each example, `X_cmp`: the run at fuel 1 (any fuel for the examples without a `match`) is
`Cmp`-related to `source% X`, from the rules of `Cleap.Bridge.PairComplete`; the side
conditions (type code of each root, a root not already protected, supports) are closed by `rfl` and
`decide`. With `X_snd`, `paired_of` gives `X_paired`. -/

open PairComplete

/-- A generated context (`X.ctx`, `X.ctxR`) has only number data roots. -/
macro "natOnly_tac" c:ident r:ident : tactic => `(tactic| (
  intro p s h
  simp only [$c:ident, $r:ident] at h
  split at h
  · cases h
  · split at h <;> first | (cases h; rfl) | cases h))

theorem two_cmp (n : Nat) :
    Cmp twoGuards.ctx [] .nil (source% twoGuards) (twoGuards.L n s₀).toRef := by
  simp only [twoGuards.L, toRef_choice2, Cleap.Tests.Milestone.toRef_hom.ensure_L,
    _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.choice (c := [3]) rfl (by decide) (Cmp.atom (Cmp.var .here))
      (Cmp.atom (Cmp.succ (Cmp.succ (Cmp.var .here)))))

theorem between_cmp (n : Nat) :
    Cmp between.ctx [] .nil (source% between) (between.L n s₀).toRef := by
  simp only [between.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.atom (Cmp.atom (Cmp.var .here)))

theorem rep1_cmp (n : Nat) :
    Cmp rep1.ctx [] .nil (source% rep1) (rep1.L n s₀).toRef := by
  simp only [rep1.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.atom (Cmp.var .here))

theorem rep2_cmp (n : Nat) :
    Cmp rep2.ctx [] .nil (source% rep2) (rep2.L n s₀).toRef := by
  simp only [rep2.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.atom (Cmp.var .here))

theorem gt_cmp (n : Nat) :
    Cmp gt.ctx [] .nil (source% gt) (gt.L n s₀).toRef := by
  simp only [gt.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.atom (Cmp.atom (Cmp.var .here)))

theorem evens_cmp (n : Nat) :
    Cmp evens.ctx [] .nil (source% evens) (evens.L n s₀).toRef := by
  simp only [evens.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.let_ [[1]] (Cmp.free (p := [1]) rfl (by decide)) (.hole (by decide))
      (Cmp.atom (Cmp.var (.there .here))))

theorem predAtom_cmp (n : Nat) :
    Cmp predAtom.ctx [] .nil (source% predAtom) (predAtom.L (n + 1) s₀).toRef := by
  simp only [predAtom.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef,
    predAtom_caseL.toRef predAtom_case, N.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.let_ [] (Cmp.case [] (Cmp.var .here) (.hole (by decide)) Cmp.nzero
        (fun _ => Cmp.var .here))
      (Supp.caseL .zero (fun _ h => h) (n + 1) (.hole (by decide)))
      (Cmp.atom (Cmp.var (.there .here))))

/-- The let-bound choice's term reads only its own root. -/
theorem letChoice_supp :
    Supp [[0]] (Cleap.choice2 (.prog [0]) (fun _ => (.zero : KicsLean.N.L)) fun _ => .succ .zero) :=
  .choice (by decide) fun
    | 0 => .zero
    | 1 => .succ .zero
    | _ + 2 => .fail

theorem letChoice_cmp (n : Nat) :
    Cmp letChoice.ctx [] .nil (source% letChoice) (letChoice.L (n + 1) s₀).toRef := by
  simp only [letChoice.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef,
    letChoice_caseL.toRef letChoice_case, toRef_choice2, N.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.choice (c := [0]) rfl (by decide) Cmp.nzero (Cmp.succ Cmp.nzero))
    letChoice_supp
    (Cmp.let_ [] (Cmp.case [] (Cmp.var .here) letChoice_supp (Cmp.succ (Cmp.succ Cmp.nzero))
        (fun _ => Cmp.var .here))
      (Supp.caseL (.succ (.succ .zero)) (fun _ h => h) (n + 1) letChoice_supp)
      (Cmp.atom (Cmp.var (.there .here))))

/-! ### The pairings -/

theorem two_paired_gen : AtomPaired.SourceLevelA twoGuards.ctx (source% twoGuards)
    AtomPaired.encNat fun n s => (twoGuards.L n s).toRef :=
  paired_of (fun n σ _ => two_snd n σ) (two_cmp 1) (by natOnly_tac twoGuards.ctx twoGuards.ctxR)

/-- **`two_paired`, from the lemma library**: the statement of step C3d's `two_paired`, with no
computation of the program's meaning. -/
theorem two_paired' : AtomPaired.SourceLevelA twoGuards.ctx AtomPaired.twoT AtomPaired.encNat
    AtomPaired.twoP := two_paired_gen

theorem between_paired : AtomPaired.SourceLevelA between.ctx (source% between)
    AtomPaired.encNat fun n s => (between.L n s).toRef :=
  paired_of (fun n σ _ => between_snd n σ) (between_cmp 1) (by natOnly_tac between.ctx between.ctxR)

theorem rep1_paired : AtomPaired.SourceLevelA rep1.ctx (source% rep1)
    AtomPaired.encNat fun n s => (rep1.L n s).toRef :=
  paired_of (fun n σ _ => rep1_snd n σ) (rep1_cmp 1) (by natOnly_tac rep1.ctx rep1.ctxR)

theorem rep2_paired : AtomPaired.SourceLevelA rep2.ctx (source% rep2)
    AtomPaired.encNat fun n s => (rep2.L n s).toRef :=
  paired_of (fun n σ _ => rep2_snd n σ) (rep2_cmp 1) (by natOnly_tac rep2.ctx rep2.ctxR)

theorem gt_paired : AtomPaired.SourceLevelA gt.ctx (source% gt)
    AtomPaired.encNat fun n s => (gt.L n s).toRef :=
  paired_of (fun n σ _ => gt_snd n σ) (gt_cmp 1) (by natOnly_tac gt.ctx gt.ctxR)

theorem evens_paired : AtomPaired.SourceLevelA evens.ctx (source% evens)
    AtomPaired.encNat fun n s => (evens.L n s).toRef :=
  paired_of (fun n σ _ => evens_snd n σ) (evens_cmp 1) (by natOnly_tac evens.ctx evens.ctxR)

theorem predAtom_paired : AtomPaired.SourceLevelA predAtom.ctx (source% predAtom)
    AtomPaired.encNat fun n s => (predAtom.L n s).toRef :=
  paired_of (fun n σ hσ => predAtom_snd n σ hσ) (predAtom_cmp 0) (by natOnly_tac predAtom.ctx predAtom.ctxR)

theorem letChoice_paired : AtomPaired.SourceLevelA letChoice.ctx (source% letChoice)
    AtomPaired.encNat fun n s => (letChoice.L n s).toRef :=
  paired_of (fun n σ hσ => letChoice_snd n σ hσ) (letChoice_cmp 0) (by natOnly_tac letChoice.ctx letChoice.ctxR)

/-! ### At the generated type -/

/-- **A reference pairing transports to the generated type** (`Transport.answersA_iff`). -/
theorem SourceLevelA.of_ref {S : KicsLean.TypingCtx} {e : Tm [] .nat} {P : KicsLean.Program N.L}
    (h : AtomPaired.SourceLevelA S e AtomPaired.encNat fun n s => (P n s).toRef) :
    AtomPaired.SourceLevelA S e AtomPaired.encN P := fun b => by
  have ht := KicsLean.Transport.answersA_iff Cleap.Tests.N.L.refIso Cleap.Tests.N.L.valIso
    Cleap.Tests.N.L.refHom S P b
  refine (h _).trans ⟨fun hv => ht.mpr ⟨_, hv, Cleap.Tests.N.L.valIso.fwd_bwd b⟩, fun hb => ?_⟩
  obtain ⟨v', hv, rfl⟩ := ht.mp hb
  have e : Cleap.Tests.N.L.toVal (Cleap.Tests.N.L.valIso.fwd v') = v' :=
    Cleap.Tests.N.L.valIso.bwd_fwd v'
  rw [e]; exact hv

/-- `two_paired_L` (step N1) from the generic pairing. -/
theorem two_paired_L' : AtomPaired.SourceLevelA twoGuards.ctx AtomPaired.twoT AtomPaired.encN
    twoGuards.L := SourceLevelA.of_ref two_paired_gen

theorem letChoice_paired_L : AtomPaired.SourceLevelA letChoice.ctx (source% letChoice)
    AtomPaired.encN letChoice.L := SourceLevelA.of_ref letChoice_paired

/-! ## Mutants: the pairing fails where the lifter goes wrong

Each mutant is the program a faulty lifter would generate for an example's source; the
pairing of the example's source with the mutant fails, by a joint answer of the mutant
(computed) that the source does not observe (by inversion of `Derives`). -/

open Cleap.Tests in
/-- `rep1` (`atom!(x + x ≤ 2)`) with the repeated operand dropped: `atom!(x ≤ 2)`. -/
@[logic] def rep1M : N := let x : N := free; atom!(x ≤ 2) &> x

open Cleap.Tests in
/-- `letChoice` with the bound choice duplicated (run-time choice): the `match` reads a second
copy, so `c` and the scrutinee can take different sides. -/
@[logic] def letChoiceM : N :=
  let c : N := N.zero <|> N.succ N.zero
  let c' : N := N.zero <|> N.succ N.zero
  let d : N := match c' with
    | .zero => N.succ (N.succ N.zero)
    | .succ p => p
  atom!(c + d ≥ 2) &> c

/-- `x + x ≤ 2` excludes 2. -/
theorem rep1_not_two : ¬ Obs (source% rep1) (Val.ofNat 2) := by
  rintro ⟨-, h⟩
  obtain ⟨u, -, h2⟩ := Derives.let_iff.mp h
  rcases Derives.guard_iff.mp h2 with h3 | ⟨hc, hv⟩
  · cases h3
  have hu : Val.ofNat 2 = u := (Total.ofNat 2).le_eq (Derives.var_iff.mp hv)
  subst hu
  rcases Derives.atom_iff.mp hc with hb | ⟨-, s, hs, ht⟩
  · cases hb
  have e : s = 4 := Option.some.inj hs.symm
  subst e
  exact absurd ht (by decide)

/-- With one operand, 2 is an answer. -/
theorem rep1M_answers_two :
    KicsLean.answersA rep1M.ctx (fun n s => (rep1M.L n s).toRef) 2 :=
  ⟨3, val (upd (fun _ => gn 0) [0] (gn 2)), AtomPaired.coherent_val _,
    wellTyped_val ((rootsOK_zero (by natOnly_tac rep1M.ctx rep1M.ctxR)).upd_data rfl 2), by decide +kernel⟩

/-- **The dropped operand is caught.** -/
theorem rep1M_unpaired : ¬ AtomPaired.SourceLevelA rep1M.ctx (source% rep1) AtomPaired.encNat
    fun n s => (rep1M.L n s).toRef := fun h =>
  rep1_not_two (by rw [← encNat_eq]; exact (h 2).mpr rep1M_answers_two)

/-- `letChoice` observes 0 only: `c = 1` makes `d = 0` and `1 + 0 ≥ 2` false. -/
theorem letChoice_not_one : ¬ Obs (source% letChoice) (Val.ofNat 1) := by
  rintro ⟨-, h⟩
  obtain ⟨uc, -, h1⟩ := Derives.let_iff.mp h
  obtain ⟨ud, hd, h2⟩ := Derives.let_iff.mp h1
  rcases Derives.guard_iff.mp h2 with h3 | ⟨hc, hv⟩
  · cases h3
  have hu : Val.ofNat 1 = uc := (Total.ofNat 1).le_eq (Derives.var_iff.mp hv)
  subst hu
  rcases Derives.atom_iff.mp hc with hb | ⟨-, s, hs, ht⟩
  · cases hb
  rcases Derives.caseNat_iff.mp hd with rfl | ⟨hz, -⟩ | ⟨u, hsu, hf⟩
  · cases hs
  · exact nomatch Derives.var_iff.mp hz
  · have hl : Val.succ u ⊑ Val.succ .nzero := Derives.var_iff.mp hsu
    cases hl with
    | succ hl =>
      have hdl : ud ⊑ u := Derives.var_iff.mp hf
      rcases Cleap.Source.Le.nzero_iff.mp (hdl.trans hl) with rfl | rfl
      · cases hs
      · have e : s = -1 := Option.some.inj hs.symm
        subst e
        exact absurd ht (by decide)

/-- With the choice duplicated, `c = 1` and `c' = 0` give `d = 2` and the answer 1. -/
theorem letChoiceM_answers_one :
    KicsLean.answersA letChoiceM.ctx (fun n s => (letChoiceM.L n s).toRef) 1 :=
  ⟨3, val (upd (fun _ => gn 0) [0] (.app 1 [])), AtomPaired.coherent_val _,
    wellTyped_val ((rootsOK_zero (by natOnly_tac letChoiceM.ctx letChoiceM.ctxR)).upd_branch rfl _),
    by decide +kernel⟩

/-- **Run-time choice is caught.** -/
theorem letChoiceM_unpaired : ¬ AtomPaired.SourceLevelA letChoiceM.ctx (source% letChoice)
    AtomPaired.encNat fun n s => (letChoiceM.L n s).toRef := fun h =>
  letChoice_not_one (by rw [← encNat_eq]; exact (h 1).mpr letChoiceM_answers_one)

/-! ## Pins -/

/-- info: 'Cleap.Bridge.AtomPairedGen.two_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.between_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms between_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.rep1_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rep1_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.rep2_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rep2_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.gt_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gt_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.evens_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evens_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.predAtom_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms predAtom_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.letChoice_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms letChoice_sound

/-- info: 'Cleap.Bridge.AtomPairedGen.dropped_operand' does not depend on any axioms -/
#guard_msgs in #print axioms dropped_operand

/-- info: 'Cleap.Bridge.AtomPairedGen.two_paired'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_paired'

/-- info: 'Cleap.Bridge.AtomPairedGen.between_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms between_paired

/-- info: 'Cleap.Bridge.AtomPairedGen.rep1_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rep1_paired

/-- info: 'Cleap.Bridge.AtomPairedGen.rep2_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rep2_paired

/-- info: 'Cleap.Bridge.AtomPairedGen.gt_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gt_paired

/-- info: 'Cleap.Bridge.AtomPairedGen.evens_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evens_paired

/-- info: 'Cleap.Bridge.AtomPairedGen.predAtom_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms predAtom_paired

/-- info: 'Cleap.Bridge.AtomPairedGen.letChoice_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms letChoice_paired

/-- info: 'Cleap.Bridge.AtomPairedGen.two_paired_L'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_paired_L'

/-- info: 'Cleap.Bridge.AtomPairedGen.letChoice_paired_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms letChoice_paired_L

/-- info: 'Cleap.Bridge.AtomPairedGen.rep1M_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rep1M_unpaired

/-- info: 'Cleap.Bridge.AtomPairedGen.letChoiceM_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms letChoiceM_unpaired

/-- info: audit: 251 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 250 none, 1 propext + Quot.sound; 407 generated proofs, structural, executable, profiles: 203 none, 204 propext + Quot.sound -/
#guard_msgs in
#audit_generated

end Cleap.Bridge.AtomPairedGen
