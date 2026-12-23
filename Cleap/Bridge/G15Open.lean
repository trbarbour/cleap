import Cleap.Bridge.PairEnvAtomMixed
import Cleap.Bridge.PairEnvJoint
library_module bridge

/-!
# Cleap.Bridge.G15Open: a match on a free pair, read as one opening (step G15.1)

doc/TASK-G15.md Y1 to Y3. `match p with | (x, y) => t`, where `p` is an unknown pair on the root `q`, runs as
`Prod.L.narrow (.prog q) k`: a choice on the root with **one** alternative, the pair of the two field holes.
Under a well-typed valuation that alternative is always the one taken, so the program means what `t` means
with the fields bound to the two holes.

* `openAt qs t`: `t` below the openings of the pairs on the roots `qs`, outermost first. The fields' holes are
  named by the pair's root, so `t` reads the same two unknowns wherever it reads the pair (Y2).
* `SoleChoice`: what a result type's joint meaning must say of a choice. Two instances, the pair and the number.
* `open_value`: opening pairs that are typed as pairs of numbers changes no value.
* `opened_value`: the readers' equivalence for a program that is `cut` below its first opening at fuel 0 (a
  `match` spends fuel) and the opened guard at every later fuel. Fuel 0 has no value, so the guard reader
  carries `n ≠ 0`.
* `FS.rebuilt`, `FC.rebuilt`: the readers of the pair itself below its `match`, where the lifter puts the pair of
  the two field holes.
* `unknown_opens`: a `match` on an unknown demands nothing, the ground for reading one as a source `let`.
-/

namespace Cleap.Bridge.G15Open

open KicsLean
open Cleap.Source (Val Ty Tm Derives Env Ctx)
open Cleap.Bridge.PairFrame (OK)

/-- **The joint meaning of a choice**, for a result type: the alternative that the valuation chooses. Evidence
passed by name, not a class: an instance on the lift of a number or a pair would belong to its owner. -/
structure SoleChoice (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
    [TermTyping α β] [BranchTerm α β] [JointSem α β] : Prop where
  /-- A choice whose decision picks alternative `k` means that alternative. -/
  semA_choice : ∀ {σ : Valuation} {i : ID} {ars : List Nat} {alts : Nat → α} {k : Nat},
    choose σ i ars = some k → JointSem.semA σ (NonDet.choice i ars alts) = JointSem.semA σ (alts k)
  /-- A program cut by fuel has no value. -/
  semA_cut : ∀ (σ : Valuation) (w : β), JointSem.semA σ (NonDet.cut : α) ≠ .value w
  /-- A choice posts an atom only where one of its alternatives does. -/
  noAtom_choice : ∀ {i : ID} {ars : List Nat} {alts : Nat → α}, (∀ k, BranchTerm.NoAtom (alts k)) →
    BranchTerm.NoAtom (NonDet.choice i ars alts)
  noAtom_fail : BranchTerm.NoAtom (NonDet.fail : α)
  noAtom_cut : BranchTerm.NoAtom (NonDet.cut : α)

/-- The number's. -/
theorem soleN : SoleChoice Cleap.Std.N.L Cleap.Std.N where
  semA_choice h := by
    show Sem.map _ (KicsLean.N.L.semA _ (Cleap.Std.N.L.toRef _)) =
      Sem.map _ (KicsLean.N.L.semA _ (Cleap.Std.N.L.toRef _))
    congr 1
    show KicsLean.N.L.semA _ (.choice _ _ _) = _
    simp only [KicsLean.N.L.semA, h]
  semA_cut _ _ h := by cases h
  noAtom_choice h := by
    show KicsLean.N.L.NoAtom (Cleap.Std.N.L.toRef (.choice _ _ _))
    simp only [Cleap.Std.N.L.toRef]
    exact .choice h
  noAtom_fail := .fail
  noAtom_cut := .cut

/-- The pair's. -/
theorem solePair {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
    [TermTyping α α'] [BranchTerm α α'] [NonDet β] [Normalize β] [Semantics β β']
    [Simulates β β'] [TermTyping β β'] [BranchTerm β β'] : SoleChoice (Prod.L α β) (α' × β') where
  semA_choice h := by
    show Cleap.Std.ProdBranch.semA _ (Prod.L.choice _ _ _) = Cleap.Std.ProdBranch.semA _ _
    simp only [Cleap.Std.ProdBranch.semA, h]
  semA_cut _ _ h := by cases h
  noAtom_choice h := .choice h
  noAtom_fail := .fail
  noAtom_cut := .cut

/-- `t` below the openings of the pairs of numbers on the roots `qs`, outermost first. -/
def openAt {γ : Type} [NonDet γ] (qs : List (List Nat)) (t : γ) : γ :=
  qs.foldr (fun q u => Prod.L.narrow (α := Cleap.Std.N.L) (β := Cleap.Std.N.L) (.prog q) fun _ => u) t

section Open

variable {γ δ : Type} [NonDet γ] [Normalize γ] [Semantics γ δ] [Simulates γ δ] [TermTyping γ δ]
  [BranchTerm γ δ] [JointSem γ δ] {S : TypingCtx} {σ : Valuation}

/-- **Opening a pair changes no value** (Y1): the sole alternative is the one a well-typed valuation takes. -/
theorem semA_open_one (c : SoleChoice γ δ) (hσ : OK S σ) {q : List Nat} (hq : S q = some (.data (.prod .nat .nat))) (u : γ) :
    JointSem.semA σ (Prod.L.narrow (α := Cleap.Std.N.L) (β := Cleap.Std.N.L) (.prog q) fun _ => u) =
      JointSem.semA σ u := by
  have ht : matchesTypeCode (.prod .nat .nat) (σ (.prog q)) = true :=
    hσ.2 (.prog q) _ (by simp only [typeCodeOf, hq])
  obtain ⟨g₁, g₂, hs, -, -⟩ := Cleap.Std.ProdProjSem.prod_shape ht
  have hch : choose σ (.prog q) [2] = some 0 := by unfold choose; rw [hs]; rfl
  exact c.semA_choice hch

/-- Every root of the list is typed as a pair of numbers. -/
def PairRoots (S : TypingCtx) : List (List Nat) → Prop
  | [] => True
  | q :: qs => S q = some (.data (.prod .nat .nat)) ∧ PairRoots S qs

instance (S : TypingCtx) : (qs : List (List Nat)) → Decidable (PairRoots S qs)
  | [] => .isTrue trivial
  | _ :: qs => @instDecidableAnd _ _ _ (instDecidablePairRoots S qs)

/-- **Opening pairs changes no value**, for any number of openings. -/
theorem semA_openAt (c : SoleChoice γ δ) (hσ : OK S σ) : ∀ {qs : List (List Nat)}, PairRoots S qs → ∀ u : γ,
    JointSem.semA σ (openAt qs u) = JointSem.semA σ u
  | [], _, _ => rfl
  | _ :: _, h, u => (semA_open_one c hσ h.1 _).trans (semA_openAt c hσ h.2 u)

/-- **The readers of an opened program** (Y1, Y3): cut below its first openings at fuel 0, and the openings
around `t` at every later fuel. Where `t` means `w` exactly when both readers hold, so does the program, at
every fuel but 0. -/
theorem opened_value (c : SoleChoice γ δ) {P : Program γ} {t : γ} {qs₀ qs : List (List Nat)} {G : Valuation → Prop}
    {R : Valuation → δ → Prop} (h₀ : P 0 Supply.root = openAt qs₀ NonDet.cut)
    (h : ∀ n, P (n + 1) Supply.root = openAt qs t) (hq₀ : PairRoots S qs₀) (hq : PairRoots S qs)
    (ht : ∀ σ w, JointSem.semA σ t = .value w ↔ G σ ∧ R σ w) (n : Nat) (σ : Valuation) (w : δ)
    (hσ : OK S σ) :
    JointSem.semA σ (P n Supply.root) = .value w ↔ (n ≠ 0 ∧ G σ) ∧ R σ w := by
  cases n with
  | zero =>
    rw [h₀, semA_openAt c hσ hq₀]
    exact ⟨fun h => absurd h (c.semA_cut σ w), fun h => absurd rfl h.1.1⟩
  | succ n =>
    rw [h n, semA_openAt c hσ hq, ht]
    exact ⟨fun h => ⟨⟨Nat.succ_ne_zero n, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- Opening pairs posts no atom. -/
theorem noAtom_openAt (c : SoleChoice γ δ) {u : γ} (h : BranchTerm.NoAtom u) : ∀ qs, BranchTerm.NoAtom (openAt qs u)
  | [] => h
  | _ :: qs => c.noAtom_choice fun k => by
      split
      · exact noAtom_openAt c h qs
      · exact c.noAtom_fail

/-- **The reader of an opened program without a guard**: the result's, at every fuel but 0. -/
theorem opened_result [LawfulJoint γ δ] (c : SoleChoice γ δ) {P : Program γ} {t : γ} {qs₀ qs : List (List Nat)}
    (h₀ : P 0 Supply.root = openAt qs₀ NonDet.cut) (h : ∀ n, P (n + 1) Supply.root = openAt qs t)
    (hq₀ : PairRoots S qs₀) (hq : PairRoots S qs) (na : BranchTerm.NoAtom t) (n : Nat) (σ : Valuation)
    (w : δ) (hσ : OK S σ) :
    JointSem.semA σ (P n Supply.root) = .value w ↔ n ≠ 0 ∧ Instance σ t w := by
  have ht : ∀ σ w, JointSem.semA σ t = .value w ↔ True ∧ Instance σ t w := fun σ w => by
    rw [← LawfulJoint.semA_eq, BranchTerm.noAtom_semA σ na, true_and]
    unfold Instance
    constructor <;> intro h <;> simp_all
  rw [opened_value c h₀ h hq₀ hq ht n σ w hσ, and_true]

end Open

section Readers

variable {β : Type} {c : Ty} [Faithful β c] {Γ : Ctx} {S : TypingCtx} {env : Valuation → Env Γ}
  {ec : Tm Γ .bit} {e : Tm Γ c} {G : Valuation → Prop} {R : Valuation → β → Prop}

/-- **The completeness of an opened program's readers**, for `SourceLevelA.env_rule2`: at the given valuation,
one unit of fuel later. -/
theorem completes_opened (cG : ∀ σ, OK S σ → Derives (env σ) ec .one → G σ)
    (cR : ∀ σ (w : β), OK S σ → Derives (env σ) e (Faithful.enc w) → R σ w) :
    Cleap.Bridge.PairEnvJoint.Completes S (fun _ => env) ec e (fun n σ => n ≠ 0 ∧ G σ)
      (fun _ => R) :=
  fun _ σ w hσ dc de => ⟨1, σ, hσ, ⟨Nat.one_ne_zero, cG σ hσ dc⟩, cR σ w hσ de⟩

/-- A guarded body that derives a total value has derived the guard and the result. -/
theorem guard_split {ρ : Env Γ} {b : β} (h : Derives ρ (.guard ec e) (Faithful.enc b)) :
    Derives ρ ec .one ∧ Derives ρ e (Faithful.enc b) :=
  (Derives.guard_iff.mp h).resolve_left fun hbot =>
    absurd (hbot ▸ Faithful.total b) (by intro t; cases t)

/-- **Coverage's premise** (`graphCovers_of_tele_fuel`) for an opened program with a guard: what the body
derives in the realisation, the program has at fuel 1. -/
theorem late_guard {γ : Type} [JointSem γ β] {P : Program γ} {env : Nat → Valuation → Env Γ}
    (hP : ∀ n σ (w : β), OK S σ →
      (JointSem.semA σ (P n Supply.root) = .value w ↔ (n ≠ 0 ∧ G σ) ∧ R σ w))
    (cG : ∀ n σ, OK S σ → Derives (env n σ) ec .one → G σ)
    (cR : ∀ n σ (w : β), OK S σ → Derives (env n σ) e (Faithful.enc w) → R σ w)
    (n : Nat) (σ : Valuation) (w : β) (hσ : OK S σ)
    (d : Derives (env n σ) (.guard ec e) (Faithful.enc w)) :
    ∃ m, JointSem.semA σ (P m Supply.root) = .value w :=
  ⟨1, (hP 1 σ w hσ).mpr ⟨⟨Nat.one_ne_zero, cG n σ hσ (guard_split d).1⟩, cR n σ w hσ (guard_split d).2⟩⟩

/-- **Coverage's premise** for an opened program without a guard. -/
theorem late_result {γ : Type} [JointSem γ β] {P : Program γ} {env : Nat → Valuation → Env Γ}
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ n ≠ 0 ∧ R σ w))
    (cR : ∀ n σ (w : β), OK S σ → Derives (env n σ) e (Faithful.enc w) → R σ w)
    (n : Nat) (σ : Valuation) (w : β) (hσ : OK S σ) (d : Derives (env n σ) e (Faithful.enc w)) :
    ∃ m, JointSem.semA σ (P m Supply.root) = .value w :=
  ⟨1, (hP 1 σ w hσ).mpr ⟨Nat.one_ne_zero, cR n σ w hσ d⟩⟩

/-- **The source theorem of an opened program without a guard**, stated jointly. -/
theorem _root_.Cleap.Bridge.SourceLevelA.opened_result_rule {γ : Type} [JointSem γ β] {P : Program γ}
    {bs : Cleap.Bridge.PairEnv.Binds Γ} (r : Cleap.Bridge.PairEnvKit.Real bs) (ht : r.Typed S)
    (hn : r.roots.Nodup)
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ n ≠ 0 ∧ R σ w))
    (sR : ∀ σ (w : β), OK S σ → R σ w → Derives (r.env σ) e (Faithful.enc w))
    (cR : ∀ σ (w : β), OK S σ → Derives (r.env σ) e (Faithful.enc w) → R σ w) :
    Cleap.Bridge.SourceLevelA S (Cleap.Bridge.PairEnv.lets bs e) Faithful.enc P := by
  intro w
  unfold Cleap.Source.Obs
  rw [Cleap.Bridge.PairEnv.derives_lets_iff]
  constructor
  · rintro ⟨-, ρ, hb, d⟩
    obtain ⟨σ, hσ, hle⟩ := r.realise ht hn ρ hb
    obtain ⟨m, hm⟩ := late_result (env := fun _ => r.env) hP (fun _ => cR) 0 σ w hσ (d.env_mono hle)
    exact ⟨m, σ, hσ.1, hσ.2, hm⟩
  · rintro ⟨n, σ, hc, hw, h⟩
    exact ⟨Faithful.total w, r.env σ, r.derivesB σ, sR σ w ⟨hc, hw⟩ ((hP n σ w ⟨hc, hw⟩).mp h).2⟩

omit [Faithful β c] in
/-- **The same theorem, in the binding reading**: opening pairs posts no atom, so the two readings are one. -/
theorem _root_.Cleap.Bridge.SourceLevelA.binding_of_opened {γ : Type} [NonDet γ] [Normalize γ]
    [Semantics γ β] [Simulates γ β] [TermTyping γ β] [BranchTerm γ β] [JointSem γ β] [LawfulJoint γ β]
    (sc : SoleChoice γ β) {P : Program γ} {t : γ} {qs₀ qs : List (List Nat)} {s : Tm [] c} {enc : β → Val c}
    (h₀ : P 0 Supply.root = openAt qs₀ NonDet.cut) (h : ∀ n, P (n + 1) Supply.root = openAt qs t)
    (na : BranchTerm.NoAtom t) (hs : Cleap.Bridge.SourceLevelA S s enc P) :
    Cleap.Bridge.SourceLevel S s enc P :=
  (Cleap.Bridge.SourceLevel.iff_joint fun n σ => by
    cases n with
    | zero => rw [h₀, ← LawfulJoint.semA_eq, BranchTerm.noAtom_semA σ (noAtom_openAt sc sc.noAtom_cut _)]
    | succ n => rw [h n, ← LawfulJoint.semA_eq, BranchTerm.noAtom_semA σ (noAtom_openAt sc na _)]).mpr hs

end Readers

/-- **Matching an unknown pair demands nothing** (Y3): what a body derives with any value of the pair, it
derives with a value that has the pair's constructor. So the reader's `let` of an unknown, which demands no
constructor, gives the same results as the `match`, also where the body reads no field. -/
theorem unknown_opens {Γ : Ctx} {a b c : Ty} {t : Tm (.pair a b :: Γ) c} {ρ : Env Γ} {u : Val (.pair a b)}
    {v : Val c} (h : Derives (.cons u ρ) t v) : ∃ u₁ u₂, Derives (.cons (.pair u₁ u₂) ρ) t v := by
  cases u with
  | bot =>
    exact ⟨.bot, .bot, h.env_mono (Env.Le.cons .bot fun _ _ => Cleap.Source.Le.refl _)⟩
  | pair u₁ u₂ => exact ⟨u₁, u₂, h⟩

section Rebuilt

open Cleap.Bridge.PairEnv (valOf)
open Cleap.Bridge.PairEnvKit (FS FC)
open Cleap.Bridge.PairEnvAtom (Proj pair_root proj_derives_iff)

variable {S : TypingCtx} {Γ : Ctx} {x : Cleap.Source.Var Γ (.pair .nat .nat)} {q : List Nat}
  {E : Valuation → Env Γ}

/-- An unknown pair means what the pair of its two projections means. -/
theorem var_iff_projections (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) {σ : Valuation} (hσ : OK S σ)
    {v₁ v₂ : Val .nat} :
    Derives (E σ) (.var x) (.pair v₁ v₂) ↔ Derives (E σ) (.pair (.fst (.var x)) (.snd (.var x))) (.pair v₁ v₂) := by
  obtain ⟨m₁, m₂, -, -, hv⟩ := pair_root hσ hq
  have hx := (he σ).trans hv
  rw [Derives.var_iff, hx, Derives.pair_pair_iff]
  have h₁ := proj_derives_iff hx .fst v₁
  have h₂ := proj_derives_iff hx .snd v₂
  constructor
  · intro h
    cases h with
    | pair a b => exact ⟨h₁.mpr a, h₂.mpr b⟩
  · rintro ⟨a, b⟩
    exact .pair (h₁.mp a) (h₂.mp b)

/-- **The pair itself below its `match`**, soundness: the lifter puts the opened pair in its place, the pair of
the two field holes. -/
theorem FS.rebuilt (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) :
    FS (β := Cleap.Std.N × Cleap.Std.N) S E (.var x)
      (Prod.L.mk (Cleap.Std.N.L.hole (.arg 0 (.prog q))) (Cleap.Std.N.L.hole (.arg 1 (.prog q)))) :=
  fun σ u hσ i => (var_iff_projections hq he hσ).mpr
    (PairEnvKit.FS.pair (PairEnvAtom.FS.proj hq he .fst) (PairEnvAtom.FS.proj hq he .snd) σ u hσ i)

/-- **The pair itself below its `match`**, completeness. -/
theorem FC.rebuilt (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) :
    FC (β := Cleap.Std.N × Cleap.Std.N) S E (.var x)
      (Prod.L.mk (Cleap.Std.N.L.hole (.arg 0 (.prog q))) (Cleap.Std.N.L.hole (.arg 1 (.prog q)))) :=
  fun σ u hσ d => PairEnvKit.FC.pair (PairEnvAtom.FC.proj hq he .fst) (PairEnvAtom.FC.proj hq he .snd) σ u hσ
    ((var_iff_projections hq he hσ).mp d)

end Rebuilt

end Cleap.Bridge.G15Open
