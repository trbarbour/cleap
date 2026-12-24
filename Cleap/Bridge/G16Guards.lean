import Cleap.Bridge.G15Open
import Cleap.Bridge.G15Atom
import Cleap.Bridge.G14Numeral
library_module bridge

/-!
# Cleap.Bridge.G16Guards: several guards before a result, one at a time (step G16)

doc/TASK-G16.md E1 to E7. A program such as `atom!(p.1 = p.2) &> atom!(1 ≤ p.1) &> p` runs as a list of **layers**
around its result: a guard that posts an atom, or the opening of an unknown pair (a `match`).

* **The program side** (`below`, `Meaning`, `semA_below`): by induction on the layers, the program means `w` exactly
  when each guard's atom is true and the result means `w`. A layer is taken off at a time and what is left has the
  same form, so one guard is the list of one (E1). An opening changes no value (step G15.1), wherever it stands:
  before the guards or after them (E7).
* **The source side** (`RS`, `RC`): the readers of a term against a relation. `FS` and `FC` are the case of a
  relation that says "an instance of this runtime term". `RS.guard` puts a guard in front, `RS.name` a binding.
* **Demand** (E2): the source's guard gives `⊥` where its condition doesn't succeed, whatever is behind it
  (`hidden`), and the program looks at nothing behind a false atom (`semA_hidden`). So the conjunction in the graph
  says nothing of a second guard that the first hides.
* **Fields and their names** (E6): `DetT.proj`, a projection of a variable is deterministic; `num_field`, what an
  atom reads of it; `Reads.field`, what a result reads of it. A name bound to one is read as the field itself.
-/

namespace Cleap.Bridge.G16Guards

open KicsLean
open Cleap.Source (Val Ty Tm Derives Env Ctx Var)
open Cleap.Bridge.PairFrame (OK)
open Cleap.Bridge.G15Open (SoleChoice semA_open_one)

/-- **A layer of a program around its result**: the opening of an unknown pair on a root, by a `match` (`opening`) or
by a number built on one of its fields (`forced`: the same choice, written without the failing alternatives), or a
guard with its own identity and the atom it posts (E3), or (step G17.2) the place where an unknown is bound, on its
root (`unknown`). -/
inductive Layer where
  | opening (q : List Nat)
  | forced (q : List Nat)
  | guard (g : ID) (a : LinAtom)
  | unknown (q : List Nat)

/-- One layer around a term. -/
def Layer.around {γ : Type} [NonDet γ] : Layer → γ → γ
  | .opening q, u => Prod.L.narrow (α := Cleap.Std.N.L) (β := Cleap.Std.N.L) (.prog q) fun _ => u
  | .forced q, u => NonDet.choice (.prog q) [2] fun _ => u
  | .guard g a, u => NonDet.guard g (.atom a) u
  | .unknown _, u => u

/-- `t` below the layers `ls`, outermost first. -/
def below {γ : Type} [NonDet γ] : List Layer → γ → γ
  | [], t => t
  | l :: ls, t => l.around (below ls t)

/-- **What the layers say** in front of a result that says `R`: each guard's atom, in order, and `R`. An opening
says nothing. -/
def Meaning (σ : Valuation) (R : Prop) : List Layer → Prop
  | [] => R
  | .opening _ :: ls | .forced _ :: ls => Meaning σ R ls
  | .guard _ a :: ls => a.truth σ = true ∧ Meaning σ R ls
  | .unknown _ :: ls => Meaning σ R ls

/-- Every opening is on a root typed as a pair of numbers, and every unknown on a root that has a type. -/
def Opens (S : TypingCtx) : List Layer → Prop
  | [] => True
  | .opening q :: ls | .forced q :: ls => S q = some (.data (.prod .nat .nat)) ∧ Opens S ls
  | .guard _ _ :: ls => Opens S ls
  | .unknown q :: ls => (S q).isSome = true ∧ Opens S ls

instance instDecidableOpens (S : TypingCtx) : (ls : List Layer) → Decidable (Opens S ls)
  | [] => .isTrue trivial
  | .opening _ :: ls | .forced _ :: ls => @instDecidableAnd _ _ _ (instDecidableOpens S ls)
  | .guard _ _ :: ls => instDecidableOpens S ls
  | .unknown _ :: ls => @instDecidableAnd _ _ _ (instDecidableOpens S ls)

/-- The identities of the guards, in order. -/
def guardIds : List Layer → List ID
  | [] => []
  | .opening _ :: ls | .forced _ :: ls => guardIds ls
  | .guard g _ :: ls => g :: guardIds ls
  | .unknown _ :: ls => guardIds ls

/-- The identity of a guard is no part of what it says: exchanging the identities of two guards, or giving one to
both, changes the key equation and not the meaning. -/
theorem meaning_ids {σ : Valuation} {R : Prop} (g g' : ID) (a : LinAtom) (ls : List Layer) :
    Meaning σ R (.guard g a :: ls) = Meaning σ R (.guard g' a :: ls) := rfl

/-- Two guards that stand next to each other may be exchanged: the meaning is a conjunction. -/
theorem meaning_swap {σ : Valuation} {R : Prop} (g₁ g₂ : ID) (a₁ a₂ : LinAtom) (ls : List Layer) :
    Meaning σ R (.guard g₁ a₁ :: .guard g₂ a₂ :: ls) ↔ Meaning σ R (.guard g₂ a₂ :: .guard g₁ a₁ :: ls) :=
  and_left_comm

/-- Two equal atoms are two guards and one condition (E3). -/
theorem meaning_twice {σ : Valuation} {R : Prop} (g₁ g₂ : ID) (a : LinAtom) (ls : List Layer) :
    Meaning σ R (.guard g₁ a :: .guard g₂ a :: ls) ↔ Meaning σ R (.guard g₁ a :: ls) :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

section Program

variable {γ δ : Type} [NonDet γ] [Normalize γ] [Semantics γ δ] [Simulates γ δ] [TermTyping γ δ]
  [BranchTerm γ δ] [JointSem γ δ] [LawfulJoint γ δ] {S : TypingCtx}

/-- **One guard**: the program under it means `w` where its atom is true and what it guards means `w`. -/
theorem semA_guard_iff (σ : Valuation) (g : ID) (a : LinAtom) (u : γ) (w : δ) :
    JointSem.semA σ (NonDet.guard g (.atom a) u) = .value w ↔ a.truth σ = true ∧ JointSem.semA σ u = .value w := by
  rw [← LawfulJoint.semA_eq, ← LawfulJoint.semA_eq, BranchTerm.semA_guard]
  split <;> simp_all

/-- **Nothing behind a false guard is looked at** (E2): whatever stands there, a failure or a program cut by fuel,
the program means a failure and not a cut. -/
theorem semA_hidden (σ : Valuation) (g : ID) {a : LinAtom} (h : a.truth σ ≠ true) (u : γ) :
    JointSem.semA (β := δ) σ (NonDet.guard g (.atom a) u) = .fail := by
  rw [← LawfulJoint.semA_eq, BranchTerm.semA_guard]
  simp [h]

omit [NonDet γ] [Normalize γ] [Semantics γ δ] [Simulates γ δ] [TermTyping γ δ] [BranchTerm γ δ] [JointSem γ δ]
  [LawfulJoint γ δ] in
/-- A well-typed valuation takes the one constructor of a pair. -/
theorem pair_chosen {σ : Valuation} (hσ : OK S σ) {q : List Nat} (hq : S q = some (.data (.prod .nat .nat))) :
    choose σ (.prog q) [2] = some 0 := by
  have ht : matchesTypeCode (.prod .nat .nat) (σ (.prog q)) = true :=
    hσ.2 (.prog q) _ (by simp only [typeCodeOf, hq])
  obtain ⟨g₁, g₂, hs, -, -⟩ := Cleap.Std.ProdProjSem.prod_shape ht
  unfold choose; rw [hs]; rfl

/-- **The layers, one at a time** (E1): where the result means `w` exactly when `R`, the program means it exactly
when the layers say so in front of `R`. -/
theorem semA_below (c : SoleChoice γ δ) {σ : Valuation} (hσ : OK S σ) {t : γ} {w : δ} {R : Prop}
    (ht : JointSem.semA σ t = .value w ↔ R) :
    ∀ {ls : List Layer}, Opens S ls → (JointSem.semA σ (below ls t) = .value w ↔ Meaning σ R ls)
  | [], _ => ht
  | .opening q :: ls, h => by
    show JointSem.semA σ ((Layer.opening q).around (below ls t)) = _ ↔ _
    unfold Layer.around
    rw [semA_open_one c hσ h.1]
    exact semA_below c hσ ht h.2
  | .forced q :: ls, h => by
    show JointSem.semA σ ((Layer.forced q).around (below ls t)) = _ ↔ _
    unfold Layer.around
    rw [c.semA_choice (pair_chosen hσ h.1)]
    exact semA_below c hσ ht h.2
  | .guard g a :: ls, h => (semA_guard_iff σ g a (below ls t) w).trans
      (and_congr_right fun _ => semA_below c hσ ht (ls := ls) h)
  | .unknown _ :: ls, h => semA_below c hσ ht (ls := ls) h.2

omit [NonDet γ] [Normalize γ] [Semantics γ δ] [Simulates γ δ] [TermTyping γ δ] [BranchTerm γ δ] [JointSem γ δ]
  [LawfulJoint γ δ] in
/-- Layers in front of nothing say nothing that holds. -/
theorem meaning_false {σ : Valuation} (ls : List Layer) : ¬ Meaning σ False ls := by
  induction ls with
  | nil => exact id
  | cons l ls ih =>
    cases l with
    | opening _ | forced _ | unknown _ => exact ih
    | guard _ _ => exact fun h => ih h.2

/-- A result that posts no atom means its instances. -/
theorem noAtom_value {t : γ} (na : BranchTerm.NoAtom t) (σ : Valuation) (w : δ) :
    JointSem.semA σ t = .value w ↔ Instance σ t w := by
  rw [← LawfulJoint.semA_eq, BranchTerm.noAtom_semA σ na]
  rfl

/-- **The readers' equivalence for a layered program** that is the same at every fuel. `G` is the first guard's
condition and `R` what the rest says; both are read off the layers (`hM`). -/
theorem layered_value (c : SoleChoice γ δ) {P : Program γ} {t : γ} {ls : List Layer} {G : Valuation → Prop}
    {R : Valuation → δ → Prop} (h : ∀ n, P n Supply.root = below ls t) (ho : Opens S ls)
    (na : BranchTerm.NoAtom t) (hM : ∀ σ w, Meaning σ (Instance σ t w) ls ↔ G σ ∧ R σ w)
    (n : Nat) (σ : Valuation) (w : δ) (hσ : OK S σ) :
    JointSem.semA σ (P n Supply.root) = .value w ↔ G σ ∧ R σ w := by
  rw [h n]
  exact (semA_below c hσ (noAtom_value na σ w) ho).trans (hM σ w)

/-- **The same for a program that a `match` cuts at fuel 0** (E7): `ls₀` are the layers down to its first opening.
From fuel 1 on it is the layers around the result. -/
theorem layered_value_cut (c : SoleChoice γ δ) {P : Program γ} {t : γ} {ls₀ ls : List Layer}
    {G : Valuation → Prop} {R : Valuation → δ → Prop} (h₀ : P 0 Supply.root = below ls₀ NonDet.cut)
    (h : ∀ n, P (n + 1) Supply.root = below ls t) (ho₀ : Opens S ls₀) (ho : Opens S ls)
    (na : BranchTerm.NoAtom t) (hM : ∀ σ w, Meaning σ (Instance σ t w) ls ↔ G σ ∧ R σ w)
    (n : Nat) (σ : Valuation) (w : δ) (hσ : OK S σ) :
    JointSem.semA σ (P n Supply.root) = .value w ↔ (n ≠ 0 ∧ G σ) ∧ R σ w := by
  cases n with
  | zero =>
    rw [h₀, semA_below c hσ (iff_false_intro (c.semA_cut σ w)) ho₀]
    exact ⟨fun h => absurd h (meaning_false ls₀), fun h => absurd rfl h.1.1⟩
  | succ n =>
    rw [h n]
    exact ((semA_below c hσ (noAtom_value na σ w) ho).trans (hM σ w)).trans
      ⟨fun h => ⟨⟨Nat.succ_ne_zero n, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

end Program

section Source

variable {β : Type} {c : Ty} [Faithful β c] {Γ : Ctx} {S : TypingCtx} {E : Valuation → Env Γ}

/-- **Soundness of a term's reader**, against the relation `R` between valuations and results. -/
def RS (S : TypingCtx) (E : Valuation → Env Γ) (e : Tm Γ c) (R : Valuation → β → Prop) : Prop :=
  ∀ σ (w : β), OK S σ → R σ w → Derives (E σ) e (Faithful.enc w)

/-- **Completeness of a term's reader**, keeping the valuation. -/
def RC (S : TypingCtx) (E : Valuation → Env Γ) (e : Tm Γ c) (R : Valuation → β → Prop) : Prop :=
  ∀ σ (w : β), OK S σ → Derives (E σ) e (Faithful.enc w) → R σ w

variable {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Valuation → β → Prop}

/-- **A guard in front**, soundness: its condition succeeds and the rest derives the result. The condition's reader
is the one the joint route gives a first guard, which holds at every fuel. -/
theorem RS.guard (hG : ∀ n σ, OK S σ → G n σ → Derives (E σ) ec .one) (h : RS S E e R) :
    RS S E (.guard ec e) (fun σ w => G 0 σ ∧ R σ w) :=
  fun σ w hσ hr => Derives.guard_iff.mpr (.inr ⟨hG 0 σ hσ hr.1, h σ w hσ hr.2⟩)

/-- **A guard in front**, completeness: a total result has derived the condition. -/
theorem RC.guard (hG : ∀ n σ, OK S σ → Derives (E σ) ec .one → G n σ) (h : RC S E e R) :
    RC S E (.guard ec e) (fun σ w => G 0 σ ∧ R σ w) :=
  fun σ w hσ d => ⟨hG 0 σ hσ (G15Open.guard_split d).1, h σ w hσ (G15Open.guard_split d).2⟩

variable {a : Ty} {b : Tm Γ a} {f : Env Γ → Val a} {t : Tm (a :: Γ) c}

/-- **A binding in front**, soundness: the rest is read with the name bound to the one value of a deterministic
term. A second name of a pair (`match p`, `let q := p`) is the case of a variable: it names the same unknown (E6). -/
theorem RS.name (d : Cleap.Bridge.DetBind.DetT b f) (h : RS S (fun σ => .cons (f (E σ)) (E σ)) t R) :
    RS S E (.let_ b t) R :=
  fun σ w hσ hr => (Cleap.Bridge.DetBind.derives_let_det d).mpr (h σ w hσ hr)

/-- **A binding in front**, completeness. -/
theorem RC.name (d : Cleap.Bridge.DetBind.DetT b f) (h : RC S (fun σ => .cons (f (E σ)) (E σ)) t R) :
    RC S E (.let_ b t) R :=
  fun σ w hσ hd => h σ w hσ ((Cleap.Bridge.DetBind.derives_let_det d).mp hd)

omit [Faithful β c] in
/-- **What a guard hides is not demanded** (E2): where the condition doesn't succeed, the guarded term derives the
undefined value only, whatever stands behind it. -/
theorem hidden {ρ : Env Γ} (h : ¬ Derives ρ ec .one) (e : Tm Γ c) (v : Val c) :
    Derives ρ (.guard ec e) v ↔ v = .bot :=
  Derives.guard_iff.trans ⟨fun h' => h'.resolve_right fun h'' => h h''.1, .inl⟩

/-- A binding in front of an atom's reader (E6). -/
theorem name_reader {ρ : Env Γ} {t : Tm (a :: Γ) .bit} {A : Prop} (d : Cleap.Bridge.DetBind.DetT b f)
    (h : A ↔ Derives (.cons (f ρ) ρ) t .one) : A ↔ Derives ρ (.let_ b t) .one :=
  h.trans (Cleap.Bridge.DetBind.derives_let_det d).symm

end Source

/-! ## Fields of an unknown pair, by any name -/

section Field

open Cleap.Bridge.PairEnvAtom (Proj)
open Cleap.Bridge.PairEnv (valOf)

/-- The field of a value: `⊥` where the pair is undefined. -/
def fieldV (k : Proj) : Val (.pair .nat .nat) → Val .nat
  | .bot => .bot
  | .pair u v => k.val u v

/-- **A projection of a variable is deterministic**: the field of the value it is bound to. -/
theorem DetT.proj {Γ : Ctx} (k : Proj) (x : Var Γ (.pair .nat .nat)) :
    Cleap.Bridge.DetBind.DetT (k.tm (.var x)) (fun ρ => fieldV k (ρ.get x)) := by
  refine ⟨fun ρ w => ?_, fun ρ ρ' hl => ?_⟩
  · cases k with
    | fst =>
      show Derives ρ (.fst (.var x)) w ↔ _
      rw [Derives.fst_iff, Derives.var_iff]
      cases ρ.get x with
      | bot =>
        constructor
        · rintro (rfl | h)
          · exact .bot
          · cases h
        · intro h; exact .inl (Cleap.Source.Le.bot_iff.mp h)
      | pair u v =>
        constructor
        · rintro (rfl | h)
          · exact .bot
          · cases h with | pair h₁ _ => exact h₁
        · intro h; exact .inr (.pair h .bot)
    | snd =>
      show Derives ρ (.snd (.var x)) w ↔ _
      rw [Derives.snd_iff, Derives.var_iff]
      cases ρ.get x with
      | bot =>
        constructor
        · rintro (rfl | h)
          · exact .bot
          · cases h
        · intro h; exact .inl (Cleap.Source.Le.bot_iff.mp h)
      | pair u v =>
        constructor
        · rintro (rfl | h)
          · exact .bot
          · cases h with | pair _ h₂ => exact h₂
        · intro h; exact .inr (.pair .bot h)
  · have h := hl _ x
    show fieldV k (ρ.get x) ⊑ fieldV k (ρ'.get x)
    revert h
    generalize ρ.get x = u
    generalize ρ'.get x = u'
    intro h
    cases h with
    | bot => exact .bot
    | pair h₁ h₂ => cases k <;> assumption

variable {S : TypingCtx} {q : List Nat}

/-- **What an atom reads of a field**: the unknown on the field's ID, whichever name the program reached it by. -/
theorem num_field {σ : Valuation} (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat))) (k : Proj) :
    (fieldV k (valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))).num? =
      (⟨some (.arg k.idx (.prog q)), 0⟩ : Cleap.Bridge.G15Atom.Operand).read σ := by
  obtain ⟨u₁, u₂, e₀, e₁, hv⟩ :=
    PairEnvAtom.pair_rootF (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) hσ hq
  rw [hv]
  show (k.val _ _).num? = _
  rw [PairEnvAtom.fields_read (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) e₀ e₁ k]
  simp [Cleap.Bridge.G15Atom.Operand.read]

section Atom

open Cleap.Bridge.PairEnvAtom (letProj extCtx relOf)
open Cleap.Bridge.PairEnvAtomMixed (postedTermsM GSAm GCAm)

variable {σ : Valuation} {Γ : Ctx} {ρ : Env Γ} {x : Var Γ (.pair .nat .nat)} {outer : Var Γ .nat → Option ID}

/-- `GSAm` at one environment: behind a binding the environment is no longer a function applied to the valuation,
and the reader of an atom only looks at the one it is read in. -/
theorem fieldsS (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat)))
    (he : ρ.get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))
    (ho : ∀ u i, outer u = some i → (ρ.get u).num? = KicsLean.N.L.decode (σ i))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTermsM q outer ks ops = some ts) (r : Cleap.Source.Rel) (d : Int)
    (ht : (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true) : Derives ρ (letProj ks x (.atom r ops d)) .one :=
  GSAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) (E := fun _ => ρ) hσ hq he ho ks ops hts r d ht

/-- `GCAm` at one environment. -/
theorem fieldsC (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat)))
    (he : ρ.get x = valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L))
    (ho : ∀ u i, outer u = some i → (ρ.get u).num? = KicsLean.N.L.decode (σ i))
    (ks : List Proj) (ops : List (Int × Var (extCtx Γ ks) .nat)) {ts : List (ID × Int)}
    (hts : postedTermsM q outer ks ops = some ts) (r : Cleap.Source.Rel) (d : Int)
    (hd : Derives ρ (letProj ks x (.atom r ops d)) .one) : (⟨ts, d, relOf r⟩ : LinAtom).truth σ = true :=
  GCAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L) (E := fun _ => ρ) hσ hq he ho ks ops hts r d hd

end Atom

/-- **What a result reads of a named field**: the field's hole reads the field. -/
theorem Reads.field (hq : S q = some (.data (.prod .nat .nat))) (k : Proj) :
    Cleap.Bridge.ChoiceBind.Reads S
      (fun σ => fieldV k (valOf (a := .pair .nat .nat) σ
        (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)))
      (Cleap.Std.N.L.hole (.arg k.idx (.prog q))) := by
  intro σ hσ u
  let E : Valuation → Env [.pair .nat .nat] := fun σ => .cons (valOf (a := .pair .nat .nat) σ
    (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)) .nil
  have hd := (DetT.proj k (Var.here : Var [.pair .nat .nat] _)).derives (E σ) (Faithful.enc u)
  exact ⟨fun i => hd.mp (PairEnvAtom.FS.proj (E := E) hq (fun _ => rfl) k σ u hσ i),
    fun h => PairEnvAtom.FC.proj (E := E) hq (fun _ => rfl) k σ u hσ (hd.mpr h)⟩

/-- The same through the pair's sole constructor (`Prod.L.fstO`, `Prod.L.sndO`), as a named field is lifted. -/
theorem Reads.fieldO (hq : S q = some (.data (.prod .nat .nat))) (k : Proj) :
    Cleap.Bridge.ChoiceBind.Reads S
      (fun σ => fieldV k (valOf (a := .pair .nat .nat) σ
        (Prod.L.hole (.prog q) : Prod.L Cleap.Std.N.L Cleap.Std.N.L)))
      (Cleap.Std.N.L.choice (.prog q) [2] fun _ => Cleap.Std.N.L.hole (.arg k.idx (.prog q))) := by
  intro σ hσ u
  rw [← Reads.field hq k σ hσ u]
  unfold Instance
  rw [PairEnvAtom.sem_sole_choice hσ hq]

end Field

end Cleap.Bridge.G16Guards

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.G16Guards.semA_below' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.semA_below
/--
info: 'Cleap.Bridge.G16Guards.layered_value' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.layered_value
/--
info: 'Cleap.Bridge.G16Guards.layered_value_cut' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.layered_value_cut
/--
info: 'Cleap.Bridge.G16Guards.RS.guard' does not depend on any axioms
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.RS.guard
/--
info: 'Cleap.Bridge.G16Guards.RC.guard' does not depend on any axioms
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.RC.guard
/--
info: 'Cleap.Bridge.G16Guards.RS.name' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.RS.name
/--
info: 'Cleap.Bridge.G16Guards.RC.name' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.RC.name
/--
info: 'Cleap.Bridge.G16Guards.hidden' does not depend on any axioms
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.hidden
/--
info: 'Cleap.Bridge.G16Guards.num_field' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.num_field
/--
info: 'Cleap.Bridge.G16Guards.Reads.fieldO' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.G16Guards.Reads.fieldO
