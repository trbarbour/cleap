import Cleap.Bridge.PairEnvGuard
import Cleap.Bridge.Statement
import Cleap.Bridge.BitType
import Cleap.Bridge.Encoding
import KicsLean.OpenAnswer
import Cleap.Std.Peano
import Cleap.Std.Ground
import KicsLean.Numerals
import Cleap.Bridge.DetBind
import Cleap.Bridge.ChoicePick
library_module bridge

/-!
# Cleap.Bridge.PairEnvKit: per-field evidence for the generated environment rule (steps V9.3, V9.4)

doc/TASK-V9.md W4, W6, W7; Fable's ruling during step V9 (`doc/reports/REPORT-V9.md`, F2). The
emitter `#logic_pair_source` (`Cleap.Meta.PairEnvEmit`) proves `SourceLevel` for a pair of scalar
fields over let-bound unknowns by applying `SourceLevel.env_rule` or
`SourceLevel.env_guard_rule` to obligations it builds from this module, one rule per construct.

* **`HoleScalar`**: a scalar lifted type whose holes realise every value (per type, never per
  query): its hole constructor, the ground term of each value, the type code, and a total value
  above each approximate one. Instances: `Bit` (`Bit.L`) and Peano numbers (`Cleap.Std.N.L`).
* **`Real bs`**: how the shared bindings are realised. A `free` binding by the hole on its root, a
  `failed` one by `⊥` (W3: never asked for a total value). `Real.env` is the realisation,
  `Real.derivesB` gives `hbs`, `Real.realise` gives `hbc`, `Real.reads` its locality.
* **Field relations** for a realisation `E` (fuel-free): `FS` (soundness, `sA`), `FC` (completeness
  keeping the valuation, `extSame`), `FCA X` (completeness that changes only roots outside `X`,
  `extAgree X`). **The closed rule set**: `var`, `pair`, `const` (a nullary constructor of the
  table `Const`), `priv` (a private `let z := free; body`), and `guard` (`x =:= c` for a shared
  variable `x` and a nullary constant `c`). Anything else is refused by the emitter, by name.
* **Read sets**: `reads_hole`, `reads_mk`, `Const.reads`; for the guard `readsG_bind`.

Every rule is stated for **every** OK valuation, as `env_rule`'s premises quantify, which is why
`Snd`/`Cmp`/`CmpF` (numbers only, root-built valuations only) are not used (F2).
-/

namespace Cleap.Bridge.PairEnvKit

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx Var)
open Cleap.Bridge.PairComplete (rootOf)
open Cleap.Bridge.PairSourceLemma
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv
open Cleap.Bridge.PairEnvGuard

/-! ## Scalars whose holes realise every value -/

/-- **A type whose holes realise every value**: a lifted type `α` with answers `β`, encoded as `a`,
whose hole on a root means the value the root holds, and every value has a ground term. Scalars
(`Bit.L`, `N.L`) and, since step V11, a pair of such types on one root. The name is historical: it
says nothing of arithmetic (an atom reads a field only through `PairEnvAtom.AtomField`, step V14
R4) and is to be renamed in a rename round (doc/TASK-V14.md R5). -/
class HoleScalar (α : Type) (β : outParam Type) [Semantics α β] (a : outParam Ty) [Faithful β a]
    where
  /-- The type code of a root holding a value. -/
  code : TypeCode
  /-- The hole constructor. -/
  hole : ID → α
  /-- The ground term of a value. -/
  gr : β → GTerm
  gr_matches : ∀ u, matchesTypeCode code (gr u) = true
  /-- A hole means what its ID holds. -/
  sem_hole : ∀ σ₁ σ₂ i, σ₁ i = σ₂ i → Semantics.sem σ₁ (hole i) = Semantics.sem σ₂ (hole i)
  inst_hole : ∀ σ i u, σ i = gr u → Instance σ (hole i) u
  /-- A total value above an approximate one. -/
  top : Val a → β
  le_top : ∀ w, w ⊑ Faithful.enc (top w)
  /-- **Totality** (step V11, Fable's ruling 1 item 2): every ground term of the type code is the
  ground term of a value, so a well-typed root always holds one. -/
  gr_onto : ∀ g, matchesTypeCode code g = true → ∃ u, g = gr u
  /-- The decoder reads a value's ground term back (what a pair's decoder asks of its fields). -/
  decode_gr : ∀ u, Semantics.decode (α := α) (gr u) = some u

export HoleScalar (code hole gr)

section Scalars

/-- The bit above an approximate bit. -/
def bitTop : Val .bit → Bit
  | .one => .one
  | _ => .zero

/-- The ground term of a bit. -/
def bitG : Bit → GTerm
  | .zero => .app 0 []
  | .one => .app 1 []

instance : HoleScalar Bit.L Bit .bit where
  code := .bool
  hole := Bit.L.hole
  gr := bitG
  gr_matches u := by cases u <;> rfl
  sem_hole σ₁ σ₂ i h := by
    show Sem.map Bit.L.ofVal (Sem.ofOption (Bool.L.decode (σ₁ i))) =
      Sem.map Bit.L.ofVal (Sem.ofOption (Bool.L.decode (σ₂ i)))
    rw [h]
  inst_hole σ i u h := by
    show Sem.map Bit.L.ofVal (Sem.ofOption (Bool.L.decode (σ i))) = _
    rw [h]; cases u <;> rfl
  top := bitTop
  le_top
    | .bot => .bot
    | .zero => .zero
    | .one => .one
  gr_onto
    | .app 0 [], _ => ⟨.zero, rfl⟩
    | .app 1 [], _ => ⟨.one, rfl⟩
  decode_gr u := by cases u <;> rfl

open Cleap.Std (N)
open KicsLean (num)

/-- The Peano number of a natural number. -/
def peN : Nat → N
  | 0 => .zero
  | k + 1 => .succ (peN k)

/-- An approximate number is below the numeral of its successor count. -/
theorem le_encN : ∀ (v : Val .nat), v ⊑ encN (peN (PairComplete.totN v)) := by
  suffices ∀ k (v : Val .nat), PairComplete.totN v = k → v ⊑ encN (peN k) from
    fun v => this _ v rfl
  intro k
  induction k with
  | zero => intro v hv; cases v with
    | bot => exact .bot
    | nzero => exact .nzero
    | succ u => exact absurd hv (Nat.succ_ne_zero _)
  | succ k ih => intro v hv; cases v with
    | bot => exact .bot
    | nzero => exact absurd hv.symm (Nat.succ_ne_zero _)
    | succ u => exact .succ (ih u (Nat.succ.inj hv))

/-- Every ground term of type code `nat` is a numeral. -/
theorem num_onto : ∀ g, matchesTypeCode .nat g = true → ∃ k, g = num k
  | .app 0 [], _ => ⟨0, rfl⟩
  | .app 1 [g], h => by
    obtain ⟨k, rfl⟩ := num_onto g h
    exact ⟨k + 1, rfl⟩

/-- A numeral matches the type code `nat` (moved from the example `Cleap.Tests.OpenAnswer`, G6.3). -/
theorem num_matchesTypeCode : ∀ k, KicsLean.matchesTypeCode .nat (KicsLean.num k) = true
  | 0 => rfl
  | k + 1 => num_matchesTypeCode k

/-! ### A pair of such types, as one root (step V11, J1; Fable's ruling 1)

A free pair is realised by **one** hole on its root, not by two fresh scalar holes: the pair's
code is the product of its fields' codes, its ground terms are the pair constructor over its
fields'. Its meaning is the joint one (`ProdJoint.sem`): what the root holds, decoded. The class
name `HoleScalar` is now a misnomer for this instance (recorded in REPORT-V11; nothing renamed). -/

section PairHole

variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂] {a b : Ty}
  [Faithful β₁ a] [Faithful β₂ b] [h₁ : HoleScalar α₁ β₁ a] [h₂ : HoleScalar α₂ β₂ b]

/-- The pair above an approximate pair, fieldwise. -/
def pairTop : Val (.pair a b) → β₁ × β₂
  | .pair w₁ w₂ => (HoleScalar.top (α := α₁) w₁, HoleScalar.top (α := α₂) w₂)
  | .bot => (HoleScalar.top (α := α₁) .bot, HoleScalar.top (α := α₂) .bot)

instance instHolePair : HoleScalar (Prod.L α₁ α₂) (β₁ × β₂) (.pair a b) where
  code := .prod (HoleScalar.code α₁) (HoleScalar.code α₂)
  hole := Prod.L.hole
  gr u := .app 0 [HoleScalar.gr (α := α₁) u.1, HoleScalar.gr (α := α₂) u.2]
  gr_matches u := by
    simp only [matchesTypeCode, HoleScalar.gr_matches, Bool.and_self]
  sem_hole σ₁ σ₂ i h := by
    show Sem.ofOption (Cleap.Std.ProdJoint.decodePair α₁ α₂ (σ₁ i)) =
      Sem.ofOption (Cleap.Std.ProdJoint.decodePair α₁ α₂ (σ₂ i))
    rw [h]
  inst_hole σ i u h := by
    show Sem.ofOption (Cleap.Std.ProdJoint.decodePair α₁ α₂ (σ i)) = _
    rw [h]
    simp only [Cleap.Std.ProdJoint.decodePair, HoleScalar.decode_gr, Sem.ofOption]
  top := pairTop
  le_top
    | .pair w₁ w₂ => .pair (HoleScalar.le_top (α := α₁) w₁) (HoleScalar.le_top (α := α₂) w₂)
    | .bot => .bot
  gr_onto
    | .app 0 [g₁, g₂], h => by
      simp only [matchesTypeCode, Bool.and_eq_true] at h
      obtain ⟨u₁, rfl⟩ := HoleScalar.gr_onto (α := α₁) g₁ h.1
      obtain ⟨u₂, rfl⟩ := HoleScalar.gr_onto (α := α₂) g₂ h.2
      exact ⟨(u₁, u₂), rfl⟩
  decode_gr u := by
    show Cleap.Std.ProdJoint.decodePair α₁ α₂ (.app 0 [_, _]) = _
    simp only [Cleap.Std.ProdJoint.decodePair, HoleScalar.decode_gr]

end PairHole

end Scalars

section Hole

variable {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] [HoleScalar α β a]

/-- **Read set of a hole**: its root. -/
theorem reads_hole {S : TypingCtx} {K : Roots} {p : List Nat} (hp : p ∈ K) :
    Reads S K (hole (α := α) (.prog p)) :=
  fun _ _ _ _ ha => HoleScalar.sem_hole _ _ _ (ha (.prog p) hp)

/-- The realisation of a hole whose root holds `gr u` is `u`'s encoding. -/
theorem valOf_hole {σ : Valuation} {i : ID} {u : β} (h : σ i = gr (α := α) u) :
    valOf (a := a) σ (hole (α := α) i) = Faithful.enc u :=
  valOf_of_instance (HoleScalar.inst_hole σ i u h)

end Hole

/-! ## Valuations built from roots -/

/-- A base root assignment, well-typed in any context: each data root its type code's witness. -/
def base (S : TypingCtx) (q : List Nat) : GTerm :=
  match S q with
  | some (.data s) => s.witness
  | _ => .app 0 []

/-- Root assignments whose data roots match their type codes give OK valuations. -/
def RootsTyped (S : TypingCtx) (f : List Nat → GTerm) : Prop :=
  ∀ q s, S q = some (.data s) → matchesTypeCode s (f q) = true

theorem rootsTyped_base (S : TypingCtx) : RootsTyped S (base S) := by
  intro q s h
  unfold base; rw [h]; exact matchesTypeCode_witness s

/-- Updating a root assignment at `p`. -/
def upd (f : List Nat → GTerm) (p : List Nat) (g : GTerm) : List Nat → GTerm :=
  fun q => if q = p then g else f q

theorem rootsTyped_upd {S : TypingCtx} {f : List Nat → GTerm} (hf : RootsTyped S f)
    {p : List Nat} {s₀ : TypeCode} (hp : S p = some (.data s₀)) {g : GTerm}
    (hg : matchesTypeCode s₀ g = true) : RootsTyped S (upd f p g) := by
  intro q s h
  unfold upd
  split
  · rename_i e; subst e; rw [hp] at h; cases h; exact hg
  · exact hf q s h

/-- Updating a root assignment at a branch site keeps it typed: only data roots are constrained. -/
theorem rootsTyped_upd_branch {S : TypingCtx} {f : List Nat → GTerm} (hf : RootsTyped S f)
    {p : List Nat} (hp : S p = some .branch) (g : GTerm) : RootsTyped S (upd f p g) := by
  intro q s h
  unfold upd
  split
  · rename_i e; subst e; rw [hp] at h; cases h
  · exact hf q s h

/-- The decisions of a tree of choices keep an assignment typed when its reserved roots are branch
sites (step G11.4). -/
theorem rootsTyped_alts {S : TypingCtx} {Γ : Ctx} {a : Ty} : ∀ {e : Tm Γ a}
    (A : Cleap.Bridge.ChoicePick.Alts e) (_ : ∀ q ∈ A.roots, S q = some .branch) (ρ : Env Γ)
    (w : Val a) {f : List Nat → GTerm} (_ : RootsTyped S f), RootsTyped S (A.asg ρ w f)
  | _, .leaf _, _, _, _, _, hf => hf
  | _, .node p l r, hA, ρ, w, f, hf => by
    have hl := rootsTyped_alts l (fun q hq => hA q (.tail _ (List.mem_append_left _ hq))) ρ w hf
    have hr := rootsTyped_alts r (fun q hq => hA q (.tail _ (List.mem_append_right _ hq))) ρ w hf
    intro q s h
    simp only [Cleap.Bridge.ChoicePick.Alts.asg]
    split
    · rename_i e; subst e; rw [hA q (.head _)] at h; cases h
    · split
      · exact hl q s h
      · exact hr q s h

theorem ok_ofRoots {S : TypingCtx} {f : List Nat → GTerm} (hf : RootsTyped S f) :
    OK S (Valuation.ofRoots f) :=
  ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT hf⟩

/-! ## The realisation of the shared bindings -/

/-- **How the shared bindings are realised** (W3, W7): a `free` binding by the hole on its root
`p`, a `failed` binding by `⊥`. -/
inductive Real : {Γ : Ctx} → Binds Γ → Type 1 where
  | nil : Real .nil
  | free {Γ : Ctx} {bs : Binds Γ} {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]
      [HoleScalar α β a] (r : Real bs) (p : List Nat) : Real (.snoc bs (.free : Tm Γ a))
  | failed {Γ : Ctx} {bs : Binds Γ} {a : Ty} (r : Real bs) : Real (.snoc bs (.failed : Tm Γ a))
  /-- Step G9.2 (D3; Fable's ruling on G9 (1)): a binding of a deterministic term `e` over the
  earlier bindings, realised by its one value `f` of the earlier realisation. No root of its own;
  the runtime term that the lifted program shares for it (one term under one valuation) is related
  to `f` where it is read (`FS.var`, `FC.var`). -/
  | det {Γ : Ctx} {bs : Binds Γ} {a : Ty} (r : Real bs) (e : Tm Γ a) (f : Env Γ → Val a)
      (hf : Cleap.Bridge.DetBind.DetT e f) : Real (.snoc bs e)
  /-- Step G10.1 and G11.4 (Y6): a shared choice among deterministic alternatives, as the tree `A` of
  its binary choices, realised by the value the decisions on its roots pick (`ChoicePick.Alts.val`).
  Every read of the bound variable reads that one value. -/
  | tree {Γ : Ctx} {bs : Binds Γ} {a : Ty} (r : Real bs) {e : Tm Γ a}
      (A : Cleap.Bridge.ChoicePick.Alts e) : Real (.snoc bs e)

/-- Step G10.1 (Y1, Y2): a shared binary choice `ea ? eb` of two deterministic alternatives, on one
root: the tree of one node. -/
@[reducible] def Real.choice {Γ : Ctx} {bs : Binds Γ} {a : Ty} (r : Real bs) (p : List Nat)
    (ea eb : Tm Γ a) (fa fb : Env Γ → Val a) (ha : Cleap.Bridge.DetBind.DetT ea fa)
    (hb : Cleap.Bridge.DetBind.DetT eb fb) : Real (.snoc bs (.choice ea eb)) :=
  .tree r (.node p (.leaf ha) (.leaf hb))

namespace Real

/-- The realisation: the source environment the shared bindings' runtime terms denote. -/
def env : {Γ : Ctx} → {bs : Binds Γ} → Real bs → Valuation → Env Γ
  | _, _, .nil, _ => .nil
  | _, _, @free _ _ α _ _ a _ _ r p, σ => .cons (valOf (a := a) σ (hole (α := α) (.prog p))) (r.env σ)
  | _, _, .failed r, σ => .cons .bot (r.env σ)
  | _, _, .det r _ f _, σ => .cons (f (r.env σ)) (r.env σ)
  | _, _, .tree r A, σ => .cons (A.val σ (r.env σ)) (r.env σ)

/-- The roots of the `free` bindings and the decision roots of the choices. -/
def roots : {Γ : Ctx} → {bs : Binds Γ} → Real bs → Roots
  | _, _, .nil => []
  | _, _, @free _ _ _ _ _ _ _ _ r p => p :: r.roots
  | _, _, .failed r => r.roots
  | _, _, .det r _ _ _ => r.roots
  | _, _, .tree r A => A.roots ++ r.roots

/-- Each `free` binding's root holds its type code in `S`. Decidable on a concrete context. -/
def Typed (S : TypingCtx) : {Γ : Ctx} → {bs : Binds Γ} → Real bs → Prop
  | _, _, .nil => True
  | _, _, @free _ _ α _ _ _ _ _ r p => S p = some (.data (HoleScalar.code α)) ∧ r.Typed S
  | _, _, .failed r => r.Typed S
  | _, _, .det r _ _ _ => r.Typed S
  | _, _, .tree r A => (∀ q ∈ A.roots, S q = some .branch) ∧ r.Typed S

instance instDecTyped (S : TypingCtx) : {Γ : Ctx} → {bs : Binds Γ} → (r : Real bs) →
    Decidable (r.Typed S)
  | _, _, .nil => isTrue trivial
  | _, _, @free _ _ α _ _ _ _ _ r p =>
    have := instDecTyped S r
    inferInstanceAs (Decidable (S p = some (.data (HoleScalar.code α)) ∧ r.Typed S))
  | _, _, .failed r => instDecTyped S r
  | _, _, .det r _ _ _ => instDecTyped S r
  | _, _, .tree r A =>
    have := instDecTyped S r
    inferInstanceAs (Decidable ((∀ q ∈ A.roots, S q = some .branch) ∧ r.Typed S))

/-- **`hbs`.** Under every valuation the shared bindings derive their realisation. -/
theorem derivesB : ∀ {Γ : Ctx} {bs : Binds Γ} (r : Real bs) (σ : Valuation), DerivesB bs (r.env σ)
  | _, _, .nil, _ => trivial
  | _, _, @free _ _ _ _ _ _ _ _ r _, σ => ⟨r.derivesB σ, .free⟩
  | _, _, .failed r, σ => ⟨r.derivesB σ, .bot⟩
  | _, _, .det r _ _ hf, σ => ⟨r.derivesB σ, (hf.derives _ _).mpr (Cleap.Source.Le.refl _)⟩
  | _, _, .tree r A, σ => ⟨r.derivesB σ, A.derives_val σ _⟩

/-- **Locality.** The realisation reads only the roots of the `free` bindings. -/
theorem reads : ∀ {Γ : Ctx} {bs : Binds Γ} (r : Real bs) {K : Roots} (_ : ∀ p, p ∈ r.roots → p ∈ K)
    {σ₁ σ₂ : Valuation}, AgreeRoots K σ₁ σ₂ → r.env σ₁ = r.env σ₂
  | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, @free _ _ α _ _ a _ _ r p, _, hK, σ₁, σ₂, ha => by
    show Env.cons _ _ = Env.cons _ _
    have e : Semantics.sem σ₁ (hole (α := α) (.prog p)) = Semantics.sem σ₂ (hole (α := α) (.prog p)) :=
      HoleScalar.sem_hole _ _ _ (ha (.prog p) (hK p (show p ∈ p :: r.roots from List.mem_cons_self)))
    unfold valOf
    rw [e, r.reads (fun q hq => hK q (show q ∈ p :: r.roots from List.mem_cons_of_mem _ hq)) ha]
  | _, _, .failed r, _, hK, _, _, ha => by
    show Env.cons _ _ = Env.cons _ _
    rw [r.reads hK ha]
  | _, _, .det r _ _ _, _, hK, _, _, ha => by
    show Env.cons _ _ = Env.cons _ _
    rw [r.reads hK ha]
  | _, _, .tree r A, _, hK, σ₁, σ₂, ha => by
    show Env.cons _ _ = Env.cons _ _
    rw [r.reads (fun q hq => hK q (List.mem_append_right _ hq)) ha,
      A.val_congr fun q hq => ha (.prog q) (hK q (List.mem_append_left _ hq))]

/-- The root assignment realising `ρ`: each `free` binding's root the ground term of a total value
above its value in `ρ`. -/
def asg : {Γ : Ctx} → {bs : Binds Γ} → Real bs → Env Γ → (List Nat → GTerm) → (List Nat → GTerm)
  | _, _, .nil, _, f => f
  | _, _, @free _ _ α _ _ _ _ _ r p, .cons w ρ, f => upd (r.asg ρ f) p (gr (α := α) (HoleScalar.top α w))
  | _, _, .failed r, .cons _ ρ, f => r.asg ρ f
  | _, _, .det r _ _ _, .cons _ ρ, f => r.asg ρ f
  | _, _, .tree r A, .cons w ρ, f => A.asg ρ w (r.asg ρ f)

theorem asg_typed {S : TypingCtx} : ∀ {Γ : Ctx} {bs : Binds Γ} (r : Real bs) (_ : r.Typed S)
    (ρ : Env Γ) {f : List Nat → GTerm}, RootsTyped S f → RootsTyped S (r.asg ρ f)
  | _, _, .nil, _, _, _, hf => hf
  | _, _, @free _ _ _ _ _ _ _ _ r _, ht, .cons _ ρ, _, hf =>
    rootsTyped_upd (r.asg_typed ht.2 ρ hf) ht.1 (HoleScalar.gr_matches _)
  | _, _, .failed r, ht, .cons _ ρ, _, hf => r.asg_typed ht ρ hf
  | _, _, .det r _ _ _, ht, .cons _ ρ, _, hf => r.asg_typed ht ρ hf
  | _, _, .tree r A, ht, .cons w ρ, _, hf => rootsTyped_alts A ht.1 ρ w (r.asg_typed ht.2 ρ hf)

/-- `ρ` is below the realisation under any valuation whose roots agree with `asg` on the roots. -/
theorem le_env : ∀ {Γ : Ctx} {bs : Binds Γ} (r : Real bs) (_ : r.roots.Nodup) (ρ : Env Γ)
    (_ : DerivesB bs ρ) (f g : List Nat → GTerm), (∀ q, q ∈ r.roots → g q = r.asg ρ f q) →
    Env.Le ρ (r.env (Valuation.ofRoots g))
  | _, _, .nil, _, .nil, _, _, _, _ => fun _ x => nomatch x
  | _, _, @free _ _ α _ _ a _ _ r p, hn, .cons w ρ, hb', f, g, hg => by
    have hb : DerivesB _ ρ := hb'.1
    have hp : g p = gr (α := α) (HoleScalar.top α w) := by
      rw [hg p (show p ∈ p :: r.roots from List.mem_cons_self)]; show upd _ p _ p = _
      unfold upd; rw [ite_eq_left rfl]
    have hnd : p ∉ r.roots ∧ r.roots.Nodup := List.nodup_cons.mp hn
    refine Cleap.Source.Env.Le.cons ?_ (r.le_env hnd.2 ρ hb f g fun q hq => ?_)
    · show w ⊑ valOf (a := a) (Valuation.ofRoots g) (hole (α := α) (.prog p))
      rw [valOf_hole (α := α) (show Valuation.ofRoots g (.prog p) = _ from hp)]
      exact HoleScalar.le_top w
    · rw [hg q (show q ∈ p :: r.roots from List.mem_cons_of_mem _ hq)]
      show upd _ p _ q = _
      unfold upd
      rw [ite_eq_right (fun (e : q = p) => hnd.1 (e ▸ hq))]
  | _, _, .failed r, hn, .cons w ρ, hb', f, g, hg => by
    have hb : DerivesB _ ρ := hb'.1
    rw [Derives.failed_iff.mp hb'.2]
    exact Cleap.Source.Env.Le.cons .bot (r.le_env hn ρ hb f g hg)
  | _, _, .det r _ fd hd, hn, .cons w ρ, hb', f, g, hg => by
    have hb : DerivesB _ ρ := hb'.1
    have hρ := r.le_env hn ρ hb f g hg
    exact Cleap.Source.Env.Le.cons
      (((hd.derives ρ w).mp hb'.2).trans (hd.mono _ _ hρ)) hρ
  | _, _, .tree r A, hn, .cons w ρ, hb', f, g, hg => by
    have hs := Cleap.Bridge.ChoicePick.nodup_parts hn
    have hρ := r.le_env hs.2.1 ρ hb'.1 f g fun q hq => by
      rw [hg q (List.mem_append_right _ hq)]
      exact A.asg_off ρ w _ fun hm => hs.2.2 q hm hq
    exact Cleap.Source.Env.Le.cons
      (A.le_val hs.1 hρ hb'.2 (r.asg ρ f) fun q hq => hg q (List.mem_append_left _ hq)) hρ

/-- **`hbc`.** Every environment the shared bindings derive is below the realisation under some
OK valuation: its `free` roots hold total values above it, the others their base. -/
theorem realise {S : TypingCtx} {Γ : Ctx} {bs : Binds Γ} (r : Real bs) (ht : r.Typed S)
    (hn : r.roots.Nodup) (ρ : Env Γ) (hb : DerivesB bs ρ) :
    ∃ σ, OK S σ ∧ Env.Le ρ (r.env σ) :=
  ⟨_, ok_ofRoots (r.asg_typed ht ρ (rootsTyped_base S)),
    r.le_env hn ρ hb (base S) _ fun _ _ => rfl⟩

end Real

/-! ## Field relations -/

section Fields

variable {S : TypingCtx} {Γ : Ctx}
variable {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]

/-- **Soundness of a field** (`sA`): an answer derives its encoding in the realisation. -/
def FS (S : TypingCtx) (E : Valuation → Env Γ) (e : Tm Γ a) (t : α) : Prop :=
  ∀ σ (u : β), OK S σ → Instance σ t u → Derives (E σ) e (Faithful.enc u)

/-- **Completeness keeping the valuation** (`cA` with `extSame`). -/
def FC (S : TypingCtx) (E : Valuation → Env Γ) (e : Tm Γ a) (t : α) : Prop :=
  ∀ σ (u : β), OK S σ → Derives (E σ) e (Faithful.enc u) → Instance σ t u

/-- **Completeness changing only roots outside `X`** (`cA` with `extAgree X`). -/
def FCA (S : TypingCtx) (X : Roots) (E : Valuation → Env Γ) (e : Tm Γ a) (t : α) : Prop :=
  ∀ σ₀ (u : β), OK S σ₀ → Derives (E σ₀) e (Faithful.enc u) →
    ∃ σ, OK S σ ∧ AgreeRoots X σ σ₀ ∧ Instance σ t u

/-- **Rule `var`**, soundness: a variable realised by the target term. -/
theorem FS.var {E : Valuation → Env Γ} {x : Var Γ a} {t : α} (he : ∀ σ, (E σ).get x = valOf σ t) :
    FS (β := β) S E (.var x) t := fun σ _ _ i =>
  Derives.var_iff.mpr (by rw [he σ, valOf_of_instance i]; exact Cleap.Source.Le.refl _)

/-- **Rule `var`**, completeness. -/
theorem FC.var {E : Valuation → Env Γ} {x : Var Γ a} {t : α} (he : ∀ σ, (E σ).get x = valOf σ t) :
    FC (β := β) S E (.var x) t := fun σ _ _ d =>
  instance_of_le_valOf (he σ ▸ Derives.var_iff.mp d)

/-- Keeping the valuation is an extension that keeps any `X`. -/
theorem FC.agree {X : Roots} {E : Valuation → Env Γ} {e : Tm Γ a} {t : α}
    (h : FC (β := β) S E e t) : FCA (β := β) S X E e t :=
  fun σ₀ u h₀ d => ⟨σ₀, h₀, AgreeRoots.refl _ _, h σ₀ u h₀ d⟩

end Fields

section Pair

variable {S : TypingCtx} {Γ : Ctx}
variable {α₁ α₂ β₁ β₂ : Type} [Semantics α₁ β₁] [Semantics α₂ β₂]
variable {a b : Ty} [Faithful β₁ a] [Faithful β₂ b]

/-- **Rule `pair`**, soundness. -/
theorem FS.pair {E : Valuation → Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {t₁ : α₁} {t₂ : α₂}
    (h₁ : FS (β := β₁) S E e₁ t₁) (h₂ : FS (β := β₂) S E e₂ t₂) :
    FS (β := β₁ × β₂) S E (.pair e₁ e₂) (Prod.L.mk t₁ t₂) := by
  rintro σ ⟨u, v⟩ hσ i
  obtain ⟨iu, iv⟩ := (Cleap.Std.ProdJoint.joint_instance σ t₁ t₂ u v).1 i
  exact Derives.pair_pair_iff.mpr ⟨h₁ σ u hσ iu, h₂ σ v hσ iv⟩

/-- **Rule `pair`**, completeness. -/
theorem FC.pair {E : Valuation → Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {t₁ : α₁} {t₂ : α₂}
    (h₁ : FC (β := β₁) S E e₁ t₁) (h₂ : FC (β := β₂) S E e₂ t₂) :
    FC (β := β₁ × β₂) S E (.pair e₁ e₂) (Prod.L.mk t₁ t₂) := by
  rintro σ ⟨u, v⟩ hσ d
  obtain ⟨d₁, d₂⟩ := Derives.pair_pair_iff.mp d
  exact (Cleap.Std.ProdJoint.joint_instance σ t₁ t₂ u v).2 ⟨h₁ σ u hσ d₁, h₂ σ v hσ d₂⟩

end Pair

section Failed

variable {S : TypingCtx} {Γ : Ctx}

/-- **Rule `failed` on a number result** (step G11.1, T4), soundness: a failure has no instance. -/
theorem FS.failed {E : Valuation → Env Γ} :
    FS (β := Cleap.Std.N) S E (.failed : Tm Γ .nat) (KicsLean.NonDet.fail : Cleap.Std.N.L) := by
  intro σ u _ i
  exact nomatch (show KicsLean.Sem.map Cleap.Std.N.L.ofVal .fail = .value u from i)

/-- **Rule `failed` on a number result**, completeness: `failed` derives no value. -/
theorem FC.failed {E : Valuation → Env Γ} :
    FC (β := Cleap.Std.N) S E (.failed : Tm Γ .nat) (KicsLean.NonDet.fail : Cleap.Std.N.L) :=
  fun _ u _ d => absurd (Derives.failed_iff.mp d) (Faithful.total u).ne_bot

end Failed

/-! ## Constants -/

/-- **The table of nullary constants** (rule `const`): a source constant `k` deriving exactly the
encoding of `c`, a target constant `t` meaning `c` under every valuation, and the decision `ctor j 0`
that a guard `x =:= k` binds a hole to, which holds exactly when the hole means `c`. -/
structure Const {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] [HoleScalar α β a]
    (k : {Γ : Ctx} → Tm Γ a) (t : α) (c : β) (j : Nat) : Prop where
  src : ∀ {Γ : Ctx} (ρ : Env Γ) (w : Val a), Derives ρ k w ↔ w ⊑ Faithful.enc c
  sem : ∀ σ, Semantics.sem σ t = .value c
  holds : ∀ σ i, (Decision.ctor j 0).holds σ i = true ↔ Instance σ (hole (α := α) i) c

section ConstRules

variable {S : TypingCtx} {Γ : Ctx}
variable {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] [HoleScalar α β a]
variable {k : {Γ : Ctx} → Tm Γ a} {t : α} {c : β} {j : Nat}

theorem Const.reads (h : Const k t c j) (K : Roots) : Reads S K t :=
  fun σ₁ σ₂ _ _ _ => (h.sem σ₁).trans (h.sem σ₂).symm

theorem Const.inst (h : Const k t c j) (σ : Valuation) (u : β) : Instance σ t u ↔ u = c := by
  unfold Instance; rw [h.sem σ]
  exact ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩

/-- **Rule `const`**, soundness. -/
theorem FS.const {E : Valuation → Env Γ} (h : Const k t c j) : FS (β := β) S E k t := by
  intro σ u _ i
  rw [(h.inst σ u).mp i]
  exact (h.src _ _).mpr (Cleap.Source.Le.refl _)

/-- **Rule `const`**, completeness. -/
theorem FC.const {E : Valuation → Env Γ} (h : Const k t c j) : FC (β := β) S E k t := by
  intro σ u _ d
  exact (h.inst σ u).mpr (Faithful.injective ((Faithful.total u).le_eq ((h.src _ _).mp d)))

end ConstRules

/-- `Bit.zero`. -/
theorem const_bit_zero : Const (α := Bit.L) (fun {_} => .zero) Bit.L.zero Bit.zero 0 where
  src _ _ := Derives.zero_iff
  sem _ := rfl
  holds σ i := by
    constructor
    · intro h
      apply HoleScalar.inst_hole
      revert h
      show (σ i).ctorIs 0 0 = true → _
      cases σ i with
      | app k args =>
        intro h
        simp only [GTerm.ctorIs, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hl⟩ := h
        have e : args = [] := List.length_eq_zero_iff.mp hl
        subst e; rfl
    · intro h
      show (σ i).ctorIs 0 0 = true
      have h' : Sem.map Bit.L.ofVal (Sem.ofOption (Bool.L.decode (σ i))) = .value Bit.zero := h
      revert h'
      cases σ i with
      | app k args =>
        match k, args with
        | 0, [] => intro _; rfl
        | 1, [] => intro h; cases h
        | 0, _ :: _ => intro h; cases h
        | 1, _ :: _ => intro h; cases h
        | _ + 2, _ => intro h; cases h

/-- `Bit.one`. -/
theorem const_bit_one : Const (α := Bit.L) (fun {_} => .one) Bit.L.one Bit.one 1 where
  src _ _ := Derives.one_iff
  sem _ := rfl
  holds σ i := by
    constructor
    · intro h
      apply HoleScalar.inst_hole
      revert h
      show (σ i).ctorIs 1 0 = true → _
      cases σ i with
      | app k args =>
        intro h
        simp only [GTerm.ctorIs, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hl⟩ := h
        have e : args = [] := List.length_eq_zero_iff.mp hl
        subst e; rfl
    · intro h
      show (σ i).ctorIs 1 0 = true
      have h' : Sem.map Bit.L.ofVal (Sem.ofOption (Bool.L.decode (σ i))) = .value Bit.one := h
      revert h'
      cases σ i with
      | app k args =>
        match k, args with
        | 0, [] => intro h; cases h
        | 1, [] => intro _; rfl
        | 0, _ :: _ => intro h; cases h
        | 1, _ :: _ => intro h; cases h
        | _ + 2, _ => intro h; cases h

/-! ## A private unknown (rule `priv`) -/

section Priv

variable {S : TypingCtx} {Γ : Ctx}
variable {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]
variable {α' β' : Type} [Semantics α' β'] {a' : Ty} [Faithful β' a'] [HoleScalar α' β' a']

/-- The realisation extended by a private unknown on the root `p`. -/
def extE (α' : Type) {β' : Type} [Semantics α' β'] {a' : Ty} [Faithful β' a'] [HoleScalar α' β' a']
    (p : List Nat) (E : Valuation → Env Γ) : Valuation → Env (a' :: Γ) :=
  fun σ => .cons (valOf (a := a') σ (hole (α := α') (.prog p))) (E σ)

/-- **Rule `priv`**, soundness: `let z := free; body`, `z` realised by the hole on `p`. -/
theorem FS.priv {E : Valuation → Env Γ} {body : Tm (a' :: Γ) a} {t : α} (p : List Nat)
    (h : FS (β := β) S (extE α' p E) body t) : FS (β := β) S E (.let_ .free body) t :=
  fun σ u hσ i => Derives.let_iff.mpr ⟨_, .free, h σ u hσ i⟩

/-- **Rule `priv`**, completeness (`extAgree X`): the derivation's value of `z` is put on the
private root `p`, outside the protected set `X`, which the realisation reads. -/
theorem FCA.priv {X : Roots} {E : Valuation → Env Γ} {body : Tm (a' :: Γ) a} {t : α}
    (p : List Nat) (hE : ∀ σ₁ σ₂, AgreeRoots X σ₁ σ₂ → E σ₁ = E σ₂) (hp : p ∉ X)
    (hS : S p = some (.data (HoleScalar.code α'))) (h : FC (β := β) S (extE α' p E) body t) :
    FCA (β := β) S X E (.let_ .free body) t := by
  intro σ₀ u h₀ d
  obtain ⟨w, -, d'⟩ := Derives.let_iff.mp d
  let f := upd (base S) p (gr (α := α') (HoleScalar.top α' w))
  let σ := merge [p] (Valuation.ofRoots f) σ₀
  have hf : RootsTyped S f := rootsTyped_upd (rootsTyped_base S) hS (HoleScalar.gr_matches _)
  have hσ : OK S σ := merge_ok (ok_ofRoots hf) h₀
  have hX : AgreeRoots X σ σ₀ :=
    merge_right (fun q hq hm => hp (by rw [List.mem_singleton.mp hm] at hq; exact hq)) _ _
  have hpv : σ (.prog p) = gr (α := α') (HoleScalar.top α' w) := by
    show merge [p] (Valuation.ofRoots f) σ₀ (.prog p) = _
    rw [merge_left [p] _ σ₀ (.prog p) (List.mem_singleton_self p)]
    show upd _ p _ p = _
    unfold upd; rw [ite_eq_left rfl]
  have hle : Env.Le (.cons w (E σ₀)) (extE α' p E σ) := by
    refine Cleap.Source.Env.Le.cons ?_ ?_
    · rw [valOf_hole (α := α') hpv]; exact HoleScalar.le_top w
    · rw [hE σ σ₀ hX]; exact fun _ _ => Cleap.Source.Le.refl _
  exact ⟨σ, hσ, hX, h σ u hσ (d'.env_mono hle)⟩

end Priv

/-! ## The guard `x =:= c` (rule `guard`) -/

section Guard

variable {S : TypingCtx} {Γ : Ctx}
variable {α β : Type} [Semantics α β] {a : Ty} [Faithful β a] [HoleScalar α β a]
variable {k : {Γ : Ctx} → Tm Γ a} {t : α} {c : β} {j : Nat}

/-- **Guard soundness** (`sG`). -/
def GS (S : TypingCtx) (E : Valuation → Env Γ) (ec : Tm Γ .bit) (C : Constraint) : Prop :=
  ∀ σ, OK S σ → C.holds σ = true → Derives (E σ) ec .one

/-- **Guard completeness keeping the valuation** (`cG`). -/
def GC (S : TypingCtx) (E : Valuation → Env Γ) (ec : Tm Γ .bit) (C : Constraint) : Prop :=
  ∀ σ, OK S σ → Derives (E σ) ec .one → C.holds σ = true

theorem holds_single (σ : Valuation) (i : ID) (d : Decision) :
    (Constraint.bind [(i, d)]).holds σ = true ↔ d.holds σ i = true := by
  show (d.holds σ i && true) = true ↔ _
  rw [Bool.and_true]

/-- **Rule `guard`**, soundness: `x =:= k` against `bind [(p, ctor j 0)]`, `x` realised by the hole
on `p`. -/
theorem GS.var_const {E : Valuation → Env Γ} {x : Var Γ a} {p : List Nat} (h : Const k t c j)
    (he : ∀ σ, (E σ).get x = valOf (a := a) σ (hole (α := α) (.prog p))) :
    GS S E (.eq (.var x) k) (.bind [(.prog p, .ctor j 0)]) := by
  intro σ _ hh
  have i : Instance σ (hole (α := α) (.prog p)) c := (h.holds σ _).mp ((holds_single σ _ _).mp hh)
  refine Derives.eq_one_iff.mpr ⟨Faithful.enc c, Faithful.total c, ?_, (h.src _ _).mpr
    (Cleap.Source.Le.refl _)⟩
  exact Derives.var_iff.mpr (by rw [he σ, valOf_of_instance i]; exact Cleap.Source.Le.refl _)

/-- **Rule `guard`**, completeness: the guard's success in the realisation is the constraint's truth
under the same valuation. -/
theorem GC.var_const {E : Valuation → Env Γ} {x : Var Γ a} {p : List Nat} (h : Const k t c j)
    (he : ∀ σ, (E σ).get x = valOf (a := a) σ (hole (α := α) (.prog p))) :
    GC S E (.eq (.var x) k) (.bind [(.prog p, .ctor j 0)]) := by
  intro σ _ d
  obtain ⟨w, hw, dx, dk⟩ := Derives.eq_one_iff.mp d
  have e : w = Faithful.enc c := hw.le_eq ((h.src _ _).mp dk)
  subst e
  have i : Instance σ (hole (α := α) (.prog p)) c :=
    instance_of_le_valOf (he σ ▸ Derives.var_iff.mp dx)
  exact (holds_single σ _ _).mpr ((h.holds σ _).mpr i)

end Guard

/-! ## The rule's premises from the field relations

Each obligation of `SourceLevel.env_rule` / `SourceLevel.env_guard_rule` is one of the following,
applied to one field relation (W7: no obligation bundled). The programs are constant in fuel (W6),
so `Mono` and `MonoG` are `Mono.const` and `MonoG.const`. -/

section Premises

variable {S : TypingCtx} {Γ : Ctx}
variable {α β : Type} [Semantics α β] {a : Ty} [Faithful β a]

theorem sA_of {E : Valuation → Env Γ} {e : Tm Γ a} {t : α} (h : FS (β := β) S E e t) :
    ∀ (n : Nat) σ (u : β), OK S σ → Instance σ ((fun _ => t) n) u →
      Derives ((fun _ => E) n σ) e (Faithful.enc u) :=
  fun _ σ u hσ i => h σ u hσ i

theorem cSame_of {E : Valuation → Env Γ} {e : Tm Γ a} {t : α} (h : FC (β := β) S E e t) :
    ∀ n₀ σ₀ (u : β), OK S σ₀ → Derives ((fun _ => E) n₀ σ₀) e (Faithful.enc u) →
      ∃ n σ, OK S σ ∧ extSame n₀ σ₀ n σ ∧ Instance σ ((fun _ => t) n) u :=
  fun n₀ σ₀ u h₀ d => ⟨n₀, σ₀, h₀, ⟨rfl, rfl⟩, h σ₀ u h₀ d⟩

theorem cAgree_of {X : Roots} {E : Valuation → Env Γ} {e : Tm Γ a} {t : α}
    (h : FCA (β := β) S X E e t) :
    ∀ n₀ σ₀ (u : β), OK S σ₀ → Derives ((fun _ => E) n₀ σ₀) e (Faithful.enc u) →
      ∃ n σ, OK S σ ∧ extAgree X n₀ σ₀ n σ ∧ Instance σ ((fun _ => t) n) u :=
  fun n₀ σ₀ u h₀ d => let ⟨σ, hσ, hX, i⟩ := h σ₀ u h₀ d; ⟨n₀, σ, hσ, hX, i⟩

theorem gS_of {E : Valuation → Env Γ} {ec : Tm Γ .bit} {C : Constraint} (h : GS S E ec C) :
    ∀ (n : Nat) σ, OK S σ → ((fun _ => C) n).holds σ = true → Derives ((fun _ => E) n σ) ec .one :=
  fun _ σ hσ hh => h σ hσ hh

theorem gAgree_of {X : Roots} {E : Valuation → Env Γ} {ec : Tm Γ .bit} {C : Constraint}
    (h : GC S E ec C) :
    ∀ n₀ σ₀, OK S σ₀ → Derives ((fun _ => E) n₀ σ₀) ec .one →
      ∃ n σ, OK S σ ∧ extAgree X n₀ σ₀ n σ ∧ ((fun _ => C) n).holds σ = true :=
  fun n₀ σ₀ h₀ d => ⟨n₀, σ₀, h₀, AgreeRoots.refl _ _, h σ₀ h₀ d⟩

theorem hbs_of {bs : Binds Γ} (r : Real bs) :
    ∀ (n : Nat) σ, OK S σ → DerivesB bs ((fun _ => r.env) n σ) :=
  fun _ σ _ => r.derivesB σ

/-- **`hbc`** (W3): realised from the bindings' derivation alone; the fields' derivations are not
needed beyond being the premise's condition. -/
theorem hbc_of {bs : Binds Γ} (r : Real bs) (ht : r.Typed S) (hn : r.roots.Nodup) :
    ∀ ρ, DerivesB bs ρ → ∃ (n : Nat) (σ : Valuation), OK S σ ∧ Env.Le ρ ((fun _ => r.env) n σ) :=
  fun ρ hb => let ⟨σ, hσ, hle⟩ := r.realise ht hn ρ hb; ⟨0, σ, hσ, hle⟩

/-- **The environment rule without a guard** (step G11.1, Y1): a program that is one term `t` at the
root at every fuel pairs with `lets bs e`, for any result type, when the result reader holds in the
realisation in both directions. The absent guard is absent: nothing in the premises mentions one. -/
theorem _root_.Cleap.Bridge.SourceLevel.env_result_rule {α β : Type} [Semantics α β] {c : Ty}
    [Faithful β c] {P : Program α} {t : α} (hP : ∀ n, P n Supply.root = t) {bs : Binds Γ}
    (r : Real bs) (ht : r.Typed S) (hn : r.roots.Nodup) {e : Tm Γ c}
    (sR : FS (β := β) S r.env e t) (cR : FC (β := β) S r.env e t) :
    Cleap.Bridge.SourceLevel S (lets bs e) Faithful.enc P := by
  intro w
  unfold Obs
  rw [derives_lets_iff]
  constructor
  · rintro ⟨-, ρ, hb, d⟩
    obtain ⟨n, σ, hσ, hle⟩ := hbc_of r ht hn ρ hb
    exact ⟨n, σ, hσ.1, hσ.2, by rw [hP n]; exact cR σ w hσ (d.env_mono hle)⟩
  · rintro ⟨n, σ, hc, hw, h⟩
    rw [hP n] at h
    exact ⟨Faithful.total w, r.env σ, r.derivesB σ, sR σ w ⟨hc, hw⟩ h⟩

theorem env_reads {bs : Binds Γ} (r : Real bs) {X : Roots} (hX : ∀ p, p ∈ r.roots → p ∈ X) :
    ∀ σ₁ σ₂, AgreeRoots X σ₁ σ₂ → r.env σ₁ = r.env σ₂ :=
  fun _ _ ha => r.reads hX ha

end Premises

end Cleap.Bridge.PairEnvKit

/-! ## Axioms (pinned; M4) -/

/-- info: 'Cleap.Bridge.PairEnvKit.Real.realise' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvKit.Real.realise
/-- info: 'Cleap.Bridge.PairEnvKit.FCA.priv' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvKit.FCA.priv
/-- info: 'Cleap.Bridge.PairEnvKit.GC.var_const' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvKit.GC.var_const
/--
info: 'Cleap.Bridge.SourceLevel.env_result_rule' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.SourceLevel.env_result_rule
/--
info: 'Cleap.Bridge.PairEnvKit.FC.failed' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvKit.FC.failed
