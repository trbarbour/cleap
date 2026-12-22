import Cleap.Bridge.G12Bind
import Cleap.Bridge.GraphTele
library_module bridge

/-!
# Cleap.Bridge.G12Agree: the joint route realises the description, and the two graphs agree (step G12.3)

doc/TASK-G12.md Y5, H2.

* **The joint route** (`Tele.realises`): its telescope of private bindings describes itself
  (`Tele.kinds`), and the open term it wraps realises that description, from the telescope's own typing
  (`Tele.Typed`). The number route proves `Realises` from its source term instead.
* **H2, the common fragment.** Two theorems, one for each sense in which both routes read a program:
  - `graph_routes_same`: on **one** open term with a number result, the number route's query (`queryN`)
    and the joint route's (`envQuery`) are the same relation between public assignments and results,
    wherever the two decode the public roots alike;
  - `graph_diag`: a pair program whose two fields are one expression `r` after the same bindings, and
    the number program that ends in `r` (`Diag`). The pair's graph, projected to the observation
    `v ↦ (v, v)`, is the number's graph. A pair program is read by the joint route and a number program
    by the number route, so this compares the two routes through what both observe. `graph_diag_fields`
    adds that each field of any result of the pair is a result of the number program.
-/

namespace Cleap.Bridge.Graph

open KicsLean (Valuation)
open KicsLean.Graph (Query)
open Cleap.Source (Val Derives Total Tm Env Ctx Ty)
open Cleap.Bridge.Bindings (Shape BindKind Realises)
open Cleap.Bridge.PairEnvKit (HoleScalar)

/-! ## The joint route's telescope describes itself -/

/-- Whether a term is `failed`. -/
def isFailed {Γ : Ctx} {a : Ty} : Tm Γ a → Bool
  | .failed => true
  | _ => false

theorem undef_of_isFailed {Γ : Ctx} {a : Ty} {e : Tm Γ a} (h : isFailed e = true) (ρ : Env Γ) :
    Cleap.Bridge.GraphRead.Undef ρ e := by
  unfold isFailed at h
  split at h
  · exact Cleap.Bridge.GraphRead.undef_failed
  · cases h

/-- The tree of a choice's alternatives, as data. -/
def altsShape {Γ : Ctx} {a : Ty} : {e : Tm Γ a} → Cleap.Bridge.ChoicePick.Alts e → Shape
  | e, .leaf _ => if isFailed e then .failed else .det
  | _, .node p l r => .node p (altsShape l) (altsShape r)

/-- The description reserves the roots the telescope's tree reserves. -/
theorem altsShape_roots {Γ : Ctx} {a : Ty} : {e : Tm Γ a} → (A : Cleap.Bridge.ChoicePick.Alts e) →
    (altsShape A).roots = A.roots
  | e, .leaf _ => by
    unfold altsShape
    cases isFailed e <;> rfl
  | _, .node p l r => by
    show p :: ((altsShape l).roots ++ (altsShape r).roots) = p :: (l.roots ++ r.roots)
    rw [altsShape_roots l, altsShape_roots r]

theorem altsShape_reads {S : KicsLean.TypingCtx} {Γ : Ctx} {a : Ty} : {e : Tm Γ a} →
    (A : Cleap.Bridge.ChoicePick.Alts e) → (∀ q ∈ A.roots, S q = some .branch) →
    (altsShape A).Reads S e
  | e, @Cleap.Bridge.ChoicePick.Alts.leaf _ _ _ f h, _ => by
    unfold altsShape
    cases hf : isFailed e with
    | true => exact undef_of_isFailed hf
    | false => exact ⟨f, h⟩
  | _, .node p l r, hS => by
    refine ⟨_, _, rfl, hS p List.mem_cons_self, altsShape_reads l fun q hq => ?_,
      altsShape_reads r fun q hq => ?_⟩
    · exact hS q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
    · exact hS q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))

namespace Tele

variable {Δ : Ctx}

/-- **The telescope's own description**, in front of the kinds `ks` of later bindings. -/
def kinds : {Γ : Ctx} → Tele Δ Γ → List BindKind → List BindKind
  | _, .nil, ks => ks
  | _, @free _ _ _ _ _ _ _ _ T p, ks => T.kinds (.free p :: ks)
  | _, .det T e _ _, ks => T.kinds ((if isFailed e then .undef .failed else .det) :: ks)
  | _, .tree T A, ks => T.kinds (.ofShape (altsShape A) :: ks)

/-- **The joint route realises its description** (Y5): in a context that types the telescope's roots,
the open term begins with the described bindings. -/
theorem realises {S : KicsLean.TypingCtx} {c : Ty} : {Γ : Ctx} → (T : Tele Δ Γ) → T.Typed S →
    {ks : List BindKind} → {t : Tm Γ c} → Realises S ks t → Realises S (T.kinds ks) (T.wrap t)
  | _, .nil, _, _, _, h => h
  | _, @free _ _ α _ _ _ _ _ T p, ht, _, _, h =>
    realises T ht.2 ⟨_, _, _, rfl, ⟨rfl, _, ht.1⟩, h⟩
  | _, .det T e f hf, ht, _, _, h => by
    refine realises T ht ⟨_, _, _, rfl, ?_, h⟩
    cases he : isFailed e with
    | true => exact ⟨rfl, undef_of_isFailed he⟩
    | false => exact ⟨f, hf⟩
  | _, .tree T A, ht, _, _, h =>
    realises T ht.2 ⟨_, _, _, rfl, BindKind.reads_ofShape (altsShape_reads A ht.1), h⟩

end Tele

/-! ## H2: the graphs of the two routes -/

/-- **One open term with a number result, on both routes**: the number route's query and the joint
route's are the same relation, at every valuation where the two routes decode the public roots alike.
(They do where the public roots hold numbers. Elsewhere the joint route decodes a number not fully defined as
`⊥`, and the number route keeps its successors.) -/
theorem graph_routes_same (ns : NumSel) (Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat)
    (env : Nat → Valuation → Env (Sel.ctx (NumSel.sel ns) [])) (h : EnvReads (ifaceN ns) env)
    {σ : Valuation} (henv : env 0 σ = Cleap.Bridge.PairComplete.envOf σ (NumSel.holes ns .nil))
    (v : Val .nat) :
    (queryN ns Q).graph σ v ↔ (envQuery (ifaceN ns) env h Q).graph σ v := by
  show (Total v ∧ Derives _ Q v) ↔ (Total v ∧ Derives (env 0 σ) Q v)
  rw [henv]

/-- **A pair program and a number program with the same bindings** (H2): `Diag t r` when `t` is `r` with
its result `e` replaced by `(e, e)`, under the same bindings, guards, choices and cases. -/
inductive Diag : {Γ : Ctx} → {a : Ty} → Tm Γ (.pair a a) → Tm Γ a → Prop where
  | pair {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Diag (.pair e e) e
  | let_ {Γ : Ctx} {a b : Ty} {e : Tm Γ b} {t : Tm (b :: Γ) (.pair a a)} {r : Tm (b :: Γ) a} :
      Diag t r → Diag (.let_ e t) (.let_ e r)
  | guard {Γ : Ctx} {a : Ty} {c : Tm Γ .bit} {t : Tm Γ (.pair a a)} {r : Tm Γ a} :
      Diag t r → Diag (.guard c t) (.guard c r)
  | choice {Γ : Ctx} {a : Ty} {t₁ t₂ : Tm Γ (.pair a a)} {r₁ r₂ : Tm Γ a} :
      Diag t₁ r₁ → Diag t₂ r₂ → Diag (.choice t₁ t₂) (.choice r₁ r₂)
  | caseNat {Γ : Ctx} {a : Ty} {s : Tm Γ .nat} {t₁ : Tm Γ (.pair a a)} {r₁ : Tm Γ a}
      {t₂ : Tm (.nat :: Γ) (.pair a a)} {r₂ : Tm (.nat :: Γ) a} :
      Diag t₁ r₁ → Diag t₂ r₂ → Diag (.caseNat s t₁ t₂) (.caseNat s r₁ r₂)

/-- The pair program derives `(v, v)` exactly when the number program derives `v`, for a defined `v`. (At
`v = ⊥` the two differ under a guard that does not hold: `(⊥, ⊥)` is a value, `⊥` is none.) -/
theorem Diag.derives {Γ : Ctx} {a : Ty} {t : Tm Γ (.pair a a)} {r : Tm Γ a} (h : Diag t r) :
    ∀ (ρ : Env Γ) (v : Val a), v ≠ .bot → (Derives ρ t (.pair v v) ↔ Derives ρ r v) := by
  induction h with
  | pair e => exact fun ρ v _ => Derives.pair_pair_iff.trans and_self_iff
  | let_ _ ih =>
    intro ρ v hv
    rw [Derives.let_iff, Derives.let_iff]
    exact exists_congr fun u => and_congr_right fun _ => ih _ v hv
  | guard _ ih =>
    intro ρ v hv
    rw [Derives.guard_iff, Derives.guard_iff, ih ρ v hv]
    exact ⟨fun h => h.elim (fun h => by cases h) .inr, fun h => h.elim (fun h => absurd h hv) .inr⟩
  | choice _ _ ih₁ ih₂ =>
    intro ρ v hv
    rw [Derives.choice_iff, Derives.choice_iff, ih₁ ρ v hv, ih₂ ρ v hv]
  | @caseNat _ _ s _ _ _ _ _ _ ih₁ ih₂ =>
    intro ρ v hv
    rw [Derives.caseNat_iff, Derives.caseNat_iff, ih₁ ρ v hv]
    have h₂ := exists_congr fun u => and_congr_right fun (_ : Derives ρ s (.succ u)) =>
      ih₂ (.cons u ρ) v hv
    exact ⟨fun h => h.elim (fun h => by cases h) fun h => .inr (h.imp_right h₂.mp),
      fun h => h.elim (fun h => absurd h hv) fun h => .inr (h.imp_right h₂.mpr)⟩

/-- Each field of a result of the pair program is a result of the number program. -/
theorem Diag.fields {Γ : Ctx} {a : Ty} {t : Tm Γ (.pair a a)} {r : Tm Γ a} (h : Diag t r) :
    ∀ (ρ : Env Γ) (v w : Val a), Derives ρ t (.pair v w) → Derives ρ r v ∧ Derives ρ r w := by
  induction h with
  | pair e => exact fun ρ v w => Derives.pair_pair_iff.mp
  | let_ _ ih =>
    intro ρ v w h
    obtain ⟨u, du, hu⟩ := Derives.let_iff.mp h
    exact ⟨Derives.let_iff.mpr ⟨u, du, (ih _ v w hu).1⟩, Derives.let_iff.mpr ⟨u, du, (ih _ v w hu).2⟩⟩
  | guard _ ih =>
    intro ρ v w h
    rcases Derives.guard_iff.mp h with h | ⟨hc, h⟩
    · cases h
    · exact ⟨Derives.guard_iff.mpr (.inr ⟨hc, (ih ρ v w h).1⟩),
        Derives.guard_iff.mpr (.inr ⟨hc, (ih ρ v w h).2⟩)⟩
  | choice _ _ ih₁ ih₂ =>
    intro ρ v w h
    rcases Derives.choice_iff.mp h with h | h
    · exact ⟨.choiceL (ih₁ ρ v w h).1, .choiceL (ih₁ ρ v w h).2⟩
    · exact ⟨.choiceR (ih₂ ρ v w h).1, .choiceR (ih₂ ρ v w h).2⟩
  | caseNat _ _ ih₁ ih₂ =>
    intro ρ v w h
    rcases Derives.caseNat_iff.mp h with h | ⟨hs, h⟩ | ⟨u, hs, h⟩
    · cases h
    · exact ⟨Derives.caseNat_iff.mpr (.inr (.inl ⟨hs, (ih₁ ρ v w h).1⟩)),
        Derives.caseNat_iff.mpr (.inr (.inl ⟨hs, (ih₁ ρ v w h).2⟩))⟩
    · exact ⟨Derives.caseNat_iff.mpr (.inr (.inr ⟨u, hs, (ih₂ _ v w h).1⟩)),
        Derives.caseNat_iff.mpr (.inr (.inr ⟨u, hs, (ih₂ _ v w h).2⟩))⟩

/-- **H2, the two graphs projected to one observation**: at one public input, `(v, v)` is in the pair
program's graph exactly when `v` is in the number program's. -/
theorem graph_diag {s : Sel} {a : Ty} {t : Tm (Sel.ctx s []) (.pair a a)} {r : Tm (Sel.ctx s []) a}
    (h : Diag t r) (u : Sel.PEnv s) (v : Val a) :
    selGraph s t u (.pair v v) ↔ selGraph s r u v := by
  constructor
  · rintro ⟨hv, d⟩
    cases hv with
    | pair hv _ => exact ⟨hv, (h.derives _ v hv.ne_bot).mp d⟩
  · rintro ⟨hv, d⟩
    exact ⟨.pair hv hv, (h.derives _ v hv.ne_bot).mpr d⟩

/-- **H2, the fields**: both fields of a result of the pair program are results of the number program. -/
theorem graph_diag_fields {s : Sel} {a : Ty} {t : Tm (Sel.ctx s []) (.pair a a)}
    {r : Tm (Sel.ctx s []) a} (h : Diag t r) (u : Sel.PEnv s) (v w : Val a)
    (hg : selGraph s t u (.pair v w)) : selGraph s r u v ∧ selGraph s r u w := by
  obtain ⟨hv, d⟩ := hg
  cases hv with
  | pair hv hw => exact ⟨⟨hv, (h.fields _ v w d).1⟩, ⟨hw, (h.fields _ v w d).2⟩⟩

end Cleap.Bridge.Graph
