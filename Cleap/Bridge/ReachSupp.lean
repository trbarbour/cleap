import Cleap.Bridge.RecSupply
library_module bridge

/-!
# Cleap.Bridge.ReachSupp: support over reachable alternatives, beside `Supp` (step V10.3)

doc/TASK-V10.md H6, L5, L6. `PairComplete.Supp`'s choice case asks every alternative index to be
supported, `∀ k, Supp R (alts k)`, including the indices past `ars.length` that no decision
selects (`choose` returns an index below `ars.length`, `choose_lt`). This module adds
`SuppR`, whose choice case ranges over `k < ars.length` only. `Supp` is unchanged.

* **L5**: `Supp` implies `SuppR` (`Supp.toR`); on a term whose choices have no out-of-range
  alternative other than `fail` (`TailFail`), they agree (`SuppR.toSupp`).
* **L6**, each consumer selects an in-range alternative before the others are discarded:
  1. the selection under a valuation (`pval_agreeR`, `csel_agreeR`, from `choose_lt`);
  2. the case rule's two uses of the scrutinee's support (`sel_moveR`, `SuppR.csel`, the
     reachable forms of `CaseRecIndexed.sel_move` and `sel_pred_supp`);
  3. the recursion rule: the recursion over a choice is the recursion over the selected, in-range
     alternative (`pval_recLS_choice`), and keeps reachable support alternative by alternative
     (`SuppR.recLS_choice`).

No rule moved to `SuppR` in step V10 (H6: a rule moves only with these proofs, in the step after).

**Step V12.2** (doc/TASK-V12.md Z3, Z4, A2) adds support notions (`SuppNotion`, instances
`full` and `reach`), environments supported in the sense of a notion (`SuppEnvG`, `SuppEnvR`),
their agreement (`envOf_agreeR`, A2), and completeness over a notion (`CmpG`, `CmpFG`; `CmpR`,
`CmpFR`) with the rules of `addC`'s step. Because the environment's support sits to the left of
an arrow, conversions run from the reachable form to the full one (`CmpR.toCmp`, `CmpFR.toF`).
-/

namespace Cleap.Bridge

namespace ReachSupp

open Cleap.Source (Val)
open KicsLean (Valuation ID GTerm choose Supply)
open Cleap.Std (val)
open PVal PairComplete PairRec AllocRec

/-- **Reachable support**: `Supp` with the choice case over in-range alternatives only. -/
inductive SuppR (R : List (List Nat)) : KicsLean.N.L → Prop
  | zero : SuppR R .zero
  | succ {x : KicsLean.N.L} : SuppR R x → SuppR R (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} :
      rootOf i ∈ R → (∀ k, k < ars.length → SuppR R (alts k)) → SuppR R (.choice i ars alts)
  | fail : SuppR R .fail
  | hole {i : ID} : rootOf i ∈ R → SuppR R (.hole i)
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} :
      csupp R c → SuppR R x → SuppR R (.guard g c x)
  | cut : SuppR R .cut

/-! ## Monotonicity in the read set -/

theorem dsupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {d : KicsLean.Decision}, dsupp R d → dsupp L d
  | .ctor _ _, _ => trivial
  | .alias _, hd => h _ hd

theorem bsupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {bs : KicsLean.Binds}, bsupp R bs → bsupp L bs
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2, h3⟩ => ⟨h _ h1, dsupp_sub h h2, bsupp_sub h h3⟩

theorem tsupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {ts : List (ID × Int)}, tsupp R ts → tsupp L ts
  | [], _ => trivial
  | (_, _) :: _, ⟨h1, h2⟩ => ⟨h _ h1, tsupp_sub h h2⟩

theorem csupp_sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {c : KicsLean.Constraint}, csupp R c → csupp L c
  | .bind _, hc => bsupp_sub h hc
  | .atom _, hc => tsupp_sub h hc

/-- `Supp` is monotone in its list, by membership. -/
theorem Supp.sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {t : KicsLean.N.L}, Supp R t → Supp L t
  | _, .zero => .zero
  | _, .succ hx => .succ (Supp.sub h hx)
  | _, .choice hi ha => .choice (h _ hi) fun k => Supp.sub h (ha k)
  | _, .fail => .fail
  | _, .hole hi => .hole (h _ hi)
  | _, .guard hc hx => .guard (csupp_sub h hc) (Supp.sub h hx)
  | _, .cut => .cut

theorem SuppR.sub {R L : List (List Nat)} (h : ∀ c ∈ R, c ∈ L) :
    ∀ {t : KicsLean.N.L}, SuppR R t → SuppR L t
  | _, .zero => .zero
  | _, .succ hx => .succ (SuppR.sub h hx)
  | _, .choice hi ha => .choice (h _ hi) fun k hk => SuppR.sub h (ha k hk)
  | _, .fail => .fail
  | _, .hole hi => .hole (h _ hi)
  | _, .guard hc hx => .guard (csupp_sub h hc) (SuppR.sub h hx)
  | _, .cut => .cut

/-! ## L5: `Supp` implies `SuppR`; they agree without out-of-range alternatives -/

/-- **L5 (1).** Every supported term has reachable support. -/
theorem Supp.toR {R : List (List Nat)} : ∀ {t : KicsLean.N.L}, Supp R t → SuppR R t
  | _, .zero => .zero
  | _, .succ hx => .succ (Supp.toR hx)
  | _, .choice hi ha => .choice hi fun k _ => Supp.toR (ha k)
  | _, .fail => .fail
  | _, .hole hi => .hole hi
  | _, .guard hc hx => .guard hc (Supp.toR hx)
  | _, .cut => .cut

/-- A term whose choices have no out-of-range alternative but `fail`. -/
inductive TailFail : KicsLean.N.L → Prop
  | zero : TailFail .zero
  | succ {x : KicsLean.N.L} : TailFail x → TailFail (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} :
      (∀ k, k < ars.length → TailFail (alts k)) → (∀ k, ars.length ≤ k → alts k = .fail) →
        TailFail (.choice i ars alts)
  | fail : TailFail .fail
  | hole {i : ID} : TailFail (.hole i)
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} : TailFail x →
      TailFail (.guard g c x)
  | cut : TailFail .cut

/-- **L5 (2).** On a term with no out-of-range alternative but `fail`, reachable support is
support. -/
theorem SuppR.toSupp {R : List (List Nat)} :
    ∀ {t : KicsLean.N.L}, TailFail t → SuppR R t → Supp R t
  | _, .zero, _ => .zero
  | _, .succ ht, .succ hx => .succ (SuppR.toSupp ht hx)
  | _, .choice (ars := ars) ht hf, .choice hi ha => .choice hi fun k => by
      by_cases hk : k < ars.length
      · exact SuppR.toSupp (ht k hk) (ha k hk)
      · rw [hf k (Nat.le_of_not_lt hk)]; exact .fail
  | _, .fail, _ => .fail
  | _, .hole, .hole hi => .hole hi
  | _, .guard ht, .guard hc hx => .guard hc (SuppR.toSupp ht hx)
  | _, .cut, _ => .cut

theorem supp_iff_suppR {R : List (List Nat)} {t : KicsLean.N.L} (ht : TailFail t) :
    Supp R t ↔ SuppR R t :=
  ⟨Supp.toR, SuppR.toSupp ht⟩

/-! ## L6 (1): the selection under a valuation is in range -/

/-- A decision selects an index below the arity list's length. -/
theorem choose_lt {σ : Valuation} {i : ID} {ars : List Nat} {k : Nat}
    (h : choose σ i ars = some k) : k < ars.length := by
  unfold choose at h
  split at h
  · cases h; rename_i h; exact (List.getElem?_eq_some_iff.mp (KicsLean.nth_eq _ _ ▸ h)).1
  · cases h

/-- **L6 (1).** A term with reachable support has the same value under agreeing root
assignments: the selection reads only an in-range alternative. -/
theorem pval_agreeR {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {t : KicsLean.N.L}, SuppR R t → pval (val r) t = pval (val r') t
  | _, .zero => rfl
  | _, .succ h => by show Val.succ _ = Val.succ _; rw [pval_agreeR hR h]
  | .choice i ars alts, .choice hi ha => by
    rw [pval.eq_3, pval.eq_3, choose_agree (hR _ hi) ars]
    cases hc : choose (val r') i ars with
    | none => rfl
    | some k => exact pval_agreeR hR (ha k (choose_lt hc))
  | _, .fail => rfl
  | .hole i, .hole hi => by show gval _ = gval _; rw [val_agree i (hR _ hi)]
  | .guard _ (.bind bs) _, .guard hc hx => by
    rw [pval.eq_6, pval.eq_6, holds_agree hR hc, pval_agreeR hR hx]
  | .guard _ (.atom a) _, .guard hc hx => by
    rw [pval.eq_7, pval.eq_7, truth_agree hR hc, pval_agreeR hR hx]
  | _, .cut => rfl

/-- **L6 (1), the selection.** A term with reachable support selects the same branch under
agreeing root assignments. -/
theorem csel_agreeR {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {t : KicsLean.N.L}, SuppR R t → csel (val r) t = csel (val r') t
  | _, .zero => rfl
  | _, .succ _ => rfl
  | .choice i ars alts, .choice hi ha => by
    rw [csel.eq_3, csel.eq_3, choose_agree (hR _ hi) ars]
    cases hc : choose (val r') i ars with
    | none => rfl
    | some k => exact csel_agreeR hR (ha k (choose_lt hc))
  | _, .fail => rfl
  | .hole i, .hole hi => by rw [csel.eq_5, csel.eq_5, val_agree i (hR _ hi)]
  | .guard _ (.bind bs) _, .guard hc hx => by
    rw [csel.eq_6, csel.eq_6, holds_agree hR hc, csel_agreeR hR hx]
  | .guard _ (.atom a) _, .guard hc hx => by
    rw [csel.eq_7, csel.eq_7, truth_agree hR hc, csel_agreeR hR hx]
  | _, .cut => rfl


/-! ## V12.2: support notions, reachable environments and their agreement

doc/TASK-V12.md Z3, Z4, A2. Reachable support is the general rule (Z3). A completeness statement
takes the support of its environment to the **left** of an arrow (`Cmp`, `CmpF`: `SuppEnv R τ →
…`), so there the conversion goes the other way (Z4): a statement on reachable environments gives
the statement on full ones (`CmpFG.toF`), never the reverse. The rules below are therefore stated
once, over a **support notion** `K`, a predicate that gives reachable support and grows with the
read set: full support (`SuppNotion.full`) and reachable support (`SuppNotion.reach`) are its two
instances, and step V10's statements are the instances at `full`. -/

/-- A support notion: it gives reachable support (what agreement and selection need) and grows
with the read set (what protecting a set needs). -/
structure SuppNotion where
  holds : List (List Nat) → KicsLean.N.L → Prop
  toR : ∀ {R : List (List Nat)} {t : KicsLean.N.L}, holds R t → SuppR R t
  sub : ∀ {R L : List (List Nat)} {t : KicsLean.N.L}, (∀ c ∈ R, c ∈ L) → holds R t → holds L t

/-- Full support, `PairComplete.Supp`. -/
abbrev SuppNotion.full : SuppNotion := ⟨Supp, Supp.toR, fun h hs => Supp.sub h hs⟩

/-- Reachable support, `SuppR`: the general rule (Z3). -/
abbrev SuppNotion.reach : SuppNotion := ⟨SuppR, id, fun h hs => SuppR.sub h hs⟩

theorem SuppNotion.mono_append (K : SuppNotion) {R : List (List Nat)} (X : List (List Nat))
    {t : KicsLean.N.L} (h : K.holds R t) : K.holds (X ++ R) t :=
  K.sub (fun _ hc => List.mem_append_right X hc) h

theorem SuppNotion.mono_cons (K : SuppNotion) {R : List (List Nat)} (c : List Nat)
    {t : KicsLean.N.L} (h : K.holds R t) : K.holds (c :: R) t :=
  K.mono_append [c] h

section Env

variable {Γ : Cleap.Source.Ctx}

/-- Every bound term is supported by `R`, in the sense of `K`. -/
def SuppEnvG (K : SuppNotion) (R : List (List Nat)) : {Γ : Cleap.Source.Ctx} → TEnv Γ → Prop
  | _, .nil => True
  | _, .cons t τ => K.holds R t ∧ SuppEnvG K R τ

/-- **Reachable environments**: every bound term has reachable support. -/
abbrev SuppEnvR (R : List (List Nat)) {Γ : Cleap.Source.Ctx} (τ : TEnv Γ) : Prop :=
  SuppEnvG .reach R τ

/-- At full support, `SuppEnvG` is `SuppEnv`. -/
theorem suppEnvG_full {R : List (List Nat)} :
    ∀ {Γ : Cleap.Source.Ctx} {τ : TEnv Γ}, SuppEnvG .full R τ ↔ SuppEnv R τ
  | _, .nil => Iff.rfl
  | _, .cons _ _ => and_congr Iff.rfl suppEnvG_full

theorem SuppEnvG.toR {K : SuppNotion} {R : List (List Nat)} :
    ∀ {Γ : Cleap.Source.Ctx} {τ : TEnv Γ}, SuppEnvG K R τ → SuppEnvR R τ
  | _, .nil, _ => trivial
  | _, .cons _ _, h => ⟨K.toR h.1, SuppEnvG.toR h.2⟩

/-- A supported environment is reachably supported. -/
theorem _root_.Cleap.Bridge.PairComplete.SuppEnv.toR {R : List (List Nat)} {τ : TEnv Γ} (h : SuppEnv R τ) : SuppEnvR R τ :=
  SuppEnvG.toR (K := .full) (suppEnvG_full.mpr h)

theorem SuppEnvG.sub {K : SuppNotion} {R L : List (List Nat)} (hRL : ∀ c ∈ R, c ∈ L) :
    ∀ {Γ : Cleap.Source.Ctx} {τ : TEnv Γ}, SuppEnvG K R τ → SuppEnvG K L τ
  | _, .nil, _ => trivial
  | _, .cons _ _, h => ⟨K.sub hRL h.1, SuppEnvG.sub hRL h.2⟩

theorem SuppEnvG.mono_append {K : SuppNotion} {R : List (List Nat)} (X : List (List Nat))
    {τ : TEnv Γ} (h : SuppEnvG K R τ) : SuppEnvG K (X ++ R) τ :=
  SuppEnvG.sub (fun _ hc => List.mem_append_right X hc) h

/-- **A2.** Two root assignments that agree on `R` give equal readings of an environment whose
bound terms have reachable support in `R`. -/
theorem envOf_agreeR {R : List (List Nat)} {r r' : List Nat → GTerm} (hR : AgreeOn R r r') :
    ∀ {Γ : Cleap.Source.Ctx} {τ : TEnv Γ}, SuppEnvR R τ → envOf (val r) τ = envOf (val r') τ
  | _, .nil, _ => rfl
  | _, .cons _ _, h => by
    show Cleap.Source.Env.cons _ _ = Cleap.Source.Env.cons _ _
    rw [pval_agreeR hR h.1, envOf_agreeR hR h.2]

/-- A2 over any support notion. -/
theorem envOf_agreeG {K : SuppNotion} {R : List (List Nat)} {r r' : List Nat → GTerm}
    (hR : AgreeOn R r r') {τ : TEnv Γ} (h : SuppEnvG K R τ) : envOf (val r) τ = envOf (val r') τ :=
  envOf_agreeR hR h.toR

end Env


/-! ### Completeness over a support notion

`CmpG K` and `CmpFG K` are `Cmp` and `CmpF` with the environment's support in the sense of `K`.
At `full` they are `Cmp` and `CmpF` (`cmpG_full`, `cmpFG_full`); at `reach` they are the
statements on reachable environments, `CmpR` and `CmpFR`, which give `Cmp` and `CmpF` (Z4). -/

section Complete

open Cleap.Source (Val Tm Derives Env Var Ctx Le)
open PairCompleteF

variable {Γ : Ctx}

/-- `Cmp` with the environment supported in the sense of `K`. -/
def CmpG (K : SuppNotion) (S : KicsLean.TypingCtx) (R : List (List Nat)) (τ : TEnv Γ)
    (e : Tm Γ .nat) (t : KicsLean.N.L) : Prop :=
  SuppEnvG K R τ → ∀ (r : List Nat → GTerm) (ρ : Env Γ) (v : Val .nat), RootsOK S r →
    Env.Le ρ (envOf (val r) τ) → Derives ρ e v →
      ∃ r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') t

/-- `CmpF` with the environment supported in the sense of `K`. -/
def CmpFG (K : SuppNotion) (S : KicsLean.TypingCtx) (R : List (List Nat)) (τ : TEnv Γ)
    (e : Tm Γ .nat) (T : Nat → KicsLean.N.L) : Prop :=
  SuppEnvG K R τ → ∀ (r : List Nat → GTerm) (ρ : Env Γ) (v : Val .nat), RootsOK S r →
    Env.Le ρ (envOf (val r) τ) → Derives ρ e v →
      ∃ n r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') (T n)

/-- Completeness on reachable environments. -/
abbrev CmpR := @CmpG Γ .reach

/-- Completeness, fuel after the derivation, on reachable environments. -/
abbrev CmpFR := @CmpFG Γ .reach

variable {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

theorem cmpG_full {e : Tm Γ .nat} {t : KicsLean.N.L} : CmpG .full S R τ e t ↔ Cmp S R τ e t :=
  ⟨fun h hτ => h (suppEnvG_full.mpr hτ), fun h hτ => h (suppEnvG_full.mp hτ)⟩

theorem cmpFG_full {e : Tm Γ .nat} {T : Nat → KicsLean.N.L} :
    CmpFG .full S R τ e T ↔ CmpF S R τ e T :=
  ⟨fun h hτ => h (suppEnvG_full.mpr hτ), fun h hτ => h (suppEnvG_full.mp hτ)⟩

/-- **Z4.** A statement on reachable environments gives the statement on supported ones: the
support sits to the left of the arrow, so the conversion runs from `CmpR` to `Cmp`. -/
theorem CmpR.toCmp {e : Tm Γ .nat} {t : KicsLean.N.L} (h : CmpR S R τ e t) : Cmp S R τ e t :=
  fun hτ => h hτ.toR

/-- **Z4**, with fuel after the derivation. -/
theorem CmpFR.toF {e : Tm Γ .nat} {T : Nat → KicsLean.N.L} (h : CmpFR S R τ e T) :
    CmpF S R τ e T :=
  fun hτ => h hτ.toR

/-- At one fuel, `CmpG` gives `CmpFG` (`Cmp.toF`). -/
theorem CmpG.toF {K : SuppNotion} {e : Tm Γ .nat} {T : Nat → KicsLean.N.L} {n : Nat}
    (h : CmpG K S R τ e (T n)) : CmpFG K S R τ e T := fun hτ r ρ v hr hρ hd => by
  obtain ⟨r', hr', ha, hle⟩ := h hτ r ρ v hr hρ hd
  exact ⟨n, r', hr', ha, hle⟩

/-! The rules of the instance's step (`AllocRec.addCxx`), over any support notion: `Cmp.var`,
`Cmp.nzero`, `Cmp.succ`, `Cmp.choice` with `envOf_agreeG` in place of `envOf_agree`. -/

theorem CmpG.var {K : SuppNotion} (x : Var Γ .nat) : CmpG K S R τ (.var x) (τ.get x) := by
  intro _ r ρ v hr hρ h
  refine ⟨r, hr, AgreeOn.refl R r, ?_⟩
  rw [← envOf_get]
  exact (Derives.var_iff.mp h).trans (hρ _ x)

theorem CmpG.nzero {K : SuppNotion} : CmpG K S R τ .nzero .zero := by
  intro _ r ρ v hr _ h
  exact ⟨r, hr, AgreeOn.refl R r, Derives.nzero_iff.mp h⟩

theorem CmpG.succ {K : SuppNotion} {e : Tm Γ .nat} {t : KicsLean.N.L} (he : CmpG K S R τ e t) :
    CmpG K S R τ (.succ e) (.succ t) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.succ_iff.mp h with rfl | ⟨u, rfl, hu⟩
  · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
  · obtain ⟨r', hr', ha, hle⟩ := he hτ r ρ u hr hρ hu
    exact ⟨r', hr', ha, .succ hle⟩

theorem CmpG.choice {K : SuppNotion} {c : List Nat} (hS : S c = some .branch) (hc : c ∉ R)
    {e₁ e₂ : Tm Γ .nat} {a b : Unit → KicsLean.N.L} (h₁ : CmpG K S (c :: R) τ e₁ (a ()))
    (h₂ : CmpG K S (c :: R) τ e₂ (b ())) :
    CmpG K S R τ (.choice e₁ e₂) (Cleap.choice2 (.prog c) a b) := by
  intro hτ r ρ v hr hρ h
  have side : ∀ (k : Nat), k < 2 → ∀ (e' : Tm Γ .nat) (t' : KicsLean.N.L),
      (∀ σ, choose σ (.prog c) [0, 0] = some k →
        pval σ (Cleap.choice2 (.prog c) a b) = pval σ t') →
      CmpG K S (c :: R) τ e' t' → Derives ρ e' v →
      ∃ r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') (Cleap.choice2 (.prog c) a b) := by
    intro k hk2 e' t' hsel hk hd
    let r₀ := upd r c (.app k [])
    have ha₀ : AgreeOn R r r₀ := upd_agree hc r _
    have hρ₀ : Env.Le ρ (envOf (val r₀) τ) := by rw [← envOf_agreeG ha₀ hτ]; exact hρ
    obtain ⟨r₁, hr₁, ha₁, hle⟩ := hk (hτ.mono_append [c]) r₀ ρ v (hr.upd_branch hS _) hρ₀ hd
    refine ⟨r₁, hr₁, ha₀.trans ha₁.cons_right, ?_⟩
    have hcr : val r₁ (.prog c) = .app k [] :=
      (ha₁ c (List.mem_cons_self ..)).symm.trans (upd_self r c _)
    rw [hsel _ (choose_app hk2 hcr)]; exact hle
  rcases Derives.choice_iff.mp h with h | h
  · exact side 0 (by decide) e₁ (a ()) (fun σ hch => pval_choice_some σ _ hch) h₁ h
  · exact side 1 (by decide) e₂ (b ()) (fun σ hch => pval_choice_some σ _ hch) h₂ h

end Complete

/-! ## L6 (2): the case rule -/

/-- **L6 (2a).** The case rule's move of the selection (`CaseRecIndexed.sel_move`) from reachable
support. -/
theorem sel_moveR {P : List (List Nat)} {r₁ r₂ : List Nat → GTerm} (ha : AgreeOn P r₁ r₂)
    {t : KicsLean.N.L} (ht : SuppR P t) {o : Option KicsLean.N.L} (h : csel (val r₁) t = some o) :
    csel (val r₂) t = some o := by
  rw [← csel_agreeR ha ht]; exact h

/-- **L6 (2b).** The predecessor that a term with reachable support selects has reachable
support (`CaseRecIndexed.sel_pred_supp`): the selection takes an in-range alternative. -/
theorem SuppR.csel {R : List (List Nat)} {σ : Valuation} :
    ∀ {t p : KicsLean.N.L}, SuppR R t → csel σ t = some (some p) → SuppR R p
  | _, _, .zero, h => nomatch h
  | _, _, .succ hx, h => by cases h; exact hx
  | .choice i ars alts, _, .choice _ ha, h => by
    rw [csel.eq_3] at h
    cases hc : choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k => rw [hc] at h; exact SuppR.csel (ha k (choose_lt hc)) h
  | _, _, .fail, h => nomatch h
  | .hole i, _, .hole hi, h => by
    obtain ⟨_, _, rfl⟩ := csel_hole_succ h
    exact .hole hi
  | .guard _ (.bind bs) _, _, .guard _ hx, h => by
    rw [csel.eq_6] at h
    cases hb : (KicsLean.Constraint.bind bs).holds σ
    · rw [hb] at h; cases h
    · rw [hb, ite_eq_left rfl] at h; exact SuppR.csel hx h
  | .guard _ (.atom a) _, _, .guard _ hx, h => by
    rw [csel.eq_7] at h
    cases hb : a.truth σ
    · rw [hb] at h; cases h
    · rw [hb, ite_eq_left rfl] at h; exact SuppR.csel hx h
  | _, _, .cut, h => nomatch h

/-! ## L6 (3): the recursion rule -/

/-- **L6 (3a).** The recursion over a choice, under a valuation, is the recursion over the
selected alternative, whose index is in range. -/
theorem pval_recLS_choice (σ : Valuation) (tz : Nat → KicsLean.N.L) (st : StepS) (n : Nat)
    (s : Supply) {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} {k : Nat}
    (hc : choose σ i ars = some k) :
    k < ars.length ∧ pval σ (recLS tz st n s (.choice i ars alts)) =
      pval σ (recLS tz st n s (alts k)) := by
  refine ⟨choose_lt hc, ?_⟩
  rw [recLS_choice, pval_choice_some σ _ hc]

/-- **L6 (3b).** The recursion over a choice keeps reachable support from its in-range
alternatives alone: unreachable alternatives of the scrutinee are never read. -/
theorem SuppR.recLS_choice {L : List (List Nat)} (tz : Nat → KicsLean.N.L) (st : StepS) (n : Nat)
    (s : Supply) {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} (hi : rootOf i ∈ L)
    (ha : ∀ k, k < ars.length → SuppR L (recLS tz st n s (alts k))) :
    SuppR L (recLS tz st n s (.choice i ars alts)) := by
  rw [AllocRec.recLS_choice]
  exact .choice hi ha

end ReachSupp

end Cleap.Bridge
