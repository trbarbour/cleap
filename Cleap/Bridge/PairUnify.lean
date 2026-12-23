import Cleap.Bridge.PairCompleteF
import Cleap.Std.Ground
import Cleap.Source.Recursion
library_module bridge

/-!
# Cleap.Bridge.PairUnify: rules for a bind guard `=:=` beside atoms (step V2.3, V6)

doc/TASK-V2.md, F7, and Fable's guidance (17 December). The source's `e₁ =:= e₂` succeeds
when both sides derive one **total** value; the target `ensure.L n (unify s ta tb) t` succeeds
when both operands mean one **ground term**. Under an arbitrary coherent valuation these differ:
two IDs given the same junk tree unify, though neither is a number
(`KicsLean.N.L.selfUnify_illTyped`). So:

* **Soundness is relativised to well-typed valuations** at the top (`answersA_soundT`,
  `paired_ofFT`), which `answersA` already quantifies over; `Snd` and the v1 rules are
  unchanged. The rule `Snd.unify` asks that one operand's ground meaning decodes (`hdec`),
  which a well-typed valuation gives for a typed operand (`hdec_of_typed`).
* The rules read `unify` through `sem` (the unifier laws) and `pval` through `semA`; the two
  agree on terms without atom guards, so both operands must be `NoAtom` (`unify_noAtom`).
* **`Cmp.unify`** (completeness): the source's equal total values make the unifier true under
  the root assignment the derivations build.
-/

namespace Cleap.Bridge.PairUnify

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le)
open KicsLean (Valuation Coherent ID GTerm Binds UnifyK)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete PairCompleteF

/-! ## The unifier has no holes and no atoms -/

section Unifier

open KicsLean.Bool.L (HoleFree NoAtom)

theorem done_holeFree (g : ID) : ∀ bs : Binds, HoleFree (KicsLean.unify.done g bs)
  | [] => .true
  | _ :: _ => .guard .true

theorem done_noAtom (g : ID) : ∀ bs : Binds, NoAtom (KicsLean.unify.done g bs)
  | [] => .true
  | _ :: _ => .guard .true

variable {k : UnifyK}

theorem bindK_holeFree (hk : ∀ bs, HoleFree (k bs)) :
    ∀ (b : KicsLean.N.L) (i : ID) (bs : Binds), HoleFree (KicsLean.N.L.bindK i b bs k)
  | .zero, _, _ => hk _
  | .succ b, _, _ => bindK_holeFree hk b _ _
  | .hole j, i, bs => by
    unfold KicsLean.N.L.bindK
    by_cases h : i = j
    · rw [ite_eq_left h]; exact hk _
    · rw [ite_eq_right h]; exact hk _
  | .choice _ _ alts, i, bs => .choice fun q => bindK_holeFree hk (alts q) i bs
  | .fail, _, _ => .fail
  | .guard _ _ x, i, bs => .guard (bindK_holeFree hk x i bs)
  | .cut, _, _ => .cut

theorem unifyZero_holeFree (hk : ∀ bs, HoleFree (k bs)) :
    ∀ (b : KicsLean.N.L) (bs : Binds), HoleFree (KicsLean.N.L.unifyZero b bs k)
  | .zero, _ => hk _
  | .succ _, _ => .fail
  | .hole _, _ => hk _
  | .choice _ _ alts, bs => .choice fun q => unifyZero_holeFree hk (alts q) bs
  | .fail, _ => .fail
  | .guard _ _ x, bs => .guard (unifyZero_holeFree hk x bs)
  | .cut, _ => .cut

theorem unifySucc_holeFree (hk : ∀ bs, HoleFree (k bs))
    {rec : KicsLean.N.L → Binds → UnifyK → KicsLean.Bool.L}
    (hrec : ∀ b bs, HoleFree (rec b bs k)) (a : KicsLean.N.L) :
    ∀ (b : KicsLean.N.L) (bs : Binds), HoleFree (KicsLean.N.L.unifySucc rec a b bs k)
  | .zero, _ => .fail
  | .succ b, bs => hrec b bs
  | .hole j, bs => bindK_holeFree hk _ j bs
  | .choice _ _ alts, bs => .choice fun q => unifySucc_holeFree hk hrec a (alts q) bs
  | .fail, _ => .fail
  | .guard _ _ x, bs => .guard (unifySucc_holeFree hk hrec a x bs)
  | .cut, _ => .cut

theorem unifyK_holeFree (hk : ∀ bs, HoleFree (k bs)) :
    ∀ (a b : KicsLean.N.L) (bs : Binds), HoleFree (KicsLean.N.L.unifyK a b bs k)
  | .zero, b, bs => unifyZero_holeFree hk b bs
  | .succ a, b, bs => unifySucc_holeFree hk (fun b bs => unifyK_holeFree hk a b bs) a b bs
  | .hole i, b, bs => bindK_holeFree hk b i bs
  | .choice _ _ alts, b, bs => .choice fun q => unifyK_holeFree hk (alts q) b bs
  | .fail, _, _ => .fail
  | .guard _ _ a, b, bs => .guard (unifyK_holeFree hk a b bs)
  | .cut, _, _ => .cut

/-- **`=:=` has no holes**, so `ensure.L` reads it as a condition. -/
theorem unify_holeFree (s : KicsLean.Supply) (a b : KicsLean.N.L) : HoleFree (KicsLean.unify s a b) :=
  unifyK_holeFree (done_holeFree s.id) a b []

theorem bindK_noAtom (hk : ∀ bs, NoAtom (k bs)) {b : KicsLean.N.L} (hb : KicsLean.N.L.NoAtom b) :
    ∀ (i : ID) (bs : Binds), NoAtom (KicsLean.N.L.bindK i b bs k) := by
  induction hb with
  | zero => intro _ _; exact hk _
  | succ _ ih => intro _ _; exact ih _ _
  | hole =>
    rename_i j
    intro i bs
    unfold KicsLean.N.L.bindK
    by_cases h : i = j
    · rw [ite_eq_left h]; exact hk _
    · rw [ite_eq_right h]; exact hk _
  | choice _ ih => intro i bs; exact .choice fun q => ih q i bs
  | fail => intro _ _; exact .fail
  | guard _ ih => intro i bs; exact .guard (ih i bs)
  | cut => intro _ _; exact .cut

theorem unifyZero_noAtom (hk : ∀ bs, NoAtom (k bs)) {b : KicsLean.N.L} (hb : KicsLean.N.L.NoAtom b) :
    ∀ bs : Binds, NoAtom (KicsLean.N.L.unifyZero b bs k) := by
  induction hb with
  | zero => intro _; exact hk _
  | succ _ _ => intro _; exact .fail
  | hole => intro _; exact hk _
  | choice _ ih => intro bs; exact .choice fun q => ih q bs
  | fail => intro _; exact .fail
  | guard _ ih => intro bs; exact .guard (ih bs)
  | cut => intro _; exact .cut

theorem unifySucc_noAtom (hk : ∀ bs, NoAtom (k bs))
    {rec : KicsLean.N.L → Binds → UnifyK → KicsLean.Bool.L} {a : KicsLean.N.L}
    (ha : KicsLean.N.L.NoAtom a)
    (hrec : ∀ b, KicsLean.N.L.NoAtom b → ∀ bs, NoAtom (rec b bs k)) {b : KicsLean.N.L}
    (hb : KicsLean.N.L.NoAtom b) : ∀ bs : Binds, NoAtom (KicsLean.N.L.unifySucc rec a b bs k) := by
  induction hb with
  | zero => intro _; exact .fail
  | succ h _ => intro bs; exact hrec _ h bs
  | hole => intro bs; exact bindK_noAtom hk (.succ ha) _ bs
  | choice _ ih => intro bs; exact .choice fun q => ih q bs
  | fail => intro _; exact .fail
  | guard _ ih => intro bs; exact .guard (ih bs)
  | cut => intro _; exact .cut

theorem unifyK_noAtom (hk : ∀ bs, NoAtom (k bs)) {a : KicsLean.N.L} (ha : KicsLean.N.L.NoAtom a) :
    ∀ {b : KicsLean.N.L}, KicsLean.N.L.NoAtom b → ∀ bs : Binds, NoAtom (KicsLean.N.L.unifyK a b bs k) := by
  induction ha with
  | zero => intro b hb bs; exact unifyZero_noAtom hk hb bs
  | succ h ih => intro b hb bs; exact unifySucc_noAtom hk h (fun b hb bs => ih hb bs) hb bs
  | hole => intro b hb bs; exact bindK_noAtom hk hb _ bs
  | choice _ ih => intro b hb bs; exact .choice fun q => ih q hb bs
  | fail => intro _ _ _; exact .fail
  | guard _ ih => intro b hb bs; exact .guard (ih hb bs)
  | cut => intro _ _ _; exact .cut

/-- **`=:=` over operands without atoms has no atoms**, so its joint and binding meanings
agree. -/
theorem unify_noAtom (s : KicsLean.Supply) {a b : KicsLean.N.L} (ha : KicsLean.N.L.NoAtom a)
    (hb : KicsLean.N.L.NoAtom b) : NoAtom (KicsLean.unify s a b) :=
  unifyK_noAtom (done_noAtom s.id) ha hb []

end Unifier


/-! ## Operands whose ground meaning decodes -/

/-- The ground meaning of `t` under `σ`, when it is a value, decodes to a number. -/
def DecOK (σ : Valuation) (t : KicsLean.N.L) : Prop :=
  ∀ g, KicsLean.N.L.gsem σ t = .value g → ∃ m, KicsLean.N.L.decode g = some m

/-- Terms whose holes all hold numbers under `σ`: a well-typed valuation gives this for a term
whose holes are typed `nat`. -/
inductive NatHoles (σ : Valuation) : KicsLean.N.L → Prop
  | zero : NatHoles σ .zero
  | succ {x : KicsLean.N.L} : NatHoles σ x → NatHoles σ (.succ x)
  | hole {i : ID} : KicsLean.matchesTypeCode .nat (σ i) = true → NatHoles σ (.hole i)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} :
      (∀ k, NatHoles σ (alts k)) → NatHoles σ (.choice i ars alts)
  | fail : NatHoles σ .fail
  | cut : NatHoles σ .cut
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} :
      NatHoles σ x → NatHoles σ (.guard g c x)

theorem NatHoles.decOK {σ : Valuation} : ∀ {t : KicsLean.N.L}, NatHoles σ t → DecOK σ t
  | _, .zero => fun g h => by cases h; exact ⟨0, rfl⟩
  | _, .succ (x := x) hx => fun g h => by
    have h' : (KicsLean.N.L.gsem σ x).map (fun g => GTerm.app 1 [g]) = .value g := h
    cases hg : KicsLean.N.L.gsem σ x with
    | value g₀ =>
      rw [hg] at h'; cases h'
      obtain ⟨m, hm⟩ := hx.decOK g₀ hg
      exact ⟨m + 1, by simp [KicsLean.N.L.decode, hm]⟩
    | fail => rw [hg] at h'; cases h'
    | cut => rw [hg] at h'; cases h'
  | _, .hole hi => fun g h => by
    cases h; exact KicsLean.N.L.decode_of_matchesTypeCode hi
  | _, .choice (i := i) (ars := ars) (alts := alts) ha => fun g h => by
    simp only [KicsLean.N.L.gsem] at h
    cases hk : KicsLean.choose σ i ars with
    | some k => rw [hk] at h; exact (ha k).decOK g h
    | none => rw [hk] at h; cases h
  | _, .fail => fun g h => nomatch h
  | _, .cut => fun g h => nomatch h
  | _, .guard (c := c) (x := x) hx => fun g h => by
    have h' : c.gate σ (KicsLean.N.L.gsem σ x) = .value g := h
    cases c with
    | bind bs =>
      rw [KicsLean.Constraint.gate_bind] at h'
      by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
      · rw [ite_eq_left hc] at h'; exact hx.decOK g h'
      · rw [ite_eq_right hc] at h'; cases h'
    | atom a => rw [KicsLean.Constraint.gate_atom] at h'; cases h'

/-- A hole typed `nat` in the context holds a number under a well-typed valuation. -/
theorem natHoles_hole {S : KicsLean.TypingCtx} {σ : Valuation}
    (hσ : KicsLean.WellTypedValuation S σ) {i : ID} (hi : KicsLean.typeCodeOf S i = some .nat) :
    NatHoles σ (.hole i) :=
  .hole (hσ i .nat hi)

/-! ## Soundness of a bind guard -/

/-- A `NoAtom` operand with a decoding ground value has that number as its approximate value. -/
theorem pval_of_gsem {σ : Valuation} {t : KicsLean.N.L} (hna : KicsLean.N.L.NoAtom t) {g : GTerm}
    {m : Nat} (hg : KicsLean.N.L.gsem σ t = .value g) (hm : KicsLean.N.L.decode g = some m) :
    pval σ t = Val.ofNat m := by
  apply (pval_iff σ t m).mp
  rw [KicsLean.N.L.noAtom_semA σ hna, KicsLean.N.L.sem_eq_gsem, hg]
  show KicsLean.Sem.ofOption _ = _
  rw [hm]; rfl

/-- **`Snd.unify`.** A bind guard `ta =:= tb` is sound for the source's `e₁ =:= e₂` when the
operands are atom-free and one of them decodes (a well-typed valuation gives that). -/
theorem Snd.unify {Γ : Ctx} {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ}
    {e₁ e₂ e : Tm Γ .nat} {s : KicsLean.Supply} {n : Nat} {ta tb t : KicsLean.N.L}
    (hna : KicsLean.N.L.NoAtom ta) (hnb : KicsLean.N.L.NoAtom tb) (hdec : DecOK σ ta)
    (h₁ : Snd σ ρ e₁ ta) (h₂ : Snd σ ρ e₂ tb) (he : Snd σ ρ e t) :
    Snd σ ρ (.guard (.eq e₁ e₂) e) (KicsLean.ensure.L n (KicsLean.unify s ta tb) t) := by
  refine Snd.guard (unify_holeFree s ta tb) (fun hb => ?_) he
  rw [btrue_iff, KicsLean.Bool.L.noAtom_semA σ (unify_noAtom s hna hnb),
    KicsLean.N.L.unify_true_iff hσ] at hb
  obtain ⟨g, ha, hb'⟩ := hb
  obtain ⟨m, hm⟩ := hdec g ha
  unfold Snd at h₁ h₂
  rw [pval_of_gsem hna ha hm] at h₁
  rw [pval_of_gsem hnb hb' hm] at h₂
  exact .eq (Total.ofNat m) h₁ h₂

/-- `Snd.unify` with the decoding operand on the right (a literal target, as in `sumTo`). -/
theorem Snd.unifyR {Γ : Ctx} {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ}
    {e₁ e₂ e : Tm Γ .nat} {s : KicsLean.Supply} {n : Nat} {ta tb t : KicsLean.N.L}
    (hna : KicsLean.N.L.NoAtom ta) (hnb : KicsLean.N.L.NoAtom tb) (hdec : DecOK σ tb)
    (h₁ : Snd σ ρ e₁ ta) (h₂ : Snd σ ρ e₂ tb) (he : Snd σ ρ e t) :
    Snd σ ρ (.guard (.eq e₁ e₂) e) (KicsLean.ensure.L n (KicsLean.unify s ta tb) t) := by
  refine Snd.guard (unify_holeFree s ta tb) (fun hb => ?_) he
  rw [btrue_iff, KicsLean.Bool.L.noAtom_semA σ (unify_noAtom s hna hnb),
    KicsLean.N.L.unify_true_iff hσ] at hb
  obtain ⟨g, ha, hb'⟩ := hb
  obtain ⟨m, hm⟩ := hdec g hb'
  unfold Snd at h₁ h₂
  rw [pval_of_gsem hna ha hm] at h₁
  rw [pval_of_gsem hnb hb' hm] at h₂
  exact .eq (Total.ofNat m) h₁ h₂

/-! ## Completeness of a bind guard -/

/-- A `NoAtom` term whose approximate value is the numeral `m` has a ground value decoding to `m`. -/
theorem gsem_of_pval {σ : Valuation} {t : KicsLean.N.L} (hna : KicsLean.N.L.NoAtom t) {m : Nat}
    (h : pval σ t = Val.ofNat m) :
    ∃ g, KicsLean.N.L.gsem σ t = .value g ∧ KicsLean.N.L.decode g = some m := by
  have hs := (pval_iff σ t m).mpr h
  rw [KicsLean.N.L.noAtom_semA σ hna, KicsLean.N.L.sem_eq_gsem] at hs
  cases hg : KicsLean.N.L.gsem σ t with
  | value g =>
    rw [hg] at hs
    cases hd : KicsLean.N.L.decode g with
    | some m' =>
      have : KicsLean.Sem.ofOption (some m') = KicsLean.Sem.value m := by rw [← hd]; exact hs
      cases this; exact ⟨g, rfl, hd⟩
    | none =>
      have : KicsLean.Sem.ofOption (none : Option Nat) = KicsLean.Sem.value m := by
        rw [← hd]; exact hs
      cases this
  | fail => rw [hg] at hs; cases hs
  | cut => rw [hg] at hs; cases hs

/-- Two atom-free operands whose approximate values are one numeral unify to `true`. -/
theorem btrue_unify {σ : Valuation} (hσ : Coherent σ) (s : KicsLean.Supply) {ta tb : KicsLean.N.L}
    (hna : KicsLean.N.L.NoAtom ta) (hnb : KicsLean.N.L.NoAtom tb) {m : Nat}
    (ha : pval σ ta = Val.ofNat m) (hb : pval σ tb = Val.ofNat m) :
    btrue σ (KicsLean.unify s ta tb) = true := by
  obtain ⟨g, hg, hdg⟩ := gsem_of_pval hna ha
  obtain ⟨g', hg', hdg'⟩ := gsem_of_pval hnb hb
  have e : g' = g := KicsLean.N.L.decode_inj hdg' hdg
  rw [e] at hg'
  rw [btrue_iff, KicsLean.Bool.L.noAtom_semA σ (unify_noAtom s hna hnb),
    KicsLean.N.L.unify_true_iff hσ]
  exact ⟨g, hg, hg'⟩

/-- A total value covered by an approximate value is that value. -/
theorem pval_eq_of_total {σ : Valuation} {t : KicsLean.N.L} {w : Val .nat} (hw : Total w)
    (h : w ⊑ pval σ t) : ∃ m, w = Val.ofNat m ∧ pval σ t = Val.ofNat m := by
  obtain ⟨m, rfl⟩ := hw.exists_ofNat
  exact ⟨m, rfl, ((Total.ofNat m).le_eq h).symm⟩

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-- **`Cmp.unify`.** The source's `e₁ =:= e₂` guard: the operands' runs give one numeral, which
the later runs keep, since the operands read only `R`; the unifier is then `true`. -/
theorem Cmp.unify {e₁ e₂ e : Tm Γ .nat} {n : Nat} {s : KicsLean.Supply} {ta tb t : KicsLean.N.L}
    (h₁ : Cmp S R τ e₁ ta) (h₂ : Cmp S R τ e₂ tb) (he : Cmp S R τ e t)
    (hsa : SuppEnv R τ → Supp R ta) (hsb : SuppEnv R τ → Supp R tb)
    (hna : KicsLean.N.L.NoAtom ta) (hnb : KicsLean.N.L.NoAtom tb) :
    Cmp S R τ (.guard (.eq e₁ e₂) e) (KicsLean.ensure.L n (KicsLean.unify s ta tb) t) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.guard_iff.mp h with rfl | ⟨hc, hv⟩
  · exact ⟨r, hr, AgreeOn.refl R r, .bot⟩
  obtain ⟨w, hw, hd₁, hd₂⟩ := Derives.eq_one_iff.mp hc
  obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := h₁ hτ r ρ w hr hρ hd₁
  have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
  obtain ⟨r₂, hr₂, ha₂, hle₂⟩ := h₂ hτ r₁ ρ w hr₁ hρ₁ hd₂
  have hρ₂ : Env.Le ρ (envOf (val r₂) τ) := by rw [← envOf_agree ha₂ hτ]; exact hρ₁
  obtain ⟨r₃, hr₃, ha₃, hle₃⟩ := he hτ r₂ ρ v hr₂ hρ₂ hv
  refine ⟨r₃, hr₃, ha₁.trans (ha₂.trans ha₃), ?_⟩
  obtain ⟨m, rfl, hpa⟩ := pval_eq_of_total hw hle₁
  obtain ⟨m', hm', hpb⟩ := pval_eq_of_total hw hle₂
  have hmm : m' = m := (Cleap.Source.Val.ofNat_injective hm').symm
  subst hmm
  have hpa₃ : pval (val r₃) ta = Val.ofNat m' := by
    rw [← pval_agree (ha₂.trans ha₃) (hsa hτ)]; exact hpa
  have hpb₃ : pval (val r₃) tb = Val.ofNat m' := by
    rw [← pval_agree ha₃ (hsb hτ)]; exact hpb
  rw [pval_ensureL _ n t (unify_holeFree s ta tb),
    ite_eq_left (btrue_unify (AtomPaired.coherent_val r₃) s hna hnb hpa₃ hpb₃)]
  exact hle₃

/-- **`CmpF.unify`.** `Cmp.unify` with the body's fuel chosen after the derivation; the
operands are fixed terms. -/
theorem CmpF.unify {e₁ e₂ e : Tm Γ .nat} {n : Nat} {s : KicsLean.Supply} {ta tb : KicsLean.N.L}
    {T : Nat → KicsLean.N.L} (h₁ : Cmp S R τ e₁ ta) (h₂ : Cmp S R τ e₂ tb) (he : CmpF S R τ e T)
    (hsa : SuppEnv R τ → Supp R ta) (hsb : SuppEnv R τ → Supp R tb)
    (hna : KicsLean.N.L.NoAtom ta) (hnb : KicsLean.N.L.NoAtom tb) :
    CmpF S R τ (.guard (.eq e₁ e₂) e) fun k => KicsLean.ensure.L n (KicsLean.unify s ta tb) (T k) := by
  intro hτ r ρ v hr hρ h
  rcases Derives.guard_iff.mp h with rfl | ⟨hc, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  obtain ⟨w, hw, hd₁, hd₂⟩ := Derives.eq_one_iff.mp hc
  obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := h₁ hτ r ρ w hr hρ hd₁
  have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
  obtain ⟨r₂, hr₂, ha₂, hle₂⟩ := h₂ hτ r₁ ρ w hr₁ hρ₁ hd₂
  have hρ₂ : Env.Le ρ (envOf (val r₂) τ) := by rw [← envOf_agree ha₂ hτ]; exact hρ₁
  obtain ⟨k, r₃, hr₃, ha₃, hle₃⟩ := he hτ r₂ ρ v hr₂ hρ₂ hv
  refine ⟨k, r₃, hr₃, ha₁.trans (ha₂.trans ha₃), ?_⟩
  obtain ⟨m, rfl, hpa⟩ := pval_eq_of_total hw hle₁
  obtain ⟨m', hm', hpb⟩ := pval_eq_of_total hw hle₂
  have hmm : m' = m := (Cleap.Source.Val.ofNat_injective hm').symm
  subst hmm
  have hpa₃ : pval (val r₃) ta = Val.ofNat m' := by
    rw [← pval_agree (ha₂.trans ha₃) (hsa hτ)]; exact hpa
  have hpb₃ : pval (val r₃) tb = Val.ofNat m' := by
    rw [← pval_agree ha₃ (hsb hτ)]; exact hpb
  rw [pval_ensureL _ n (T k) (unify_holeFree s ta tb),
    ite_eq_left (btrue_unify (AtomPaired.coherent_val r₃) s hna hnb hpa₃ hpb₃)]
  exact hle₃

/-- **`CmpF.unifyL`.** The bind guard with a left operand whose term depends on the fuel (a
recursion, as `add x y` in `sumTo`): the fuel is the one the operand's derivation chose. -/
theorem CmpF.unifyL {e₁ e₂ e : Tm Γ .nat} {s : KicsLean.Supply} {TA : Nat → KicsLean.N.L}
    {tb t : KicsLean.N.L} (h₁ : CmpF S R τ e₁ TA) (h₂ : Cmp S R τ e₂ tb) (he : Cmp S R τ e t)
    (hsa : SuppEnv R τ → ∀ k, Supp R (TA k)) (hsb : SuppEnv R τ → Supp R tb)
    (hna : ∀ k, KicsLean.N.L.NoAtom (TA k)) (hnb : KicsLean.N.L.NoAtom tb) :
    CmpF S R τ (.guard (.eq e₁ e₂) e) fun k => KicsLean.ensure.L k (KicsLean.unify s (TA k) tb) t := by
  intro hτ r ρ v hr hρ h
  rcases Derives.guard_iff.mp h with rfl | ⟨hc, hv⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  obtain ⟨w, hw, hd₁, hd₂⟩ := Derives.eq_one_iff.mp hc
  obtain ⟨k, r₁, hr₁, ha₁, hle₁⟩ := h₁ hτ r ρ w hr hρ hd₁
  have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
  obtain ⟨r₂, hr₂, ha₂, hle₂⟩ := h₂ hτ r₁ ρ w hr₁ hρ₁ hd₂
  have hρ₂ : Env.Le ρ (envOf (val r₂) τ) := by rw [← envOf_agree ha₂ hτ]; exact hρ₁
  obtain ⟨r₃, hr₃, ha₃, hle₃⟩ := he hτ r₂ ρ v hr₂ hρ₂ hv
  refine ⟨k, r₃, hr₃, ha₁.trans (ha₂.trans ha₃), ?_⟩
  obtain ⟨m, rfl, hpa⟩ := pval_eq_of_total hw hle₁
  obtain ⟨m', hm', hpb⟩ := pval_eq_of_total hw hle₂
  have hmm : m' = m := (Cleap.Source.Val.ofNat_injective hm').symm
  subst hmm
  have hpa₃ : pval (val r₃) (TA k) = Val.ofNat m' := by
    rw [← pval_agree (ha₂.trans ha₃) (hsa hτ k)]; exact hpa
  have hpb₃ : pval (val r₃) tb = Val.ofNat m' := by
    rw [← pval_agree ha₃ (hsb hτ)]; exact hpb
  rw [pval_ensureL _ k t (unify_holeFree s (TA k) tb),
    ite_eq_left (btrue_unify (AtomPaired.coherent_val r₃) s (hna k) hnb hpa₃ hpb₃)]
  exact hle₃

/-! ## Soundness at the top, relativised to well-typed valuations -/

/-- **`answersA_soundT`.** Like `answersA_sound`, with `Snd` asked only under well-typed
valuations, which `answersA` quantifies over. -/
theorem answersA_soundT {S : KicsLean.TypingCtx} {e : Tm [] .nat}
    {P : KicsLean.Program KicsLean.N.L}
    (hs : ∀ n σ, Coherent σ → KicsLean.WellTypedValuation S σ →
      Snd σ .nil e (P n KicsLean.Supply.root))
    {b : Nat} (h : KicsLean.answersA S P b) : Obs e (Val.ofNat b) := by
  obtain ⟨n, σ, hσ, hw, hv⟩ := h
  have hp := (pval_iff σ _ b).mp hv
  have hd := hs n σ hσ hw
  unfold Snd at hd
  rw [hp] at hd
  exact ⟨Total.ofNat b, hd⟩

/-- **`paired_ofFT`.** `paired_ofF` with soundness under well-typed valuations only. -/
theorem paired_ofFT {S : KicsLean.TypingCtx} {e : Tm [] .nat}
    {P : KicsLean.Program KicsLean.N.L}
    (hs : ∀ n σ, Coherent σ → KicsLean.WellTypedValuation S σ →
      Snd σ .nil e (P n KicsLean.Supply.root))
    (hc : CmpF S [] .nil e fun n => P n KicsLean.Supply.root) (hS : NatOnly S) :
    AtomPaired.SourceLevelA S e AtomPaired.encNat P := fun b => by
  rw [encNat_eq]
  exact ⟨answersA_completeF hc hS, answersA_soundT hs⟩

/-- `paired_ofF` is the special case whose soundness ignores typing. -/
example {S : KicsLean.TypingCtx} {e : Tm [] .nat} {P : KicsLean.Program KicsLean.N.L}
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P n KicsLean.Supply.root))
    (hc : CmpF S [] .nil e fun n => P n KicsLean.Supply.root) (hS : NatOnly S) :
    AtomPaired.SourceLevelA S e AtomPaired.encNat P :=
  paired_ofFT (fun n σ hσ _ => hs n σ hσ) hc hS

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairUnify.unify_holeFree' does not depend on any axioms -/
#guard_msgs in #print axioms unify_holeFree
/-- info: 'Cleap.Bridge.PairUnify.unify_noAtom' does not depend on any axioms -/
#guard_msgs in #print axioms unify_noAtom
/-- info: 'Cleap.Bridge.PairUnify.NatHoles.decOK' depends on axioms: [propext] -/
#guard_msgs in #print axioms NatHoles.decOK
/-- info: 'Cleap.Bridge.PairUnify.Snd.unify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Snd.unify
/-- info: 'Cleap.Bridge.PairUnify.Cmp.unify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cmp.unify
/-- info: 'Cleap.Bridge.PairUnify.CmpF.unify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CmpF.unify
/-- info: 'Cleap.Bridge.PairUnify.Snd.unifyR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Snd.unifyR
/-- info: 'Cleap.Bridge.PairUnify.CmpF.unifyL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CmpF.unifyL
/-- info: 'Cleap.Bridge.PairUnify.answersA_soundT' depends on axioms: [propext] -/
#guard_msgs in #print axioms answersA_soundT
/-- info: 'Cleap.Bridge.PairUnify.paired_ofFT' depends on axioms: [propext] -/
#guard_msgs in #print axioms paired_ofFT

end Cleap.Bridge.PairUnify
