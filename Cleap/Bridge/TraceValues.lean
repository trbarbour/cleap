import Cleap.Bridge.TraceCount
import Cleap.Source.Renaming
library_module bridge

/-!
# Cleap.Bridge.TraceValues: forgetting the choices (step C6.3, K9)

doc/TASK-C6.md K9, K10. The values of a program that have a trace are the values that the present
source semantics derives for the same program (`trace_iff_derives`): `Cleap.Source.Derives`, which
says nothing of how often. A name of code has no counterpart there, so `toSource` writes the code
where it is used.

**The proof fixes the decisions**, the other way of K10. Under a function `σ` that decides every
identity, a program has one value (`Tm.fixed`), and

* it is the value of the translation under `σ` (`tr_val`), which some list of alternatives reads, and
  which is what every list reads that agrees with `σ` (`whole_val`, `whole_reaches`);
* the source derives it (`Full.reads`), and every value that the source derives is below one of
  these. For that, the decisions of the parts of a program are put together, which works because the
  parts read regions that are apart (`Reads`).

No order of demands occurs here, and no heap.
-/

namespace Cleap.Trace

open KicsLean

/-- A function that decides every choice. -/
abbrev Oracle : Type := ID → Bool

/-! ## The value under fixed decisions -/

/-- What a name stands for: a value, or a value for each supply. -/
def FixedName : Bind → Type
  | .shared a => Val a
  | .code a => Supply → Val a

/-- One of two, by a bit. -/
def two {α : Type} : Bool → α → α → α
  | false, x, _ => x
  | true, _, y => y

/-- **The value of a program under fixed decisions**, with the identities of the translation. -/
def Tm.fixed (σ : Oracle) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row FixedName Γ → Supply → Nat → Val a
  | _, _, .lit b, _, _, _ => b
  | _, _, .choice _ e₀ e₁, η, s, n =>
    two (σ (.prog ((n + e₀.sites + e₁.sites) :: s))) (e₀.fixed σ η s n) (e₁.fixed σ η s (n + e₀.sites))
  | _, _, .ite c e₀ e₁, η, s, n =>
    two (c.fixed σ η s n) (e₀.fixed σ η s (n + c.sites)) (e₁.fixed σ η s (n + c.sites + e₀.sites))
  | _, _, .pair e₁ e₂, η, s, n => (e₁.fixed σ η s n, e₂.fixed σ η s (n + e₁.sites))
  | _, _, .fst e, η, s, n => (e.fixed σ η s n).1
  | _, _, .snd e, η, s, n => (e.fixed σ η s n).2
  | _, _, .var x, η, _, _ => η.get x
  | _, _, .call x, η, s, n => η.get x (n :: s)
  | _, _, .letS e e', η, s, n =>
    e'.fixed σ (.cons (b := .shared _) (e.fixed σ η s n) η) s (n + e.sites)
  | _, _, .letN e e', η, s, n => e'.fixed σ (.cons (b := .code _) (fun s' => e.fixed σ η s' 0) η) s n

/-- The alternative that `σ` takes at a choice. -/
def follow {β : Type} (σ : Oracle) (i : ID) (ars : List Nat) (go : Nat → Option β) : Option β :=
  match (dec (σ i)).pick ars with
  | some k => go k
  | none => none

/-- The value of a lifted bit. -/
def valBit (σ : Oracle) : Bool.L → Option Bool
  | .false => some false
  | .true => some true
  | .choice i ars alts => follow σ i ars fun k => valBit σ (alts k)
  | _ => none

/-- The value of a lifted pair. -/
def valPair {α β α' β' : Type} (σ : Oracle) (f : α → Option α') (g : β → Option β') :
    Pair.L α β → Option (α' × β')
  | .mk x y => match f x, g y with
    | some v, some w => some (v, w)
    | _, _ => none
  | .choice i ars alts => follow σ i ars fun k => valPair σ f g (alts k)
  | _ => none

/-- **The value of a lifted value under fixed decisions**; `none` for one that isn't ours. -/
def val (σ : Oracle) : (a : Ty) → L a → Option (Val a)
  | .bit => valBit σ
  | .pair a b => valPair σ (val σ a) (val σ b)

/-! ## The translation has the program's value -/

section Lifted

variable {σ : Oracle} {a b : Ty}

theorem val_choice (i : ID) (ars : List Nat) (alts : Nat → L a) :
    val σ a (NonDet.choice i ars alts) = follow σ i ars fun k => val σ a (alts k) := by
  cases a <;> rfl

theorem follow_some {β : Type} {i : ID} {ars : List Nat} {go : Nat → Option β} {v : β}
    (h : follow σ i ars go = some v) : ∃ k, (dec (σ i)).pick ars = some k ∧ go k = some v := by
  unfold follow at h
  split at h
  · rename_i k hk; exact ⟨k, hk, h⟩
  · cases h

theorem follow_eq {β : Type} {i : ID} {ars : List Nat} {k : Nat} (h : (dec (σ i)).pick ars = some k)
    (go : Nat → Option β) : follow σ i ars go = go k := by unfold follow; rw [h]

theorem val_iteG (k : Bool.L → L a) (e₀ e₁ : Unit → L a) : ∀ {c : Bool.L} {v : Bool},
    valBit σ c = some v →
      val σ a (iteG k e₀ e₁ c) = val σ a (two v (e₀ ()) (e₁ ()))
  | .false, _, h => by cases h; rfl
  | .true, _, h => by cases h; rfl
  | .choice i ars alts, v, h => by
    obtain ⟨j, hj, h⟩ := follow_some h
    exact (val_choice i ars _).trans ((follow_eq hj _).trans (val_iteG k e₀ e₁ h))
  | .fail, _, h => by cases h
  | .hole _, _, h => by cases h
  | .guard .., _, h => by cases h
  | .cut, _, h => by cases h

theorem val_ite (lvl : Nat) (e₀ e₁ : Unit → L a) {c : Bool.L} {v : Bool} (h : valBit σ c = some v) :
    val σ a (iteL lvl e₀ e₁ c) = val σ a (two v (e₀ ()) (e₁ ())) := by
  cases lvl <;> exact val_iteG _ e₀ e₁ h

theorem val_mk {x : L a} {y : L b} {v : Val a × Val b}
    (h : valPair σ (val σ a) (val σ b) (.mk x y) = some v) :
    val σ a x = some v.1 ∧ val σ b y = some v.2 := by
  unfold valPair at h
  split at h
  · rename_i h₁ h₂; cases h; exact ⟨h₁, h₂⟩
  · cases h

theorem val_fstG (k : Pair.L (L a) (L b) → L a) : ∀ {p : Pair.L (L a) (L b)} {v : Val a × Val b},
    valPair σ (val σ a) (val σ b) p = some v → val σ a (fst.G k p) = some v.1
  | .mk _ _, _, h => (val_mk h).1
  | .choice i ars alts, v, h => by
    obtain ⟨j, hj, h⟩ := follow_some h
    exact (val_choice i ars _).trans ((follow_eq hj _).trans (val_fstG k h))
  | .fail, _, h => by cases h
  | .hole _, _, h => by cases h
  | .guard .., _, h => by cases h
  | .cut, _, h => by cases h

theorem val_sndG (k : Pair.L (L a) (L b) → L b) : ∀ {p : Pair.L (L a) (L b)} {v : Val a × Val b},
    valPair σ (val σ a) (val σ b) p = some v → val σ b (sndG k p) = some v.2
  | .mk _ _, _, h => (val_mk h).2
  | .choice i ars alts, v, h => by
    obtain ⟨j, hj, h⟩ := follow_some h
    exact (val_choice i ars _).trans ((follow_eq hj _).trans (val_sndG k h))
  | .fail, _, h => by cases h
  | .hole _, _, h => by cases h
  | .guard .., _, h => by cases h
  | .cut, _, h => by cases h

theorem val_fst (lvl : Nat) {p : Pair.L (L a) (L b)} {v : Val a × Val b}
    (h : valPair σ (val σ a) (val σ b) p = some v) : val σ a (fst.L lvl p) = some v.1 := by
  cases lvl <;> exact val_fstG _ h

theorem val_snd (lvl : Nat) {p : Pair.L (L a) (L b)} {v : Val a × Val b}
    (h : valPair σ (val σ a) (val σ b) p = some v) : val σ b (sndL lvl p) = some v.2 := by
  cases lvl <;> exact val_sndG _ h

/-- The rows of the translation have the values of the other row. -/
inductive ValR (σ : Oracle) : {Γ : Ctx} → Row kics.Name Γ → Row FixedName Γ → Prop
  | nil : ValR σ .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ : Row kics.Name Γ} {η : Row FixedName Γ} {x : L a} {v : Val a}
      (hx : val σ a x = some v) (h : ValR σ τ η) :
      ValR σ (.cons (b := .shared a) x τ) (.cons (b := .shared a) v η)
  | code {Γ : Ctx} {a : Ty} {τ : Row kics.Name Γ} {η : Row FixedName Γ} {f : Supply → L a}
      {g : Supply → Val a} (hf : ∀ s, val σ a (f s) = some (g s)) (h : ValR σ τ η) :
      ValR σ (.cons (b := .code a) f τ) (.cons (b := .code a) g η)

theorem ValR.get_shared {Γ : Ctx} {τ : Row kics.Name Γ} {η : Row FixedName Γ} (h : ValR σ τ η)
    (x : Var Γ (.shared a)) : val σ a (τ.get x) = some (η.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem ValR.get_code {Γ : Ctx} {τ : Row kics.Name Γ} {η : Row FixedName Γ} (h : ValR σ τ η)
    (x : Var Γ (.code a)) (s : Supply) : val σ a (τ.get x s) = some (η.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

/-- **The translation has the program's value**, under any decisions. -/
theorem tr_val (lvl : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {τ : Row kics.Name Γ}
    {η : Row FixedName Γ}, ValR σ τ η → ∀ (s : Supply) (n : Nat),
    val σ a (tr kics lvl t τ s n) = some (t.fixed σ η s n)
  | _, _, .lit b, _, _, _, _, _ => by cases b <;> rfl
  | _, a, .choice i e₀ e₁, τ, η, h, s, n => by
    refine (val_choice (a := a) (.prog ((n + e₀.sites + e₁.sites) :: s)) [0, 0] _).trans ?_
    refine (follow_eq (pick_dec _) _).trans ?_
    unfold Tm.fixed
    cases σ (.prog ((n + e₀.sites + e₁.sites) :: s))
    · exact tr_val lvl e₀ h s n
    · exact tr_val lvl e₁ h s _
  | _, a, .ite c e₀ e₁, τ, η, h, s, n => by
    have hc := val_ite lvl (fun _ => tr kics lvl e₀ τ s (n + c.sites))
      (fun _ => tr kics lvl e₁ τ s (n + c.sites + e₀.sites)) (tr_val lvl c h s n)
    refine hc.trans ?_
    show _ = some (two (c.fixed σ η s n) _ _)
    generalize c.fixed σ η s n = v
    cases v
    · exact tr_val lvl e₀ h s _
    · exact tr_val lvl e₁ h s _
  | _, .pair a b, .pair e₁ e₂, τ, η, h, s, n => by
    show valPair σ (val σ a) (val σ b) (.mk (tr kics lvl e₁ τ s n) (tr kics lvl e₂ τ s _)) = _
    unfold valPair
    rw [tr_val lvl e₁ h s n, tr_val lvl e₂ h s _]
    rfl
  | _, _, .fst e, _, _, h, s, n => val_fst lvl (tr_val lvl e h s n)
  | _, _, .snd e, _, _, h, s, n => val_snd lvl (tr_val lvl e h s n)
  | _, _, .var x, _, _, h, _, _ => h.get_shared x
  | _, _, .call x, _, _, h, s, n => h.get_code x (n :: s)
  | _, _, .letS e e', _, _, h, s, n => tr_val lvl e' (.shared (tr_val lvl e h s n) h) s _
  | _, _, .letN e e', _, _, h, s, n => tr_val lvl e' (.code (fun s' => tr_val lvl e h s' 0) h) s n

end Lifted

/-! ## Lists of alternatives and fixed decisions -/

/-- The decisions of the map are those of `σ`. -/
def Agrees (σ : Oracle) (D : DecisionMap) : Prop := ∀ i d, D.lookup i = some d → d = dec (σ i)

theorem Agrees.ext {σ : Oracle} {D D' : DecisionMap} (h : Agrees σ D') (hD : Ext D D') : Agrees σ D :=
  fun i d hi => h i d (hD i d hi)

theorem Agrees.cons {σ : Oracle} {D : DecisionMap} (h : Agrees σ D) (i : ID) :
    Agrees σ ((i, dec (σ i)) :: D) := fun j d hj => by
  by_cases hij : j = i
  · subst hij
    rw [Grows.lookup_cons_self] at hj
    exact (Option.some.inj hj).symm
  · rw [lookup_cons_ne' hij] at hj
    exact h j d hj

section Reading

variable {σ : Oracle}

/-- At a choice, whatever `σ` agrees with took the alternative of `σ`. -/
theorem atChoice_ok {β : Type} {i : ID} {ars : List Nat} {D D' : DecisionMap} {ks ks' : List Bool}
    {go : Nat → DecisionMap → List Bool → Walk β} {y : β} (h : atChoice i ars D ks go = .ok y D' ks')
    (hext : ∀ k D₁ ks₁, go k D₁ ks₁ = .ok y D' ks' → Ext D₁ D') :
    Ext D D' ∧ (Agrees σ D' → ∃ k D₁ ks₁, (dec (σ i)).pick ars = some k ∧ go k D₁ ks₁ = .ok y D' ks') := by
  unfold atChoice at h
  cases hl : D.lookup i with
  | some d =>
    rw [hl] at h
    dsimp only at h
    cases hp : d.pick ars with
    | none => rw [hp] at h; cases h
    | some k =>
      rw [hp] at h
      have hD := hext _ _ _ h
      exact ⟨hD, fun hσ => ⟨k, D, ks, hσ i d (hD i d hl) ▸ hp, h⟩⟩
  | none =>
    rw [hl] at h
    dsimp only at h
    cases ht : isTwo ars with
    | false => rw [ht] at h; cases h
    | true =>
      rw [ht] at h
      cases ks with
      | nil => cases h
      | cons k ks =>
        have hD := hext _ _ _ h
        refine ⟨(Ext.cons hl _).trans hD, fun hσ => ?_⟩
        have hk := hσ i _ (hD i _ (Grows.lookup_cons_self ..))
        refine ⟨_, _, _, ?_, h⟩
        rw [← hk, isTwo_eq ht, pick_dec]

theorem walkBit_val : ∀ {x : Bool.L} {D D' : DecisionMap} {ks ks' : List Bool} {v : Bool},
    walkBit x D ks = .ok v D' ks' → Ext D D' ∧ (Agrees σ D' → valBit σ x = some v)
  | .false, _, _, _, _, _, h => by cases h; exact ⟨Ext.refl _, fun _ => rfl⟩
  | .true, _, _, _, _, _, h => by cases h; exact ⟨Ext.refl _, fun _ => rfl⟩
  | .choice i ars alts, _, _, _, _, _, h => by
    obtain ⟨hD, hσ⟩ := atChoice_ok (σ := σ) h fun k _ _ h => (walkBit_val (x := alts k) h).1
    refine ⟨hD, fun ha => ?_⟩
    obtain ⟨k, _, _, hk, h⟩ := hσ ha
    exact (follow_eq hk _).trans ((walkBit_val h).2 ha)
  | .fail, _, _, _, _, _, h => by cases h
  | .hole _, _, _, _, _, _, h => by cases h
  | .guard .., _, _, _, _, _, h => by cases h
  | .cut, _, _, _, _, _, h => by cases h

theorem walkPair_val {α β α' β' : Type} {f : α → Option α'} {g : β → Option β'} :
    ∀ {x : Pair.L α β} {D D' : DecisionMap} {ks ks' : List Bool} {y : α × β},
    walkPair x D ks = .ok y D' ks' →
      Ext D D' ∧ (Agrees σ D' → valPair σ f g x = valPair σ f g (.mk y.1 y.2))
  | .mk _ _, _, _, _, _, _, h => by cases h; exact ⟨Ext.refl _, fun _ => rfl⟩
  | .choice i ars alts, _, _, _, _, _, h => by
    obtain ⟨hD, hσ⟩ := atChoice_ok (σ := σ) h fun k _ _ h =>
      (walkPair_val (f := f) (g := g) (x := alts k) h).1
    refine ⟨hD, fun ha => ?_⟩
    obtain ⟨k, _, _, hk, h⟩ := hσ ha
    exact (follow_eq hk _).trans ((walkPair_val h).2 ha)
  | .fail, _, _, _, _, _, h => by cases h
  | .hole _, _, _, _, _, _, h => by cases h
  | .guard .., _, _, _, _, _, h => by cases h
  | .cut, _, _, _, _, _, h => by cases h

theorem Walk.bind_eq_ok {α β : Type} {r : Walk α} {f : α → DecisionMap → List Bool → Walk β} {y : β}
    {D : DecisionMap} {ks : List Bool} (h : r.bind f = .ok y D ks) :
    ∃ x D₁ ks₁, r = .ok x D₁ ks₁ ∧ f x D₁ ks₁ = .ok y D ks := by
  cases r with
  | ok x D₁ ks₁ => exact ⟨x, D₁, ks₁, rfl, h⟩
  | need i => cases h
  | bad => cases h

/-- **What a list of alternatives reads** is the value under any decisions that agree with it. -/
theorem whole_val : ∀ {a : Ty} {x : L a} {D D' : DecisionMap} {ks ks' : List Bool} {v : Val a},
    whole a x D ks = .ok v D' ks' → Ext D D' ∧ (Agrees σ D' → val σ a x = some v)
  | .bit, x, D, D', ks, ks', v, h => by
    obtain ⟨b, D₁, ks₁, h₁, h₂⟩ := Walk.bind_eq_ok h
    cases h₂
    exact walkBit_val h₁
  | .pair a b, x, D, D', ks, ks', v, h => by
    obtain ⟨⟨u, w⟩, D₁, ks₁, h₁, h⟩ := Walk.bind_eq_ok h
    obtain ⟨v₁, D₂, ks₂, h₂, h⟩ := Walk.bind_eq_ok h
    obtain ⟨v₂, D₃, ks₃, h₃, h⟩ := Walk.bind_eq_ok h
    cases h
    obtain ⟨e₁, w₁⟩ := walkPair_val (σ := σ) (f := val σ a) (g := val σ b) h₁
    obtain ⟨e₂, w₂⟩ := whole_val (x := u) h₂
    obtain ⟨e₃, w₃⟩ := whole_val (x := w) h₃
    refine ⟨e₁.trans (e₂.trans e₃), fun ha => ?_⟩
    refine (w₁ (ha.ext (e₂.trans e₃))).trans ?_
    unfold valPair
    rw [w₂ (ha.ext e₃), w₃ ha]
    rfl

/-- `m`, from the map `D`, has a result on some list, with decisions of `σ`. -/
def Reaches {β : Type} (σ : Oracle) (m : DecisionMap → List Bool → Walk β) (D : DecisionMap) : Prop :=
  ∃ ks y D', (∀ more, m D (ks ++ more) = .ok y D' more) ∧ Agrees σ D'

theorem Reaches.atChoice {β : Type} {i : ID} {ars : List Nat} {D : DecisionMap}
    {go : Nat → DecisionMap → List Bool → Walk β} (hD : Agrees σ D)
    (hb : ∀ ks, Trace.atChoice i ars D ks go ≠ .bad)
    (h : ∀ k D, Agrees σ D → (∀ ks, go k D ks ≠ .bad) → Reaches σ (go k) D) :
    Reaches σ (fun D ks => Trace.atChoice i ars D ks go) D := by
  unfold Trace.atChoice at hb
  cases hl : D.lookup i with
  | some d =>
    rw [hl] at hb
    dsimp only at hb
    cases hp : d.pick ars with
    | none => rw [hp] at hb; exact (hb [] rfl).elim
    | some k =>
      rw [hp] at hb
      obtain ⟨ks, y, D', h, hD'⟩ := h k D hD hb
      exact ⟨ks, y, D', fun more => by simp only [Trace.atChoice, hl, hp, h], hD'⟩
  | none =>
    rw [hl] at hb
    dsimp only at hb
    cases ht : isTwo ars with
    | false => rw [ht] at hb; exact (hb [] rfl).elim
    | true =>
      rw [ht] at hb
      obtain ⟨ks, y, D', h, hD'⟩ := h (altIx (σ i)) _ (hD.cons i) fun ks => hb (σ i :: ks)
      exact ⟨σ i :: ks, y, D', fun more => by
        simp only [Trace.atChoice, hl, ht, List.cons_append, h], hD'⟩

theorem walkBit_reaches : ∀ (x : Bool.L) (D : DecisionMap), Agrees σ D →
    (∀ ks, walkBit x D ks ≠ .bad) → Reaches σ (walkBit x) D
  | .false, D, h, _ => ⟨[], false, D, fun _ => rfl, h⟩
  | .true, D, h, _ => ⟨[], true, D, fun _ => rfl, h⟩
  | .choice _ _ alts, _, h, hb => Reaches.atChoice h hb fun k D => walkBit_reaches (alts k) D
  | .fail, _, _, hb => (hb [] rfl).elim
  | .hole _, _, _, hb => (hb [] rfl).elim
  | .guard .., _, _, hb => (hb [] rfl).elim
  | .cut, _, _, hb => (hb [] rfl).elim

theorem walkPair_reaches {α β : Type} : ∀ (x : Pair.L α β) (D : DecisionMap), Agrees σ D →
    (∀ ks, walkPair x D ks ≠ .bad) → Reaches σ (walkPair x) D
  | .mk _ _, D, h, _ => ⟨[], _, D, fun _ => rfl, h⟩
  | .choice _ _ alts, _, h, hb => Reaches.atChoice h hb fun k D => walkPair_reaches (alts k) D
  | .fail, _, _, hb => (hb [] rfl).elim
  | .hole _, _, _, hb => (hb [] rfl).elim
  | .guard .., _, _, hb => (hb [] rfl).elim
  | .cut, _, _, hb => (hb [] rfl).elim

theorem Reaches.bind {α β : Type} {m : DecisionMap → List Bool → Walk α}
    {f : α → DecisionMap → List Bool → Walk β} {D : DecisionMap}
    (hb : ∀ ks, (m D ks).bind f ≠ .bad) (hm : (∀ ks, m D ks ≠ .bad) → Reaches σ m D)
    (hf : ∀ y D, Agrees σ D → (∀ ks, f y D ks ≠ .bad) → Reaches σ (f y) D) :
    Reaches σ (fun D ks => (m D ks).bind f) D := by
  obtain ⟨ks, y, D₁, h, hD₁⟩ := hm fun ks h => hb ks (by rw [h]; rfl)
  obtain ⟨ks', z, D₂, h', hD₂⟩ := hf y D₁ hD₁ fun ks' h' => hb (ks ++ ks') (by rw [h]; exact h')
  exact ⟨ks ++ ks', z, D₂, fun more => by simp only [List.append_assoc, h, Walk.bind, h'], hD₂⟩

/-- **Every choice of decisions is read by some list**, if the value has no error. -/
theorem whole_reaches : ∀ {a : Ty} (x : L a) (D : DecisionMap), Agrees σ D →
    (∀ ks, whole a x D ks ≠ .bad) → Reaches σ (whole a x) D
  | .bit, x, D, h, hb => Reaches.bind hb (walkBit_reaches x D h) fun b D h _ =>
      ⟨[], b, D, fun _ => rfl, h⟩
  | .pair a b, x, D, h, hb => by
    refine Reaches.bind hb (walkPair_reaches x D h) ?_
    rintro ⟨u, w⟩ D h hb
    refine Reaches.bind hb (whole_reaches u D h) ?_
    intro v D h hb
    refine Reaches.bind hb (whole_reaches w D h) ?_
    exact fun v' D h _ => ⟨[], (v, v'), D, fun _ => rfl, h⟩

end Reading

/-- **The values with a trace** are the values under fixed decisions. -/
theorem trace_iff_fixed {a : Ty} (e : Tm [] a) (v : Val a) :
    (∃ ks, Valid e v ks) ↔ ∃ σ, e.fixed σ .nil Supply.root 0 = v := by
  constructor
  · rintro ⟨ks, h⟩
    obtain ⟨D, hD⟩ := (valid_iff e 0 v ks).mp h
    -- The decisions of the map, and `false` elsewhere.
    let σ : Oracle := fun i => match D.lookup i with
      | some d => altOf d
      | none => false
    have hT : TwoMap D := by
      have := (derivationAt_spec h 0).1.1
      rw [show derivationAt e 0 v ks = ⟨emb a v, D⟩ by rw [derivationAt, hD]; rfl] at this
      obtain ⟨d, hd, _⟩ := this
      exact (levels_whole (target_not_bad e 0) d hd).1
    have hσ : Agrees σ D := fun i d hi => by
      have hm : (i, d) ∈ D := by
        clear hD hT
        induction D with
        | nil => cases hi
        | cons x D ih =>
          obtain ⟨j, d'⟩ := x
          by_cases hij : i = j
          · subst hij
            rw [Grows.lookup_cons_self] at hi
            cases hi
            exact List.mem_cons_self
          · rw [lookup_cons_ne' hij] at hi
            exact List.mem_cons_of_mem _ (ih hi)
      obtain ⟨k, hk⟩ := hT _ hm
      show d = dec (match D.lookup i with
        | some d => altOf d
        | none => false)
      rw [hi]
      show d = dec (altOf d)
      rw [show d = dec k from hk, altOf_dec]
    have h₁ := (whole_val (σ := σ) hD).2 hσ
    have h₂ := tr_val (σ := σ) 0 e .nil Supply.root 0
    exact ⟨σ, Option.some.inj (h₂.symm.trans h₁)⟩
  · rintro ⟨σ, rfl⟩
    obtain ⟨ks, v, D, h, hσ⟩ := whole_reaches (σ := σ) (target e 0) [] (fun _ _ h => nomatch h)
      (target_not_bad e 0)
    have h₀ := h []
    rw [List.append_nil] at h₀
    have h₁ := (whole_val (σ := σ) h₀).2 hσ
    have h₂ := tr_val (σ := σ) 0 e .nil Supply.root 0
    cases Option.some.inj (h₂.symm.trans h₁)
    exact ⟨ks, (valid_iff e 0 _ ks).mpr ⟨D, h₀⟩⟩

/-! ## The same program in the present source -/

/-- The type in the present source. -/
def srcTy : Ty → Source.Ty
  | .bit => .bit
  | .pair a b => .pair (srcTy a) (srcTy b)

/-- The value in the present source. -/
def srcVal : (a : Ty) → Val a → Source.Val (srcTy a)
  | .bit, false => .zero
  | .bit, true => .one
  | .pair a b, (v, w) => .pair (srcVal a v) (srcVal b w)

theorem srcVal_inj : ∀ {a : Ty} {v w : Val a}, srcVal a v = srcVal a w → v = w
  | .bit, false, false, _ => rfl
  | .bit, true, true, _ => rfl
  | .bit, false, true, h => by cases h
  | .bit, true, false, h => by cases h
  | .pair a b, (v, v'), (w, w'), h => by
    injection h with _ _ h h'
    rw [srcVal_inj h, srcVal_inj h']

theorem srcVal_total : ∀ (a : Ty) (v : Val a), Source.Total (srcVal a v)
  | .bit, false => .zero
  | .bit, true => .one
  | .pair a b, (v, w) => .pair (srcVal_total a v) (srcVal_total b w)

/-- What a name becomes in the context `Δ`: a variable, or the code itself. -/
def SrcName (Δ : Source.Ctx) : Bind → Type
  | .shared a => Source.Var Δ (srcTy a)
  | .code a => Source.Tm Δ (srcTy a)

/-- The names under one more variable. -/
def weakenRow {Δ : Source.Ctx} {c : Source.Ty} : {Γ : Ctx} → Row (SrcName Δ) Γ →
    Row (SrcName (c :: Δ)) Γ
  | _, .nil => .nil
  | .shared _ :: _, .cons x θ => .cons (b := .shared _) (.there x) (weakenRow θ)
  | .code _ :: _, .cons e θ => .cons (b := .code _) (Source.Tm.weaken e) (weakenRow θ)

/-- **The same program in the present source.** Code is written out at each use; places are gone. -/
def toSource : {Γ : Ctx} → {a : Ty} → {Δ : Source.Ctx} → Tm Γ a → Row (SrcName Δ) Γ →
    Source.Tm Δ (srcTy a)
  | _, _, _, .lit false, _ => .zero
  | _, _, _, .lit true, _ => .one
  | _, _, _, .choice _ e₀ e₁, θ => .choice (toSource e₀ θ) (toSource e₁ θ)
  | _, _, _, .ite c e₀ e₁, θ => .caseBit (toSource c θ) (toSource e₀ θ) (toSource e₁ θ)
  | _, _, _, .pair e₁ e₂, θ => .pair (toSource e₁ θ) (toSource e₂ θ)
  | _, _, _, .fst e, θ => .fst (toSource e θ)
  | _, _, _, .snd e, θ => .snd (toSource e θ)
  | _, _, _, .var x, θ => .var (θ.get x)
  | _, _, _, .call x, θ => θ.get x
  | _, _, _, .letS e e', θ =>
    .let_ (toSource e θ) (toSource e' (.cons (b := .shared _) .here (weakenRow θ)))
  | _, _, _, .letN e e', θ => toSource e' (.cons (b := .code _) (toSource e θ) θ)

/-! ## Putting the decisions of the parts together -/

/-- What runs below a supply. -/
def Under (s : Supply) (i : ID) : Prop := ∃ m, Reg s 0 m i

/-- `σ` and `σ'` agree on the region `Q`. -/
def OnReg (Q : ID → Prop) (σ σ' : Oracle) : Prop := ∀ i, Q i → σ i = σ' i

/-- `σ` and `σ'` agree outside of the region `Q`. -/
def OffReg (Q : ID → Prop) (σ σ' : Oracle) : Prop := ∀ i, ¬ Q i → σ i = σ' i

theorem OnReg.sub {Q Q' : ID → Prop} {σ σ' : Oracle} (h : OnReg Q σ σ') (hQ : ∀ i, Q' i → Q i) :
    OnReg Q' σ σ' := fun i hi => h i (hQ i hi)

theorem OffReg.sub {Q Q' : ID → Prop} {σ σ' : Oracle} (h : OffReg Q σ σ') (hQ : ∀ i, Q i → Q' i) :
    OffReg Q' σ σ' := fun i hi => h i fun h => hi (hQ i h)

theorem OffReg.trans {Q : ID → Prop} {σ σ' σ'' : Oracle} (h : OffReg Q σ σ') (h' : OffReg Q σ' σ'') :
    OffReg Q σ σ'' := fun i hi => (h i hi).trans (h' i hi)

open Source (Derives) in
/-- The names of a program, in the present source and under fixed decisions. A shared name has one
value on both sides, whatever is decided. A name of code derives what it has under some decisions,
and reads nothing outside of its supply. -/
inductive Full {Δ : Source.Ctx} (ρ : Source.Env Δ) : {Γ : Ctx} → Row (SrcName Δ) Γ →
    (Oracle → Row FixedName Γ) → Prop
  | nil : Full ρ .nil fun _ => .nil
  | shared {Γ : Ctx} {a : Ty} {θ : Row (SrcName Δ) Γ} {H : Oracle → Row FixedName Γ}
      {x : Source.Var Δ (srcTy a)} {v : Val a} (hx : ρ.get x = srcVal a v) (h : Full ρ θ H) :
      Full ρ (.cons (b := .shared a) x θ) fun σ => .cons (b := .shared a) v (H σ)
  | code {Γ : Ctx} {a : Ty} {θ : Row (SrcName Δ) Γ} {H : Oracle → Row FixedName Γ}
      {e : Source.Tm Δ (srcTy a)} {f : Oracle → Supply → Val a}
      (hs : ∀ σ s, Derives ρ e (srcVal a (f σ s)))
      (hc : ∀ v, Derives ρ e v → ∀ s σ, ∃ σ', OffReg (Under s) σ' σ ∧ v ⊑ srcVal a (f σ' s))
      (hl : ∀ σ σ' s, OnReg (Under s) σ σ' → f σ s = f σ' s) (h : Full ρ θ H) :
      Full ρ (.cons (b := .code a) e θ) fun σ => .cons (b := .code a) (f σ) (H σ)

section Glue

open Source (Derives)

variable {Δ : Source.Ctx} {ρ : Source.Env Δ} {a : Ty}

theorem Full.weaken {c : Source.Ty} (u : Source.Val c) {Γ : Ctx} {θ : Row (SrcName Δ) Γ}
    {H : Oracle → Row FixedName Γ} (h : Full ρ θ H) : Full (.cons u ρ) (weakenRow θ) H := by
  induction h with
  | nil => exact .nil
  | shared hx _ ih => exact .shared hx ih
  | code hs hc hl _ ih =>
    exact .code (fun σ s => (Derives.weaken_iff u).mpr (hs σ s))
      (fun v hv => hc v ((Derives.weaken_iff u).mp hv)) hl ih

theorem Full.get_shared {Γ : Ctx} {θ : Row (SrcName Δ) Γ} {H : Oracle → Row FixedName Γ}
    (h : Full ρ θ H) (x : Var Γ (.shared a)) :
    ∃ v, ρ.get (θ.get x) = srcVal a v ∧ ∀ σ, (H σ).get x = v := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact ⟨_, hx, fun _ => rfl⟩
    | there x => exact ih x
  | code _ _ _ _ ih => cases x with
    | there x => exact ih x

theorem Full.get_code {Γ : Ctx} {θ : Row (SrcName Δ) Γ} {H : Oracle → Row FixedName Γ}
    (h : Full ρ θ H) (x : Var Γ (.code a)) :
    (∀ σ s, Derives ρ (θ.get x) (srcVal a ((H σ).get x s))) ∧
    (∀ v, Derives ρ (θ.get x) v → ∀ s σ, ∃ σ', OffReg (Under s) σ' σ ∧ v ⊑ srcVal a ((H σ').get x s)) ∧
    ∀ σ σ' s, OnReg (Under s) σ σ' → (H σ).get x s = (H σ').get x s := by
  induction h with
  | nil => cases x
  | code hs hc hl _ ih => cases x with
    | here => exact ⟨hs, hc, hl⟩
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

theorem Under.reg {s : Supply} {n : Nat} {i : ID} (h : Under (n :: s) i) : Reg s n (n + 1) i :=
  h.elim fun _ h => h.inner

/-- **A program under fixed decisions**, in an environment with `Full`: the source derives its value,
which only the decisions of its own region matter to; and what the source derives is below its value
under some decisions, which differ from any given ones in that region alone. -/
structure Reads (ρ : Source.Env Δ) {Γ : Ctx} (t : Tm Γ a) (θ : Row (SrcName Δ) Γ)
    (H : Oracle → Row FixedName Γ) : Prop where
  derives : ∀ σ s n, Derives ρ (toSource t θ) (srcVal a (t.fixed σ (H σ) s n))
  frame : ∀ {σ σ' s n}, OnReg (Reg s n (n + t.sites)) σ σ' →
    t.fixed σ (H σ) s n = t.fixed σ' (H σ') s n
  complete : ∀ {v}, Derives ρ (toSource t θ) v → ∀ s n σ, ∃ σ',
    OffReg (Reg s n (n + t.sites)) σ' σ ∧ v ⊑ srcVal a (t.fixed σ' (H σ') s n)

/-- `σ` with another decision for `i`. -/
def Oracle.set (σ : Oracle) (i : ID) (k : Bool) : Oracle := fun j => if j = i then k else σ j

theorem Oracle.set_self (σ : Oracle) (i : ID) (k : Bool) : σ.set i k i = k := ite_eq_left rfl

theorem Oracle.set_off {Q : ID → Prop} (σ : Oracle) {i : ID} (hi : Q i) (k : Bool) :
    OffReg Q (σ.set i k) σ := fun _ hj => ite_eq_right fun e => hj (by rw [e]; exact hi)

/-- Agreement outside of one region is agreement on another that is apart. -/
theorem OffReg.on {Q Q' : ID → Prop} {σ σ' : Oracle} (h : OffReg Q σ σ') (hQ : ∀ i, Q' i → ¬ Q i) :
    OnReg Q' σ σ' := fun i hi => h i (hQ i hi)

/-- **Every program reads so**, in every environment. -/
theorem Full.reads : ∀ {Γ : Ctx} {a : Ty} {Δ : Source.Ctx} {ρ : Source.Env Δ} (t : Tm Γ a)
    {θ : Row (SrcName Δ) Γ} {H : Oracle → Row FixedName Γ}, Full ρ θ H → Reads ρ t θ H
  | _, _, _, _, .lit b, _, _, _ => by
    refine ⟨fun _ _ _ => ?_, fun _ => rfl, fun h _ _ σ => ⟨σ, fun _ _ => rfl, ?_⟩⟩
    · cases b
      · exact .zero
      · exact .one
    · cases b <;> cases h <;> constructor
  | _, a, _, ρ, .choice i e₀ e₁, θ, H, h => by
    have h₀ := Full.reads e₀ h
    have h₁ := Full.reads e₁ h
    refine ⟨fun σ s n => ?_, fun {σ σ' s n} hσ => ?_, fun {v} hv s n σ => ?_⟩
    · unfold Tm.fixed
      cases σ (.prog ((n + e₀.sites + e₁.sites) :: s))
      · exact .choiceL (h₀.derives σ s n)
      · exact .choiceR (h₁.derives σ s _)
    · have h₀ := h₀.frame (hσ.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
      have h₁ := h₁.frame (n := n + e₀.sites)
        (hσ.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
      unfold Tm.fixed
      rw [hσ (.prog ((n + e₀.sites + e₁.sites) :: s))
        ⟨[], _, rfl, by omega, by simp only [Tm.sites]; omega⟩, h₀, h₁]
    · have hi : Reg s n (n + (Tm.choice i e₀ e₁).sites) (.prog ((n + e₀.sites + e₁.sites) :: s)) :=
        ⟨[], _, rfl, by omega, by simp only [Tm.sites]; omega⟩
      have hi' : ∀ m m', m' ≤ n + e₀.sites + e₁.sites →
          ¬ Reg s m m' (.prog ((n + e₀.sites + e₁.sites) :: s)) := fun m m' hm h =>
        h.apart hm ⟨[], _, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
      rcases Derives.choice_iff.mp hv with hv | hv
      · obtain ⟨σ', ho, hle⟩ := h₀.complete hv s n
          (σ.set (.prog ((n + e₀.sites + e₁.sites) :: s)) false)
        refine ⟨σ', (ho.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega)).trans
          (σ.set_off hi _), ?_⟩
        unfold Tm.fixed
        rw [ho _ (hi' _ _ (by omega)), Oracle.set_self]
        exact hle
      · obtain ⟨σ', ho, hle⟩ := h₁.complete hv s (n + e₀.sites)
          (σ.set (.prog ((n + e₀.sites + e₁.sites) :: s)) true)
        refine ⟨σ', (ho.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)).trans
          (σ.set_off hi _), ?_⟩
        unfold Tm.fixed
        rw [ho _ (hi' _ _ (Nat.le_refl _)), Oracle.set_self]
        exact hle
  | _, a, _, ρ, .ite c e₀ e₁, θ, H, h => by
    have hc := Full.reads c h
    have h₀ := Full.reads e₀ h
    have h₁ := Full.reads e₁ h
    refine ⟨fun σ s n => ?_, fun {σ σ' s n} hσ => ?_, fun {v} hv s n σ => ?_⟩
    · have hc := hc.derives σ s n
      unfold Tm.fixed
      cases e : c.fixed σ (H σ) s n
      · rw [e] at hc; exact .caseZero hc (h₀.derives σ s _)
      · rw [e] at hc; exact .caseOne hc (h₁.derives σ s _)
    · have hc := hc.frame (hσ.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
      have h₀ := h₀.frame (n := n + c.sites)
        (hσ.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
      have h₁ := h₁.frame (n := n + c.sites + e₀.sites)
        (hσ.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
      unfold Tm.fixed
      rw [hc, h₀, h₁]
    · rcases Derives.caseBit_iff.mp hv with rfl | ⟨hz, hv⟩ | ⟨hz, hv⟩
      · exact ⟨σ, fun _ _ => rfl, .bot⟩
      · obtain ⟨σ₁, ho₁, hle₁⟩ := hc.complete hz s n σ
        obtain ⟨σ₂, ho₂, hle₂⟩ := h₀.complete hv s (n + c.sites) σ₁
        refine ⟨σ₂, (ho₂.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)).trans
          (ho₁.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega)), ?_⟩
        have hl := hc.frame (ho₂.on fun i hi hi' => hi.apart (Nat.le_refl _) hi')
        unfold Tm.fixed
        rw [hl]
        generalize c.fixed σ₁ (H σ₁) s n = b at hle₁
        cases b
        · exact hle₂
        · cases hle₁
      · obtain ⟨σ₁, ho₁, hle₁⟩ := hc.complete hz s n σ
        obtain ⟨σ₂, ho₂, hle₂⟩ := h₁.complete hv s (n + c.sites + e₀.sites) σ₁
        refine ⟨σ₂, (ho₂.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)).trans
          (ho₁.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega)), ?_⟩
        have hl := hc.frame (ho₂.on fun i hi hi' => hi.apart (Nat.le_add_right _ _) hi')
        unfold Tm.fixed
        rw [hl]
        generalize c.fixed σ₁ (H σ₁) s n = b at hle₁
        cases b
        · cases hle₁
        · exact hle₂
  | _, _, _, ρ, .pair e₁ e₂, θ, H, h => by
    have h₁ := Full.reads e₁ h
    have h₂ := Full.reads e₂ h
    refine ⟨fun σ s n => .pair (h₁.derives σ s n) (h₂.derives σ s _), fun {σ σ' s n} hσ => ?_,
      fun {v} hv s n σ => ?_⟩
    · have h₁ := h₁.frame (hσ.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
      have h₂ := h₂.frame (n := n + e₁.sites)
        (hσ.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
      unfold Tm.fixed
      rw [h₁, h₂]
    · cases hv with
      | bot => exact ⟨σ, fun _ _ => rfl, .bot⟩
      | pair hv₁ hv₂ =>
        obtain ⟨σ₁, ho₁, hle₁⟩ := h₁.complete hv₁ s n σ
        obtain ⟨σ₂, ho₂, hle₂⟩ := h₂.complete hv₂ s (n + e₁.sites) σ₁
        refine ⟨σ₂, (ho₂.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)).trans
          (ho₁.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega)), ?_⟩
        have hl := h₁.frame (ho₂.on fun i hi hi' => hi.apart (Nat.le_refl _) hi')
        unfold Tm.fixed
        rw [hl]
        exact .pair hle₁ hle₂
  | _, _, _, ρ, .fst e, θ, H, h => by
    have he := Full.reads e h
    refine ⟨fun σ s n => .fst ((he.derives σ s n).mono (.pair (.refl _) .bot)),
      fun hσ => congrArg Prod.fst (he.frame hσ), fun {v} hv s n σ => ?_⟩
    rcases Derives.fst_iff.mp hv with rfl | hv
    · exact ⟨σ, fun _ _ => rfl, .bot⟩
    · obtain ⟨σ', ho, hle⟩ := he.complete hv s n σ
      refine ⟨σ', ho, ?_⟩
      cases hle with | pair h _ => exact h
  | _, _, _, ρ, .snd e, θ, H, h => by
    have he := Full.reads e h
    refine ⟨fun σ s n => .snd ((he.derives σ s n).mono (.pair .bot (.refl _))),
      fun hσ => congrArg Prod.snd (he.frame hσ), fun {v} hv s n σ => ?_⟩
    rcases Derives.snd_iff.mp hv with rfl | hv
    · exact ⟨σ, fun _ _ => rfl, .bot⟩
    · obtain ⟨σ', ho, hle⟩ := he.complete hv s n σ
      refine ⟨σ', ho, ?_⟩
      cases hle with | pair _ h => exact h
  | _, _, _, ρ, .var x, θ, H, h => by
    obtain ⟨w, hx, hw⟩ := h.get_shared x
    have hw : ∀ σ s n, Tm.fixed σ (.var x) (H σ) s n = w := fun σ _ _ => hw σ
    refine ⟨fun σ s n => .var (by rw [hx, hw]; exact .refl _), fun _ => (hw _ _ _).trans (hw _ _ _).symm,
      fun {v} hv s n σ => ⟨σ, fun _ _ => rfl, ?_⟩⟩
    rw [hw, ← hx]
    exact Derives.var_iff.mp hv
  | _, _, _, ρ, .call x, θ, H, h => by
    obtain ⟨hs, hc, hl⟩ := h.get_code x
    refine ⟨fun σ s n => hs σ (n :: s), fun hσ => hl _ _ _ (hσ.sub fun _ => Under.reg),
      fun {v} hv s n σ => ?_⟩
    obtain ⟨σ', ho, hle⟩ := hc v hv (n :: s) σ
    exact ⟨σ', ho.sub fun _ => Under.reg, hle⟩
  | _, _, _, ρ, .letS e e', θ, H, h => by
    have he := Full.reads e h
    have he' : ∀ w, Reads (.cons (srcVal _ w) ρ) e' (.cons (b := .shared _) .here (weakenRow θ))
        fun σ => .cons (b := .shared _) w (H σ) := fun w =>
      Full.reads e' (.shared (x := .here) rfl (h.weaken (srcVal _ w)))
    refine ⟨fun σ s n => .let_ (he.derives σ s n) ((he' _).derives σ s _), fun {σ σ' s n} hσ => ?_,
      fun {v} hv s n σ => ?_⟩
    · have h₁ := he.frame (hσ.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
      unfold Tm.fixed
      rw [h₁]
      exact (he' _).frame (hσ.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
    · obtain ⟨u, hu, hv⟩ := Derives.let_iff.mp hv
      obtain ⟨σ₁, ho₁, hle₁⟩ := he.complete hu s n σ
      have hv := hv.env_mono (.cons hle₁ fun _ _ => .refl _)
      obtain ⟨σ₂, ho₂, hle₂⟩ := (he' _).complete hv s (n + e.sites) σ₁
      refine ⟨σ₂, (ho₂.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)).trans
        (ho₁.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega)), ?_⟩
      have hl := he.frame (ho₂.on fun i hi hi' => hi.apart (Nat.le_refl _) hi')
      unfold Tm.fixed
      rw [hl]
      exact hle₂
  | _, _, _, ρ, .letN e e', θ, H, h => by
    have he := Full.reads e h
    have h' : Full ρ (.cons (b := .code _) (toSource e θ) θ)
        fun σ => .cons (b := .code _) (fun s => e.fixed σ (H σ) s 0) (H σ) :=
      .code (fun σ s => he.derives σ s 0)
        (fun v hv s σ => by
          obtain ⟨σ', ho, hle⟩ := he.complete hv s 0 σ
          exact ⟨σ', ho.sub fun _ h => ⟨_, h⟩, hle⟩)
        (fun σ σ' s hσ => he.frame (hσ.sub fun _ h => ⟨_, h⟩)) h
    have he' := Full.reads e' h'
    exact ⟨he'.derives, he'.frame, he'.complete⟩

end Glue

/-- A closed program in the present source. -/
abbrev source {a : Ty} (e : Tm [] a) : Source.Tm [] (srcTy a) := toSource e .nil

/-- **K9. Forgetting the choices.** The values of a program that have a trace are those that the present
source semantics derives. -/
theorem trace_iff_derives {a : Ty} (e : Tm [] a) (v : Val a) :
    (∃ ks, Valid e v ks) ↔ Source.Derives .nil (source e) (srcVal a v) := by
  have h : Reads .nil e .nil fun _ => .nil := Full.reads e .nil
  rw [trace_iff_fixed]
  constructor
  · rintro ⟨σ, rfl⟩
    exact h.derives σ _ _
  · intro hv
    obtain ⟨σ, _, hle⟩ := h.complete hv Supply.root 0 fun _ => false
    exact ⟨σ, (srcVal_inj ((srcVal_total a v).le_eq hle)).symm⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.trace_iff_derives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms trace_iff_derives

end Cleap.Trace
