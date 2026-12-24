import Cleap.Bridge.TraceTranslation
library_module bridge

/-!
# Cleap.Bridge.TraceWalk: a lifted value, read with a list of alternatives (step C6.3)

doc/TASK-C6.md K7, K8. The source's evaluator takes its alternatives from a list; the search splits
at the first open choice that its probe meets. To compare them, this module reads a lifted value as
the evaluator reads a program: `walk` goes to the outermost constructor and `whole` to the whole
value, each with a decision map, and a list of alternatives for the choices that the map doesn't
decide yet.

`whole_tells` says what the two have to do with each other, for any lifted value: the probe of the
search stops at the choice where `whole` takes its next alternative. `derivation_iff` follows: the
derivations of a lifted value (step C5) are the lists of alternatives that `whole` uses up, one to
one. Nothing here speaks of a source.
-/

namespace Cleap.Trace

open KicsLean

/-! ## Alternatives as decisions -/

/-- The number of an alternative. -/
def altIx : Bool → Nat
  | false => 0
  | true => 1

/-- The decision for an alternative. -/
def dec (k : Bool) : Decision := .ctor (altIx k) 0

/-- The alternative of a decision. -/
def altOf : Decision → Bool
  | .ctor 1 _ => true
  | _ => false

@[simp] theorem altOf_dec (k : Bool) : altOf (dec k) = k := by cases k <;> rfl

/-- Two alternatives without arguments: what a source choice becomes. -/
def isTwo : List Nat → Bool
  | [0, 0] => true
  | _ => false

theorem isTwo_eq {ars : List Nat} (h : isTwo ars = true) : ars = [0, 0] := by
  unfold isTwo at h
  split at h
  · rfl
  · cases h

theorem pick_dec (k : Bool) : (dec k).pick [0, 0] = some (altIx k) := by cases k <;> rfl

/-! ## Reading with a list of alternatives -/

/-- The outcome: a result, with the map and the alternatives that are left; an open choice, with none
left; or a value that isn't one of ours. -/
inductive Walk (α : Type) : Type where
  | ok (x : α) (D : DecisionMap) (ks : List Bool)
  | need (i : ID)
  | bad

/-- Go on with the result. -/
def Walk.bind {α β : Type} (r : Walk α) (f : α → DecisionMap → List Bool → Walk β) : Walk β :=
  match r with
  | ok x D ks => f x D ks
  | need i => need i
  | bad => bad

theorem Walk.bind_assoc {α β γ : Type} (r : Walk α) (f : α → DecisionMap → List Bool → Walk β)
    (g : β → DecisionMap → List Bool → Walk γ) :
    (r.bind f).bind g = r.bind fun x D ks => (f x D ks).bind g := by cases r <;> rfl

/-- At a choice: the map decides it, or the next alternative does, and the map records that. -/
def atChoice {β : Type} (i : ID) (ars : List Nat) (D : DecisionMap) (ks : List Bool)
    (go : Nat → DecisionMap → List Bool → Walk β) : Walk β :=
  match D.lookup i with
  | some d => match d.pick ars with
    | some k => go k D ks
    | none => .bad
  | none => match isTwo ars with
    | false => .bad
    | true => match ks with
      | [] => .need i
      | k :: ks => go (altIx k) ((i, dec k) :: D) ks

theorem atChoice_bind {β γ : Type} (i : ID) (ars : List Nat) (D : DecisionMap) (ks : List Bool)
    (go : Nat → DecisionMap → List Bool → Walk β) (f : β → DecisionMap → List Bool → Walk γ) :
    (atChoice i ars D ks go).bind f = atChoice i ars D ks fun k D ks => (go k D ks).bind f := by
  unfold atChoice
  cases D.lookup i with
  | some d => dsimp only; cases d.pick ars <;> rfl
  | none => dsimp only; cases isTwo ars <;> first | rfl | (cases ks <;> rfl)

/-- Two ways to go on agree at a choice, if they do wherever a third isn't an error. -/
theorem atChoice_congr {β γ : Type} {i : ID} {ars : List Nat} {D : DecisionMap} {ks : List Bool}
    {go₀ : Nat → DecisionMap → List Bool → Walk γ} {go go' : Nat → DecisionMap → List Bool → Walk β}
    (h : atChoice i ars D ks go₀ ≠ .bad)
    (hgo : ∀ k D ks, go₀ k D ks ≠ .bad → go k D ks = go' k D ks) :
    atChoice i ars D ks go = atChoice i ars D ks go' := by
  unfold atChoice at h ⊢
  cases hl : D.lookup i with
  | some d =>
    rw [hl] at h
    dsimp only at h ⊢
    cases hp : d.pick ars with
    | none => rfl
    | some k => rw [hp] at h; exact hgo _ _ _ h
  | none =>
    rw [hl] at h
    dsimp only at h ⊢
    cases ht : isTwo ars with
    | false => rfl
    | true =>
      rw [ht] at h
      cases ks with
      | nil => rfl
      | cons k ks => exact hgo _ _ _ h

/-- A bit, evaluated. -/
def walkBit : Bool.L → DecisionMap → List Bool → Walk Bool
  | .false, D, ks => .ok false D ks
  | .true, D, ks => .ok true D ks
  | .choice i ars alts, D, ks => atChoice i ars D ks fun k => walkBit (alts k)
  | _, _, _ => .bad

/-- A pair, evaluated to the constructor. -/
def walkPair {α β : Type} : Pair.L α β → DecisionMap → List Bool → Walk (α × β)
  | .mk x y, D, ks => .ok (x, y) D ks
  | .choice i ars alts, D, ks => atChoice i ars D ks fun k => walkPair (alts k)
  | _, _, _ => .bad

/-- An evaluated outermost constructor. -/
def Head : Ty → Type
  | .bit => Bool
  | .pair a b => L a × L b

/-- **To the outermost constructor.** -/
def walk : (a : Ty) → L a → DecisionMap → List Bool → Walk (Head a)
  | .bit => walkBit
  | .pair _ _ => walkPair

/-- The rest of the value, from left to right. -/
def below : (a : Ty) → Head a → DecisionMap → List Bool → Walk (Val a)
  | .bit, b, D, ks => .ok b D ks
  | .pair a b, (x, y), D, ks =>
    ((walk a x D ks).bind (below a)).bind fun v D ks =>
      ((walk b y D ks).bind (below b)).bind fun w D ks => .ok (v, w) D ks

/-- **The whole value.** -/
def whole (a : Ty) (x : L a) (D : DecisionMap) (ks : List Bool) : Walk (Val a) :=
  (walk a x D ks).bind (below a)

/-! ## The lifted functions, read -/

section Lifted

variable {a b : Ty}

theorem walk_choice (i : ID) (ars : List Nat) (alts : Nat → L a) (D : DecisionMap)
    (ks : List Bool) :
    walk a (NonDet.choice i ars alts) D ks = atChoice i ars D ks fun k => walk a (alts k) := by
  cases a <;> rfl

theorem walk_iteG (k : Bool.L → L a) (e₀ e₁ : Unit → L a) (c : Bool.L) :
    ∀ (D : DecisionMap) (ks : List Bool), walkBit c D ks ≠ .bad →
      walk a (iteG k e₀ e₁ c) D ks = (walkBit c D ks).bind fun
        | false => walk a (e₀ ())
        | true => walk a (e₁ ()) := by
  induction c with
  | false => intro D ks _; rfl
  | true => intro D ks _; rfl
  | choice i ars alts ih =>
    intro D ks h
    exact ((walk_choice ..).trans (atChoice_congr h ih)).trans (atChoice_bind ..).symm
  | fail => intro D ks h; exact (h rfl).elim
  | hole i => intro D ks h; exact (h rfl).elim
  | guard g c x => intro D ks h; exact (h rfl).elim
  | cut => intro D ks h; exact (h rfl).elim

theorem walk_ite (lvl : Nat) (e₀ e₁ : Unit → L a) (c : Bool.L) (D : DecisionMap) (ks : List Bool)
    (h : walkBit c D ks ≠ .bad) :
    walk a (iteL lvl e₀ e₁ c) D ks = (walkBit c D ks).bind fun
      | false => walk a (e₀ ())
      | true => walk a (e₁ ()) := by
  cases lvl <;> exact walk_iteG _ e₀ e₁ c D ks h

theorem walk_fstG (k : Pair.L (L a) (L b) → L a) (p : Pair.L (L a) (L b)) :
    ∀ (D : DecisionMap) (ks : List Bool), walkPair p D ks ≠ .bad →
      walk a (fst.G k p) D ks = (walkPair p D ks).bind fun y => walk a y.1 := by
  induction p with
  | mk x y => intro D ks _; rfl
  | choice i ars alts ih =>
    intro D ks h
    exact ((walk_choice ..).trans (atChoice_congr h ih)).trans (atChoice_bind ..).symm
  | fail => intro D ks h; exact (h rfl).elim
  | hole i => intro D ks h; exact (h rfl).elim
  | guard g c x => intro D ks h; exact (h rfl).elim
  | cut => intro D ks h; exact (h rfl).elim

theorem walk_sndG (k : Pair.L (L a) (L b) → L b) (p : Pair.L (L a) (L b)) :
    ∀ (D : DecisionMap) (ks : List Bool), walkPair p D ks ≠ .bad →
      walk b (sndG k p) D ks = (walkPair p D ks).bind fun y => walk b y.2 := by
  induction p with
  | mk x y => intro D ks _; rfl
  | choice i ars alts ih =>
    intro D ks h
    exact ((walk_choice ..).trans (atChoice_congr h ih)).trans (atChoice_bind ..).symm
  | fail => intro D ks h; exact (h rfl).elim
  | hole i => intro D ks h; exact (h rfl).elim
  | guard g c x => intro D ks h; exact (h rfl).elim
  | cut => intro D ks h; exact (h rfl).elim

theorem walk_fst (lvl : Nat) (p : Pair.L (L a) (L b)) (D : DecisionMap) (ks : List Bool)
    (h : walkPair p D ks ≠ .bad) :
    walk a (fst.L lvl p) D ks = (walkPair p D ks).bind fun y => walk a y.1 := by
  cases lvl <;> exact walk_fstG _ p D ks h

theorem walk_snd (lvl : Nat) (p : Pair.L (L a) (L b)) (D : DecisionMap) (ks : List Bool)
    (h : walkPair p D ks ≠ .bad) :
    walk b (sndL lvl p) D ks = (walkPair p D ks).bind fun y => walk b y.2 := by
  cases lvl <;> exact walk_sndG _ p D ks h

end Lifted

/-! ## The probe of the search and the next alternative -/

theorem canon_of_noAlias {D : DecisionMap} (h : D.hasAlias = false) (i : ID) : D.canon i = i := by
  unfold DecisionMap.canon
  rw [h]
  rfl

/-- The map `D'` decides what `D` decides, as `D` does. -/
def Ext (D D' : DecisionMap) : Prop := ∀ i d, D.lookup i = some d → D'.lookup i = some d

theorem Ext.refl (D : DecisionMap) : Ext D D := fun _ _ h => h

theorem Ext.trans {D D' D'' : DecisionMap} (h : Ext D D') (h' : Ext D' D'') : Ext D D'' :=
  fun i d hi => h' i d (h i d hi)

/-- A decision for an open choice changes no other. -/
theorem Ext.cons {D : DecisionMap} {i : ID} (h : D.lookup i = none) (d : Decision) :
    Ext D ((i, d) :: D) := fun j e hj => by
  have : j ≠ i := fun hij => by rw [hij, h] at hj; cases hj
  exact (Grows.lookup_cons_ne this _ _).trans hj

/-- **What the probe says about the reading** `o` of the same value, at the map `D`: an error; the
value, which later decisions don't change; or the open choice at which `o` takes its next alternative. -/
def Tells {α β : Type} (D : DecisionMap) (e : β → α) (p : Probe α)
    (o : DecisionMap → List Bool → Walk β) : Prop :=
  (∀ ks, o D ks = .bad) ∨
  (∃ v, p = .value (e v) ∧ ∀ D', Ext D D' → ∀ ks, o D' ks = .ok v D' ks) ∨
  (∃ i, p = .need i [0, 0] ∧ D.lookup i = none ∧ o D [] = .need i ∧ ∀ k ks, o D (k :: ks) = o ((i, dec k) :: D) ks)

/-- At a choice, if the alternatives are told. -/
theorem Tells.atChoice {α β : Type} {D : DecisionMap} (hD : D.hasAlias = false) {e : β → α} {i : ID}
    {ars : List Nat} {pr : Nat → Probe α} {go : Nat → DecisionMap → List Bool → Walk β}
    (h : ∀ k, Tells D e (pr k) (go k)) :
    Tells D e
      (match D.lookup (D.canon i) with
        | none => .need (D.canon i) ars
        | some d => match d.pick ars with
          | some k => pr k
          | none => .fail)
      (fun D ks => Trace.atChoice i ars D ks go) := by
  rw [canon_of_noAlias hD]
  cases hl : D.lookup i with
  | some d =>
    dsimp only
    cases hp : d.pick ars with
    | none => exact .inl fun ks => by simp only [Trace.atChoice, hl, hp]
    | some k =>
      have e₁ : ∀ ks, Trace.atChoice i ars D ks go = go k D ks := fun ks => by
        simp only [Trace.atChoice, hl, hp]
      rcases h k with h | ⟨v, h, h'⟩ | ⟨j, h, hj, h', h''⟩
      · exact .inl fun ks => (e₁ ks).trans (h ks)
      · refine .inr (.inl ⟨v, h, fun D' hD' ks => ?_⟩)
        simp only [Trace.atChoice, hD' _ _ hl, hp, h' D' hD' ks]
      · have hij : i ≠ j := fun hij => by rw [← hij, hl] at hj; cases hj
        refine .inr (.inr ⟨j, h, hj, (e₁ _).trans h', fun k' ks => ?_⟩)
        refine (e₁ _).trans ((h'' k' ks).trans ?_)
        have : DecisionMap.lookup ((j, dec k') :: D) i = some d :=
          (Grows.lookup_cons_ne hij _ _).trans hl
        simp only [Trace.atChoice, this, hp]
  | none =>
    dsimp only
    cases ht : isTwo ars with
    | false => exact .inl fun ks => by simp only [Trace.atChoice, hl, ht]
    | true =>
      refine .inr (.inr ⟨i, by rw [isTwo_eq ht], hl, by simp only [Trace.atChoice, hl, ht], fun k ks => ?_⟩)
      have : DecisionMap.lookup ((i, dec k) :: D) i = some (dec k) := Grows.lookup_cons_self ..
      simp only [Trace.atChoice, hl, ht, this]
      rw [isTwo_eq ht, pick_dec]

/-- One after the other, as the probe of a pair does it. -/
theorem Tells.seq2 {α β α' β' : Type} {D : DecisionMap} {e : α' → α} {e' : β' → β} {p : Probe α}
    {q : Probe β} {o : DecisionMap → List Bool → Walk α'} {o' : DecisionMap → List Bool → Walk β'}
    (h : Tells D e p o) (h' : Tells D e' q o') :
    Tells D (fun v : α' × β' => Pair.L.mk (e v.1) (e' v.2)) (Probe.seq2 Pair.L.mk p q)
      (fun D ks => (o D ks).bind fun v D ks => (o' D ks).bind fun w D ks => .ok (v, w) D ks) := by
  rcases h with h | ⟨v, rfl, h⟩ | ⟨i, rfl, hi, h₀, h₁⟩
  · exact .inl fun ks => by simp only [h, Walk.bind]
  · have h₂ := h D (Ext.refl D)
    rcases h' with h' | ⟨w, rfl, h'⟩ | ⟨i, rfl, hi, h₀, h₁⟩
    · exact .inl fun ks => by simp only [h₂, h', Walk.bind]
    · exact .inr (.inl ⟨(v, w), rfl, fun D' hD' ks => by simp only [h D' hD', h' D' hD', Walk.bind]⟩)
    · refine .inr (.inr ⟨i, rfl, hi, by simp only [h₂, h₀, Walk.bind], fun k ks => ?_⟩)
      simp only [h₂, h₁, h _ (Ext.cons hi (dec k)), Walk.bind]
  · exact .inr (.inr ⟨i, rfl, hi, by simp only [h₀, Walk.bind], fun k ks => by simp only [h₁]⟩)

theorem bit_tells {D : DecisionMap} (hD : D.hasAlias = false) (x : Bool.L) :
    Tells D (emb .bit) (Bool.L.probe D x) (walkBit x) := by
  induction x with
  | false => exact .inr (.inl ⟨false, rfl, fun _ _ _ => rfl⟩)
  | true => exact .inr (.inl ⟨true, rfl, fun _ _ _ => rfl⟩)
  | choice i ars alts ih =>
    simp only [Bool.L.probe]
    exact Tells.atChoice hD ih
  | fail => exact .inl fun _ => rfl
  | hole i => exact .inl fun _ => rfl
  | guard g c x => exact .inl fun _ => rfl
  | cut => exact .inl fun _ => rfl

/-- **The probe of the search and the reading with a list of alternatives.** -/
theorem whole_tells {D : DecisionMap} (hD : D.hasAlias = false) :
    ∀ {a : Ty} (x : L a), Tells D (emb a) (Normalize.probe D x) (whole a x)
  | .bit, x => by
    have h := bit_tells hD x
    have e : whole .bit x = walkBit x := by
      funext D ks
      show (walkBit x D ks).bind _ = _
      cases walkBit x D ks <;> rfl
    rw [e]
    exact h
  | .pair a b, x => by
    have key : ∀ x : Pair.L (L a) (L b),
        Tells D (emb (.pair a b)) (Pair.L.probe D x) (whole (.pair a b) x) := by
      intro x
      induction x with
      | mk u v => exact Tells.seq2 (whole_tells hD u) (whole_tells hD v)
      | choice i ars alts ih =>
        have e : whole (.pair a b) (Pair.L.choice i ars alts) =
            fun D ks => atChoice i ars D ks fun k => whole (.pair a b) (alts k) := by
          funext D ks
          exact atChoice_bind ..
        rw [e]
        simp only [Pair.L.probe]
        exact Tells.atChoice hD ih
      | fail => exact .inl fun _ => rfl
      | hole i => exact .inl fun _ => rfl
      | guard g c x => exact .inl fun _ => rfl
      | cut => exact .inl fun _ => rfl
    exact key x

/-! ## Derivations are lists of alternatives -/

/-- The alternatives of a map, in the order in which the search made the decisions. -/
def altsOf (D : DecisionMap) : List Bool := (D.map fun d => altOf d.2).reverse

/-- A map that a search makes from choices between two alternatives. -/
def TwoMap (D : DecisionMap) : Prop := ∀ e ∈ D, ∃ k, e.2 = dec k

theorem TwoMap.cons {D : DecisionMap} (h : TwoMap D) (i : ID) (k : Bool) : TwoMap ((i, dec k) :: D) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨k, rfl⟩
  · exact h e he

theorem TwoMap.noAlias : ∀ {D : DecisionMap}, TwoMap D → D.hasAlias = false
  | [], _ => rfl
  | e :: D, h => by
    obtain ⟨k, hk⟩ := h e List.mem_cons_self
    have ih := TwoMap.noAlias (D := D) fun e he => h e (List.mem_cons_of_mem _ he)
    unfold DecisionMap.hasAlias at ih ⊢
    rw [List.any_cons, ih, hk]
    rfl

section Derivations

variable {a : Ty} {x : L a}

/-- Every node of the search is where the reading is after the node's own alternatives. -/
theorem levels_whole (hx : ∀ ks, whole a x [] ks ≠ .bad) : ∀ (d : Nat) {D : DecisionMap},
    D ∈ levels x d → TwoMap D ∧ ∀ ks, whole a x [] (altsOf D ++ ks) = whole a x D ks
  | 0, D, h => by
    cases List.mem_singleton.mp h
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
  | d + 1, E, h => by
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp h
    obtain ⟨hT, hw⟩ := levels_whole hx d hD
    unfold kids at hE
    rcases whole_tells hT.noAlias x with h | ⟨v, h, _⟩ | ⟨i, h, hi, _, h₁⟩
    · exact (hx _ ((hw []).trans (h []))).elim
    · rw [h] at hE; exact (List.not_mem_nil hE).elim
    · rw [h] at hE
      have : ∃ k, E = (i, dec k) :: D := by
        rcases List.mem_cons.mp hE with rfl | hE
        · exact ⟨false, rfl⟩
        · exact ⟨true, List.mem_singleton.mp hE⟩
      obtain ⟨k, rfl⟩ := this
      refine ⟨hT.cons i k, fun ks => ?_⟩
      rw [← h₁, ← hw, altsOf, List.map_cons, List.reverse_cons, altOf_dec, List.append_assoc]
      rfl

/-- What a reading from a node uses up leads to a derivation. -/
theorem derivation_of_whole {v : Val a} {D' : DecisionMap} : ∀ (ks : List Bool) {d : Nat}
    {D : DecisionMap}, D ∈ levels x d → TwoMap D → whole a x D ks = .ok v D' [] →
    ∃ d', Derivation x d' D' (emb a v)
  | ks, d, D, hD, hT, h => by
    rcases whole_tells hT.noAlias x with h' | ⟨w, hp, h'⟩ | ⟨i, hp, _, h₀, h₁⟩
    · rw [h'] at h; cases h
    · rw [h' D (Ext.refl D)] at h
      cases h
      exact ⟨d, hD, hp⟩
    · cases ks with
      | nil => rw [h₀] at h; cases h
      | cons k ks =>
        rw [h₁] at h
        refine derivation_of_whole ks (d := d + 1) ?_ (hT.cons i k) h
        refine List.mem_flatMap.mpr ⟨D, hD, ?_⟩
        unfold kids
        rw [hp]
        cases k
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **The derivations of a lifted value are the lists of alternatives that its reading uses up**,
one to one: the list is the derivation's own alternatives, in order. -/
theorem derivation_iff (hx : ∀ ks, whole a x [] ks ≠ .bad) (t : Answer (L a)) :
    HasDerivation x t ↔ ∃ v, t.value = emb a v ∧ whole a x [] (altsOf t.map) = .ok v t.map [] := by
  constructor
  · rintro ⟨d, hD, hp⟩
    obtain ⟨hT, hw⟩ := levels_whole hx d hD
    have hw := hw []
    rw [List.append_nil] at hw
    rcases whole_tells hT.noAlias x with h | ⟨v, h, h'⟩ | ⟨i, h, _⟩
    · exact (hx _ (hw.trans (h []))).elim
    · rw [hp] at h
      exact ⟨v, Probe.value.inj h, hw.trans (h' _ (Ext.refl _) [])⟩
    · rw [hp] at h; cases h
  · rintro ⟨v, hv, h⟩
    obtain ⟨d, hd⟩ := derivation_of_whole _ (d := 0) List.mem_cons_self
      (fun _ h => (List.not_mem_nil h).elim) h
    exact ⟨d, hv ▸ hd⟩

end Derivations

end Cleap.Trace
