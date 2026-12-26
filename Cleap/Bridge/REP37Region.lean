import Cleap.Bridge.REP37World

/-!
# Cleap.Bridge.REP37Region: a path's completions are the product (step REP37)

doc/TASK-LEAN-AFTER-654.md, "REP37". The proof of `region_share`, stated in `Cleap.Bridge.REP37World`. It removes one entry of
the path at a time. An entry can only be removed if no other entry depends on it:

1. first the equalities between choices that have arguments;
2. then the entries for bits and for other choices without arguments, the ones that others are equal to last;
3. last the constructors with arguments, when no bit below them has an entry any more.
-/

namespace Cleap.REP37

open KicsLean Cleap.REP24 Cleap.REP28

/-! ## Entries that don't look at a choice -/

theorem holds_congr {σ σ' : Valuation} {i : ID} {d : Decision} (h : σ i = σ' i) (hj : ∀ j, d = .alias j → σ j = σ' j) :
    d.holds σ i = d.holds σ' i := by
  rw [Bool.eq_iff_iff]
  cases d with
  | ctor k a => rw [Decision.holds_ctor_iff, Decision.holds_ctor_iff, h]
  | alias j => rw [Decision.holds_alias_iff, Decision.holds_alias_iff, h, hj j rfl]

theorem satB_congr {σ σ' : Valuation} : ∀ {D : DecisionMap}, (∀ e ∈ D, e.2.holds σ e.1 = e.2.holds σ' e.1) → satB σ D = satB σ' D
  | [], _ => rfl
  | e :: D, h => by
    show (e.2.holds σ e.1 && satB σ D) = (e.2.holds σ' e.1 && satB σ' D)
    rw [h e List.mem_cons_self, satB_congr fun e he => h e (List.mem_cons_of_mem _ he)]

/-- No entry of `E` is about `p` or a bit below it, or makes something equal to one of these. -/
def Clear (p : Supply) (E : DecisionMap) : Prop := ∀ e ∈ E, place e.1 ≠ p ∧ ∀ j, e.2 = .alias j → place j ≠ p

theorem Clear.sat {p : Supply} {E : DecisionMap} (h : Clear p E) (g : GTerm) (ρ : Assign) :
    satB (val (set p g ρ)) E = satB (val ρ) E :=
  satB_congr fun e he => holds_congr (val_set g ρ (h e he).1) fun j hj => val_set g ρ ((h e he).2 j hj)

theorem region_total (W : World) (D : DecisionMap) : region W D = total W fun ρ => (satB (val ρ) D).toNat := countP_sum _ _

/-! ## Removing an entry -/

section Peel

variable {W : World} (hW : (W.map Prod.fst).Nodup) {D E : DecisionMap} {c : ID} {d : Decision}
  (hsat : ∀ σ : Valuation, satB σ D = (d.holds σ c && satB σ E))
include hW hsat

/-- An entry for a whole choice that nothing else looks at: of the values of the choice, `m` satisfy it. -/
theorem region_root {p : Supply} {ars : List Nat} {m : Nat} (hp : (p, ars) ∈ W) (hc : c = .prog p) (hE : Clear p E)
    (hm : ∀ ρ ∈ all W, ((vals ars).map fun g => (d.holds (val (set p g ρ)) (.prog p)).toNat).sum = m) :
    size ars * region W D = m * region W E := by
  subst hc
  rw [region_total, region_total, ← total_draw hW hp, ← total_mul]
  refine total_congr fun ρ hρ => ?_
  rw [List.map_congr_left (g := fun g => (satB (val ρ) E).toNat * (d.holds (val (set p g ρ)) (.prog p)).toNat) fun g _ => ?_,
    sum_mul, hm ρ hρ, Nat.mul_comm]
  rw [hsat, hE.sat]
  cases satB (val ρ) E <;> cases Decision.holds (val (set p g ρ)) (.prog p) d <;> rfl

/-- An entry for a bit that nothing else looks at: of an assignment and the one with the other bit, one satisfies it. -/
theorem region_bit {p : Supply} {t : Nat} (hE : ∀ ρ ∈ all W, satB (val (flip p t ρ)) E = satB (val ρ) E)
    (hd : ∀ ρ ∈ all W, satB (val ρ) E = true → d.holds (val (flip p t ρ)) c = !d.holds (val ρ) c) :
    2 * region W D = region W E := by
  rw [Nat.two_mul, region_total, region_total]
  refine (congrArg (_ + ·) (total_flip p t hW fun ρ => (satB (val ρ) D).toNat).symm).trans ?_
  rw [← total_add]
  refine total_congr fun ρ hρ => ?_
  rw [hsat, hsat, hE ρ hρ]
  cases h : satB (val ρ) E with
  | false => rw [Bool.and_false, Bool.and_false]; rfl
  | true => rw [hd ρ hρ h]; cases d.holds (val ρ) c <;> rfl

end Peel

/-! ## The values that an entry allows -/

theorem ctor_values {p : Supply} {ars : List Nat} {k a : Nat} (h : nth ars k = some a) (ρ : Assign) :
    ((vals ars).map fun g => ((Decision.ctor k a).holds (val (set p g ρ)) (.prog p)).toNat).sum = 2 ^ a := by
  rw [← vals_count h]
  refine congrArg List.sum (List.map_congr_left fun g _ => congrArg Bool.toNat ?_)
  rw [Bool.eq_iff_iff, Decision.holds_ctor_iff, GTerm.ctorIs_iff]
  show (∃ as, set p g ρ p = _ ∧ _) ↔ _
  rw [set_same]

theorem alias_values {W : World} (hW : (W.map Prod.fst).Nodup) {p : Supply} {ars : List Nat} {j : ID} (hj : At W j ars)
    (hp : place j ≠ p) {ρ : Assign} (hρ : ρ ∈ all W) :
    ((vals ars).map fun g => ((Decision.alias j).holds (val (set p g ρ)) (.prog p)).toNat).sum = 1 := by
  rw [← sum_one (valsFrom_nodup ars 0) (val_mem hW hρ hj)]
  refine congrArg List.sum (List.map_congr_left fun g _ => congrArg Bool.toNat ?_)
  rw [Bool.eq_iff_iff, Decision.holds_alias_iff, val_set g ρ hp, decide_eq_true_iff]
  show set p g ρ p = _ ↔ _
  rw [set_same]

/-! ## The other value of a bit -/

/-- Flipping changes the choice itself and that bit, nothing else in the world. -/
theorem val_flip {W : World} {p : Supply} {t : Nat} (ρ : Assign) {i : ID} {ars : List Nat} (h : At W i ars)
    (h₁ : i ≠ .prog p) (h₂ : i ≠ .arg t (.prog p)) : val (flip p t ρ) i = val ρ i := by
  cases h with
  | @root q => exact set_other (fun e => h₁ (congrArg ID.prog e)) _ _
  | @field q _ t' =>
    by_cases e : q = p
    · subst e
      show (nth (set q _ ρ q).args t').getD _ = (nth (ρ q).args t').getD _
      rw [set_same]
      cases ρ q with
      | app k l => exact congrArg (Option.getD · (bitT 0)) (flipAt_other l fun e => h₂ (e ▸ rfl))
    · exact val_set _ ρ e

theorem flip_ctor (p : Supply) (t k a : Nat) (ρ : Assign) :
    (Decision.ctor k a).holds (val (flip p t ρ)) (.prog p) = (Decision.ctor k a).holds (val ρ) (.prog p) := by
  rw [Bool.eq_iff_iff, Decision.holds_ctor_iff, Decision.holds_ctor_iff]
  show (∃ as, set p _ ρ p = _ ∧ _) ↔ ∃ as, ρ p = _ ∧ _
  rw [set_same]
  cases ρ p with
  | app k' l =>
    constructor
    · rintro ⟨as, e, h⟩
      obtain ⟨rfl, rfl⟩ := GTerm.app.inj e
      exact ⟨l, rfl, (flipAt_length t l).symm.trans h⟩
    · rintro ⟨as, e, h⟩
      obtain ⟨rfl, rfl⟩ := GTerm.app.inj e
      exact ⟨_, rfl, (flipAt_length t l).trans h⟩

theorem nth_mem : ∀ {l : List GTerm} {t : Nat} {x : GTerm}, nth l t = some x → x ∈ l
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)

/-- A bit that is there has the other value after the flip. -/
theorem flip_bit {W : World} (hW : (W.map Prod.fst).Nodup) {p : Supply} {ars : List Nat} (hp : (p, ars) ∈ W) {ρ : Assign}
    (hρ : ρ ∈ all W) {t k a : Nat} (ht : t < a) (h : (Decision.ctor k a).holds (val ρ) (.prog p) = true) :
    (val ρ (.arg t (.prog p)) = bitT 0 ∧ val (flip p t ρ) (.arg t (.prog p)) = bitT 1) ∨
      (val ρ (.arg t (.prog p)) = bitT 1 ∧ val (flip p t ρ) (.arg t (.prog p)) = bitT 0) := by
  obtain ⟨as, e, hl⟩ := Decision.holds_ctor_iff.mp h
  have e : ρ p = .app k as := e
  obtain ⟨k', a', l, _, hm, e'⟩ := vals_mem (all_mem hW hρ hp)
  obtain ⟨_, rfl⟩ := GTerm.app.inj (e.symm.trans e')
  have hn := nth_get (hl.symm ▸ ht)
  have h₀ : val ρ (.arg t (.prog p)) = as[t]'(hl.symm ▸ ht) := by
    show (nth (ρ p).args t).getD _ = _
    rw [e]; show (nth as t).getD _ = _; rw [hn]; rfl
  have h₁ : val (flip p t ρ) (.arg t (.prog p)) = flipBit (as[t]'(hl.symm ▸ ht)) := by
    show (nth (set p _ ρ p).args t).getD _ = _
    rw [set_same, e]; show (nth (flipAt t as) t).getD _ = _; rw [flipAt_nth hn]; rfl
  rw [h₀, h₁]
  rcases (bitLists_mem hm).2 _ (nth_mem hn) with e | e <;> rw [e]
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-! ## The order -/

/-- Whether an ID is a choice with arguments. -/
def wide (W : World) : ID → Bool
  | .prog p => W.any fun e => decide (e.1 = p) && e.2.any fun a => Nat.blt 0 a
  | .arg .. => false

theorem nth_pos : ∀ {ars : List Nat} {k a : Nat}, nth ars k = some a → 0 < a → (ars.any fun a => Nat.blt 0 a) = true
  | [], _, _, h, _ => nomatch h
  | a :: ars, 0, _, h, h' => by
    cases h; show (Nat.blt 0 a || _) = true
    rw [show Nat.blt 0 a = true from Nat.ble_eq_true_of_le h']; rfl
  | a :: ars, k + 1, _, h, h' => by
    show (_ || ars.any _) = true
    rw [nth_pos (ars := ars) h h', Bool.or_true]

/-- A choice with an argument is wide. -/
theorem wide_of {W : World} {p : Supply} {ars : List Nat} (h : (p, ars) ∈ W) {k a : Nat} (hk : nth ars k = some a) (ha : 0 < a) :
    wide W (.prog p) = true :=
  List.any_eq_true.mpr ⟨_, h, Bool.and_eq_true _ _ ▸ ⟨decide_eq_true rfl, nth_pos hk ha⟩⟩

theorem not_wide {W : World} {i : ID} {ars : List Nat} (h : At W i ars) (hw : wide W i = false) : Flat ars := by
  cases h with
  | root h => exact fun k a hk => (Nat.eq_zero_or_pos a).resolve_right fun ha => by rw [wide_of h hk ha] at hw; cases hw
  | field => exact flat_bit

/-- Wideness depends only on the arities. -/
theorem wide_shape {W : World} (hW : (W.map Prod.fst).Nodup) {i j : ID} {ars : List Nat} (hi : At W i ars) (hj : At W j ars)
    (h : wide W j = true) : wide W i = true := by
  cases h' : wide W i with
  | true => rfl
  | false =>
    have hf := not_wide hi h'
    cases hj with
    | field => cases h
    | root hj =>
      obtain ⟨⟨q, ars'⟩, he, hb⟩ := List.any_eq_true.mp h
      rw [Bool.and_eq_true] at hb
      obtain rfl : q = _ := of_decide_eq_true hb.1
      obtain rfl := shape_unique hW he hj
      have : ∀ {l : List Nat}, (l.any fun a => Nat.blt 0 a) = true → ∃ k a, nth l k = some a ∧ 0 < a := by
        intro l
        induction l with
        | nil => exact fun h => nomatch h
        | cons a l ih =>
          intro h
          rcases (Bool.or_eq_true _ _).mp h with h | h
          · exact ⟨0, a, rfl, Nat.le_of_ble_eq_true h⟩
          · obtain ⟨k, a, h⟩ := ih h; exact ⟨k + 1, a, h⟩
      obtain ⟨k, a, hk, ha⟩ := this hb.2
      rw [hf k a hk] at ha; exact absurd ha (Nat.lt_irrefl 0)

def isAlias : Decision → Bool
  | .alias _ => true
  | .ctor .. => false

/-- What the removal keeps. `owned`: a bit that is mentioned belongs to a constructor that the path has decided. -/
structure Path (W : World) (r : ID → Nat) (D : DecisionMap) : Prop where
  nodup : (D.map Prod.fst).Nodup
  linked : Linked W D
  rank : ∀ i j, (i, Decision.alias j) ∈ D → r j < r i
  owned : ∀ t q, (∃ d, (ID.arg t q, d) ∈ D) ∨ (∃ i, (i, Decision.alias (.arg t q)) ∈ D) → ∃ k a, (q, Decision.ctor k a) ∈ D ∧ t < a

theorem lookup_middle {c : ID} {d : Decision} (l₂ : DecisionMap) {i : ID} (h : i ≠ c) : ∀ l₁ : DecisionMap,
    (l₁ ++ (c, d) :: l₂).lookup i = (l₁ ++ l₂).lookup i
  | [] => by
    show List.lookup i ((c, d) :: l₂) = List.lookup i l₂
    simp only [List.lookup]
    rw [beq_eq_false_iff_ne.mpr h]
  | (j, e) :: l₁ => by
    show List.lookup i ((j, e) :: (l₁ ++ (c, d) :: l₂)) = List.lookup i ((j, e) :: (l₁ ++ l₂))
    simp only [List.lookup]
    split
    · rfl
    · exact lookup_middle l₂ h l₁

/-- One entry taken out of a path. -/
structure Take (c : ID) (d : Decision) (D E : DecisionMap) : Prop where
  length : D.length = E.length + 1
  mem : ∀ e, e ∈ D ↔ e = (c, d) ∨ e ∈ E
  other : ∀ i, i ≠ c → D.lookup i = E.lookup i
  sat : ∀ σ : Valuation, satB σ D = (d.holds σ c && satB σ E)
  nodup : (D.map Prod.fst).Nodup → c ∉ E.map Prod.fst ∧ (E.map Prod.fst).Nodup

theorem exists_take {c : ID} {d : Decision} {D : DecisionMap} (h : (c, d) ∈ D) : ∃ E, Take c d D E := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  have hp : (l₁ ++ (c, d) :: l₂).Perm ((c, d) :: (l₁ ++ l₂)) := List.perm_middle
  refine ⟨l₁ ++ l₂, hp.length_eq, fun e => hp.mem_iff.trans List.mem_cons, fun i hi => lookup_middle l₂ hi l₁, fun σ => ?_,
    fun hn => List.nodup_cons.mp ((hp.map Prod.fst).nodup_iff.mp hn)⟩
  rw [Bool.eq_iff_iff, Bool.and_eq_true, satB_iff, satB_iff]
  exact ⟨fun h => ⟨h _ (hp.mem_iff.mpr List.mem_cons_self), fun e he => h e (hp.mem_iff.mpr (List.mem_cons_of_mem _ he))⟩,
    fun ⟨h₁, h₂⟩ e he => (List.mem_cons.mp (hp.mem_iff.mp he)).elim (fun e' => e' ▸ h₁) (h₂ e)⟩

section Step

variable {W : World} (hW : (W.map Prod.fst).Nodup) {r : ID → Nat} {D E : DecisionMap} {c : ID} {d : Decision}
  (hD : Path W r D) (hT : Take c d D E)
include hD hT

omit hT in
theorem Path.key_unique {i : ID} {d₁ d₂ : Decision} (h₁ : (i, d₁) ∈ D) (h₂ : (i, d₂) ∈ D) : d₁ = d₂ :=
  Option.some.inj ((DecisionMap.lookup_of_mem hD.nodup h₁).symm.trans (DecisionMap.lookup_of_mem hD.nodup h₂))

omit hW in
/-- A path without an entry whose bits aren't mentioned is a path. -/
theorem Path.take (hf : ∀ t, ¬ ((∃ d, (ID.arg t c, d) ∈ E) ∨ ∃ i, (i, Decision.alias (.arg t c)) ∈ E)) : Path W r E := by
  have hs : ∀ e ∈ E, e ∈ D := fun e he => (hT.mem e).mpr (.inr he)
  refine ⟨(hT.nodup hD.nodup).2, fun e he => hD.linked e (hs e he), fun i j h => hD.rank i j (hs _ h), fun t q h => ?_⟩
  obtain ⟨k, a, h₁, h₂⟩ := hD.owned t q (h.imp (fun ⟨d, h⟩ => ⟨d, hs _ h⟩) fun ⟨i, h⟩ => ⟨i, hs _ h⟩)
  refine ⟨k, a, ((hT.mem _).mp h₁).resolve_left fun e => ?_, h₂⟩
  obtain rfl := (Prod.mk.inj e).1
  exact hf t h

include hW in
/-- **Removing the entry of a whole choice** `p`: nothing is equal to it, and its bits aren't mentioned. -/
theorem root_step (hne : ∀ e ∈ W, e.2 ≠ []) {p : Supply} (hc : c = .prog p) (hno : ∀ i, (i, Decision.alias (.prog p)) ∉ D)
    (hf : ∀ t, ¬ ((∃ d, (ID.arg t c, d) ∈ E) ∨ ∃ i, (i, Decision.alias (.arg t c)) ∈ E))
    (ih : region W E = share W E) : region W D = share W D := by
  subst hc
  have hcD : (ID.prog p, d) ∈ D := (hT.mem _).mpr (.inl rfl)
  have hs : ∀ e ∈ E, e ∈ D := fun e he => (hT.mem e).mpr (.inr he)
  have hn := (hT.nodup hD.nodup).1
  -- An ID of the world at the place `p` is `p` or one of its bits.
  have at_p : ∀ {i : ID} {ars : List Nat}, At W i ars → place i = p → i = .prog p ∨ ∃ t, i = .arg t (.prog p) := by
    intro i ars h e
    cases h with
    | root => exact .inl (congrArg ID.prog e)
    | @field q _ t => exact .inr ⟨t, congrArg (fun q => ID.arg t (.prog q)) e⟩
  have clear : Clear p E := by
    rintro ⟨i, d'⟩ he
    obtain ⟨ars, hi, h⟩ := hD.linked _ (hs _ he)
    refine ⟨fun e => ?_, fun j hj e => ?_⟩
    · rcases at_p hi e with rfl | ⟨t, rfl⟩
      · exact hn (List.mem_map_of_mem (f := Prod.fst) he)
      · exact hf t (.inl ⟨d', he⟩)
    · dsimp only at hj; subst hj
      rcases h with ⟨_, _, e', _⟩ | ⟨j', e', hj'⟩
      · cases e'
      · cases e'
        rcases at_p hj' e with rfl | ⟨t, rfl⟩
        · exact hno i (hs _ he)
        · exact hf t (.inr ⟨i, he⟩)
  obtain ⟨ars, hp, h⟩ := hD.linked _ hcD
  have hp : (p, ars) ∈ W := by cases hp with | root hp => exact hp
  have bits : ∀ t, D.lookup (.arg t (.prog p)) = none := fun t => by
    rw [hT.other (.arg t (.prog p)) fun e => nomatch e]
    cases hl : E.lookup (.arg t (.prog p)) with
    | none => rfl
    | some d' => exact (hf t (.inl ⟨d', DecisionMap.lookup_mem hl⟩)).elim
  have hE : factor E p ars = size ars := by
    unfold factor
    cases hl : E.lookup (.prog p) with
    | none => rfl
    | some d' => exact (hn (List.mem_map_of_mem (f := Prod.fst) (DecisionMap.lookup_mem hl))).elim
  have hl : D.lookup (.prog p) = some d := DecisionMap.lookup_of_mem hD.nodup hcD
  have key : ∀ m, factor D p ars = m →
      (∀ ρ ∈ all W, ((vals ars).map fun g => (d.holds (val (set p g ρ)) (.prog p)).toNat).sum = m) →
      region W D = share W D := fun m hm hv => by
    refine Nat.eq_of_mul_eq_mul_left (size_pos (hne _ hp)) ?_
    show size ars * _ = size ars * _
    rw [region_root hW hT.sat hp rfl clear hv, ih]
    refine (share_at hW hp (fun q ars' hq => ?_) ?_).symm
    · have he : ∀ i, place i = q → D.lookup i = E.lookup i := fun i hi => hT.other i fun e => by subst e; exact hq hi.symm
      unfold factor
      rw [he (.prog q) rfl]
      split
      · rfl
      · exact openBits_congr fun t _ => by rw [he (.arg t (.prog q)) rfl]
      · rfl
    · rw [hm, hE, Nat.mul_comm]
  rcases h with ⟨k, a, e, hk⟩ | ⟨j, e, hj⟩
  · dsimp only at e; subst e
    exact key (2 ^ a) (by unfold factor; rw [hl]; exact openBits_none bits a) fun ρ _ => ctor_values hk ρ
  · dsimp only at e; subst e
    refine key 1 (by unfold factor; rw [hl]) fun ρ hρ => alias_values hW hj (fun e => ?_) hρ
    rcases at_p hj e with rfl | ⟨t, rfl⟩
    · exact Nat.lt_irrefl _ (hD.rank _ _ hcD)
    · obtain ⟨k, a, h, _⟩ := hD.owned t (.prog p) (.inr ⟨_, hcD⟩)
      cases hD.key_unique hcD h

include hW in
/-- **Removing the entry of a bit** that nothing is equal to. No choice is equal to the one that the bit belongs to. -/
theorem bit_step {t : Nat} {p : Supply} (hc : c = .arg t (.prog p)) (hno : ∀ i, (i, Decision.alias c) ∉ D)
    (hwide : ∀ i j, (i, Decision.alias j) ∈ D → wide W i = false) (ih : region W E = share W E) : region W D = share W D := by
  subst hc
  have hcD : (ID.arg t (.prog p), d) ∈ D := (hT.mem _).mpr (.inl rfl)
  have hs : ∀ e ∈ E, e ∈ D := fun e he => (hT.mem e).mpr (.inr he)
  have hn := (hT.nodup hD.nodup).1
  obtain ⟨k, a, hown, ht⟩ := hD.owned t (.prog p) (.inl ⟨d, hcD⟩)
  have hownE : (ID.prog p, Decision.ctor k a) ∈ E := ((hT.mem _).mp hown).resolve_left fun e => nomatch (Prod.mk.inj e).1
  obtain ⟨ars, hp, h⟩ := hD.linked _ hown
  have hp : (p, ars) ∈ W := by cases hp with | root hp => exact hp
  have hk : nth ars k = some a := by
    rcases h with ⟨_, _, e, hk⟩ | ⟨_, e, _⟩
    · cases e; exact hk
    · cases e
  have hpw : wide W (.prog p) = true := wide_of hp hk (Nat.lt_of_le_of_lt (Nat.zero_le t) ht)
  -- Nothing else in the path changes with the bit.
  have still : ∀ ρ, satB (val (flip p t ρ)) E = satB (val ρ) E := fun ρ => satB_congr fun ⟨i, d'⟩ he => by
    obtain ⟨ars', hi, h⟩ := hD.linked _ (hs _ he)
    have hic : i ≠ .arg t (.prog p) := fun e => hn (e ▸ List.mem_map_of_mem (f := Prod.fst) he)
    by_cases hip : i = .prog p
    · subst hip
      obtain rfl := hD.key_unique hown (hs _ he)
      exact flip_ctor p t k a ρ
    · refine holds_congr (val_flip ρ hi hip hic) fun j hj => ?_
      dsimp only at hj; subst hj
      rcases h with ⟨_, _, e, _⟩ | ⟨j', e, hj⟩
      · cases e
      · cases e
        refine val_flip ρ hj (fun e => ?_) fun e => hno i (e ▸ hs _ he)
        subst e
        have := wide_shape hW hi hj hpw
        rw [hwide _ _ (hs _ he)] at this; cases this
  have two : 2 * region W D = region W E := by
    refine region_bit hW hT.sat (fun ρ _ => still ρ) fun ρ hρ hE => ?_
    have hb := flip_bit hW hp hρ ht (((satB_iff _ _).mp hE) _ hownE)
    obtain ⟨ars', hi, h⟩ := hD.linked _ hcD
    obtain rfl : ars' = [0, 0] := by cases hi; rfl
    -- `d` compares the bit with something that doesn't change and is a bit too.
    have done : ∀ (P : GTerm → Prop) [DecidablePred P] (x : GTerm), (x = bitT 0 ∨ x = bitT 1) → (∀ g, P g ↔ g = x) →
        (d.holds (val ρ) (.arg t (.prog p)) = true ↔ P (val ρ (.arg t (.prog p)))) →
        (d.holds (val (flip p t ρ)) (.arg t (.prog p)) = true ↔ P (val (flip p t ρ) (.arg t (.prog p)))) →
        d.holds (val (flip p t ρ)) (.arg t (.prog p)) = !d.holds (val ρ) (.arg t (.prog p)) := by
      intro P _ x hx hP h₀ h₁
      rw [hP] at h₀ h₁
      have ne : bitT 0 ≠ bitT 1 := fun e => nomatch (GTerm.app.inj e).1
      have flips : ∀ {x y : Bool}, (x = true ↔ ¬ y = true) → x = !y := fun {x y} h => by
        cases x <;> cases y <;> first | rfl | exact absurd rfl (h.mp rfl) | exact (Bool.false_ne_true (h.mpr Bool.false_ne_true)).elim
      refine flips (h₁.trans ((Iff.trans ?_ (not_congr h₀).symm)))
      rcases hb with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hx with rfl | rfl <;> rw [e, e']
      · exact ⟨fun h => (ne h.symm).elim, fun h => (h rfl).elim⟩
      · exact ⟨fun _ => ne, fun _ => rfl⟩
      · exact ⟨fun _ h => ne h.symm, fun _ => rfl⟩
      · exact ⟨fun h => (ne h).elim, fun h => (h rfl).elim⟩
    rcases h with ⟨b, a', e, hb'⟩ | ⟨j, e, hj⟩
    · dsimp only at e; subst e
      have : a' = 0 := flat_bit b a' hb'
      subst this
      refine done (fun g => g = bitT b) (bitT b) ?_ (fun _ => Iff.rfl) ?_ ?_
      · match b, hb' with
        | 0, _ => exact .inl rfl
        | 1, _ => exact .inr rfl
      all_goals
        rw [Decision.holds_ctor_iff]
        exact ⟨fun ⟨as, e, h⟩ => by rw [e, List.eq_nil_of_length_eq_zero h]; rfl, fun e => ⟨[], e, rfl⟩⟩
    · dsimp only at e; subst e
      have hjc : j ≠ .arg t (.prog p) := fun e => by subst e; exact Nat.lt_irrefl _ (hD.rank _ _ hcD)
      have hjp : j ≠ .prog p := fun e => by
        subst e
        have := wide_shape hW hi hj hpw
        cases this
      have hv := val_mem hW hρ hj
      refine done (fun g => g = val ρ j) (val ρ j) ?_ (fun _ => Iff.rfl) Decision.holds_alias_iff ?_
      · rcases List.mem_cons.mp hv with h | h
        · exact .inl h
        · exact .inr (List.mem_singleton.mp h)
      · rw [Decision.holds_alias_iff, val_flip ρ hj hjp hjc]
  refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) ?_
  show 2 * _ = 2 * _
  rw [two, ih]
  refine ((share_at hW hp (y := 1) (fun q ars' hq => ?_) ?_).trans (Nat.one_mul _)).symm
  · unfold factor
    rw [hT.other (.prog q) fun e => nomatch e]
    split
    · rfl
    · exact openBits_congr fun t' _ => by rw [hT.other (.arg t' (.prog q)) fun e => by cases e; exact hq rfl]
    · rfl
  · have hlE : E.lookup (.prog p) = some (.ctor k a) := DecisionMap.lookup_of_mem (hT.nodup hD.nodup).2 hownE
    have at_p : ∀ {F : DecisionMap}, F.lookup (.prog p) = some (.ctor k a) → factor F p ars = openBits F p a := fun h => by
      unfold factor; rw [h]
    rw [at_p hlE, at_p ((hT.other (.prog p) fun e => nomatch e).trans hlE), Nat.one_mul]
    refine openBits_entry (isSome_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hcD)) ?_ (fun t' ht' => ?_) ht
    · cases h : (E.lookup (.arg t (.prog p))).isSome with
      | false => rfl
      | true => exact (hn (isSome_iff.mp h)).elim
    · rw [hT.other _ fun e => by cases e; exact ht' rfl]

end Step

/-! ## The product formula -/

/-- An entry of a nonempty list with the greatest rank. -/
theorem top_of (r : ID → Nat) {l : DecisionMap} (h : l ≠ []) : ∃ x ∈ l, ∀ y ∈ l, r y.1 ≤ r x.1 := by
  cases l with
  | nil => exact absurd rfl h
  | cons e l => exact exists_top r e l

theorem filter_none {f : ID × Decision → Bool} {l : DecisionMap} (h : l.filter f = []) {x : ID × Decision} (hx : x ∈ l) :
    f x = false := by
  cases hf : f x with
  | false => rfl
  | true => have := List.mem_filter.mpr ⟨hx, hf⟩; rw [h] at this; cases this

/-- **The completions of a path are the product over the choices.** A bit counts only below the constructor that has it. -/
theorem region_share {W : World} (hW : (W.map Prod.fst).Nodup) (hne : ∀ e ∈ W, e.2 ≠ []) {D : DecisionMap} (hD : D.WellScoped)
    (hl : Linked W D) : region W D = share W D := by
  obtain ⟨r, hr, _⟩ := hD.acyclic
  have go : ∀ (n : Nat) (D : DecisionMap), D.length = n → Path W r D → region W D = share W D := by
    intro n
    induction n with
    | zero =>
      intro D h _
      cases List.eq_nil_of_length_eq_zero h
      show (all W).countP (fun _ => true) = _
      rw [show (all W).countP (fun _ => true) = (all W).length from congrFun List.countP_true _, all_length]
      have : ∀ V : World, worldSize V = share V [] := fun V => by
        induction V with
        | nil => rfl
        | cons e V ih => simp only [worldSize, share, ih]; rfl
      exact this W
    | succ n ih =>
      intro D hn hD
      have step : ∀ {c d E}, Take c d D E → Path W r E → region W E = share W E := fun hT hE =>
        ih _ (Nat.succ.inj (hT.length.symm.trans hn)) hE
      -- 1. An equality between choices with arguments.
      by_cases h₁ : D.filter (fun e => isAlias e.2 && wide W e.1) = []
      case neg =>
        obtain ⟨⟨c, d⟩, hc, top⟩ := top_of r h₁
        obtain ⟨hc, hw⟩ := List.mem_filter.mp hc
        dsimp only at hw
        rw [Bool.and_eq_true] at hw
        obtain ⟨E, hT⟩ := exists_take hc
        cases d with
        | ctor => cases hw.1
        | alias j =>
        cases c with
        | arg => cases hw.2
        | prog p =>
        obtain ⟨ars, hp, h⟩ := hD.linked _ hc
        have hf : ∀ t, ¬ ((∃ d, (ID.arg t (.prog p), d) ∈ E) ∨ ∃ i, (i, Decision.alias (.arg t (.prog p))) ∈ E) := fun t h => by
          obtain ⟨k, a, h, _⟩ := hD.owned t (.prog p) (h.imp (fun ⟨d, h⟩ => ⟨d, (hT.mem _).mpr (.inr h)⟩)
            fun ⟨i, h⟩ => ⟨i, (hT.mem _).mpr (.inr h)⟩)
          cases hD.key_unique hc h
        refine root_step hW hD hT hne rfl (fun i hi => ?_) hf (step hT (hD.take hT hf))
        obtain ⟨ars', hi', h'⟩ := hD.linked _ hi
        have hp' : At W (.prog p) ars' := by
          rcases h' with ⟨_, _, e, _⟩ | ⟨_, e, h'⟩
          · cases e
          · cases e; exact h'
        have := top _ (List.mem_filter.mpr ⟨hi, Bool.and_eq_true _ _ ▸ ⟨rfl, wide_shape hW hi' hp' hw.2⟩⟩)
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hD.rank _ _ hi) this)
      have narrow : ∀ i j, (i, Decision.alias j) ∈ D → wide W i = false := fun i j h => by
        cases hw : wide W i with
        | false => rfl
        | true =>
          have := filter_none h₁ h
          rw [show (isAlias (.alias j) && wide W i) = true from hw] at this; cases this
      -- 2. A bit, or another choice without arguments.
      by_cases h₂ : D.filter (fun e => !wide W e.1) = []
      case neg =>
        obtain ⟨⟨c, d⟩, hc, top⟩ := top_of r h₂
        obtain ⟨hc, hw⟩ := List.mem_filter.mp hc
        have hw : wide W c = false := by
          cases h : wide W c with
          | false => rfl
          | true => dsimp only at hw; rw [h] at hw; cases hw
        obtain ⟨E, hT⟩ := exists_take hc
        have hno : ∀ i, (i, Decision.alias c) ∉ D := fun i hi =>
          Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hD.rank _ _ hi)
            (top _ (List.mem_filter.mpr ⟨hi, congrArg Bool.not (narrow _ _ hi)⟩)))
        obtain ⟨ars, hp, h⟩ := hD.linked _ hc
        have hflat := not_wide hp hw
        have hf : ∀ t, ¬ ((∃ d, (ID.arg t c, d) ∈ E) ∨ ∃ i, (i, Decision.alias (.arg t c)) ∈ E) := fun t h' => by
          obtain ⟨k, a, h', ht⟩ := hD.owned t c (h'.imp (fun ⟨d, h⟩ => ⟨d, (hT.mem _).mpr (.inr h)⟩)
            fun ⟨i, h⟩ => ⟨i, (hT.mem _).mpr (.inr h)⟩)
          obtain rfl := hD.key_unique hc h'
          rcases h with ⟨_, _, e, hk⟩ | ⟨_, e, _⟩
          · cases e; rw [hflat _ _ hk] at ht; exact absurd ht (Nat.not_lt_zero _)
          · cases e
        cases hp with
        | root hp => exact root_step hW hD hT hne rfl hno hf (step hT (hD.take hT hf))
        | field => exact bit_step hW hD hT rfl hno narrow (step hT (hD.take hT hf))
      -- 3. Only constructors with arguments are left.
      cases D with
      | nil => cases hn
      | cons e D₀ =>
      generalize hDe : e :: D₀ = D at *
      obtain ⟨c, d⟩ := e
      have hc : (c, d) ∈ D := hDe ▸ List.mem_cons_self
      obtain ⟨E, hT⟩ := exists_take hc
      have hwide : ∀ x ∈ D, wide W x.1 = true := fun x hx => by
        have := filter_none h₂ hx
        cases hw : wide W x.1 with
        | true => rfl
        | false => rw [hw] at this; cases this
      have noAlias : ∀ i j, (i, Decision.alias j) ∉ D := fun i j h => by
        have := hwide _ h; rw [narrow i j h] at this; cases this
      have hf : ∀ t, ¬ ((∃ d, (ID.arg t c, d) ∈ E) ∨ ∃ i, (i, Decision.alias (.arg t c)) ∈ E) := by
        rintro t (⟨d', h⟩ | ⟨i, h⟩)
        · cases hwide _ ((hT.mem _).mpr (.inr h))
        · exact noAlias _ _ ((hT.mem _).mpr (.inr h))
      have hw := hwide _ hc
      cases c with
      | arg => cases hw
      | prog p => exact root_step hW hD hT hne rfl (fun i => noAlias i _) hf (step hT (hD.take hT hf))
  refine go _ D rfl ⟨hD.nodup, hl, hr, fun t q h => ?_⟩
  rcases h with ⟨d, h⟩ | ⟨i, h⟩
  · exact (hD.keys _ h).2
  · exact (hD.targets _ _ h).2

/-! ## The branches of an unread choice -/

/-- **The runtime's branches share out the factor of an unread choice**: each constructor gets the values that it has. -/
theorem share_split {W : World} (hW : (W.map Prod.fst).Nodup) {p : Supply} {ars : List Nat} (hp : (p, ars) ∈ W)
    {D : DecisionMap} (h : D.lookup (.prog p) = none) (hb : ∀ t, D.lookup (.arg t (.prog p)) = none) :
    ((branchMaps (.prog p) D 0 ars).map (share W)).sum = share W D := by
  have hE : factor D p ars = size ars := by unfold factor; rw [h]
  -- The other choices give one common factor `m`.
  have rest : ∃ m, share W D = size ars * m ∧ ∀ k a, share W ((.prog p, .ctor k a) :: D) = 2 ^ a * m := by
    have look : ∀ k a (i : ID), i ≠ .prog p → DecisionMap.lookup ((.prog p, .ctor k a) :: D) i = D.lookup i := fun k a i hi =>
      lookup_middle (c := .prog p) (d := .ctor k a) D hi []
    have same : ∀ k a q ars', q ≠ p → factor ((.prog p, .ctor k a) :: D) q ars' = factor D q ars' := fun k a q ars' hq => by
      unfold factor
      rw [look k a (.prog q) fun e => hq (ID.prog.inj e)]
      split
      · rfl
      · exact openBits_congr fun t _ => by rw [look k a (.arg t (.prog q)) fun e => nomatch e]
      · rfl
    have at_p : ∀ k a, factor ((.prog p, .ctor k a) :: D) p ars = 2 ^ a := fun k a => by
      unfold factor
      have : DecisionMap.lookup ((.prog p, .ctor k a) :: D) (.prog p) = some (.ctor k a) := by
        show List.lookup _ (_ :: _) = _
        simp only [List.lookup, beq_self_eq_true]
      rw [this]
      exact openBits_none (fun t => (look k a (.arg t (.prog p)) fun e => nomatch e).trans (hb t)) a
    clear hb h
    induction W with
    | nil => cases hp
    | cons e V ih =>
      obtain ⟨q, ars'⟩ := e
      rw [List.map_cons, List.nodup_cons] at hW
      rcases List.mem_cons.mp hp with e | hp
      · cases e
        refine ⟨share V D, by simp only [share, hE], fun k a => ?_⟩
        simp only [share, at_p]
        exact congrArg (2 ^ a * ·) (share_congr fun e he => same k a _ _ fun h => hW.1 (h ▸ key_mem (ars := e.2) he))
      · obtain ⟨m, h₁, h₂⟩ := ih hW.2 hp
        have hq : q ≠ p := fun e => hW.1 (e ▸ key_mem hp)
        exact ⟨factor D q ars' * m, by simp only [share, h₁]; exact Nat.mul_left_comm _ _ _,
          fun k a => by simp only [share, h₂, same k a q ars' hq]; exact Nat.mul_left_comm _ _ _⟩
  obtain ⟨m, h₁, h₂⟩ := rest
  rw [h₁]
  have : ∀ (ars : List Nat) (k : Nat), ((branchMaps (.prog p) D k ars).map (share W)).sum = size ars * m := by
    intro ars
    induction ars with
    | nil => exact fun _ => (Nat.zero_mul m).symm
    | cons a ars ih =>
      intro k
      simp only [branchMaps, List.map_cons, List.sum_cons, size]
      rw [h₂, ih, Nat.add_mul]
  exact this ars 0

end Cleap.REP37
