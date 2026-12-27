import Cleap.Bridge.REP114Interval

/-!
# Cleap.Bridge.REP123Paths: how many assignments two lists of paths have together (step REP123, an experiment)

doc/TASK-LEAN-AFTER-1147.md, "REP123"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP123.md. Step REP114 joins two sets of
failures and counts the result by a walk over all assignments. Here it is counted from the paths alone.

* **`meet B E`**: the runtime's own `addBinds` adds the entries of the path `E` to `B`. It finds out whether the entries agree,
  also through equalities, and what is still unread. **`meet_sat`**: the result has exactly the assignments of both.
  `posts`: the entries of a path in an order in which each has its type before it is used.
* `Fits W E`: the premise about a path. It is decidable, and every path of a search has it (`fits_node`).
* **`common`**: the number of assignments that two paths have in common, a product over what neither has read.
* **`cover`**: the number of assignments in at least one path of a list. **`cover_points`**: for any list, also with overlaps
  inside it. So nothing has to be made disjoint first.
* **`union_two`**: for two lists of disjoint paths it is the sum, less all common parts.
* `failing`: a list of failing paths as a set of failures. **`mass_failing`**, **`mass_search_or`**: its number, alone and with
  the failures that a search has closed. **`narrow`**: the client of step REP114 with a number from here.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP123

open KicsLean KicsLean.DecisionMap Cleap.REP24 Cleap.REP51 Cleap.REP59 Cleap.REP107 Cleap.REP114
open Cleap.REP37 (val val_coherent)
open Cleap.REP96 (Setting size_all)
open Cleap.REP104 (Lower)

/-! ## The entries of a path in order -/

/-- How far an ID is below its unknown. -/
def depth : ID → Nat
  | .prog _ => 0
  | .arg _ i => depth i + 1

/-- The entry names a constructor. Otherwise it is an equality. -/
def isCtor (e : ID × Decision) : Bool := match e.2 with
  | .ctor .. => true
  | .alias _ => false

/-- The constructors at one depth. -/
def level (E : DecisionMap) (d : Nat) : DecisionMap := E.filter fun e => isCtor e && depth e.1 == d

def height : DecisionMap → Nat
  | [] => 0
  | e :: E => max (depth e.1 + 1) (height E)

/-- **The entries, constructors first and from the top down, then the equalities.** So an ID is posted after all that is above
it. -/
def posts (E : DecisionMap) : Binds := (List.range' 0 (height E)).flatMap (level E) ++ E.filter fun e => !isCtor e

theorem depth_height {E : DecisionMap} {e : ID × Decision} (h : e ∈ E) : depth e.1 < height E := by
  induction E with
  | nil => cases h
  | cons c E ih =>
    show _ < max _ _
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

theorem mem_level {E : DecisionMap} {d : Nat} {e : ID × Decision} : e ∈ level E d ↔ e ∈ E ∧ isCtor e = true ∧ depth e.1 = d := by
  unfold level
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq]

/-- Nothing is lost and nothing is added. -/
theorem mem_posts {E : DecisionMap} {e : ID × Decision} : e ∈ posts E ↔ e ∈ E := by
  unfold posts
  rw [List.mem_append, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro (⟨d, _, h⟩ | ⟨h, _⟩)
    · exact (mem_level.mp h).1
    · exact h
  · intro h
    cases hc : isCtor e with
    | true => exact .inl ⟨depth e.1, List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact depth_height h⟩,
        mem_level.mpr ⟨h, hc, rfl⟩⟩
    | false => exact .inr ⟨h, rfl⟩

theorem posts_sat {E : DecisionMap} {σ : Valuation} : (σ ⊨ posts E) ↔ (σ ⊨ E) :=
  ⟨fun h e he => h e (mem_posts.mpr he), fun h e he => h e (mem_posts.mp he)⟩

/-- **The premise about a path**: one entry for each ID, and every entry fits the types. -/
def Fits (W : REP51.World) (E : DecisionMap) : Prop := (E.map Prod.fst).Nodup ∧ Linked W E

instance (W : REP51.World) (E : DecisionMap) : Decidable (Fits W E) := inferInstanceAs (Decidable (_ ∧ _))

section Order

variable {W : REP51.World} {E : DecisionMap} (hE : (E.map Prod.fst).Nodup)

/-- In a part of a path an ID is looked up as in the path. -/
theorem lookup_part {K : DecisionMap} (hK : ∀ e ∈ K, e ∈ E) (hE : (E.map Prod.fst).Nodup) {i : ID} {d : Decision}
    (h : (i, d) ∈ K) : K.lookup i = some d := by
  cases e : K.lookup i with
  | none =>
    unfold DecisionMap.lookup at e
    have := List.lookup_eq_none_iff.mp e _ h
    exact absurd rfl (bne_iff_ne.mp this)
  | some x => exact (lookup_of_mem hE (hK _ (lookup_mem e))).symm.trans (lookup_of_mem hE (hK _ h))

include hE

/-- **A part that has all constructors above an ID gives it the same type.** -/
theorem type_part {K : DecisionMap} (hK : ∀ e ∈ K, e ∈ E) : ∀ {i : ID} {t : REP41.Ty .type},
    (∀ e ∈ E, isCtor e = true → depth e.1 < depth i → e ∈ K) → typeAt W E i = some t → typeAt W K i = some t
  | .prog _, _, _, h => h
  | .arg q i, t, hc, h => by
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    exact typeAt_field (type_part hK (fun e he h hd => hc e he h (Nat.lt_succ_of_lt hd)) h₁)
      (lookup_part hK hE (hc _ (lookup_mem h₂) rfl (Nat.lt_succ_self _))) h₃ h₄

/-- A larger part keeps the types. -/
theorem type_more {K K' : DecisionMap} (hK' : ∀ e ∈ K', e ∈ E) (hs : ∀ e ∈ K, e ∈ K') : Ext W K K' := by
  intro i
  induction i with
  | prog => exact fun h => h
  | arg q i ih =>
    intro t h
    obtain ⟨cs, k, a, fs, h₁, h₂, h₃, h₄⟩ := typeAt_arg h
    exact typeAt_field (ih h₁) (lookup_part hK' hE (hs _ (lookup_mem h₂))) h₃ h₄

omit hE in
theorem know_mem {K : DecisionMap} {b e : ID × Decision} : e ∈ know K b ↔ e ∈ K ∨ (e = b ∧ isCtor b = true) := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a => exact ⟨fun h => (List.mem_cons.mp h).elim (fun h => .inr ⟨h, rfl⟩) .inl,
      fun h => List.mem_cons.mpr (h.elim .inr fun h => .inl h.1)⟩
  | alias j => exact ⟨.inl, fun h => h.elim id fun h => nomatch h.2⟩

/-- **Entries that fit now can be posted one after the other**, before what fits with them. -/
theorem fit_list : ∀ (l : Binds) {K : DecisionMap} {rest : Binds}, (∀ e ∈ l, e ∈ E) → (∀ e ∈ K, e ∈ E) →
    (∀ e ∈ l, fitsB W K e = true) →
    (∀ K' : DecisionMap, (∀ e ∈ K', e ∈ E) → (∀ e ∈ K, e ∈ K') → (∀ e ∈ l, isCtor e = true → e ∈ K') → BindsFit W K' rest) →
    BindsFit W K (l ++ rest)
  | [], K, _, _, hK, _, h => h K hK (fun _ h => h) fun _ h => nomatch h
  | b :: l, K, rest, hl, hK, hf, h => by
    have hK' : ∀ e ∈ know K b, e ∈ E := fun e he =>
      (know_mem.mp he).elim (hK e) fun h => h.1 ▸ hl b List.mem_cons_self
    refine ⟨hf b List.mem_cons_self, fit_list l (fun e he => hl e (List.mem_cons_of_mem _ he)) hK' (fun e he => ?_) ?_⟩
    · exact fits_ext (type_more hE hK' fun e h => know_mem.mpr (.inl h)) (hf e (List.mem_cons_of_mem _ he))
    · intro K₂ h₁ h₂ h₃
      refine h K₂ h₁ (fun e he => h₂ e (know_mem.mpr (.inl he))) fun e he hc => ?_
      rcases List.mem_cons.mp he with rfl | he
      · exact h₂ e (know_mem.mpr (.inr ⟨rfl, hc⟩))
      · exact h₃ e he hc

theorem fits_part (hl : Linked W E) {K : DecisionMap} (hK : ∀ e ∈ K, e ∈ E) {e : ID × Decision} (he : e ∈ E)
    (hc : ∀ c ∈ E, isCtor c = true → isCtor e = false ∨ depth c.1 < depth e.1 → c ∈ K) : fitsB W K e = true := by
  have h := hl e he
  obtain ⟨i, d⟩ := e
  cases ht : typeAt W E i with
  | none => simp only [fitsB, ht] at h; cases h
  | some t =>
    simp only [fitsB, ht] at h
    have hi := type_part hE hK (fun c h₁ h₂ h₃ => hc c h₁ h₂ (.inr h₃)) ht
    simp only [fitsB, hi]
    cases d with
    | ctor k a => exact h
    | alias j => exact decide_eq_true (type_part hE hK (fun c h₁ h₂ _ => hc c h₁ h₂ (.inl rfl)) (of_decide_eq_true h))

theorem fit_levels (hl : Linked W E) : ∀ (n d : Nat) {K : DecisionMap}, (∀ e ∈ K, e ∈ E) → d + n = height E →
    (∀ c ∈ E, isCtor c = true → depth c.1 < d → c ∈ K) →
    BindsFit W K ((List.range' d n).flatMap (level E) ++ E.filter fun e => !isCtor e)
  | 0, d, K, hK, hn, hc => by
    have h := fit_list hE (W := W) (E.filter fun e => !isCtor e) (K := K) (rest := []) (fun e he => (List.mem_filter.mp he).1) hK
      (fun e he => fits_part hE hl hK (List.mem_filter.mp he).1 fun c h₁ h₂ _ => hc c h₁ h₂ (by have := depth_height h₁; omega))
      fun _ _ _ _ => trivial
    rw [List.append_nil] at h; exact h
  | n + 1, d, K, hK, hn, hc => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc]
    refine fit_list hE (level E d) (fun e he => (mem_level.mp he).1) hK (fun e he => ?_) fun K' h₁ h₂ h₃ =>
      fit_levels hl n (d + 1) h₁ (by omega) fun c h h' hd => ?_
    · obtain ⟨he, hk, hd⟩ := mem_level.mp he
      refine fits_part hE hl hK he fun c h₁ h₂ h₃ => hc c h₁ h₂ ?_
      rcases h₃ with h₃ | h₃
      · rw [hk] at h₃; cases h₃
      · exact hd ▸ h₃
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | hd
      · exact h₂ c (hc c h h' hd)
      · exact h₃ c (mem_level.mpr ⟨h, h', hd⟩) h'

end Order

/-- **In this order every entry fits when it is posted.** -/
theorem posts_fit {W : REP51.World} {E : DecisionMap} (h : Fits W E) : BindsFit W [] (posts E) :=
  fit_levels h.1 h.2 _ 0 (fun _ h => nomatch h) (Nat.zero_add _) fun _ _ _ h => absurd h (Nat.not_lt_zero _)

/-! ## Two paths as one -/

/-- **The path of the assignments that are in both**, if there are any. The work is done by the runtime's `addBinds`. -/
def meet (B E : DecisionMap) : Option DecisionMap := B.addBinds (posts E)

section Meet

variable {W : REP51.World}

theorem binds_ws : ∀ (bs : Binds) {K D : DecisionMap}, D.WellScoped → Linked W D → Holds K D → BindsFit W K bs → BindsWS' D bs
  | [], _, _, _, _, _, _ => trivial
  | b :: bs, K, D, hD, hl, hK, hb => by
    have hok := known_ok hl hK hb.1
    refine ⟨hok, fun D₁ h₁ => ?_⟩
    have hD₁ := (step_spec hD hok).ws D₁ h₁
    have hK₁ : Holds K D₁ := fun i k a h => decision_extends hD hD₁ (Extends.sub (addBind_extends h₁)) (hK i k a h)
    refine binds_ws bs hD₁ (addBind_type hl hK hb.1 h₁) ?_ hb.2
    obtain ⟨i, d⟩ := b
    cases d with
    | alias j => exact hK₁
    | ctor k a => exact holds_cons hK₁ (addBind_ctor_decides hD hok.1 h₁)

theorem nothing_held {D : DecisionMap} : Holds [] D := fun _ _ _ h => nomatch h

/-- A path that the runtime could have: well-scoped, and of the types. -/
def Good (W : REP51.World) (B : DecisionMap) : Prop := B.WellScoped ∧ Linked W B

theorem good_nil : Good W [] := ⟨wellScoped_nil, fun _ h => nomatch h⟩

theorem Good.fits {B : DecisionMap} (h : Good W B) : Fits W B := ⟨h.1.nodup, h.2⟩

variable {B E : DecisionMap} (hB : Good W B) (hE : Fits W E)
include hB hE

theorem meet_ws : BindsWS' B (posts E) := binds_ws (posts E) hB.1 hB.2 nothing_held (posts_fit hE)

theorem meet_good {M : DecisionMap} (h : meet B E = some M) : Good W M := by
  have := addBinds_type (posts E) hB.1 hB.2 nothing_held (posts_fit hE) h
  exact ⟨this.2, this.1⟩

/-- **The joint path has exactly the assignments of both.** -/
theorem meet_sat {M : DecisionMap} (h : meet B E = some M) {σ : Valuation} (hc : Coherent σ) :
    satB σ M = (satB σ B && satB σ E) := by
  have := (addBinds_sat_iff hB.1 (meet_ws hB hE) h hc).trans (and_congr_right fun _ => posts_sat)
  rw [Bool.eq_iff_iff, Bool.and_eq_true, satB_iff, satB_iff, satB_iff]; exact this

/-- **If there is none, they have no assignment in common.** -/
theorem meet_none (h : meet B E = none) {σ : Valuation} (hc : Coherent σ) : (satB σ B && satB σ E) = false :=
  Bool.eq_false_iff.mpr fun hs => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨M, hM⟩ := (addBinds_spec _ B hB.1 (meet_ws hB hE)).2 σ hc
      ((satB_iff _ _).mp h₁) (posts_sat.mpr ((satB_iff _ _).mp h₂))
    exact nomatch h.symm.trans hM

end Meet

/-! ## The numbers -/

/-- **The assignments that are in `B` and in every path of a list**, as a product over what is unread at the end. -/
def inAll (W : REP51.World) (B : DecisionMap) : List DecisionMap → Nat
  | [] => REP51.size W B
  | E :: L => match meet B E with
    | none => 0
    | some M => inAll W M L

/-- The assignments of one path. -/
def alone (W : REP51.World) (D : DecisionMap) : Nat := inAll W [] [D]

/-- **The assignments that two paths have in common.** -/
def common (W : REP51.World) (D E : DecisionMap) : Nat := inAll W [] [D, E]

/-- **The assignments that are in `B` and in at least one path of a list.** The parts that the first path shares with the others
are taken off, and only paths that agree with it are looked at there. -/
def cover (W : REP51.World) (B : DecisionMap) : List DecisionMap → Nat
  | [] => 0
  | E :: L => match meet B E with
    | none => cover W B L
    | some M => REP51.size W M + cover W B L - cover W M L

/-- The number of assignments with a property. This walks over all of them, and only the theorems and the tests use it. -/
def points (W : REP51.World) (p : Point W → Bool) : Nat := (REP41.all (record W)).countP p

/-- An assignment is in a path. -/
abbrev on {W : REP51.World} (D : DecisionMap) (x : Point W) : Bool := satB (val (assign x)) D

section Numbers

variable {W : REP51.World} (hW : (W.map Prod.fst).Nodup)

theorem points_congr {p q : Point W → Bool} (h : ∀ x, p x = q x) : points W p = points W q := congrArg (points W) (funext h)

theorem points_none {p : Point W → Bool} (h : ∀ x, p x = false) : points W p = 0 :=
  countP_zero fun x _ hx => by rw [h x] at hx; cases hx

include hW

theorem size_points {B : DecisionMap} (hB : Good W B) : REP51.size W B = points W (on B) := (region_size hW hB.1 hB.2).symm

theorem inAll_points : ∀ (L : List DecisionMap) {B : DecisionMap}, Good W B → (∀ E ∈ L, Fits W E) →
    inAll W B L = points W fun x => on B x && L.all (on · x)
  | [], B, hB, _ => (size_points hW hB).trans (points_congr fun x => (Bool.and_true _).symm)
  | E :: L, B, hB, hL => by
    have hE := hL E List.mem_cons_self
    simp only [inAll]
    cases h : meet B E with
    | none =>
      refine (points_none fun x => ?_).symm
      rw [List.all_cons, ← Bool.and_assoc, meet_none hB hE h (val_coherent _), Bool.false_and]
    | some M =>
      refine (inAll_points L (meet_good hB hE h) fun E h => hL E (List.mem_cons_of_mem _ h)).trans (points_congr fun x => ?_)
      rw [List.all_cons, ← Bool.and_assoc, ← meet_sat hB hE h (val_coherent _)]

theorem alone_points {D : DecisionMap} (hD : Fits W D) : alone W D = points W (on D) :=
  (inAll_points hW [D] good_nil fun _ h => List.mem_singleton.mp h ▸ hD).trans (points_congr fun _ => Bool.and_true _)

/-- **`common` counts the assignments that satisfy both paths.** -/
theorem common_points {D E : DecisionMap} (hD : Fits W D) (hE : Fits W E) :
    common W D E = points W fun x => on D x && on E x :=
  (inAll_points hW [D, E] good_nil fun _ h => (List.mem_cons.mp h).elim (· ▸ hD) fun h => List.mem_singleton.mp h ▸ hE).trans
    (points_congr fun x => congrArg (on D x && ·) (Bool.and_true _))

/-- For a path of the runtime it is the known product. -/
theorem alone_size {D : DecisionMap} (hD : Good W D) : alone W D = REP51.size W D :=
  (alone_points hW hD.fits).trans (size_points hW hD).symm

/-- **`cover` counts the assignments that satisfy at least one path**, for any list. -/
theorem cover_in : ∀ (L : List DecisionMap) {B : DecisionMap}, Good W B → (∀ E ∈ L, Fits W E) →
    cover W B L = points W fun x => on B x && L.any (on · x)
  | [], _, _, _ => (points_none fun _ => Bool.and_false _).symm
  | E :: L, B, hB, hL => by
    have hE := hL E List.mem_cons_self
    have hL' : ∀ E ∈ L, Fits W E := fun E h => hL E (List.mem_cons_of_mem _ h)
    simp only [cover]
    cases h : meet B E with
    | none =>
      refine (cover_in L hB hL').trans (points_congr fun x => ?_)
      rw [List.any_cons, Bool.and_or_distrib_left, meet_none hB hE h (val_coherent _), Bool.false_or]
    | some M =>
      have hM := meet_good hB hE h
      have s := countP_split (fun x : Point W => on B x && on E x) (fun x => on B x && L.any (on · x)) (REP41.all (record W))
      have e₁ : REP51.size W M = points W fun x => on B x && on E x :=
        (size_points hW hM).trans (points_congr fun x => meet_sat hB hE h (val_coherent _))
      have e₂ : cover W M L = points W fun x => (on B x && on E x) && (on B x && L.any (on · x)) :=
        (cover_in L hM hL').trans (points_congr fun x => by
          rw [show on M x = (on B x && on E x) from meet_sat hB hE h (val_coherent _)]
          cases on B x <;> cases on E x <;> rfl)
      have e₃ : points W (fun x => on B x && (E :: L).any (on · x)) =
          points W fun x => (on B x && on E x) || (on B x && L.any (on · x)) :=
        points_congr fun x => by rw [List.any_cons, Bool.and_or_distrib_left]
      dsimp only
      rw [e₁, e₂, e₃, cover_in L hB hL']
      unfold points at s ⊢
      omega

theorem cover_points {L : List DecisionMap} (hL : ∀ E ∈ L, Fits W E) : cover W [] L = points W fun x => L.any (on · x) :=
  cover_in hW L good_nil hL

/-! ## Two lists -/

omit hW in
theorem countP_pairs {α : Type} (p : α → Bool) (l l' : List α) :
    (l.flatMap fun a => l'.map (a, ·)).countP (fun e => p e.1 && p e.2) = l.countP p * l'.countP p := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map, List.countP_cons, Nat.add_mul, Nat.add_comm]
    refine congrArg (l.countP p * l'.countP p + ·) ?_
    cases h : p a with
    | true => rw [ite_eq_left rfl, Nat.one_mul]; exact List.countP_congr fun b _ => by simp only [Function.comp, h, Bool.true_and]
    | false =>
      rw [ite_eq_right Bool.false_ne_true, Nat.zero_mul]
      exact countP_zero fun b _ hb => by simp only [Function.comp, h, Bool.false_and] at hb; cases hb

/-- All paths of a list are disjoint. This is decidable, and no assignment is looked at. -/
def Apart (W : REP51.World) (L : List DecisionMap) : Prop := L.Pairwise fun D E => common W D E = 0

instance (W : REP51.World) (L : List DecisionMap) : Decidable (Apart W L) := inferInstanceAs (Decidable (List.Pairwise _ _))

/-- What all pairs from two lists have in common, added up. -/
def shared (W : REP51.World) (L L' : List DecisionMap) : Nat :=
  ((L.flatMap fun D => L'.map (D, ·)).map fun e => common W e.1 e.2).sum

theorem apart_one {L : List DecisionMap} (hL : ∀ E ∈ L, Fits W E) (h : Apart W L) (x : Point W) (hx : x ∈ REP41.all (record W)) :
    L.countP (on · x) ≤ 1 := by
  refine countP_le_one (List.Pairwise.imp_of_mem (fun {D E} hD hE h h₁ h₂ => ?_) h)
  rw [common_points hW (hL D hD) (hL E hE)] at h
  have : 0 < points W fun x => on D x && on E x := List.countP_pos_iff.mpr ⟨x, hx, Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩⟩
  omega

/-- **The union of two lists of disjoint paths**: the two sums, less what the pairs have in common. -/
theorem union_two {L L' : List DecisionMap} (hL : ∀ E ∈ L, Fits W E) (hL' : ∀ E ∈ L', Fits W E) (h : Apart W L)
    (h' : Apart W L') :
    cover W [] (L ++ L') + shared W L L' = (L.map (alone W)).sum + (L'.map (alone W)).sum := by
  have sums : ∀ {L : List DecisionMap}, (∀ E ∈ L, Fits W E) →
      (L.map (alone W)).sum = ((REP41.all (record W)).map fun x => L.countP (on · x)).sum := fun {L} hL =>
    (congrArg List.sum (List.map_congr_left fun D hD => alone_points hW (hL D hD))).trans
      (count_swap (fun x D => on D x) (REP41.all (record W)) L)
  have pairs : shared W L L' = ((REP41.all (record W)).map fun x => L.countP (on · x) * L'.countP (on · x)).sum := by
    refine (congrArg List.sum (List.map_congr_left fun e he => ?_)).trans
      ((count_swap (fun (x : Point W) (e : DecisionMap × DecisionMap) => on e.1 x && on e.2 x) (REP41.all (record W)) _).trans
        (congrArg List.sum (List.map_congr_left fun x _ => countP_pairs (on · x) L L')))
    obtain ⟨D, hD, he⟩ := List.mem_flatMap.mp he
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp he
    exact common_points hW (hL D hD) (hL' E hE)
  rw [cover_points hW fun E h => (List.mem_append.mp h).elim (hL E) (hL' E), pairs, sums hL, sums hL', ← sum_add]
  unfold points
  rw [countP_sum, ← sum_add]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have h₁ := apart_one hW hL h x hx
  have h₂ := apart_one hW hL' h' x hx
  have any : ∀ L : List DecisionMap, L.countP (on · x) ≤ 1 → (L.any (on · x)).toNat = L.countP (on · x) := fun L h => by
    cases ha : L.any (on · x) with
    | true =>
      obtain ⟨D, hD, hs⟩ := List.any_eq_true.mp ha
      exact Nat.le_antisymm (List.countP_pos_iff.mpr ⟨D, hD, hs⟩) h
    | false => exact (countP_zero fun D hD hs => List.any_eq_false.mp ha D hD hs).symm
  rw [List.any_append, ← any L h₁, ← any L' h₂]
  cases L.any (on · x) <;> cases L'.any (on · x) <;> rfl

end Numbers

/-! ## Failures -/

section World

variable {W : REP51.World} {P : Refining Ref}

/-- **Paths on which the program never gives a value**, as a set of failures. They may overlap. -/
def failing (L : List DecisionMap) (h : ∀ D ∈ L, ∀ x : Point W, on D x = true → Never W P x) : Dead W P where
  has x := L.any (on · x)
  never _ hx := by obtain ⟨D, hD, hs⟩ := List.any_eq_true.mp hx; exact h D hD _ hs

/-- **The number of these failures, from the paths alone.** -/
theorem mass_failing (hW : (W.map Prod.fst).Nodup) {L : List DecisionMap} (hL : ∀ E ∈ L, Fits W E)
    (h : ∀ D ∈ L, ∀ x : Point W, on D x = true → Never W P x) :
    (failing L h).mass = cover W [] L := (cover_points hW hL).symm

/-- Two lists together are the joined set of step REP114. -/
theorem failing_or {L L' : List DecisionMap} (h : ∀ D ∈ L, ∀ x : Point W, on D x = true → Never W P x)
    (h' : ∀ D ∈ L', ∀ x : Point W, on D x = true → Never W P x) :
    ((failing L h).or (failing L' h')).mass =
      (failing (L ++ L') fun D hD => (List.mem_append.mp hD).elim (h D) (h' D)).mass :=
  points_congr fun _ => (List.any_append (xs := L) (ys := L')).symm

variable (hT : ∀ m, Typed W (P.run m Supply.root))
include hT

/-- Every path of a search has the premise. -/
theorem fits_node {n d : Nat} {D : DecisionMap} (hD : D ∈ levels (P.run n Supply.root) d) : Good W D :=
  ⟨REP28.levels_wellScoped (α := Ref) (hT n).good ⟨d, hD⟩, (hT n).linked d D hD⟩

theorem fits_round {n budget : Nat} {D : DecisionMap} (hD : D ∈ everywhere (round (P.run n Supply.root) budget)) : Good W D :=
  (round_nodes _ budget D hD).elim fun _ h => fits_node hT h

theorem fits_open {n budget : Nat} {D : DecisionMap} (hD : D ∈ openPaths (P.run n Supply.root) budget) : Good W D :=
  fits_round hT ((everywhere_perm _ _).mem_iff.mpr (List.mem_append_right _ hD))

/-- **The failures that a search has closed, with a list of failing paths.** Those that a guard has refused have no path, so the
search's part is counted from the paths that it left open. -/
theorem mass_search_or (n budget : Nat) {L : List DecisionMap} (hL : ∀ E ∈ L, Fits W E)
    (h : ∀ D ∈ L, ∀ x : Point W, on D x = true → Never W P x) :
    ((Dead.search hT n budget).or (failing L h)).mass =
      REP51.size W [] + cover W [] L - cover W [] (openPaths (P.run n Supply.root) budget ++ L) := by
  have hW := (hT 0).nodup
  have hO : ∀ E ∈ openPaths (P.run n Supply.root) budget ++ L, Fits W E := fun E h =>
    (List.mem_append.mp h).elim (fun h => (fits_open hT h).fits) (hL E)
  refine Nat.eq_sub_of_add_eq ?_
  rw [cover_points hW hO, cover_points hW hL, size_all hW]
  show (REP41.all (record W)).countP _ + (REP41.all (record W)).countP _ = _ + (REP41.all (record W)).countP _
  induction REP41.all (record W) with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, List.length_cons]
    have e : ((Dead.search hT n budget).or (failing L h)).has x =
        (!(openPaths (P.run n Supply.root) budget).any (on · x) || L.any (on · x)) := rfl
    rw [e, List.any_append]
    cases (openPaths (P.run n Supply.root) budget).any (on · x) <;> cases L.any (on · x) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false, ite_true, Bool.false_eq_true, ite_false] <;> omega

end World

/-! ## The client -/

section Client

variable {W : REP51.World} {P : Refining Ref} {g : Answer Ref → Bool} {text low : Bool → Nat}

/-- **Step REP114's client with a number for the failures.** Whoever has the number has proved it, so no assignment is visited. -/
def narrow (S : Setting W g P text) (F : Dead W P) (h : Lower text low) (m : Nat) (hm : F.mass = m) : Interval text :=
  if he : low true + low false + m = REP51.size W [] then .exact low (certify S F h (hm ▸ he))
  else .open low (fun v => REP51.size W [] - low (!v) - m) (hm ▸ inside S F h)

/-- It says the same. -/
theorem narrow_eq (S : Setting W g P text) (F : Dead W P) (h : Lower text low) {m : Nat} (hm : F.mass = m) :
    narrow S F h m hm = interval S F h := by cases hm; rfl

end Client

end Cleap.REP123
