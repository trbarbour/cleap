import Cleap.Bridge.REP28Guard
library_module bridge

/-!
# Cleap.Bridge.REP28Runtime: guards that the runtime posts, and the product formula (step REP28)

doc/TASK-LEAN-AFTER-588.md, "REP28". The second half of `Cleap.Bridge.REP28Guard`, whose introduction states the results.
-/

namespace Cleap.REP28

open KicsLean Cleap.REP24

/-! ## Fixing one choice divides a count -/

/-- `p` doesn't look at the choice `c`. -/
def Blind {W : World} (c : ID) (p : Total W → Bool) : Prop :=
  ∀ ρ ρ' : Total W, (∀ i, i ≠ c → ρ.pick W i = ρ'.pick W i) → p ρ = p ρ'

theorem sum_mul {γ : Type} (n : Nat) (f : γ → Nat) : ∀ l : List γ, (l.map fun x => n * f x).sum = n * (l.map f).sum
  | [] => (Nat.mul_zero n).symm
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_mul n f l, Nat.mul_add]

theorem countP_all {i : ID} {m : Nat} {W : World} (p : Total ((i, m) :: W) → Bool) :
    (all ((i, m) :: W)).countP p = ((List.finRange m).map fun k => (all W).countP fun ρ => p (k, ρ)).sum := by
  show List.countP _ (List.flatMap _ _) = _
  rw [List.countP_flatMap]
  exact congrArg List.sum (List.map_congr_left fun k _ => List.countP_map)

/-- The numbers below `n`. -/
def below (n : Nat) : List Nat := (List.finRange n).map Fin.val

theorem below_nodup (n : Nat) : (below n).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange n).imp fun h e => h (Fin.eq_of_val_eq e))

theorem mem_below {n k : Nat} : k ∈ below n ↔ k < n :=
  ⟨fun h => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact i.isLt,
    fun h => List.mem_map.mpr ⟨⟨k, h⟩, List.mem_finRange _, rfl⟩⟩

/-- **Each alternative of `c` has the same number of assignments**, for a condition that doesn't look at `c`. -/
theorem count_pick {c : ID} {n k : Nat} (hk : k < n) : ∀ {W : World}, (W.map Prod.fst).Nodup → (c, n) ∈ W →
    ∀ p : Total W → Bool, Blind c p → n * ((all W).countP fun ρ => p ρ && decide (ρ.pick W c = k)) = (all W).countP p
  | [], _, h, _, _ => nomatch h
  | (i, m) :: W, hW, h, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hW
    rw [countP_all, countP_all]
    rcases List.mem_cons.mp h with h | h
    · cases h
      have same : ∀ k' : Fin n, ((all W).countP fun ρ => p (k', ρ)) = (all W).countP fun ρ => p (⟨k, hk⟩, ρ) := fun k' =>
        List.countP_congr fun ρ _ => by
          rw [hp (k', ρ) (⟨k, hk⟩, ρ) fun j hj => by simp only [Total.pick, ite_eq_right hj]]
      rw [List.map_congr_left fun k' _ => same k', sum_const, List.length_finRange]
      refine congrArg (n * ·) ?_
      have one : ∀ k' : Fin n, ((all W).countP fun ρ => p (k', ρ) && decide (Total.pick ((c, n) :: W) (k', ρ) c = k)) =
          if k = k'.val then (all W).countP fun ρ => p (⟨k, hk⟩, ρ) else 0 := fun k' => by
        simp only [Total.pick, ite_true]
        rw [countP_and, same k']
        by_cases e : k'.val = k
        · rw [ite_eq_left (decide_eq_true e), ite_eq_left e.symm]
        · rw [ite_eq_right fun h' => e (of_decide_eq_true h'), ite_eq_right fun h' => e h'.symm]
      rw [List.map_congr_left fun k' _ => one k']
      have : ((List.finRange n).map fun k' : Fin n => if k = k'.val then (all W).countP fun ρ => p (⟨k, hk⟩, ρ) else 0) =
          (below n).map fun j => if k = j then (all W).countP fun ρ => p (⟨k, hk⟩, ρ) else 0 := by
        unfold below; rw [List.map_map]; rfl
      rw [this]
      exact sum_pick _ k (below_nodup n) (mem_below.mpr hk)
    · have hci : c ≠ i := fun e => hW.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) (a := (c, n)) h)
      rw [← sum_mul]
      refine congrArg List.sum (List.map_congr_left fun k' _ => ?_)
      simp only [Total.pick, ite_eq_right hci]
      refine count_pick hk hW.2 h (fun ρ => p (k', ρ)) fun ρ ρ' e => hp _ _ fun j hj => ?_
      simp only [Total.pick]
      by_cases e' : j = i
      · rw [ite_eq_left e', ite_eq_left e']
      · rw [ite_eq_right e', ite_eq_right e']; exact e j hj

/-- Cases on the alternative of `j`. -/
theorem count_cases {W : World} (hW : (W.map Prod.fst).Nodup) {j : ID} {n : Nat} (hj : (j, n) ∈ W) (p : Total W → Bool) :
    ((below n).map fun k => (all W).countP fun ρ => p ρ && decide (ρ.pick W j = k)).sum = (all W).countP p := by
  rw [count_swap (fun (ρ : Total W) k => p ρ && decide (ρ.pick W j = k)) (all W) (below n), countP_sum]
  refine congrArg List.sum (List.map_congr_left fun ρ _ => ?_)
  rw [countP_sum]
  cases p ρ with
  | false => exact (congrArg List.sum (List.map_congr_left fun _ _ => rfl)).trans (sum_zero _)
  | true =>
    refine (congrArg List.sum (List.map_congr_left fun k _ => ?_)).trans
      (sum_pick 1 (ρ.pick W j) (below_nodup n) (mem_below.mpr (Total.pick_lt hW ρ hj)))
    rw [Bool.true_and]
    by_cases e : ρ.pick W j = k
    · rw [ite_eq_left e, decide_eq_true e]; rfl
    · rw [ite_eq_right e, decide_eq_false e]; rfl

/-- The same if `c` must take the alternative of another choice with as many. -/
theorem count_equal {W : World} (hW : (W.map Prod.fst).Nodup) {c j : ID} {n : Nat} (hc : (c, n) ∈ W) (hj : (j, n) ∈ W)
    (hcj : j ≠ c) (p : Total W → Bool) (hp : Blind c p) :
    n * ((all W).countP fun ρ => p ρ && decide (ρ.pick W c = ρ.pick W j)) = (all W).countP p := by
  rw [← count_cases hW hj, ← count_cases hW hj p, ← sum_mul]
  refine congrArg List.sum (List.map_congr_left fun k hk => ?_)
  rw [← count_pick (mem_below.mp hk) hW hc (fun ρ => p ρ && decide (ρ.pick W j = k)) fun ρ ρ' e => by
    show (p ρ && decide (ρ.pick W j = k)) = (p ρ' && decide (ρ'.pick W j = k))
    rw [hp ρ ρ' e, e j hcj]]
  refine congrArg (n * ·) (List.countP_congr fun ρ _ => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₂.trans h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃.trans h₂.symm⟩, h₂⟩⟩

/-! ## The product formula with equalities -/

/-- A map over a world, with equalities: each entry takes an alternative that its choice has, or makes the choice equal to
another one with the same number of alternatives. -/
def Linked (W : World) (D : DecisionMap) : Prop := ∀ e ∈ D,
  (∃ k n, e.2 = .ctor k 0 ∧ (e.1, n) ∈ W ∧ k < n) ∨ ∃ j n, e.2 = .alias j ∧ (e.1, n) ∈ W ∧ (j, n) ∈ W

/-- The same, computed. -/
def linkedB (W : World) (D : DecisionMap) : Bool := D.all fun e => match e.2 with
  | .ctor k a => Nat.beq a 0 && W.any fun w => w.1 == e.1 && decide (k < w.2)
  | .alias j => W.any fun w => w.1 == e.1 && W.any fun w' => w'.1 == j && Nat.beq w'.2 w.2

theorem linked_of_linkedB {W : World} {D : DecisionMap} (h : linkedB W D = true) : Linked W D := by
  rintro ⟨i, d⟩ he
  have h := List.all_eq_true.mp h _ he
  cases d with
  | ctor k a =>
    dsimp only at h
    rw [Bool.and_eq_true] at h
    obtain ⟨⟨j, n⟩, hw, h'⟩ := List.any_eq_true.mp h.2
    rw [Bool.and_eq_true] at h'
    obtain rfl := eq_of_beq h'.1
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    exact .inl ⟨k, n, rfl, hw, of_decide_eq_true h'.2⟩
  | alias j =>
    obtain ⟨⟨i', n⟩, hw, h'⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at h'
    obtain ⟨⟨j', n'⟩, hw', h''⟩ := List.any_eq_true.mp h'.2
    rw [Bool.and_eq_true] at h''
    obtain rfl := eq_of_beq h'.1
    obtain rfl := eq_of_beq h''.1
    obtain rfl := Nat.eq_of_beq_eq_true h''.2
    exact .inr ⟨j', n', rfl, hw, hw'⟩

theorem isSome_iff {D : DecisionMap} {i : ID} : (D.lookup i).isSome = true ↔ i ∈ D.map Prod.fst := by
  constructor
  · intro h
    cases hl : D.lookup i with
    | none => rw [hl] at h; cases h
    | some d => exact List.mem_map_of_mem (f := Prod.fst) (a := (i, d)) (DecisionMap.lookup_mem hl)
  · intro h
    cases hl : D.lookup i with
    | none =>
      obtain ⟨⟨j, d⟩, hm, rfl⟩ := List.mem_map.mp h
      exact (DecisionMap.lookup_none hl hm).elim
    | some => rfl

/-- An entry for `c` divides the share by the alternatives of `c`, whatever the entry says. -/
theorem share_entry {c : ID} {n : Nat} {D E : DecisionMap} (h₁ : c ∈ D.map Prod.fst) (h₂ : ¬ c ∈ E.map Prod.fst)
    (hs : ∀ i, i ≠ c → (i ∈ D.map Prod.fst ↔ i ∈ E.map Prod.fst)) :
    ∀ {W : World}, (W.map Prod.fst).Nodup → (c, n) ∈ W → n * share W D = share W E
  | [], _, h => nomatch h
  | (i, m) :: W, hW, h => by
    rw [List.map_cons, List.nodup_cons] at hW
    have same : ∀ j, j ≠ c → (D.lookup j).isSome = (E.lookup j).isSome := fun j hj => by
      rw [Bool.eq_iff_iff, isSome_iff, isSome_iff, hs j hj]
    simp only [share]
    rcases List.mem_cons.mp h with h | h
    · cases h
      rw [isSome_iff.mpr h₁, ite_eq_left rfl, Nat.one_mul, ite_eq_right fun h => h₂ (isSome_iff.mp h)]
      refine congrArg (n * ·) ?_
      have : ∀ {V : World}, ¬ c ∈ V.map Prod.fst → share V D = share V E := by
        intro V hV
        induction V with
        | nil => rfl
        | cons e V ih =>
          rw [List.map_cons, List.mem_cons] at hV
          simp only [share]
          rw [same e.1 fun h => hV (.inl h.symm), ih fun h => hV (.inr h)]
      exact this hW.1
    · have hic : i ≠ c := fun e => hW.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) (a := (c, n)) h)
      rw [same i hic, Nat.mul_left_comm, share_entry h₁ h₂ hs hW.2 h]

theorem pick_eq_iff {W : World} (ρ : Total W) (i j : ID) :
    (Decision.alias j).holds ρ.val i = true ↔ ρ.pick W i = ρ.pick W j := by
  rw [Decision.holds_alias_iff]
  exact ⟨fun h => (GTerm.app.inj h).1, fun h => congrArg (GTerm.app · []) h⟩

/-- An entry with the greatest rank. -/
theorem exists_top (r : ID → Nat) : ∀ (e : ID × Decision) (D : DecisionMap), ∃ x ∈ e :: D, ∀ y ∈ e :: D, r y.1 ≤ r x.1
  | e, [] => ⟨e, List.mem_cons_self, fun y hy => by cases List.mem_singleton.mp hy; exact Nat.le_refl _⟩
  | e, e' :: D => by
    obtain ⟨x, hx, h⟩ := exists_top r e' D
    rcases Nat.le_total (r e.1) (r x.1) with h' | h'
    · exact ⟨x, List.mem_cons_of_mem _ hx, fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ h') (h y)⟩
    · exact ⟨e, List.mem_cons_self, fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ Nat.le_refl _)
        fun hy => Nat.le_trans (h y hy) h'⟩

/-- **A path's completions are still a product**: the alternatives of the choices without an entry. A decision and an equality
each make one entry. -/
theorem region_share {W : World} (hW : (W.map Prod.fst).Nodup) (hp : ∀ e ∈ W, 0 < e.2) {D : DecisionMap}
    (hD : D.WellScoped) (hl : Linked W D) : region W D = share W D := by
  obtain ⟨r, hr, _⟩ := hD.acyclic
  have go : ∀ (m : Nat) (D : DecisionMap), D.length = m → (D.map Prod.fst).Nodup → Linked W D →
      (∀ i j, (i, Decision.alias j) ∈ D → r j < r i) → region W D = share W D := by
    intro m
    induction m with
    | zero =>
      intro D hm _ _ _
      cases List.eq_nil_of_length_eq_zero hm
      show (all W).countP (fun _ => true) = _
      rw [show (all W).countP (fun _ => true) = (all W).length from congrFun List.countP_true _, all_length]
      have : ∀ V : World, size V = share V [] := fun V => by
        induction V with
        | nil => rfl
        | cons e V ih => simp only [size, share, ih]; rfl
      exact this W
    | succ m ih =>
      intro D hm hn hl hr
      cases D with
      | nil => cases hm
      | cons e₀ D₀ =>
      obtain ⟨⟨c, d⟩, hc, top⟩ := exists_top r e₀ D₀
      generalize hDe : e₀ :: D₀ = D at hc top hm hn hl hr
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      have hsub : ∀ e ∈ l₁ ++ l₂, e ∈ l₁ ++ (c, d) :: l₂ := fun e he =>
        (List.mem_append.mp he).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
      have hperm : (l₁ ++ (c, d) :: l₂).Perm ((c, d) :: (l₁ ++ l₂)) := List.perm_middle
      have hn' := (hperm.map Prod.fst).nodup_iff.mp hn
      rw [List.map_cons, List.nodup_cons] at hn'
      have hE := ih (l₁ ++ l₂) (by have := hperm.length_eq; rw [hm, List.length_cons] at this; exact (Nat.succ.inj this).symm)
        hn'.2 (fun e he => hl e (hsub e he)) fun i j h => hr i j (hsub _ h)
      -- No other entry looks at `c`.
      have blind : Blind (W := W) c fun ρ => satB ρ.val (l₁ ++ l₂) := by
        intro ρ ρ' h
        have one : ∀ ρ ρ' : Total W, (∀ i, i ≠ c → ρ.pick W i = ρ'.pick W i) → satB ρ.val (l₁ ++ l₂) = true →
            satB ρ'.val (l₁ ++ l₂) = true := by
          intro ρ ρ' h hs
          rw [satB_iff] at hs ⊢
          rintro ⟨i, d'⟩ he
          have hi : i ≠ c := fun e => hn'.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) (a := (i, d')) he)
          have hs := hs _ he
          rcases hl _ (hsub _ he) with ⟨k, n, e, _⟩ | ⟨j, n, e, _⟩
          · dsimp only at e hs ⊢
            subst e
            rw [Total.holds_iff] at hs ⊢
            rw [← h i hi, hs]
          · dsimp only at e hs ⊢
            subst e
            have hj : j ≠ c := fun e => by
              subst e
              exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hr i j (hsub _ he)) (top _ (hsub _ he)))
            rw [pick_eq_iff] at hs ⊢
            rw [← h i hi, ← h j hj, hs]
        exact Bool.eq_iff_iff.mpr ⟨one ρ ρ' h, one ρ' ρ fun i hi => (h i hi).symm⟩
      have hsat : ∀ ρ : Total W, satB ρ.val (l₁ ++ (c, d) :: l₂) = true ↔
          satB ρ.val (l₁ ++ l₂) = true ∧ d.holds ρ.val c = true := fun ρ => by
        rw [satB_iff, satB_iff]
        exact ⟨fun h => ⟨fun e he => h e (hsub e he), h _ hc⟩, fun ⟨h, h'⟩ e he =>
          (List.mem_cons.mp (hperm.mem_iff.mp he)).elim (fun e' => e' ▸ h') (h e)⟩
      have shares : ∀ {n}, (c, n) ∈ W → n * share W (l₁ ++ (c, d) :: l₂) = share W (l₁ ++ l₂) := fun hi =>
        share_entry (List.mem_map_of_mem (f := Prod.fst) hc) hn'.1 (fun i hi => by
          rw [(hperm.map Prod.fst).mem_iff, List.map_cons, List.mem_cons]
          exact ⟨fun h => h.resolve_left hi, .inr⟩) hW hi
      rcases hl _ hc with ⟨k, n, e, hi, hk⟩ | ⟨j, n, e, hi, hj⟩
      · dsimp only at e hi
        subst e
        refine Nat.eq_of_mul_eq_mul_left (hp _ hi) ?_
        show n * _ = n * _
        rw [shares hi, ← hE, ← show _ = region W (l₁ ++ l₂) from count_pick hk hW hi _ blind]
        refine congrArg (n * ·) (List.countP_congr fun ρ _ => ?_)
        rw [hsat, Bool.and_eq_true, Total.holds_iff, decide_eq_true_iff]
      · dsimp only at e hi
        subst e
        have hjc : j ≠ c := fun e => by subst e; exact Nat.lt_irrefl _ (hr _ _ hc)
        refine Nat.eq_of_mul_eq_mul_left (hp _ hi) ?_
        show n * _ = n * _
        rw [shares hi, ← hE, ← show _ = region W (l₁ ++ l₂) from count_equal hW hi hj hjc _ blind]
        refine congrArg (n * ·) (List.countP_congr fun ρ _ => ?_)
        rw [hsat, Bool.and_eq_true, pick_eq_iff, decide_eq_true_iff]
  exact go _ D rfl hD.nodup hl hr

/-! ## The runtime's search -/

section Tree

variable {α : Type} [Normalize α]

/-- A check of every node of a tree that ends above depth `m`. -/
def treeB (ok : DecisionMap → Bool) (t : α) : Nat → List DecisionMap → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | m + 1, l => l.all ok && treeB ok t m (l.flatMap (kids t))

theorem tree_of_treeB {ok : DecisionMap → Bool} {t : α} : ∀ (m d : Nat), treeB ok t m (levels t d) = true →
    ∀ e, ∀ D ∈ levels t (d + e), ok D = true := by
  have empty : ∀ {d}, levels t d = [] → ∀ e, levels t (d + e) = [] := fun {d} hd e => by
    induction e with
    | zero => exact hd
    | succ e ih => show (levels t (d + e)).flatMap (kids t) = []; rw [ih]; rfl
  intro m
  induction m with
  | zero =>
    intro d h e D hD
    cases hl : levels t d with
    | nil => rw [empty hl e] at hD; cases hD
    | cons => rw [hl] at h; cases h
  | succ m ih =>
    intro d h e D hD
    cases hl : levels t d with
    | nil => rw [empty hl e] at hD; cases hD
    | cons E l =>
      have h' : (levels t d).all ok = true ∧ treeB ok t m (levels t (d + 1)) = true := by
        rw [hl] at h
        simp only [treeB, Bool.and_eq_true] at h
        rw [show levels t (d + 1) = (levels t d).flatMap (kids t) from rfl, hl]
        exact h
      cases e with
      | zero => exact List.all_eq_true.mp h'.1 D hD
      | succ e => exact ih (d + 1) h'.2 e D (by rw [Nat.succ_add]; exact hD)

/-- Every map that the search of `t` can build is linked: its entries are decisions and equalities of the world's choices.
The program may post guards. -/
def LinkedTree (W : World) (t : α) : Prop := ∀ d, ∀ D ∈ levels t d, Linked W D

/-- **A computed check of `LinkedTree`** for a tree that ends above depth `m`. -/
theorem linkedTree_of_treeB {W : World} {t : α} {m : Nat} (h : treeB (linkedB W) t m [[]] = true) : LinkedTree W t :=
  fun d D hD => linked_of_linkedB (tree_of_treeB m 0 h d D (by rw [Nat.zero_add]; exact hD))

/-- **If the guard comes first**, the paths of a round hold exactly the assignments that satisfy it. `D'` is the map that the
guard posts at the root, and below it the program asks only for choices of the world. -/
theorem guard_first [OpenSteps α] {W : World} (hW : (W.map Prod.fst).Nodup) {t : α} {i : ID} {D' : DecisionMap}
    (h : Normalize.probe [] t = .assume i D') (hA : ∀ d, ∀ D ∈ levels t (d + 1), Asks W (Normalize.probe D t))
    (budget : Nat) (ρ : Total W) :
    (everywhere (round t (budget + 1))).countP (satB ρ.val) = (satB ρ.val D').toNat := by
  have hk : kids t [] = [D'] := by unfold kids; rw [h]; rfl
  have step : round t (budget + 1) = tour t budget [] [D'] .empty := by
    unfold round
    simp only [tour]
    rw [hk, h]; rfl
  rw [step]
  refine (tour_keeps t (fun l q => (∀ D ∈ q, ∃ d, D ∈ levels t (d + 1)) ∧
      (l.maps ++ q).countP (satB ρ.val) = (satB ρ.val D').toNat) (fun l D rest hJ => ?_) budget [] [D'] .empty ?_).2
  · obtain ⟨hq, hc⟩ := hJ
    obtain ⟨d, hd⟩ := hq D List.mem_cons_self
    refine ⟨fun E hE => (List.mem_append.mp hE).elim (fun hE => hq E (List.mem_cons_of_mem _ hE)) fun hE =>
      ⟨d + 1, List.mem_flatMap.mpr ⟨D, hd, hE⟩⟩, ?_⟩
    by_cases he : Ends (Normalize.probe D t)
    · rw [kids_of_ends he, List.append_nil, ← hc]
      exact (((file_maps_of_ends l D he).append_right rest).trans List.perm_middle.symm).countP_eq _
    · rw [file_of_not_ends l D he, List.countP_append, List.countP_append, kids_count hW (hA d D hd) he ρ, ← hc,
        List.countP_append, List.countP_cons]
      have : (satB ρ.val D).toNat = if satB ρ.val D = true then 1 else 0 := by cases satB ρ.val D <;> rfl
      rw [this]
  · refine ⟨fun D hD => ⟨0, ?_⟩, ?_⟩
    · rw [List.nil_append] at hD
      cases List.mem_singleton.mp hD
      show D' ∈ [[]].flatMap (kids t)
      rw [List.flatMap_cons, hk]; exact List.mem_cons_self
    · show List.countP _ [D'] = _
      rw [List.countP_cons, List.countP_nil]
      cases satB ρ.val D' <;> rfl

variable {β : Type} [DecidableEq β] [NonDet α] [Semantics α β] [Simulates α β] [OpenSteps α] {W : World}
  (hW : (W.map Prod.fst).Nodup) (hp : ∀ e ∈ W, 0 < e.2) {t : α} (hG : Simulates.Good [] t)

omit [OpenSteps α] [DecidableEq β] in
include hW hp hG in
/-- The regions of a round's maps are given by the product formula, guards included. -/
theorem round_region (hL : LinkedTree W t) (budget : Nat) :
    ∀ D ∈ everywhere (round t budget), region W D = share W D := fun D hD =>
  have h := round_nodes t budget D hD
  region_share hW hp (levels_wellScoped hG h) (h.elim fun d hd => hL d D hd)

omit hG in
include hW hp in
/-- **REP24's count, for programs that post guards**: if the node budget sufficed, the shares of the answers with the value `v`
add up to the assignments under which the program means `v`. The shares are the same products as before. -/
theorem searchAt_guarded {P : Program α} {n budget : Nat} (hL : LinkedTree W (P n Supply.root))
    (hG : Simulates.Good [] (P n Supply.root)) (hq : (searchAt P n budget).flags.budgetCut = false)
    {g : Answer α → β} (hg : Reads g (searchAt P n budget).answers) (v : β) :
    valued W (P n Supply.root) v = shares W (occurrences g v (searchAt P n budget).answers) := by
  rw [← valuedIf_always, searchAt_part always v hG hq hg]
  unfold partsOf parts shares
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  have ha := (List.mem_filter.mp ha).1
  rw [(searchAt_round P n budget).1] at ha
  exact (part_always W a.map).trans (round_region hW hp hG hL budget a.map
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mp ha)))))

end Tree

/-! ## What a posted guard means, and what can't be posted -/

/-- The assignments that satisfy a list of bindings. -/
def holdsAll (W : World) (bs : Binds) : Total W → Bool := fun ρ => satB ρ.val bs

/-- **The map that the runtime posts for a guard holds exactly the assignments that satisfy the guard.** -/
theorem posted {W : World} {bs : Binds} (hbs : DecisionMap.BindsWS' [] bs) {D' : DecisionMap}
    (h : DecisionMap.addBinds [] bs = some D') : region W D' = satisfying W (holdsAll W bs) :=
  List.countP_congr fun ρ _ => by
    unfold holdsAll
    rw [satB_iff, satB_iff, DecisionMap.addBinds_sat_iff DecisionMap.wellScoped_nil hbs h ρ.coherent]
    exact ⟨And.right, fun h => ⟨fun _ h => (nomatch h), h⟩⟩

/-- **A posted guard counts as the same guard beside the program.** -/
theorem valued_guard (W : World) (g : ID) (bs : Binds) (t : KicsLean.Bool.L) (v : Bool) :
    valued W (KicsLean.Bool.L.guard g (.bind bs) t) v = valuedIf W (holdsAll W bs) t v :=
  List.countP_congr fun ρ _ => by
    have : (Constraint.bind bs).holds ρ.val = satB ρ.val bs := by
      rw [Bool.eq_iff_iff, Constraint.holds_bind_iff, satB_iff]
    show decide ((Constraint.bind bs).gate ρ.val (KicsLean.Bool.L.sem ρ.val t) = .value v) = true ↔
      (satB ρ.val bs && decide (KicsLean.Bool.L.sem ρ.val t = .value v)) = true
    rw [Constraint.gate_bind, this]
    cases satB ρ.val bs with
    | true => rw [ite_eq_left rfl, Bool.true_and]
    | false => rw [ite_eq_right Bool.false_ne_true, Bool.false_and, decide_eq_false fun h => nomatch h]

/-- **Bindings are closed under pointwise operations** `f` with `f k k = k`, such as the minimum: if two assignments satisfy a
list of bindings, so does the one that `f` makes of them. -/
theorem meet_sat {W : World} (f : Nat → Nat → Nat) (hf : ∀ k, f k k = k) {ρ ρ' ρ'' : Total W}
    (h : ∀ i, ρ''.pick W i = f (ρ.pick W i) (ρ'.pick W i)) {bs : Binds} (h₁ : holdsAll W bs ρ = true)
    (h₂ : holdsAll W bs ρ' = true) : holdsAll W bs ρ'' = true := by
  unfold holdsAll at *
  rw [satB_iff] at *
  rintro ⟨i, d⟩ he
  have h₁ := h₁ _ he
  have h₂ := h₂ _ he
  cases d with
  | alias j =>
    rw [pick_eq_iff] at *
    rw [h, h, h₁, h₂]
  | ctor k a =>
    obtain ⟨as, e, ha⟩ := Decision.holds_ctor_iff.mp h₁
    obtain ⟨_, rfl⟩ := GTerm.app.inj e
    obtain rfl : 0 = a := ha
    rw [Total.holds_iff] at h₁ h₂
    refine (Total.holds_iff ρ'' i k).mpr ?_
    rw [h, h₁, h₂, hf]

end Cleap.REP28
