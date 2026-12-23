import Cleap.Bridge.V21Occ
import Cleap.Bridge.V23Term

/-!
# Cleap.Bridge.V23Rec: the obligation behind refusal G3, from the term (step V23.2)

doc/TASK-V23.md W4, W6, H2 to H4. `IsUnitG G M o e` says that the level `G` is the recursion on a list
whose `cons` step is the value of the term `e` (S4), and whose other arms are the class's. Everything
here is proved for **every** term `e`, so a class needs no adequacy proof of its own.

* `Inv`: the invocations of the step in a recursion on a list, each with its history: the runs taken
  into the recursion and the alternatives of the list. `Made`: the executions they make.
* `Sep`: two histories separate at the first place where they differ, by alternatives of one choice or
  by arms of one selection. Two that don't separate can lie in one execution.
* **S2** (`Made.disjoint`): two executions in histories that don't separate, neither inside the other,
  have disjoint supplies, for every fuel, supply, predicate and list.
* **S3** (`covers`): the recursion depends on its predicate only at the executions made.
* **The obligation** (`Obl`): S1 to S4 for one unit, named by its levels, its matcher, its operations
  and its term. `obl_of` makes it from the unit's equations and the check.
* **The bridge** (`filterTerm_inv`): for a unit whose term is `List.filter`'s, V20's `G3Inv`, with the
  adequacy from S3. V21's `G3Obl` follows from it (`Cleap.Bridge.V23Fixtures`).
-/

namespace Cleap.Bridge.V23Rec

open KicsLean (ID Supply NonDet)
open Cleap.Bridge.V20Filter
open Cleap.Bridge.V21Occ (Ops Disjoint disjoint_sites)
open Cleap.Bridge.V23Term

local notation "BL" => _root_.Bool.L
local notation "LL" => _root_.List.L

variable {α : Type}

/-! ## The unit -/

/-- The calls of a step at supply `s` on `cons h t`: `R` is the recursion on the tail, by supply. -/
def algF (R : Supply → LL α) (M : (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : Ops (LL α))
    (p : Pred α) (h : α) (s : Supply) : Alg BL (LL α) where
  call d := R (Cleap.Supply.site d s)
  ask d := p (Cleap.Supply.site d s) h
  sel v x y := M (fun _ => x) (fun _ => y) v
  f0 := o.f0
  f1 := o.f1
  f2 := o.f2

variable [NonDet α]

/-- **The defining equations of a level whose `cons` step is the term `e`** (S4 is `cons`). -/
structure IsUnitG (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : α → Ops (LL α))
    (e : Tm [] [] .list) : Prop where
  nil : ∀ k n s p, G k n s p .nil = .nil
  cons : ∀ k n s p h t, G k n s p (.cons h t) =
    den (algF (fun s' => G k n s' p t) (M n) (o h) p h s) .nil .nil e
  choice : ∀ k n s p i ars alts,
    G k n s p (.choice i ars alts) = NonDet.choice i ars fun j => G k n s p (alts j)
  fail : ∀ k n s p, G k n s p .fail = NonDet.fail
  hole : ∀ k n s p i, G k n s p (.hole i) = _root_.List.L.narrow i (k s p)
  guard : ∀ k n s p g c x, G k n s p (.guard g c x) = NonDet.guard g c (G k n s p x)
  cut : ∀ k n s p, G k n s p .cut = NonDet.cut

/-! ## The invocations, with their histories -/

/-- Arm `b` is selected by `v` on some decision path (from the scrutinee alone, H2 of step V20). -/
def Sels (n : Nat) (v : BL) (b : Bool) : Prop := ∃ π, SelectsB n v π b

/-- One step of a history: an execution of the recursion's call, or an alternative of the list. A
narrowed hole takes alternative `1`. -/
inductive Step | run (r : Run) | alt (j : Nat) deriving DecidableEq, Repr

/-- The executions the step makes at an invocation. -/
def Exec (L : Nat → Supply → Pred α → LL α → LL α) (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α)
    (o : α → Ops (LL α)) (e : Tm [] [] .list) (p : Pred α) (n : Nat) (s : Supply) (h : α) (t : LL α)
    (r : Run) : Prop :=
  e.Live (algF (fun s' => L n s' p t) (M n) (o h) p h s) (Sels n) r

/-- **The invocations of the step** (`Inv … n s x Q m s' h t`): the recursion at fuel `n`, supply `s`,
on `x` invokes the step at fuel `m`, supply `s'`, on `cons h t`, with history `Q`, outermost first. -/
inductive Inv (L : Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : α → Ops (LL α)) (e : Tm [] [] .list)
    (p : Pred α) : Nat → Supply → LL α → List Step → Nat → Supply → α → LL α → Prop
  | here {n : Nat} {s : Supply} {h : α} {t : LL α} : Inv L M o e p n s (.cons h t) [] n s h t
  | deeper {n : Nat} {s : Supply} {h : α} {t : LL α} {r : Run} {Q : List Step} {m : Nat}
      {s' : Supply} {h' : α} {t' : LL α} :
      Exec L M o e p n s h t r → r.isRec = true →
      Inv L M o e p n (Cleap.Supply.site r.site s) t Q m s' h' t' →
      Inv L M o e p n s (.cons h t) (.run r :: Q) m s' h' t'
  | alt {n : Nat} {s : Supply} {i : ID} {ars : List Nat} {alts : Nat → LL α} {j : Nat}
      {Q : List Step} {m : Nat} {s' : Supply} {h : α} {t : LL α} :
      Inv L M o e p n s (alts j) Q m s' h t →
      Inv L M o e p n s (.choice i ars alts) (.alt j :: Q) m s' h t
  | guard {n : Nat} {s : Supply} {g : ID} {c : KicsLean.Constraint} {x : LL α} {Q : List Step}
      {m : Nat} {s' : Supply} {h : α} {t : LL α} :
      Inv L M o e p n s x Q m s' h t → Inv L M o e p n s (.guard g c x) Q m s' h t
  | hole {n : Nat} {s : Supply} {i : ID} {Q : List Step} {m : Nat} {s' : Supply} {h : α} {t : LL α} :
      Inv L M o e p n s (.cons (NonDet.hole (.child 0 i)) (NonDet.hole (.child 1 i))) Q m s' h t →
      Inv L M o e p (n + 1) s (.hole i) (.alt 1 :: Q) m s' h t

/-- **The executions of the recursion's and the predicate's calls** (`Made … n s x Q s'`): `Q` ends
with the execution's own run, and `s'` is the supply it is given. -/
def Made (L : Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : α → Ops (LL α)) (e : Tm [] [] .list)
    (p : Pred α) (n : Nat) (s : Supply) (x : LL α) (Q : List Step) (s' : Supply) : Prop :=
  ∃ Q₀ m s₀ h t r, Inv L M o e p n s x Q₀ m s₀ h t ∧ Exec L M o e p m s₀ h t r ∧
    Q = Q₀ ++ [.run r] ∧ s' = Cleap.Supply.site r.site s₀

/-- **Two histories separate**: where they first differ, by two alternatives of one choice, or by two
runs that a selection sends to different arms. No execution holds both. -/
def Sep : List Step → List Step → Bool
  | .run r :: Q, .run r' :: Q' => if r = r' then Sep Q Q' else r.apart r'
  | .alt j :: Q, .alt j' :: Q' => if j = j' then Sep Q Q' else true
  | _, _ => false

variable {L : Nat → Supply → Pred α → LL α → LL α}
  {G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α}
  {M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α}
  {MG : (BL → LL α) → Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α}
  {o : α → Ops (LL α)} {e : Tm [] [] .list} {p : Pred α}

/-! ## S2 -/

/-- An invocation's supply lies below the recursion's. -/
theorem Inv.supply {n : Nat} {s : Supply} {x : LL α} {Q : List Step} {m : Nat} {s' : Supply} {h : α}
    {t : LL α} (i : Inv L M o e p n s x Q m s' h t) : ∃ w : List Nat, s' = w ++ s := by
  induction i with
  | here => exact ⟨[], rfl⟩
  | @deeper _ _ _ _ r _ _ _ _ _ _ _ _ ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨w ++ [r.site], by simp [Cleap.Supply.site]⟩
  | alt _ ih | guard _ ih | hole _ ih => exact ih

omit [NonDet α] in
/-- Two different executions of one invocation that nothing separates have two sites. -/
theorem site_ne (he : e.once = true) {n : Nat} {s : Supply} {h : α} {t : LL α} {r r' : Run}
    (hr : Exec L M o e p n s h t r) (hr' : Exec L M o e p n s h t r') (hne : r ≠ r')
    (hs : r.apart r' = false) : r.site ≠ r'.site :=
  fun hd => hne (once_sound he (live_mem hr) (live_mem hr') hs hd)

/-- **S2: independent calls have disjoint supplies.** Two executions in histories that don't
separate, neither inside the other. -/
theorem Made.disjoint (he : e.once = true) {n : Nat} {s : Supply} {x : LL α} {Q₁ Q₂ : List Step}
    {s₁ s₂ : Supply} (h₁ : Made L M o e p n s x Q₁ s₁) (h₂ : Made L M o e p n s x Q₂ s₂)
    (hs : Sep Q₁ Q₂ = false) (h₁₂ : ¬ Q₁ <+: Q₂) (h₂₁ : ¬ Q₂ <+: Q₁) : Disjoint s₁ s₂ := by
  obtain ⟨P₁, m₁, t₁, e₁, l₁, r₁, i₁, x₁, rfl, rfl⟩ := h₁
  obtain ⟨P₂, m₂, t₂, e₂, l₂, r₂, i₂, x₂, rfl, rfl⟩ := h₂
  -- two runs at one invocation, each followed by more
  have two : ∀ {n : Nat} {s : Supply} {h : α} {t : LL α} {r r' : Run} {Q Q' : List Step}
      (w w' : List Nat), Exec L M o e p n s h t r → Exec L M o e p n s h t r' →
      Sep (.run r :: Q) (.run r' :: Q') = false → r ≠ r' →
      Disjoint (w ++ Cleap.Supply.site r.site s) (w' ++ Cleap.Supply.site r'.site s) := by
    intro n s h t r r' Q Q' w w' hr hr' hsep hne
    rw [Sep, ite_eq_right hne] at hsep
    exact disjoint_sites (site_ne he hr hr' hne hsep) w w' s
  induction i₁ generalizing P₂ with
  | here =>
    cases i₂ with
    | here =>
      exact two [] [] x₁ x₂ hs fun h => h₁₂ (h ▸ List.prefix_refl _)
    | @deeper _ _ _ _ r _ _ _ _ _ x _ i₂ =>
      obtain ⟨w, rfl⟩ := i₂.supply
      have := two [] (r₂.site :: w) x₁ x hs fun h => h₁₂ (h ▸ by simp)
      simpa [Cleap.Supply.site] using this
  | @deeper _ _ _ _ r _ _ _ _ _ x _ i₁ ih =>
    cases i₂ with
    | here =>
      obtain ⟨w, rfl⟩ := i₁.supply
      have := two (r₁.site :: w) [] x x₂ hs fun h => h₂₁ (h ▸ by simp)
      simpa [Cleap.Supply.site] using this
    | @deeper _ _ _ _ r' _ _ _ _ _ x' _ i₂ =>
      by_cases hr : r = r'
      · subst hr
        refine ih x₁ _ i₂ ?_ ?_ ?_
        · simpa [Sep] using hs
        · exact fun h => h₁₂ (by simpa using h)
        · exact fun h => h₂₁ (by simpa using h)
      · obtain ⟨w, rfl⟩ := i₁.supply
        obtain ⟨w', rfl⟩ := i₂.supply
        have := two (r₁.site :: w) (r₂.site :: w') x x' hs hr
        simpa [Cleap.Supply.site] using this
  | @alt _ _ _ _ _ j _ _ _ _ _ _ ih => cases i₂ with
    | @alt _ _ _ _ _ j' _ _ _ _ _ i₂ =>
      by_cases hj : j = j'
      · subst hj
        refine ih x₁ _ i₂ ?_ ?_ ?_
        · simpa [Sep] using hs
        · exact fun h => h₁₂ (by simpa using h)
        · exact fun h => h₂₁ (by simpa using h)
      · simp [Sep, hj] at hs
  | guard _ ih => cases i₂ with
    | guard i₂ => exact ih x₁ _ i₂ hs h₁₂ h₂₁
  | hole _ ih => cases i₂ with
    | hole i₂ =>
      refine ih x₁ _ i₂ ?_ ?_ ?_
      · simpa [Sep] using hs
      · exact fun h => h₁₂ (by simpa using h)
      · exact fun h => h₂₁ (by simpa using h)

/-! ## S3 -/

/-- The recursion depends on its predicate only at the executions made, stated for a predicate. -/
def Covers (L : Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : α → Ops (LL α)) (e : Tm [] [] .list)
    (p : Pred α) (n : Nat) (s : Supply) (x : LL α) : Prop :=
  ∀ p' : Pred α, (∀ Q m s' h t r, Inv L M o e p n s x Q m s' h t → Exec L M o e p m s' h t r →
    r.isRec = false → p (Cleap.Supply.site r.site s') h = p' (Cleap.Supply.site r.site s') h) →
    L n s p x = L n s p' x

omit [NonDet α] in
/-- The matcher depends on its arms only as `Sels` says (H2 of step V20). -/
theorem sel_congr (hM : IsCaseBoolL M MG) (hMG : IsCaseBoolG MG) (n : Nat) (v : BL)
    (x y x' y' : LL α) (hx : Sels n v false → x = x') (hy : Sels n v true → y = y') :
    M n (fun _ => x) (fun _ => y) v = M n (fun _ => x') (fun _ => y') v :=
  caseBoolL_adequate hM hMG n v _ _ _ _ fun π b h => by
    cases b with
    | false => exact hx ⟨π, h⟩
    | true => exact hy ⟨π, h⟩

/-- One fuel level of S3, given the narrowed hole's case. -/
theorem covers_level (hL : IsFilterL L G) (hG : IsUnitG G M o e) (hM : IsCaseBoolL M MG)
    (hMG : IsCaseBoolG MG) (p : Pred α) (n : Nat) (hhole : ∀ s i, Covers L M o e p n s (.hole i)) :
    ∀ (x : LL α) (s : Supply), Covers L M o e p n s x := by
  intro x
  induction x with
  | nil => intro s p' _; rw [filterL_eq hL, hG.nil, filterL_eq hL, hG.nil]
  | cons h t ih =>
    intro s p' hyp
    rw [filterL_eq hL, hG.cons, filterL_eq hL n s p', hG.cons]
    simp only [← filterL_eq hL]
    refine den_congr (A := algF (fun s' => L n s' p t) (M n) (o h) p h s)
      (A' := algF (fun s' => L n s' p' t) (M n) (o h) p' h s) (sl := Sels n) ?_ rfl rfl rfl e
      fun r hr => ?_
    · exact sel_congr hM hMG n
    unfold Agree
    split
    · next hrec =>
      exact ih _ p' fun Q m s' h' t' r' hi hr' => hyp _ m s' h' t' r' (.deeper hr hrec hi) hr'
    · next hrec => exact hyp [] n s h t r .here hr (by simpa using hrec)
  | choice i ars alts ih =>
    intro s p' hyp
    rw [filterL_eq hL, hG.choice, filterL_eq hL n s p', hG.choice]
    congr 1; funext j
    rw [← filterL_eq hL, ← filterL_eq hL]
    exact ih j s p' fun Q m s' h t r hi hr => hyp _ m s' h t r (.alt hi) hr
  | fail => intro s p' _; rw [filterL_eq hL, hG.fail, filterL_eq hL n s p', hG.fail]
  | hole i => exact fun s => hhole s i
  | guard g c x ih =>
    intro s p' hyp
    rw [filterL_eq hL, hG.guard, filterL_eq hL n s p', hG.guard, ← filterL_eq hL, ← filterL_eq hL,
      ih s p' fun Q m s' h t r hi hr => hyp _ m s' h t r (.guard hi) hr]
  | cut => intro s p' _; rw [filterL_eq hL, hG.cut, filterL_eq hL n s p', hG.cut]

/-- **S3 for the recursion**, for every fuel, supply, predicate and list. -/
theorem covers (hL : IsFilterL L G) (hG : IsUnitG G M o e) (hM : IsCaseBoolL M MG)
    (hMG : IsCaseBoolG MG) (p : Pred α) (n : Nat) (s : Supply) (x : LL α) :
    Covers L M o e p n s x := by
  induction n generalizing s x with
  | zero =>
    refine covers_level hL hG hM hMG p 0 (fun s i p' _ => ?_) x s
    rw [filterL_eq hL, hG.hole, filterL_eq hL, hG.hole]; rfl
  | succ n ihn =>
    refine covers_level hL hG hM hMG p (n + 1) (fun s i p' hh => ?_) x s
    rw [filterL_eq hL, hG.hole, filterL_eq hL, hG.hole]
    unfold _root_.List.L.narrow
    congr 1; funext j
    rcases j with _ | _ | j
    · show L n s p .nil = L n s p' .nil
      rw [filterL_eq hL, hG.nil, filterL_eq hL, hG.nil]
    · exact ihn s _ p' fun Q m s' h t r hi hr => hh _ m s' h t r (.hole hi) hr
    · rfl

/-! ## The obligation -/

/-- **What refusal G3 protects, for the unit with levels `L`, `G`, matcher `M`, operations `o`**,
stated on its term `e`. -/
structure Obl (L : Nat → Supply → Pred α → LL α → LL α)
    (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (o : α → Ops (LL α))
    (e : Tm [] [] .list) : Prop where
  /-- The unit's fuel levels, and its equations: S4 is the one on `cons`. -/
  fuel : IsFilterL L G
  unit : IsUnitG G M o e
  /-- The matcher's equations: `Sels`, by which the arms are read, is this matcher's. -/
  matcher : ∃ MG : (BL → LL α) → Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α,
    IsCaseBoolL M MG ∧ IsCaseBoolG MG
  /-- S1: two executions that no selection separates have two sites. -/
  once : OnePath e
  /-- S2. -/
  disjoint : ∀ (p : Pred α) (n : Nat) (s : Supply) (x : LL α) {Q₁ Q₂ : List Step} {s₁ s₂ : Supply},
    Made L M o e p n s x Q₁ s₁ → Made L M o e p n s x Q₂ s₂ → Sep Q₁ Q₂ = false →
    ¬ Q₁ <+: Q₂ → ¬ Q₂ <+: Q₁ → Disjoint s₁ s₂
  /-- S3. -/
  covers : ∀ (p : Pred α) (n : Nat) (s : Supply) (x : LL α), Covers L M o e p n s x

/-- **H4: the obligation from the unit's equations and the check.** -/
theorem obl_of (hL : IsFilterL L G) (hG : IsUnitG G M o e) (hM : IsCaseBoolL M MG)
    (hMG : IsCaseBoolG MG) (he : e.once = true) : Obl L G M o e where
  fuel := hL
  unit := hG
  matcher := ⟨MG, hM, hMG⟩
  once := of_decide_eq_true he
  disjoint := fun _ _ _ _ _ _ _ _ h₁ h₂ => h₁.disjoint he h₂
  covers := covers hL hG hM hMG

/-! ## The regression: V20's invariant from the term -/

/-- `List.filter`'s term: the predicate's result bound, the matcher on it, one call in each arm. -/
def filterTerm : Tm [] [] .list :=
  .bind (.ask 0) (.select (.read .here) (.call 1) (.op1 0 (.call 2)))

omit [NonDet α] in
/-- The executions of `List.filter`'s step. -/
theorem filterTerm_exec {n : Nat} {s : Supply} {h : α} {t : LL α} {r : Run}
    (hr : Exec L M o filterTerm p n s h t r) :
    (r.isRec = false ∧ r.site = 0) ∨
    (r.isRec = true ∧ r.site = 1 ∧ Sels n (p (Cleap.Supply.site 0 s) h) false) ∨
    (r.isRec = true ∧ r.site = 2 ∧ Sels n (p (Cleap.Supply.site 0 s) h) true) := by
  rcases hr with ⟨r, h, rfl⟩ | ⟨r, ⟨_, h, -⟩ | ⟨hs, r', h, rfl⟩ | ⟨hs, r', ⟨r'', h, rfl⟩, rfl⟩, rfl⟩
  · cases h; exact .inl ⟨rfl, rfl⟩
  · exact h.elim
  · cases h; exact .inr (.inl ⟨rfl, rfl, hs⟩)
  · cases h; exact .inr (.inr ⟨rfl, rfl, hs⟩)

/-- An invocation of a unit with `List.filter`'s term is one of V20's. -/
theorem filterTerm_invoked {n : Nat} {s : Supply} {x : LL α} {Q : List Step} {m : Nat} {s' : Supply}
    {h : α} {t : LL α} (i : Inv L M o filterTerm p n s x Q m s' h t) :
    ∃ π k, InvokedF 0 1 2 p n s x π k m s' h t := by
  induction i with
  | here => exact ⟨_, _, .here⟩
  | deeper hr hrec _ ih =>
    obtain ⟨π, k, ih⟩ := ih
    rcases filterTerm_exec hr with ⟨h, -⟩ | ⟨-, h, π', hs⟩ | ⟨-, h, π', hs⟩
    · rw [hrec] at h; cases h
    · rw [h] at ih; exact ⟨_, _, .deeper₁ hs ih⟩
    · rw [h] at ih; exact ⟨_, _, .deeper₂ hs ih⟩
  | alt _ ih => obtain ⟨π, k, ih⟩ := ih; exact ⟨_, _, .alt ih⟩
  | guard _ ih => obtain ⟨π, k, ih⟩ := ih; exact ⟨_, _, .guard ih⟩
  | hole _ ih => obtain ⟨π, k, ih⟩ := ih; exact ⟨_, _, .hole ih⟩

/-- **V20's invariant from the term** (W6). Its adequacy is S3; the other two parts are facts about
V20's relation alone, and need only that the predicate's site is neither call's. -/
theorem filterTerm_inv (h : Obl L G M o filterTerm) (n : Nat) (p : Pred α) (x : LL α) :
    G3Inv L 0 1 2 n p x := by
  refine ⟨fun s p' hyp => h.covers p n s x p' fun Q m s' h t r hi hr hrec => ?_,
    filter_J7 (by decide) (by decide) p n x, fun i₁ i₂ hπ => InvokedF.unique i₁ i₂ hπ⟩
  obtain ⟨π, k, hi⟩ := filterTerm_invoked hi
  rcases filterTerm_exec hr with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; exact hyp π k m s' h t hi
  · rw [hrec] at e; cases e
  · rw [hrec] at e; cases e

end Cleap.Bridge.V23Rec
