import Cleap.Bridge.REP212Mirror

/-!
# Cleap.Bridge.REP212Client: a program with three shared bits (step REP212)

Brief REP212 of the work packages after #1635 (#1702); doc/DESIGN.md D24, D33, Q22.

* `text T`: the program that tosses as the tree `T` does, and gives the bit at its end. All tosses are at place 0.
* **`three N t q`**: `let n := N; let t := t; let q := q; (x₁, x₂)`. Here `x₁` reads `t`, then `n`, then `q` if `t` says
  so. And `x₂` reads `n`, then `t`, then `q` if `t` says so, but leaves `q` alone if `n` is `true`.
* `text_sees`: reading a shared bit for the first time gives its tree, and later readings give the bit.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses Tr

/-! ## Trees as programs -/

/-- The same tree with each choice at the place 0. -/
def mark {β : Type} : Tr β → Tr β
  | .leaf y => .leaf y
  | .node _ l r => .node (some 0) (mark l) (mark r)

/-- The program that tosses as the tree does. -/
def text {Γ : Ctx} : Tr Bool → Tm Γ .bit
  | .leaf b => .lit b
  | .node _ l r => .choice 0 (text l) (text r)

theorem text_place : ∀ (T : Tr Bool) {Γ : Ctx} (π : Row PlaceName Γ) {n k : Nat}, n ≤ k → k < n +
    (text (Γ := Γ) T).sites →
    (text T).place π n k [] = some 0
  | .leaf _, _, _, n, k, h, h' => absurd h' (Nat.not_lt.mpr h)
  | .node _ l r, Γ, π, n, k, h, h' => by
    have h' : k < n + ((text (Γ := Γ) l).sites + (text (Γ := Γ) r).sites + 1) := h'
    unfold text Tm.place
    split
    · exact text_place l π h ‹_›
    · split
      · exact text_place r π (Nat.le_of_not_lt ‹_›) ‹_›
      · exact ite_eq_left (by omega)

/-! ## Reading a shared bit -/

/-- The choices with the numbers from `n` to `m` are open. -/
def Open (n m : Nat) (D : DecisionMap) : Prop := ∀ k, n ≤ k → k < m → D.lookup (.prog [k]) = none
/-- The bit has been read, with the value `b`. -/
def Known₁ (x : Bool.L) (b : Bool) (D : DecisionMap) : Prop :=
  ∀ E, Ext D E → ∀ ks, demand .bit (a := .bit) x E ks = .ok b E ks
/-- Nothing was decided but choices with the numbers from `n` to `m`. -/
def Only (n m : Nat) (D E : DecisionMap) : Prop :=
  Ext D E ∧ ∀ k, k < n ∨ m ≤ k → E.lookup (.prog [k]) = D.lookup (.prog [k])

theorem Known₁.ext {x : Bool.L} {b : Bool} {D E : DecisionMap} (h : Known₁ x b D) (e : Ext D E) : Known₁ x b E :=
  fun F hF => h F (e.trans hF)

theorem Open.only {n m n' m' : Nat} {D E : DecisionMap} (h : Open n m D) (o : Only n' m' D E) (a : m ≤ n' ∨ m' ≤ n) :
    Open n m E := fun k hk hk' => (o.2 k (by omega)).trans (h k hk hk')

theorem number_ne {k i : Nat} (h : k ≠ i) : ID.prog [k] ≠ .prog [i] := fun e => h (by injection e with e; injection e)

theorem text_sees (P : ID → Option Nat) (lvl : Nat) : ∀ (T : Tr Bool) {Γ : Ctx} (τ : Row kics.Name Γ) {n : Nat}
    {D : DecisionMap}, (∀ k, n ≤ k → k < n + (text (Γ := Γ) T).sites → P (.prog [k]) = some 0) →
    Open n (n + (text (Γ := Γ) T).sites) D →
    Sees P (fun v E b => v = b ∧ Known₁ (tr kics lvl (text T) τ [] n) b E ∧ Only n (n + (text (Γ := Γ) T).sites) D E)
      (mark T) (demand .bit (a := .bit) (tr kics lvl (text T) τ [] n) D)
  | .leaf b, _, _, _, D, _, _ => by
    cases b
    · exact ⟨false, D, fun _ => rfl, rfl, fun _ _ _ => rfl, Ext.refl D, fun _ _ => rfl⟩
    · exact ⟨true, D, fun _ => rfl, rfl, fun _ _ _ => rfl, Ext.refl D, fun _ _ => rfl⟩
  | .node p l r, Γ, τ, n, D, hP, hD => by
    have hP : ∀ k, n ≤ k → k < n + ((text (Γ := Γ) l).sites + (text (Γ := Γ) r).sites + 1) → P (.prog [k]) = some 0 :=
        hP
    have hD : Open n (n + ((text (Γ := Γ) l).sites + (text (Γ := Γ) r).sites + 1)) D := hD
    show Sees P (fun v E b => v = b ∧ Known₁ (tr kics lvl (text (.node p l r)) τ [] n) b E ∧
      Only n (n + ((text (Γ := Γ) l).sites + (text (Γ := Γ) r).sites + 1)) D E) _ _
    let i : Nat := n + (text (Γ := Γ) l).sites + (text (Γ := Γ) r).sites
    have whole : tr kics lvl (text (.node p l r)) τ [] n = choice2 (α := L .bit) (.prog [i])
        (fun _ => tr kics lvl (text l) τ [] n) (fun _ => tr kics lvl (text r) τ [] (n + (text (Γ := Γ) l).sites)) := rfl
    have open_ : D.lookup (.prog [i]) = none := hD i (by omega) (by omega)
    have read : ∀ {b : Bool} {E : DecisionMap}, E.lookup (.prog [i]) = some (dec b) → ∀ ks,
        demand .bit (a := .bit) (tr kics lvl (text (.node p l r)) τ [] n) E ks =
          cond b (demand .bit (a := .bit) (tr kics lvl (text r) τ [] (n + (text (Γ := Γ) l).sites)) E ks)
            (demand .bit (a := .bit) (tr kics lvl (text l) τ [] n) E ks) := fun {b E} e ks => by
      rw [whole]
      unfold choice2
      rw [demand_choice]
      unfold atChoice
      rw [e]
      dsimp only
      rw [pick_dec]
      cases b <;> rfl
    have step : ∀ (b : Bool) ks, demand .bit (a := .bit) (tr kics lvl (text (.node p l r)) τ [] n) D (b :: ks) =
        cond b (demand .bit (a := .bit) (tr kics lvl (text r) τ [] (n + (text (Γ := Γ) l).sites))
            ((.prog [i], dec b) :: D) ks)
          (demand .bit (a := .bit) (tr kics lvl (text l) τ [] n) ((.prog [i], dec b) :: D) ks) := fun b ks => by
      rw [whole]
      unfold choice2
      rw [demand_choice]
      unfold atChoice
      rw [open_]
      cases b <;> rfl
    have first : demand .bit (a := .bit) (tr kics lvl (text (.node p l r)) τ [] n) D [] = .need (.prog [i]) := by
      rw [whole]
      unfold choice2
      rw [demand_choice]
      unfold atChoice
      rw [open_]
      rfl
    have out : ∀ b k, k ≠ i → DecisionMap.lookup ((.prog [i], dec b) :: D) (.prog [k]) = D.lookup (.prog [k]) :=
      fun b k h => Grows.lookup_cons_ne (number_ne h) _ _
    have now : ∀ {b E}, Ext ((.prog [i], dec b) :: D) E → E.lookup (.prog [i]) = some (dec b) :=
      fun h => h _ _ (Grows.lookup_cons_self ..)
    refine ⟨.prog [i], first, hP i (by omega) (by omega), ?_, ?_⟩
    · rw [show (fun ks => demand .bit (a := .bit) (tr kics lvl (text (.node p l r)) τ [] n) D (false :: ks)) = _ from
        funext (step false)]
      refine (text_sees P lvl l τ (fun k h h' => hP k h (by omega)) fun k h h' =>
        (out false k (by omega)).trans (hD k h (by omega))).imp ?_
      rintro v E y u - - ⟨rfl, k, e, o⟩
      exact ⟨rfl, fun F hF ks => (read (now (e.trans hF)) ks).trans (k F hF ks), (Ext.cons open_ _).trans e,
        fun k h => (o k (by omega)).trans (out false k (by omega))⟩
    · rw [show (fun ks => demand .bit (a := .bit) (tr kics lvl (text (.node p l r)) τ [] n) D (true :: ks)) = _ from
        funext (step true)]
      refine (text_sees P lvl r τ (fun k h h' => hP k (by omega) (by omega)) fun k h h' =>
        (out true k (by omega)).trans (hD k (by omega) (by omega))).imp ?_
      rintro v E y u - - ⟨rfl, k, e, o⟩
      exact ⟨rfl, fun F hF ks => (read (now (e.trans hF)) ks).trans (k F hF ks), (Ext.cons open_ _).trans e,
        fun k h => (o k (by omega)).trans (out true k (by omega))⟩

/-! ## Trees of one reading -/

section

variable {β γ δ : Type} {P : ID → Option Nat}

theorem Sees.fine {Q : γ → DecisionMap → β → Prop} : ∀ {T : Tr β} {g : List Bool → Walk γ}, Sees P Q T g →
    ∀ ks, g ks ≠ .bad
  | .leaf _, _, ⟨_, _, h, _⟩, ks => by rw [h ks]; exact nofun
  | .node _ _ _, _, ⟨_, h, _⟩, [] => by rw [h]; exact nofun
  | .node _ _ _, _, ⟨_, _, _, h, _⟩, false :: ks => h.fine ks
  | .node _ _ _, _, ⟨_, _, _, _, h⟩, true :: ks => h.fine ks

/-- **A reading has one tree.** -/
theorem Sees.unique {Q : γ → DecisionMap → β → Prop} {Q' : γ → DecisionMap → δ → Prop} : ∀ {T : Tr β} {T' : Tr δ}
    {g : List Bool → Walk γ}, Sees P Q T g → Sees P Q' T' g → Rel (fun y y' => ∃ v D, Q v D y ∧ Q' v D y') T T'
  | .leaf _, .leaf _, _, ⟨v, D, h, q⟩, ⟨_, _, h', q'⟩ => by
    cases (h []).symm.trans (h' [])
    exact ⟨v, D, q, q'⟩
  | .leaf _, .node _ _ _, _, ⟨_, _, h, _⟩, ⟨_, h', _⟩ => nomatch (h []).symm.trans h'
  | .node _ _ _, .leaf _, _, ⟨_, h, _⟩, ⟨_, _, h', _⟩ => nomatch h.symm.trans (h' [])
  | .node _ _ _, .node _ _ _, _, ⟨_, h, p, h₁, h₂⟩, ⟨_, h', p', h₁', h₂'⟩ => by
    cases h.symm.trans h'
    exact ⟨p.symm.trans p', h₁.unique h₁', h₂.unique h₂'⟩

theorem Sees.ite {a : Ty} {l : Leaf a} {lvl : Nat} {e₀ e₁ : Unit → L a} {c : L .bit} {D : DecisionMap} {T : Tr β}
    {f : β → Tr δ} {Q : Bool → DecisionMap → β → Prop} {R : Bool → DecisionMap → δ → Prop}
    (h : Sees P Q T (demand .bit c D))
    (hi : ∀ v E y, Q v E y → Sees P R (f y) (demand l (cond v (e₁ ()) (e₀ ())) E)) :
    Sees P R (T.bind f) (demand l (iteL lvl e₀ e₁ c) D) := by
  rw [show demand l (iteL lvl e₀ e₁ c) D = fun ks => (demand .bit c D ks).bind fun v => demand l
      (cond v (e₁ ()) (e₀ ()))
    from funext fun ks => (demand_ite l lvl e₀ e₁ c D ks (h.fine ks)).trans
      (congrArg _ (funext fun v => by cases v <;> rfl))]
  exact h.bind hi

theorem Known₁.sees {x : Bool.L} {b : Bool} {D : DecisionMap} (h : Known₁ x b D) :
    Sees P (fun v E y => v = y ∧ v = b ∧ E = D) (.leaf b) (demand .bit (a := .bit) x D) :=
  ⟨b, D, h D (Ext.refl D), rfl, rfl, rfl⟩

end

/-! ## The program -/

/-- **Two fields from three shared bits**, which are `n`, `t` and `q`. -/
def three (N t q : Tr Bool) : Tm [] Duo :=
  .letS (text N) (.letS (text t) (.letS (text q) (.pair
    (.ite (.var (.there .here)) (.ite (.var (.there (.there .here))) (.lit false) (.lit false))
      (.ite (.var (.there (.there .here))) (.var .here) (.var .here)))
    (.ite (.var (.there (.there .here))) (.ite (.var (.there .here)) (.lit false) (.var .here))
      (.ite (.var (.there .here)) (.lit false) (.lit false))))))

section Three

variable (N t q : Tr Bool)

/-- The numbers of choices of the three bits. -/
abbrev len (T : Tr Bool) : Nat := (text (Γ := []) T).sites

theorem text_len {Γ : Ctx} : ∀ T : Tr Bool, (text (Γ := Γ) T).sites = len T
  | .leaf _ => rfl
  | .node _ l r => by
    show _ + _ + 1 = len l + len r + 1
    rw [text_len l, text_len r]

abbrev rowN : Row kics.Name [.shared .bit] := .cons (b := .shared .bit) (tr kics 0 (text N) .nil [] 0) .nil
abbrev rowT : Row kics.Name [.shared .bit, .shared .bit] :=
  .cons (b := .shared .bit) (tr kics 0 (text t) (rowN N) [] (0 + len N)) (rowN N)

/-- The values of the three bits. -/
def bitN : Bool.L := tr kics 0 (text (Γ := []) N) .nil [] 0
def bitT : Bool.L := tr kics 0 (text t) (rowN N) [] (0 + len N)
def bitQ : Bool.L := tr kics 0 (text q) (rowT N t) [] (0 + len N + (text (Γ := [.shared .bit]) t).sites)

theorem three_first (D : DecisionMap) : readF (three N t q) false D =
    demand .bit (iteL (α := L .bit) 0 (fun _ => iteL (α := L .bit) 0 (fun _ => litL false) (fun _ => litL false)
        (bitN N))
      (fun _ => iteL (α := L .bit) 0 (fun _ => bitQ N t q) (fun _ => bitQ N t q) (bitN N)) (bitT N t)) D := rfl

theorem three_second (D : DecisionMap) : readF (three N t q) true D =
    demand .bit (iteL (α := L .bit) 0 (fun _ => iteL (α := L .bit) 0 (fun _ => litL false) (fun _ => bitQ N t q)
        (bitT N t))
      (fun _ => iteL (α := L .bit) 0 (fun _ => litL false) (fun _ => litL false) (bitT N t)) (bitN N)) D := rfl

theorem three_place {k : Nat} (h : k < 0 + len N + (text (Γ := [.shared .bit]) t).sites +
    (text (Γ := [.shared .bit, .shared .bit]) q).sites) : placeOf (three N t q) (.prog [k]) = some 0 := by
  show (three N t q).place .nil 0 k [] = some 0
  unfold three Tm.place
  split
  · exact text_place N _ (Nat.zero_le k) ‹_›
  · unfold Tm.place
    split
    · exact text_place t _ (Nat.le_of_not_lt ‹_›) ‹_›
    · unfold Tm.place
      exact (ite_eq_left h).trans (text_place q _ (Nat.le_of_not_lt ‹_›) h)

/-! ## What is known at each stage -/

/-- The choices of `q` are open. -/
abbrev OpenQ (D : DecisionMap) : Prop :=
  Open (0 + len N + (text (Γ := [.shared .bit]) t).sites) (0 + len N + (text (Γ := [.shared .bit]) t).sites +
    (text (Γ := [.shared .bit, .shared .bit]) q).sites) D

/-- The maps of decisions at a stage: nothing was decided, or `n` and `t` are `true` and `q` is open, or both fields can
be computed. -/
def At₃ : Stage → DecisionMap → Prop
  | .start, D => D = []
  | .wait, D => Known₁ (bitN N) true D ∧ Known₁ (bitT N t) true D ∧
      OpenQ N t q D
  | .known, D => ∃ b w, Known₁ (bitN N) b D ∧ Known₁ (bitT N t) w D ∧ (w = true → Known₁ (bitQ N t q) false D)

/-- What the two fields ask for. -/
def asks₃ : Bool → Stage → Tr (Bool × Stage)
  | false, .start => (mark t).bind fun w => (mark N).bind fun _ =>
      cond w ((mark q).map fun _ => (false, .known)) (.leaf (false, .known))
  | true, .start => (mark N).bind fun b => (mark t).bind fun w =>
      cond w (cond b (.leaf (false, .wait)) ((mark q).map fun _ => (false, .known))) (.leaf (false, .known))
  | false, .wait => (mark q).map fun _ => (false, .known)
  | true, .wait => .leaf (false, .wait)
  | _, .known => .leaf (false, .known)

variable {N t q}

theorem mark_mem {β : Type} {y : β} : ∀ {T : Tr β}, (mark T).Mem y → T.Mem y
  | .leaf _, h => h
  | .node _ _ _, h => h.imp mark_mem mark_mem

/-- What a reading shows, and its stage then. -/
abbrev Ends₃ (N t q : Tr Bool) (v : Bool) (E : DecisionMap) (y : Bool × Stage) : Prop := v = y.1 ∧ At₃ N t q y.2 E

/-- **The program goes through the three stages.** All runs of `q` give `false`. -/
theorem three_sees (hq : ∀ b, q.Mem b → b = false) (l : Bool) (s : Stage) {D : DecisionMap} (h : At₃ N t q s D) :
    Sees (placeOf (three N t q)) (Ends₃ N t q) (asks₃ N t q l s) (readF (three N t q) l D) := by
  let P := placeOf (three N t q)
  -- The first reading of each bit.
  have firstN : ∀ {D}, Open 0 (0 + len N) D → Sees P (fun v E b => v = b ∧ Known₁ (bitN N) b E ∧ Only 0 (0 + len N) D E)
      (mark N) (demand .bit (a := .bit) (bitN N) D) := fun o =>
    text_sees P 0 N .nil (fun k _ h => three_place N t q (Nat.lt_of_lt_of_le h
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))) o
  have firstT : ∀ {D}, Open (0 + len N) (0 + len N + (text (Γ := [.shared .bit]) t).sites) D → Sees P
      (fun v E b => v = b ∧
      Known₁ (bitT N t) b E ∧ Only (0 + len N) (0 + len N + (text (Γ := [.shared .bit]) t).sites) D E)
      (mark t) (demand .bit (a := .bit) (bitT N t) D) := fun o =>
    text_sees P 0 t (rowN N) (fun k _ h => three_place N t q (Nat.lt_of_lt_of_le h (Nat.le_add_right ..))) o
  have firstQ : ∀ {D}, OpenQ N t q D →
      Sees P (fun v E _ => v = false ∧ Known₁ (bitQ N t q) false E ∧ Ext D E)
      (mark q) (demand .bit (a := .bit) (bitQ N t q) D) := fun o =>
    (text_sees P 0 q (rowT N t) (fun k _ h => three_place N t q h) o).imp fun v E b _ m _ e => by
      cases hq b (mark_mem m)
      exact ⟨e.1, e.2.1, e.2.2.1⟩
  have lit : ∀ {D}, At₃ N t q .known D →
      Sees P (Ends₃ N t q) (.leaf (false, .known)) (demand .bit (a := .bit) (litL false) D) :=
    fun h => ⟨false, _, fun _ => rfl, rfl, h⟩
  have lastQ : ∀ {D b}, Known₁ (bitN N) b D → Known₁ (bitT N t) true D → OpenQ N t q D → Sees P (Ends₃ N t q)
      ((mark q).map fun _ => (false, .known)) (demand .bit (a := .bit) (bitQ N t q) D) := fun {D b} kn kt o => by
    have a := (firstQ o).bind (f := fun _ => .leaf (false, .known)) (h := fun v E ks => .ok v E ks) (R := Ends₃ N t q)
      fun v E _ e => ⟨v, E, fun _ => rfl, e.1, b, true, kn.ext e.2.2, kt.ext e.2.2, fun _ => e.2.1⟩
    refine (congrArg (Sees P _ _) (funext fun ks => ?_)).mp a
    cases demand .bit (a := .bit) (bitQ N t q) D ks <;> rfl
  cases s with
  | start =>
    cases h
    have none : ∀ n m, Open n m [] := fun _ _ _ _ _ => rfl
    cases l
    · rw [three_first]
      refine (firstT (none _ _)).ite fun v E w ⟨e, k, o⟩ => ?_
      cases e
      have z : ∀ {F b}, Only 0 (0 + len N) E F → Known₁ (bitN N) b F → v = true → OpenQ N t q F := fun o' _ _ =>
        ((none _ _).only o (.inr (Nat.le_refl _))).only o' (.inr (Nat.le_add_right ..))
      cases v
      · refine (firstN ((none _ _).only o (.inl (Nat.le_refl _)))).ite fun v F b ⟨e, k', o'⟩ => ?_
        cases e
        cases v <;> exact lit ⟨_, _, k', k.ext o'.1, nofun⟩
      · refine (firstN ((none _ _).only o (.inl (Nat.le_refl _)))).ite fun v F b ⟨e, k', o'⟩ => ?_
        cases e
        cases v <;> exact lastQ k' (k.ext o'.1) (z o' k' rfl)
    · rw [three_second]
      refine (firstN (none _ _)).ite fun v E b ⟨e, k, o⟩ => ?_
      cases e
      have z : ∀ {F}, Only (0 + len N) _ E F → OpenQ N t q F := fun o' =>
        ((none _ _).only o (.inr (Nat.le_add_right ..))).only o' (.inr (Nat.le_refl _))
      cases v
      · refine (firstT ((none _ _).only o (.inr (Nat.le_refl _)))).ite fun v F w ⟨e, k', o'⟩ => ?_
        cases e
        cases v
        · exact lit ⟨_, _, k.ext o'.1, k', nofun⟩
        · exact lastQ (k.ext o'.1) k' (z o')
      · refine (firstT ((none _ _).only o (.inr (Nat.le_refl _)))).ite fun v F w ⟨e, k', o'⟩ => ?_
        cases e
        cases v
        · exact lit ⟨_, _, k.ext o'.1, k', nofun⟩
        · exact ⟨false, _, fun _ => rfl, rfl, k.ext o'.1, k', z o'⟩
  | wait =>
    obtain ⟨kn, kt, o⟩ := h
    cases l
    · rw [three_first]
      refine (kt.sees.ite (f := fun _ => (mark q).map fun _ => (false, Stage.known)) fun v E w ⟨_, e, e'⟩ => ?_)
      cases e; cases e'
      refine (kn.sees.ite (f := fun _ => (mark q).map fun _ => (false, Stage.known)) fun v E w ⟨_, e, e'⟩ => ?_)
      cases e; cases e'
      exact lastQ kn kt o
    · rw [three_second]
      refine (kn.sees.ite (f := fun _ => .leaf (false, Stage.wait)) fun v E w ⟨_, e, e'⟩ => ?_)
      cases e; cases e'
      refine (kt.sees.ite (f := fun _ => .leaf (false, Stage.wait)) fun v E w ⟨_, e, e'⟩ => ?_)
      cases e; cases e'
      exact ⟨false, _, fun _ => rfl, rfl, kn, kt, o⟩
  | known =>
    have keep := h
    obtain ⟨b, w, kn, kt, kq⟩ := h
    have last : w = true → Sees P (Ends₃ N t q) (.leaf (false, .known)) (demand .bit (a := .bit) (bitQ N t q) D) :=
      fun e => ⟨false, D, kq e D (Ext.refl D), rfl, keep⟩
    cases l
    · rw [three_first]
      cases b <;> cases w <;>
      · refine (kt.sees.ite (f := fun _ => .leaf (false, Stage.known)) fun v E w ⟨_, e, e'⟩ => ?_)
        cases e; cases e'
        refine (kn.sees.ite (f := fun _ => .leaf (false, Stage.known)) fun v E w ⟨_, e, e'⟩ => ?_)
        cases e; cases e'
        first | exact lit keep | exact last rfl
    · rw [three_second]
      cases b <;> cases w <;>
      · refine (kn.sees.ite (f := fun _ => .leaf (false, Stage.known)) fun v E w ⟨_, e, e'⟩ => ?_)
        cases e; cases e'
        refine (kt.sees.ite (f := fun _ => .leaf (false, Stage.known)) fun v E w ⟨_, e, e'⟩ => ?_)
        cases e; cases e'
        first | exact lit keep | exact last rfl

end Three

end Cleap.Trace.Obs.FieldsEnv.Nine
