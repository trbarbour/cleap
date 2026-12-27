import Cleap.Bridge.REP75Last

/-!
# Cleap.Bridge.REP92Own: fields with coins of their own (step REP92)

doc/TASK-LEAN-AFTER-928.md, "REP92"; doc/DESIGN.md D24, Q22. Each field has one coin of its own. It shows the coin
(`s i = true`), or it waits for it and shows nothing. Which orders tell all pieces apart, if this is known?

* `form`: what a piece does once some fields are known: coins, and requests for fields that show something. A field that
  shows nothing is only a coin there. `read_form`: what a client sees depends on the form only.
* **`form_inj`**: the client that asks for nothing after the result, and those that ask for one field that shows its
  coin, together see the whole form.
* `form_drop`: the form with more shown fields known is made from the form with fewer.
* **`form_last`**: the form of a piece that asks for a field at its end is made from forms of the piece itself. For a
  field that waits, `comp` finds out where it was asked for already, by counting leaves (`full`).
* **`own_all`**: so two pieces that agree in the orders (some waiting fields; the result; at most one field that
  shows its coin) agree in all orders.
-/

namespace Cleap.Trace.Obs.Coins.OwnCoin

variable {α : Type} [DecidableEq α]

/-! ## The environment -/

/-- The value of a field with the coin `k`. -/
def value (s : α → Bool) (i : α) (k : Bool) : Bool := if s i then k else true

/-- Each field has the coin `own i`, and shows it if `s i`. -/
def field (s : α → Bool) (own : α → Fin 4) (i : α) : Field := .see (own i) (.out (value s i false)) (.out (value s i true))

/-- What is known of the fields. -/
def add (K : α → Bool) (i : α) : α → Bool := fun j => K j || decide (j = i)

theorem add_self (K : α → Bool) (i : α) : add K i i = true := by
  unfold add; rw [decide_eq_true rfl, Bool.or_true]

theorem add_ne (K : α → Bool) {i j : α} (h : j ≠ i) : add K i j = K j := by
  unfold add; rw [decide_eq_false h, Bool.or_false]

theorem add_known {K : α → Bool} {i : α} (h : K i = true) : add K i = K := funext fun j => by
  by_cases e : j = i
  · rw [e, add_self, h]
  · exact add_ne K e

theorem add_comm (K : α → Bool) (i j : α) : add (add K i) j = add (add K j) i := funext fun k => by
  unfold add; rw [Bool.or_assoc, Bool.or_assoc, Bool.or_comm (decide (k = i))]

/-! ## The form of a piece -/

/-- Coins, and requests for fields that show something. After a request the piece is the same for both values. -/
inductive Form (α : Type) : Type where
  | out (b : Bool)
  | coin (l r : Form α)
  | one (i : α) (l : Form α)
  deriving DecidableEq

/-- What the piece does if the fields `K` are known. -/
def form (s : α → Bool) (K : α → Bool) : Piece α → Form α
  | .out b => .out b
  | .toss e₀ e₁ => .coin (form s K e₀) (form s K e₁)
  | .ask i e => if K i then form s K e else
      if s i then .one i (form s (add K i) e) else .coin (form s (add K i) e) (form s (add K i) e)

section Form

variable {s : α → Bool} {K : α → Bool} {i : α} {e : Piece α}

theorem form_known (h : K i = true) : form s K (.ask i e) = form s K e := ite_eq_left h

theorem form_shown (h : K i = false) (hs : s i = true) : form s K (.ask i e) = .one i (form s (add K i) e) := by
  show (if K i = true then _ else if s i = true then _ else _) = _
  rw [ite_eq_right (by rw [h]; exact nofun), ite_eq_left hs]

theorem form_wait (h : K i = false) (hs : s i = false) :
    form s K (.ask i e) = .coin (form s (add K i) e) (form s (add K i) e) := by
  show (if K i = true then _ else if s i = true then _ else _) = _
  rw [ite_eq_right (by rw [h]; exact nofun), ite_eq_right (by rw [hs]; exact nofun)]

omit [DecidableEq α] in
/-- The three cases of a request. -/
theorem ask_cases {P : Prop} (K : α → Bool) (s : α → Bool) (i : α) (h₁ : K i = true → P) (h₂ : K i = false → s i = true → P)
    (h₃ : K i = false → s i = false → P) : P :=
  match hk : K i, hs : s i with
  | true, _ => h₁ hk
  | false, true => h₂ hk hs
  | false, false => h₃ hk hs

/-- The fields in the form weren't known, and show something. -/
def Fresh (s : α → Bool) : (α → Bool) → Form α → Prop
  | _, .out _ => True
  | K, .coin l r => Fresh s K l ∧ Fresh s K r
  | K, .one i l => K i = false ∧ s i = true ∧ Fresh s (add K i) l

theorem Fresh.less : ∀ {f : Form α} {K K' : α → Bool}, (∀ j, s j = true → K' j = K j) → Fresh s K f → Fresh s K' f
  | .out _, _, _, _, _ => trivial
  | .coin _ _, _, _, h, hf => ⟨hf.1.less h, hf.2.less h⟩
  | .one i _, K, K', h, hf => ⟨(h i hf.2.1).trans hf.1, hf.2.1, hf.2.2.less fun j hj => by
      show (K' j || _) = (K j || _); rw [h j hj]⟩

theorem form_fresh : ∀ (e : Piece α) (K : α → Bool), Fresh s K (form s K e)
  | .out _, _ => trivial
  | .toss e₀ e₁, K => ⟨form_fresh e₀ K, form_fresh e₁ K⟩
  | .ask i e, K => by
    refine ask_cases K s i (fun h => ?_) (fun h hs => ?_) fun h hs => ?_
    · rw [form_known h]; exact form_fresh e K
    · rw [form_shown h hs]; exact ⟨h, hs, form_fresh e _⟩
    · rw [form_wait h hs]
      have := Fresh.less (K' := K) (fun j hj => (add_ne K fun e => by rw [e, hs] at hj; cases hj).symm)
        (form_fresh e (add K i))
      exact ⟨this, this⟩

end Form

/-! ## What a client sees -/

section See

variable {β : Type} {s : α → Bool} {own : α → Fin 4}

/-- The form as a tree. `g` makes the report from the result and from what is known. -/
def view (own : α → Fin 4) (g : Bool → St → β) : Form α → St → Tree β
  | .out b, S => .leaf (g b S)
  | .coin l r, S => .node (view own g l S) (view own g r S)
  | .one i l, S => .node (view own g l (S.set (own i) false)) (view own g l (S.set (own i) true))

/-- The two states know the same of the fields that show something. -/
def Near (s : α → Bool) (own : α → Fin 4) (S S' : St) : Prop := ∀ i, s i = true → S (own i) = S' (own i)

/-- The state `S` knows the coins of the fields `K`. -/
def Knows (own : α → Fin 4) (S : St) (K : α → Bool) : Prop := ∀ i, (S (own i)).isSome = K i

theorem set_own (S : St) (j : Fin 4) (k : Bool) : S.set j k j = some k := ite_eq_left rfl
theorem set_ne (S : St) {j j' : Fin 4} (k : Bool) (h : j' ≠ j) : S.set j k j' = S j' := ite_eq_right h

omit [DecidableEq α] in
theorem Near.set {S S' : St} (h : Near s own S S') (j : Fin 4) (k : Bool) : Near s own (S.set j k) (S'.set j k) := fun i hi => by
  by_cases e : own i = j
  · rw [e, set_own, set_own]
  · rw [set_ne _ _ e, set_ne _ _ e, h i hi]

omit [DecidableEq α] in
theorem Near.wait (inj : ∀ i j, own i = own j → i = j) {S S' : St} (h : Near s own S S') {i : α} (hi : s i = false) (k : Bool) :
    Near s own (S.set (own i) k) S' := fun j hj => by
  rw [set_ne S k fun e => Bool.false_ne_true (hi.symm.trans (inj j i e ▸ hj)), h j hj]

theorem Knows.set (inj : ∀ i j, own i = own j → i = j) {S : St} {K : α → Bool} (h : Knows own S K) (i : α) (k : Bool) :
    Knows own (S.set (own i) k) (add K i) := fun j => by
  by_cases e : j = i
  · rw [e, set_own, add_self]; rfl
  · rw [set_ne _ _ fun e' => e (inj _ _ e'), add_ne K e, h j]

omit [DecidableEq α] in
theorem field_known {S : St} {i : α} {k : Bool} (h : S (own i) = some k) :
    (field s own i).read S = .leaf (value s i k, S) := by
  unfold field Field.read
  rw [h]
  cases k <;> rfl

omit [DecidableEq α] in
theorem field_new {S : St} {i : α} (h : S (own i) = none) : (field s own i).read S =
    .node (.leaf (value s i false, S.set (own i) false)) (.leaf (value s i true, S.set (own i) true)) := by
  unfold field Field.read
  rw [h]
  rfl

/-- **What a client sees of a piece depends on the form only**, if its report looks at fields that show something. -/
theorem read_form (inj : ∀ i j, own i = own j → i = j) {g : Bool → St → β}
    (hg : ∀ b S S', Near s own S S' → g b S = g b S') : ∀ (e : Piece α) {K : α → Bool} {S S' : St}, Knows own S K →
      Near s own S S' → ((e.read (field s own) S).bind fun x => .leaf (g x.1 x.2)) = view own g (form s K e) S'
  | .out b, _, _, _, _, hn => congrArg Tree.leaf (hg b _ _ hn)
  | .toss e₀ e₁, _, _, _, hk, hn => by
    show Tree.node _ _ = Tree.node _ _
    rw [read_form inj hg e₀ hk hn, read_form inj hg e₁ hk hn]
  | .ask i e, K, S, S', hk, hn => by
    have hi := hk i
    unfold Piece.read
    cases hS : S (own i) with
    | some k =>
      rw [hS] at hi
      rw [field_known hS, form_known hi.symm]
      exact read_form inj hg e hk hn
    | none =>
      rw [hS] at hi
      rw [field_new hS]
      cases hs : s i with
      | true =>
        rw [form_shown hi.symm hs]
        show Tree.node _ _ = Tree.node _ _
        exact congr (congrArg _ (read_form inj hg e (hk.set inj i _) (hn.set _ _)))
          (read_form inj hg e (hk.set inj i _) (hn.set _ _))
      | false =>
        rw [form_wait hi.symm hs]
        show Tree.node _ _ = Tree.node _ _
        exact congr (congrArg _ (read_form inj hg e (hk.set inj i _) (hn.wait inj hs _)))
          (read_form inj hg e (hk.set inj i _) (hn.wait inj hs _))

/-! ## Fields after the result are asked for by a longer piece -/

/-- The piece, and then the field `a`. -/
def last (a : α) : Piece α → Piece α
  | .out b => .ask a (.out b)
  | .toss e₀ e₁ => .toss (last a e₀) (last a e₁)
  | .ask i e => .ask i (last a e)

/-- The piece, and then the fields `t`. -/
def lasts : List α → Piece α → Piece α
  | [], e => e
  | a :: t, e => lasts t (last a e)

omit [DecidableEq α] in
theorem read_last {F : α → Field} (a : α) : ∀ (e : Piece α) (S : St),
    (last a e).read F S = (e.read F S).bind fun x => ((F a).read x.2).bind fun y => .leaf (x.1, y.2)
  | .out _, _ => rfl
  | .toss e₀ e₁, S => by
    show Tree.node _ _ = Tree.node _ _
    rw [read_last a e₀, read_last a e₁]
  | .ask i e, S => by
    show ((F i).read S).bind _ = (((F i).read S).bind _).bind _
    rw [Tree.bind_bind]
    exact congrArg _ (funext fun x => read_last a e x.2)

omit [DecidableEq α] in
theorem read_lasts {F : α → Field} : ∀ (t : List α) (e : Piece α) (S : St),
    (lasts t e).read F S = (e.read F S).bind fun x => (reads F t x.2).bind fun y => .leaf (x.1, y.2)
  | [], e, S => by
    have : ∀ t : Tree (Bool × St), t.bind (fun x => .leaf (x.1, x.2)) = t := fun t => by
      induction t with
      | leaf _ => rfl
      | node _ _ h₀ h₁ => show Tree.node _ _ = _; rw [h₀, h₁]
    exact (this _).symm
  | a :: t, e, S => by
    show (lasts t (last a e)).read F S = _
    rw [read_lasts t, read_last, Tree.bind_bind]
    refine congrArg _ (funext fun x => ?_)
    show _ = Tree.bind (Tree.bind _ _) _
    rw [Tree.bind_bind, Tree.bind_bind]
    exact congrArg _ (funext fun y => by rw [Tree.bind_bind]; rfl)

/-- The value of a field, from the state. -/
def seen (s : α → Bool) (own : α → Fin 4) (S : St) (i : α) : Bool := value s i ((S (own i)).getD false)

omit [DecidableEq α] in
theorem reads_seen (t : List α) (S : St) : (reads (field s own) t S).All fun y => y.1 = t.map (seen s own y.2) :=
  (reads_val t S).imp fun y hy => by
    obtain ⟨ρ, hρ, e⟩ : ∃ ρ : Fin 4 → Bool, y.2.Fits ρ ∧ ∀ j, ρ j = (y.2 j).getD false :=
      ⟨fun j => (y.2 j).getD false, fun j k h => by show (y.2 j).getD false = k; rw [h]; rfl, fun _ => rfl⟩
    rw [(hy ρ hρ).2]
    refine List.map_congr_left fun i _ => ?_
    show (if ρ (own i) then value s i true else value s i false) = value s i _
    rw [e]
    cases (y.2 (own i)).getD false <;> rfl

/-- The report of a client that asks for `t` after the result. -/
def report (s : α → Bool) (own : α → Fin 4) (t : List α) (b : Bool) (S : St) : List Bool := b :: t.map (seen s own S)

omit [DecidableEq α] in
theorem report_near (t : List α) (b : Bool) {S S' : St} (h : Near s own S S') : report s own t b S = report s own t b S' := by
  refine congrArg (b :: ·) (List.map_congr_left fun i _ => ?_)
  unfold seen value
  cases hs : s i with
  | false => rfl
  | true => rw [h i hs]

theorem later_form (inj : ∀ i j, own i = own j → i = j) (e : Piece α) (t : List α) {K : α → Bool} {S : St} (hk : Knows own S K) :
    later (field s own) e t S = view own (report s own t) (form s K (lasts t e)) S := by
  rw [← read_form inj (report_near t) (lasts t e) hk fun _ _ => rfl, read_lasts, Tree.bind_bind]
  unfold later
  refine congrArg _ (funext fun x => ?_)
  rw [Tree.bind_bind]
  exact Tree.bind_congr ((reads_seen t x.2).imp fun y hy => by rw [hy]; rfl)

/-- What is known after the fields `g`. -/
theorem reads_knows (inj : ∀ i j, own i = own j → i = j) : ∀ (g : List α) {K : α → Bool} {S : St}, Knows own S K →
    (reads (field s own) g S).All fun x => Knows own x.2 fun i => K i || decide (i ∈ g)
  | [], K, S, h => fun i => by
    show _ = (K i || decide (i ∈ []))
    rw [decide_eq_false List.not_mem_nil, Bool.or_false]; exact h i
  | a :: g, K, S, h => by
    have key : ∀ (v : Bool) {S' : St}, Knows own S' (add K a) → ((reads (field s own) g S').bind fun y =>
        .leaf (v :: y.1, y.2)).All fun x => Knows own x.2 fun i => K i || decide (i ∈ a :: g) := fun v S' h' =>
      all_bind.mpr ((reads_knows inj g h').imp fun y hy => fun i => by
        refine (hy i).trans ?_
        show (K i || _ || _) = (K i || _)
        rw [Bool.or_assoc]
        refine congrArg _ ?_
        rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, List.mem_cons])
    unfold reads
    cases hS : S (own a) with
    | some k =>
      rw [field_known hS]
      refine key _ ?_
      have : K a = true := by rw [← h a, hS]; rfl
      rw [add_known this]; exact h
    | none =>
      rw [field_new hS]
      exact ⟨key _ (h.set inj a _), key _ (h.set inj a _)⟩

/-- **Two pieces agree in an order exactly if** they do so in each state that the fields before the result can leave. -/
theorem obs_later (inj : ∀ i j, own i = own j → i = j) {e e' : Piece α} (g t : List α) :
    obs (field s own) e g t = obs (field s own) e' g t ↔ (reads (field s own) g St.none).All fun x =>
      Knows own x.2 (fun i => decide (i ∈ g)) ∧ later (field s own) e t x.2 = later (field s own) e' t x.2 := by
  have k : (reads (field s own) g St.none).All fun x => Knows own x.2 fun i => decide (i ∈ g) :=
    (reads_knows inj g (K := fun _ => false) fun _ => rfl).imp fun x h i => (h i).trans (Bool.false_or _)
  rw [obs_eq_iff]
  exact ⟨fun h => k.and h, fun h => h.imp fun _ h => h.2⟩

theorem obs_of_form (inj : ∀ i j, own i = own j → i = j) {e e' : Piece α} {g t : List α}
    (h : form s (fun i => decide (i ∈ g)) (lasts t e) = form s (fun i => decide (i ∈ g)) (lasts t e')) :
    obs (field s own) e g t = obs (field s own) e' g t := by
  rw [obs_eq_iff]
  refine (reads_knows inj g (K := fun _ => false) fun _ => rfl).imp fun x hx => ?_
  have hx : Knows own x.2 fun i => decide (i ∈ g) := fun i => (hx i).trans (Bool.false_or _)
  rw [later_form inj e t hx, later_form inj e' t hx, h]

end See

/-! ## One field at the end -/

/-- The form, with a shown field at the end of each path that hasn't asked for it. -/
def Form.then (a : α) : Form α → Form α
  | .out b => .one a (.out b)
  | .coin l r => .coin (l.then a) (r.then a)
  | .one i l => if i = a then .one i l else .one i (l.then a)

section Last

variable {s : α → Bool} {a : α}

theorem last_known : ∀ (e : Piece α) {K : α → Bool}, K a = true → form s K (last a e) = form s K e
  | .out _, _, h => form_known h
  | .toss e₀ e₁, _, h => by
    show Form.coin _ _ = Form.coin _ _
    rw [last_known e₀ h, last_known e₁ h]
  | .ask i e, K, h => by
    have h' : add K i a = true := by unfold add; rw [h, Bool.true_or]
    show form s K (.ask i (last a e)) = _
    refine ask_cases K s i (fun k => ?_) (fun k hs => ?_) fun k hs => ?_
    · rw [form_known k, form_known k, last_known e h]
    · rw [form_shown k hs, form_shown k hs, last_known e h']
    · rw [form_wait k hs, form_wait k hs, last_known e h']

theorem last_shown (ha : s a = true) : ∀ (e : Piece α) {K : α → Bool}, K a = false →
    form s K (last a e) = (form s K e).then a
  | .out _, _, h => form_shown h ha
  | .toss e₀ e₁, _, h => by
    show Form.coin _ _ = Form.coin _ _
    rw [last_shown ha e₀ h, last_shown ha e₁ h]
  | .ask i e, K, h => by
    show form s K (.ask i (last a e)) = _
    by_cases e' : i = a
    · rw [e', form_shown h ha, form_shown h ha, last_known e (add_self K a)]
      exact (ite_eq_left rfl).symm
    have h' : add K i a = false := (add_ne K (Ne.symm e')).trans h
    refine ask_cases K s i (fun k => ?_) (fun k hs => ?_) fun k hs => ?_
    · rw [form_known k, form_known k, last_shown ha e h]
    · rw [form_shown k hs, form_shown k hs, last_shown ha e h']
      exact (ite_eq_right e').symm
    · rw [form_wait k hs, form_wait k hs, last_shown ha e h']; rfl

/-! ### A field that waits -/

/-- The number of leaves. A request has one half here, so it counts twice. -/
def Form.size : Form α → Nat
  | .out _ => 1
  | .coin l r => l.size + r.size
  | .one _ l => l.size + l.size

/-- **Where it was asked for already.** `f` is a form in which the coin of a waiting field is there, and `g` the form without
it. The coin is put at the end of each path that doesn't have it. -/
def comp : Form α → Form α → Form α
  | .out b, _ => .coin (.out b) (.out b)
  | .coin l r, g => if l = g ∧ r = g then .coin l r else match g with
    | .coin l' r' => .coin (comp l l') (comp r r')
    | _ => .coin l r
  | .one i l, .one _ l' => .one i (comp l l')
  | f, _ => f

/-- A waiting field has at most one coin on each path. If the number of leaves is twice that without it, each path has it. -/
theorem full (ha : s a = false) : ∀ (e : Piece α) {K : α → Bool}, K a = false →
    (form s K e).size ≤ (form s (add K a) e).size + (form s (add K a) e).size ∧
      ((form s (add K a) e).size + (form s (add K a) e).size ≤ (form s K e).size → form s K (last a e) = form s K e) := by
  have both : ∀ {x x' y y' : Nat}, x ≤ y + y → x' ≤ y' + y' → x + x' ≤ (y + y') + (y + y') ∧
      ((y + y') + (y + y') ≤ x + x' → y + y ≤ x ∧ y' + y' ≤ x') := fun {x x' y y'} h h' => by
    have e : (y + y') + (y + y') = (y + y) + (y' + y') := Nat.add_add_add_comm _ _ _ _
    rw [e]
    refine ⟨Nat.add_le_add h h', fun k => ⟨?_, ?_⟩⟩
    · exact Nat.le_of_add_le_add_right (Nat.le_trans k (Nat.add_le_add_left h' _))
    · exact Nat.le_of_add_le_add_left (Nat.le_trans k (Nat.add_le_add_right h _))
  intro e
  induction e with
  | out b => exact fun _ => ⟨Nat.le_succ 1, fun h => absurd h (Nat.not_succ_le_self 1)⟩
  | toss e₀ e₁ h₀ h₁ =>
    intro K h
    obtain ⟨p, q⟩ := both (h₀ h).1 (h₁ h).1
    refine ⟨p, fun k => ?_⟩
    show Form.coin _ _ = Form.coin _ _
    rw [(h₀ h).2 (q k).1, (h₁ h).2 (q k).2]
  | ask i e ih =>
    intro K h
    show _ ∧ (_ → form s K (.ask i (last a e)) = _)
    by_cases e' : i = a
    · rw [e', form_wait h ha, form_known (add_self K a), form_wait h ha, last_known e (add_self K a)]
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
    have h' : add K i a = false := (add_ne K (Ne.symm e')).trans h
    have same : add K a i = K i := add_ne K e'
    obtain ⟨p, q⟩ := both (ih h').1 (ih h').1
    refine ask_cases K s i (fun k => ?_) (fun k hs => ?_) fun k hs => ?_
    · rw [form_known k, form_known k, form_known (same.trans k)]; exact ih h
    · rw [form_shown k hs, form_shown k hs, form_shown (same.trans k) hs, add_comm]
      exact ⟨p, fun k' => by rw [(ih h').2 (q k').1]⟩
    · rw [form_wait k hs, form_wait k hs, form_wait (same.trans k) hs, add_comm]
      exact ⟨p, fun k' => by rw [(ih h').2 (q k').1]⟩

theorem comp_coin {l r l' r' x y : Form α} (h : (l'.size + r'.size) + (l'.size + r'.size) ≤ l.size + r.size →
      Form.coin x y = .coin l r) (hl : x = comp l l') (hr : y = comp r r') :
    Form.coin x y = comp (.coin l r) (.coin l' r') := by
  show _ = if l = .coin l' r' ∧ r = .coin l' r' then Form.coin l r else .coin (comp l l') (comp r r')
  by_cases c : l = .coin l' r' ∧ r = .coin l' r'
  · rw [ite_eq_left c]
    exact h (by rw [c.1, c.2]; exact Nat.le_refl _)
  · rw [ite_eq_right c, hl, hr]

theorem last_wait (ha : s a = false) : ∀ (e : Piece α) {K : α → Bool}, K a = false →
    form s K (last a e) = comp (form s K e) (form s (add K a) e)
  | .out _, _, h => form_wait h ha
  | .toss e₀ e₁, _, h => comp_coin (full ha (.toss e₀ e₁) h).2 (last_wait ha e₀ h) (last_wait ha e₁ h)
  | .ask i e, K, h => by
    have f := (full ha (.ask i e) h).2
    show form s K (.ask i (last a e)) = _
    by_cases e' : i = a
    · rw [e', form_wait h ha, form_known (add_self K a), form_wait h ha, last_known e (add_self K a)]
      exact (ite_eq_left ⟨rfl, rfl⟩).symm
    have h' : add K i a = false := (add_ne K (Ne.symm e')).trans h
    have same : add K a i = K i := add_ne K e'
    have f : _ → form s K (.ask i (last a e)) = _ := f
    refine ask_cases K s i (fun k => ?_) (fun k hs => ?_) fun k hs => ?_
    · rw [form_known k, form_known k, form_known (same.trans k)]; exact last_wait ha e h
    · rw [form_shown k hs, form_shown k hs, form_shown (same.trans k) hs, last_wait ha e h', add_comm K a]; rfl
    · rw [form_wait k hs, form_wait k hs, form_wait (same.trans k) hs, add_comm K a] at f ⊢
      exact comp_coin f (last_wait ha e h') (last_wait ha e h')

/-- **A field at the end adds nothing new**: pieces with the same forms have the same forms then. -/
theorem form_last {e e' : Piece α} (h : ∀ K, form s K e = form s K e') (a : α) (K : α → Bool) :
    form s K (last a e) = form s K (last a e') := by
  cases hk : K a with
  | true => rw [last_known e hk, last_known e' hk, h]
  | false => cases hs : s a with
    | true => rw [last_shown hs e hk, last_shown hs e' hk, h]
    | false => rw [last_wait hs e hk, last_wait hs e' hk, h, h]

theorem form_lasts : ∀ (t : List α) {e e' : Piece α}, (∀ K, form s K e = form s K e') → ∀ K,
    form s K (lasts t e) = form s K (lasts t e')
  | [], _, _, h => h
  | a :: t, _, _, h => form_lasts t (form_last h a)

end Last

/-! ## Shown fields before the result -/

/-- The form, if the fields `D` are known too. -/
def Form.drop (D : α → Bool) : Form α → Form α
  | .out b => .out b
  | .coin l r => .coin (l.drop D) (r.drop D)
  | .one i l => if D i then l.drop D else .one i (l.drop D)

theorem form_drop {s D : α → Bool} : ∀ (e : Piece α) {K₀ K : α → Bool}, (∀ i, s i = false → K i = K₀ i) →
    (∀ i, s i = true → K i = (K₀ i || D i)) → form s K e = (form s K₀ e).drop D
  | .out _, _, _, _, _ => rfl
  | .toss e₀ e₁, _, _, h, h' => by
    show Form.coin _ _ = Form.coin _ _
    rw [form_drop e₀ h h', form_drop e₁ h h']
  | .ask i e, K₀, K, h, h' => by
    have both : (∀ j, s j = false → add K i j = add K₀ i j) ∧ ∀ j, s j = true → add K i j = (add K₀ i j || D j) :=
      ⟨fun j hj => by show (K j || _) = (K₀ j || _); rw [h j hj], fun j hj => by
        show (K j || _) = (K₀ j || _ || _)
        rw [h' j hj, Bool.or_assoc, Bool.or_assoc, Bool.or_comm (D j)]⟩
    refine ask_cases K₀ s i (fun k => ?_) (fun k hs => ?_) fun k hs => ?_
    · have : K i = true := by
        cases hs : s i with
        | false => rw [h i hs, k]
        | true => rw [h' i hs, k]; rfl
      rw [form_known k, form_known this]; exact form_drop e h h'
    · rw [form_shown k hs]
      cases hd : D i with
      | true =>
        rw [form_known (by rw [h' i hs, hd, Bool.or_true])]
        refine (form_drop e (K₀ := add K₀ i) (fun j hj => ?_) fun j hj => ?_).trans (ite_eq_left hd).symm
        · rw [h j hj, add_ne K₀ fun e => by rw [e, hs] at hj; cases hj]
        · by_cases e : j = i
          · rw [e, add_self, h' i hs, hd, Bool.or_true]; rfl
          · rw [add_ne K₀ e, h' j hj]
      | false =>
        rw [form_shown (by rw [h' i hs, hd, k]; rfl) hs, form_drop e both.1 both.2]
        exact (ite_eq_right (by rw [hd]; exact nofun)).symm
    · rw [form_wait k hs, form_wait ((h i hs).trans k) hs, form_drop e both.1 both.2]; rfl

/-! ## The whole form is seen -/

section Inj

variable {s : α → Bool} {own : α → Fin 4}

/-- The value of a known field stays as it is. -/
theorem stays (inj : ∀ i j, own i = own j → i = j) {i : α} (hi : s i = true) {v : Bool} : ∀ {f : Form α} {K : α → Bool} {S : St},
    Fresh s K f → K i = true → S (own i) = some v → (view own (report s own [i]) f S).All fun l => ∃ b, l = [b, v]
  | .out b, _, S, _, _, h => ⟨b, by
      show [b, value s i ((S (own i)).getD false)] = _
      rw [h]; unfold value; rw [ite_eq_left hi]; rfl⟩
  | .coin _ _, _, _, hf, hk, h => ⟨stays inj hi hf.1 hk h, stays inj hi hf.2 hk h⟩
  | .one j _, K, S, hf, hk, h => by
    have ne : own i ≠ own j := fun e => Bool.false_ne_true (hf.1.symm.trans (inj i j e ▸ hk))
    have hk' : add K j i = true := by unfold add; rw [hk, Bool.true_or]
    exact ⟨stays inj hi hf.2.2 hk' ((set_ne S _ ne).trans h), stays inj hi hf.2.2 hk' ((set_ne S _ ne).trans h)⟩

theorem one_only {t : Tree (List Bool)} {v v' : Bool} (h : t.All fun l => ∃ b, l = [b, v])
    (h' : t.All fun l => ∃ b, l = [b, v']) : v = v' :=
  ((h.and h').imp (q := fun _ => v = v') fun _ h => by
    obtain ⟨⟨b, e⟩, b', e'⟩ := h
    exact (List.cons.inj (List.cons.inj (e.symm.trans e')).2).1).any

theorem then_ne {i j : α} {l : Form α} (h : j ≠ i) : (Form.one j l).then i = .one j (l.then i) := ite_eq_right h
theorem then_self {i : α} {l : Form α} : (Form.one i l).then i = .one i l := ite_eq_left rfl

/-- **A field that isn't known yet shows both values.** -/
theorem shows_both (inj : ∀ i j, own i = own j → i = j) {i : α} (hi : s i = true) (v : Bool) : ∀ {f : Form α} {K : α → Bool}
    {S : St}, Fresh s K f → K i = false → ¬ (view own (report s own [i]) (f.then i) S).All fun l => ∃ b, l = [b, v]
  | .out b, K, S, _, _, h => by
    have h₀ := one_only h.1 (stays (f := .out b) (K := add K i) inj hi trivial (add_self K i) (set_own S _ false))
    have h₁ := one_only h.2 (stays (f := .out b) (K := add K i) inj hi trivial (add_self K i) (set_own S _ true))
    exact nomatch h₀.symm.trans h₁
  | .coin _ _, _, _, hf, hk, h => shows_both inj hi v hf.1 hk h.1
  | .one j l, K, S, hf, hk, h => by
    by_cases e : j = i
    · subst e
      rw [then_self] at h
      have h₀ := one_only h.1 (stays inj hi hf.2.2 (add_self K j) (set_own S _ false))
      have h₁ := one_only h.2 (stays inj hi hf.2.2 (add_self K j) (set_own S _ true))
      exact nomatch h₀.symm.trans h₁
    · rw [then_ne e] at h
      exact shows_both inj hi v hf.2.2 ((add_ne K (Ne.symm e)).trans hk) h.1

/-- A request for `i` at the root differs from anything after which `i` isn't known. -/
theorem no_root (inj : ∀ i j, own i = own j → i = j) {i : α} {l m : Form α} {K K' : α → Bool} {S S' : St}
    (hf : Fresh s K (.one i l)) (hm : Fresh s K' m) (hk : K' i = false) :
    view own (report s own [i]) l (S.set (own i) false) ≠ view own (report s own [i]) (m.then i) S' := fun h =>
  shows_both inj hf.2.1 false hm hk (h ▸ stays inj hf.2.1 hf.2.2 (add_self K i) (set_own S _ false))

/-- **The whole form is seen**, by the clients that ask for nothing or for one field after the result. -/
theorem form_inj (inj : ∀ i j, own i = own j → i = j) : ∀ {f f' : Form α} {K : α → Bool} {S : St}, Fresh s K f → Fresh s K f' →
    view own (report s own []) f S = view own (report s own []) f' S →
    (∀ i, s i = true → K i = false → view own (report s own [i]) (f.then i) S = view own (report s own [i]) (f'.then i) S) →
    f = f'
  | .out _, .out _, _, _, _, _, h, _ => congrArg _ (List.cons.inj (Tree.leaf.inj h)).1
  | .out _, .coin _ _, _, _, _, _, h, _ => nomatch h
  | .out _, .one _ _, _, _, _, _, h, _ => nomatch h
  | .coin _ _, .out _, _, _, _, _, h, _ => nomatch h
  | .one _ _, .out _, _, _, _, _, h, _ => nomatch h
  | .coin _ _, .coin _ _, _, _, hf, hf', h, k => by
    rw [form_inj inj hf.1 hf'.1 (Tree.node.inj h).1 fun i hi hk => (Tree.node.inj (k i hi hk)).1,
      form_inj inj hf.2 hf'.2 (Tree.node.inj h).2 fun i hi hk => (Tree.node.inj (k i hi hk)).2]
  | .one i _, .coin _ _, _, _, hf, hf', _, k => by
    have := k i hf.2.1 hf.1
    rw [then_self] at this
    exact (no_root inj hf hf'.1 hf.1 (Tree.node.inj this).1).elim
  | .coin _ _, .one i _, _, _, hf, hf', _, k => by
    have := k i hf'.2.1 hf'.1
    rw [then_self] at this
    exact (no_root inj hf' hf.1 hf'.1 (Tree.node.inj this).1.symm).elim
  | .one i l, .one j l', K, S, hf, hf', h, k => by
    by_cases e : j = i
    · subst e
      rw [form_inj inj hf.2.2 hf'.2.2 (Tree.node.inj h).1 fun m hm hk => by
        have ne : m ≠ j := fun e => by rw [e, add_self] at hk; cases hk
        have := k m hm ((add_ne K ne).symm.trans hk)
        rw [then_ne (Ne.symm ne), then_ne (Ne.symm ne)] at this
        exact (Tree.node.inj this).1]
    · have := k i hf.2.1 hf.1
      rw [then_self, then_ne e] at this
      exact (no_root inj hf hf'.2.2 ((add_ne K (Ne.symm e)).trans hf.1) (Tree.node.inj this).1).elim

/-- In one state that knows the fields `K`, the client sees the form. -/
theorem form_of_later (inj : ∀ i j, own i = own j → i = j) {e e' : Piece α} {K : α → Bool} {S : St} (hk : Knows own S K)
    (h : later (field s own) e [] S = later (field s own) e' [] S)
    (k : ∀ i, s i = true → K i = false → later (field s own) e [i] S = later (field s own) e' [i] S) :
    form s K e = form s K e' := by
  rw [later_form inj e [] hk, later_form inj e' [] hk] at h
  refine form_inj inj (form_fresh e K) (form_fresh e' K) h fun i hi hK => ?_
  have := k i hi hK
  rw [later_form inj e [i] hk, later_form inj e' [i] hk] at this
  rw [← last_shown hi e hK, ← last_shown hi e' hK]
  exact this

/-- **Which orders are enough.** Two pieces agree in all orders, if they agree in those that ask for some waiting fields, the
result, and then nothing or one field that shows its coin. `list` gives the waiting fields that are asked for. -/
theorem own_all (inj : ∀ i j, own i = own j → i = j) {e e' : Piece α} (list : (α → Bool) → List α)
    (hl : ∀ K, (∀ i, K i = true → s i = false) → ∀ i, i ∈ list K ↔ K i = true)
    (h : ∀ K, (∀ i, K i = true → s i = false) → obs (field s own) e (list K) [] = obs (field s own) e' (list K) [] ∧
      ∀ i, s i = true → obs (field s own) e (list K) [i] = obs (field s own) e' (list K) [i]) (g t : List α) :
    obs (field s own) e g t = obs (field s own) e' g t := by
  have waits : ∀ K, (∀ i, K i = true → s i = false) → form s K e = form s K e' := fun K hK => by
    have h₀ := (obs_later inj _ _).mp (h K hK).1
    have h₁ : ∀ i, s i = true → _ := fun i hi => (obs_later inj _ _).mp ((h K hK).2 i hi)
    have eq : (fun i => decide (i ∈ list K)) = K := funext fun i => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, hl K hK]
    rw [eq] at h₀ h₁
    -- One of the states that the fields before the result can leave is enough.
    have first : ∀ t : Tree (List Bool × St), ∃ x, ∀ p : List Bool × St → Prop, t.All p → p x := fun t => by
      induction t with
      | leaf y => exact ⟨y, fun _ h => h⟩
      | node _ _ h₀ _ => obtain ⟨x, hx⟩ := h₀; exact ⟨x, fun p h => hx p h.1⟩
    obtain ⟨x, hx⟩ := first (reads (field s own) (list K) St.none)
    exact form_of_later inj (hx _ h₀).1 (hx _ h₀).2 fun i hi _ => (hx _ (h₁ i hi)).2
  have all : ∀ K, form s K e = form s K e' := fun K => by
    have a : ∀ i, s i = false → K i = (K i && !s i) := fun i hi => by rw [hi]; exact (Bool.and_true _).symm
    have b : ∀ i, s i = true → K i = ((K i && !s i) || K i) := fun i hi => by rw [hi]; cases K i <;> rfl
    rw [form_drop e a b, form_drop e' a b, waits _ fun i hi => ?_]
    cases hs : s i with
    | false => rfl
    | true => rw [hs] at hi; cases hk : K i <;> rw [hk] at hi <;> cases hi
  exact obs_of_form inj (form_lasts t all _)

end Inj

end Cleap.Trace.Obs.Coins.OwnCoin
