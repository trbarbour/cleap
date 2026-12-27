import Cleap.Bridge.REP66Shared

/-!
# Cleap.Bridge.REP86Form: two fields that show both values (step REP86)

doc/TASK-LEAN-AFTER-928.md, "REP86"; doc/DESIGN.md D24, Q22. The environment is known, and all fields but `a` and `b` have been
asked for.

* `two`: what a piece still does then. It tosses coins, asks for one of the two fields, tosses, asks for the other one, and
  tosses.
* `Mutual F a b S`: in the state `S` each of the two fields shows both values, and still does once the other one is known.
* **`two_eq`**: in such a state the client that asks for `a` and `b` after the result sees all of `two`. If one field is asked
  for first, then on each path its value is fixed before the other one's (`Early`), so the client sees which one it is. And a toss
  before it makes the least depth at which its value is fixed larger (`fixed`), so the client sees that too.
* **`both_last`**: `two` doesn't speak of the state. So one such state is enough: two pieces that agree there agree in each
  order that asks for one of the two fields last, after the result, in all states.
-/

namespace Cleap.Trace.Obs.Coins.LastTwo

open KicsLean
open FieldsEnv
open Tree (leaf node All)

/-! ## Trees -/

section Trees

variable {β γ δ : Type}

theorem bind_bind {f : β → Tree γ} {k : γ → Tree δ} : ∀ t : Tree β, (t.bind f).bind k = t.bind fun x => (f x).bind k
  | leaf _ => rfl
  | node t₀ t₁ => by
    show node _ _ = node _ _
    rw [bind_bind t₀, bind_bind t₁]

theorem bind_congr {f f' : β → Tree γ} {t : Tree β} (h : t.All fun y => f y = f' y) : t.bind f = t.bind f' :=
  Tree.bind_eq_iff.mpr h

theorem all_of {p : β → Prop} (h : ∀ y, p y) : ∀ t : Tree β, t.All p
  | leaf _ => h _
  | node t₀ t₁ => ⟨all_of h t₀, all_of h t₁⟩

theorem all_leaf {t : Tree β} : (t.bind leaf) = t := by
  induction t with
  | leaf _ => rfl
  | node _ _ h₀ h₁ => show node _ _ = _; rw [h₀, h₁]

/-- What holds at each result holds, if it doesn't speak of the result. -/
theorem any {P : Prop} : ∀ {t : Tree β}, (t.All fun _ => P) → P
  | leaf _, h => h
  | node _ _, h => any h.1

/-- Some result has this property. -/
def Some (p : β → Prop) : Tree β → Prop
  | leaf y => p y
  | node t₀ t₁ => Some p t₀ ∨ Some p t₁

theorem Some.both {p q : β → Prop} : ∀ {t : Tree β}, Some p t → t.All q → Some (fun y => p y ∧ q y) t
  | leaf _, h, h' => ⟨h, h'⟩
  | node _ _, .inl h, h' => .inl (h.both h'.1)
  | node _ _, .inr h, h' => .inr (h.both h'.2)

theorem Some.elim {p : β → Prop} {P : Prop} (hp : ∀ y, p y → P) : ∀ {t : Tree β}, Some p t → P
  | leaf _, h => hp _ h
  | node _ _, .inl h => h.elim hp
  | node _ _, .inr h => h.elim hp

theorem Some.imp_ {p q : β → Prop} (h : ∀ y, p y → q y) : ∀ {t : Tree β}, Some p t → Some q t
  | leaf _, ht => h _ ht
  | node _ _, .inl ht => .inl (ht.imp_ h)
  | node _ _, .inr ht => .inr (ht.imp_ h)

/-- The label `p` has one value in the whole tree. -/
def Const (p : β → Bool) (t : Tree β) : Prop := ∃ v, t.All fun y => p y = v

theorem Const.left {p : β → Bool} {t₀ t₁ : Tree β} : Const p (node t₀ t₁) → Const p t₀ := fun ⟨v, h⟩ => ⟨v, h.1⟩

/-- After each result of `t` comes a tree that has the label of this result. -/
abbrev Keeps (q : β → Bool) (p : γ → Bool) (t : Tree β) (f : β → Tree γ) : Prop := t.All fun x => (f x).All fun y => p y = q x

theorem const_bind {q : β → Bool} {p : γ → Bool} {f : β → Tree γ} {t : Tree β} (hf : Keeps q p t f) :
    Const p (t.bind f) ↔ Const q t := by
  refine ⟨fun ⟨v, h⟩ => ⟨v, ?_⟩, fun ⟨v, h⟩ => ⟨v, all_bind.mpr ?_⟩⟩
  · exact (hf.and (all_bind.mp h)).imp fun x hx => any ((hx.1.and hx.2).imp fun y hy => hy.1.symm.trans hy.2)
  · exact (hf.and h).imp fun x hx => hx.1.imp fun y hy => hy.trans hx.2

/-- At the depth `n` there is a place from which on the label is fixed. -/
def fixed (p : β → Bool) : Nat → Tree β → Prop
  | 0, t => Const p t
  | _ + 1, leaf _ => False
  | n + 1, node t₀ t₁ => fixed p n t₀ ∨ fixed p n t₁

theorem fixed_some (p : β → Bool) : ∀ t : Tree β, ∃ n, fixed p n t
  | leaf y => ⟨0, p y, rfl⟩
  | node t₀ _ => let ⟨n, h⟩ := fixed_some p t₀; ⟨n + 1, .inl h⟩

theorem fixed_up {q : β → Bool} {p : γ → Bool} {f : β → Tree γ} : ∀ {t : Tree β} {n : Nat}, Keeps q p t f →
    fixed q n t → fixed p n (t.bind f)
  | _, 0, hf, h => (const_bind hf).mpr h
  | node _ _, _ + 1, hf, .inl h => .inl (fixed_up hf.1 h)
  | node _ _, _ + 1, hf, .inr h => .inr (fixed_up hf.2 h)

theorem fixed_down {q : β → Bool} {p : γ → Bool} {f : β → Tree γ} : ∀ {t : Tree β} {n : Nat}, Keeps q p t f →
    fixed p n (t.bind f) → ∃ m, m ≤ n ∧ fixed q m t
  | _, 0, hf, h => ⟨0, Nat.le_refl _, (const_bind hf).mp h⟩
  | leaf x, _ + 1, _, _ => ⟨0, Nat.zero_le _, q x, rfl⟩
  | node _ _, _ + 1, hf, .inl h => let ⟨m, hm, h⟩ := fixed_down hf.1 h; ⟨m + 1, Nat.succ_le_succ hm, .inl h⟩
  | node _ _, _ + 1, hf, .inr h => let ⟨m, hm, h⟩ := fixed_down hf.2 h; ⟨m + 1, Nat.succ_le_succ hm, .inr h⟩

/-- A tree that starts with a reading of `T`, whose label is `q`. -/
def Starts (q : β → Bool) (p : γ → Bool) (T : Tree β) (s : Tree γ) : Prop := ∃ f, Keeps q p T f ∧ s = T.bind f

/-- Coins before the reading don't fix the label. -/
theorem fixed_tosses {q : β → Bool} {p : γ → Bool} {T : Tree β} {G : δ → Tree γ} : ∀ {k : Tree δ} {n : Nat},
    (k.All fun d => Starts q p T (G d)) → fixed p n (k.bind G) → ∃ m, m ≤ n ∧ fixed q m T
  | leaf _, _, ⟨_, hf, e⟩, h => fixed_down hf (show fixed p _ _ from e ▸ h)
  | node _ _, 0, hG, h => fixed_tosses (n := 0) hG.1 (Const.left h)
  | node _ _, _ + 1, hG, .inl h => let ⟨m, hm, h⟩ := fixed_tosses hG.1 h; ⟨m, Nat.le_succ_of_le hm, h⟩
  | node _ _, _ + 1, hG, .inr h => let ⟨m, hm, h⟩ := fixed_tosses hG.2 h; ⟨m, Nat.le_succ_of_le hm, h⟩

/-- **A reading that shows both values isn't hidden behind a coin.** -/
theorem no_toss {q : β → Bool} {p : γ → Bool} {T : Tree β} (hT : ¬ Const q T) {s : Tree γ} (hs : Starts q p T s)
    {G : δ → Tree γ} {k₀ k₁ : Tree δ} (h₀ : k₀.All fun d => Starts q p T (G d)) (h₁ : k₁.All fun d => Starts q p T (G d)) :
    s ≠ node (k₀.bind G) (k₁.bind G) := by
  intro e
  obtain ⟨f, hf, rfl⟩ := hs
  have none_ : ∀ n m, m ≤ n → ¬ fixed q m T := by
    intro n
    induction n with
    | zero => exact fun m hm h => hT (by cases Nat.le_zero.mp hm; exact h)
    | succ n ih =>
      intro m hm h
      cases m with
      | zero => exact hT h
      | succ m =>
        have := fixed_up hf h
        rw [e] at this
        rcases this with h | h
        · obtain ⟨m', hm', h⟩ := fixed_tosses h₀ h
          exact ih m' (Nat.le_trans hm' (Nat.le_of_succ_le_succ hm)) h
        · obtain ⟨m', hm', h⟩ := fixed_tosses h₁ h
          exact ih m' (Nat.le_trans hm' (Nat.le_of_succ_le_succ hm)) h
  obtain ⟨n, h⟩ := fixed_some q T
  exact none_ n n (Nat.le_refl n) h

/-- From each place on, `q` is fixed if `p` is. -/
def Early (q p : β → Bool) : Tree β → Prop
  | leaf _ => True
  | node t₀ t₁ => (Const p (node t₀ t₁) → Const q (node t₀ t₁)) ∧ Early q p t₀ ∧ Early q p t₁

theorem Early.here {q p : β → Bool} : ∀ {t : Tree β}, Early q p t → Const p t → Const q t
  | leaf y, _, _ => ⟨q y, rfl⟩
  | node _ _, h, h' => h.1 h'

theorem Early.of_const {q p : β → Bool} {v : Bool} : ∀ {t : Tree β}, (t.All fun y => q y = v) → Early q p t
  | leaf _, _ => trivial
  | node _ _, h => ⟨fun _ => ⟨v, h⟩, .of_const h.1, .of_const h.2⟩

theorem Early.after {q p : γ → Bool} {f : β → Tree γ} : ∀ {t : Tree β}, Early q p (t.bind f) → t.All fun x => Early q p (f x)
  | leaf _, h => h
  | node _ _, h => ⟨h.2.1.after, h.2.2.after⟩

theorem open_bind {p : γ → Bool} {f : β → Tree γ} : ∀ {t : Tree β}, (t.All fun x => ¬ Const p (f x)) → ¬ Const p (t.bind f)
  | leaf _, h => h
  | node _ _, h => fun h' => open_bind h.1 h'.left

/-- If `q` is read first, and `p` still shows both values then, then `q` is fixed before `p`. -/
theorem Early.of_bind {r : β → Bool} {q p : γ → Bool} {f : β → Tree γ} : ∀ {t : Tree β}, Keeps r q t f →
    (t.All fun x => ¬ Const p (f x)) → Early q p (t.bind f)
  | leaf _, hf, _ => .of_const hf
  | node _ _, hf, ho => ⟨fun h => (open_bind (t := node _ _) ho h).elim, .of_bind hf.1 ho.1, .of_bind hf.2 ho.2⟩

theorem results_inj {f : β → γ} (hf : ∀ y y', f y = f y' → y = y') : ∀ {t s : Tree β},
    (t.bind fun y => leaf (f y)) = (s.bind fun y => leaf (f y)) → t = s
  | leaf _, leaf _, h => congrArg _ (hf _ _ (Tree.leaf.inj h))
  | leaf _, node _ _, h => nomatch h
  | node _ _, leaf _, h => nomatch h
  | node _ _, node _ _, h => by
    obtain ⟨h₀, h₁⟩ := Tree.node.inj h
    rw [results_inj hf h₀, results_inj hf h₁]

/-! ## One field is left -/

/-- Toss the coins of `k`, read `T`, and toss again. The client sees the result and what was read. -/
def show₁ (mk : Bool → β → γ) (T : Tree β) (k : Tree (Tree Bool)) : Tree γ :=
  k.bind fun k₀ => T.bind fun x => k₀.bind fun r => leaf (mk r x)

variable {mk : Bool → β → γ} {q : β → Bool} {p : γ → Bool} {T : Tree β}

theorem starts₁ (hp : ∀ r x, p (mk r x) = q x) (k₀ : Tree Bool) :
    Starts q p T (T.bind fun x => k₀.bind fun r => leaf (mk r x)) :=
  ⟨_, all_of (fun x => all_bind.mpr (all_of (fun r => hp r x) k₀)) T, rfl⟩

/-- **If the field shows both values, then the client sees when it is read.** -/
theorem show₁_inj (hT : ¬ Const q T) (hp : ∀ r x, p (mk r x) = q x) (hr : ∀ x r r', mk r x = mk r' x → r = r') :
    ∀ {k k' : Tree (Tree Bool)}, show₁ mk T k = show₁ mk T k' → k = k'
  | leaf _, leaf _, h => congrArg _ (any ((Tree.bind_eq_iff.mp (show T.bind _ = T.bind _ from h)).imp
    fun x hx => results_inj (hr x) hx))
  | leaf k₀, node _ _, h => (no_toss (p := p) hT (starts₁ hp k₀) (all_of (starts₁ hp) _) (all_of (starts₁ hp) _) h).elim
  | node _ _, leaf k₀, h => (no_toss (p := p) hT (starts₁ hp k₀) (all_of (starts₁ hp) _) (all_of (starts₁ hp) _) h.symm).elim
  | node _ _, node _ _, h => by
    obtain ⟨h₀, h₁⟩ := Tree.node.inj h
    rw [show₁_inj hT hp hr h₀, show₁_inj hT hp hr h₁]

end Trees

/-! ## What is known stays known -/

/-- The state `S'` has all that `S` has. -/
def Ext (S S' : St) : Prop := ∀ j k, S j = some k → S' j = some k

theorem Ext.set {S : St} {j : Fin 4} (hj : S j = .none) (k : Bool) : Ext S (S.set j k) := fun i b hi => by
  unfold St.set
  rw [ite_eq_right (fun e => by rw [e, hj] at hi; cases hi)]
  exact hi

theorem read_ext : ∀ (f : Field) (S : St), (f.read S).All fun x => Ext S x.2
  | .out _, _ => fun _ _ h => h
  | .see j f₀ f₁, S => by
    unfold Field.read
    cases hj : S j with
    | none => exact ⟨(read_ext f₀ _).imp fun _ h i b hi => h i b (Ext.set hj _ i b hi),
        (read_ext f₁ _).imp fun _ h i b hi => h i b (Ext.set hj _ i b hi)⟩
    | some k => cases k with
      | false => exact read_ext f₀ S
      | true => exact read_ext f₁ S

theorem known_ext {v : Bool} : ∀ (f : Field) {S S' : St}, f.read S = .leaf (v, S) → Ext S S' → f.read S' = .leaf (v, S')
  | .out _, _, _, h, _ => by cases h; rfl
  | .see j f₀ f₁, S, S', h, hS => by
    unfold Field.read at h ⊢
    cases hj : S j with
    | none => rw [hj] at h; cases h
    | some k =>
      rw [hj] at h
      rw [hS j k hj]
      cases k with
      | false => exact known_ext f₀ h hS
      | true => exact known_ext f₁ h hS

/-- A field that has been read is known, with its value. -/
theorem read_known : ∀ (f : Field) (S : St), (f.read S).All fun x => f.read x.2 = .leaf (x.1, x.2)
  | .out _, _ => rfl
  | .see j f₀ f₁, S => by
    have step : ∀ (k : Bool) (f : Field) (S' : St), S' j = some k → f = (if k then f₁ else f₀) →
        ((f.read S').All fun x => f.read x.2 = .leaf (x.1, x.2)) →
        (f.read S').All fun x => (Field.see j f₀ f₁).read x.2 = .leaf (x.1, x.2) := fun k f S' hk hf h =>
      (h.and (read_ext f S')).imp fun x hx => by
        unfold Field.read
        rw [hx.2 j k hk]
        cases k with
        | false => cases hf; exact hx.1
        | true => cases hf; exact hx.1
    unfold Field.read
    cases hj : S j with
    | none => exact ⟨step false f₀ _ (ite_eq_left rfl) rfl (read_known f₀ _),
        step true f₁ _ (ite_eq_left rfl) rfl (read_known f₁ _)⟩
    | some k => cases k with
      | false => exact step false f₀ S hj rfl (read_known f₀ S)
      | true => exact step true f₁ S hj rfl (read_known f₁ S)

section Pieces

variable {α : Type} (F : α → Field)

/-- The field is known: to read it takes no coin. -/
def Known (S : St) (i : α) : Prop := ∃ v, (F i).read S = .leaf (v, S)

variable {F}

theorem Known.ext {S S' : St} {i : α} (h : Known F S i) (hS : Ext S S') : Known F S' i :=
  let ⟨v, hv⟩ := h; ⟨v, known_ext _ hv hS⟩

theorem reads_known : ∀ (g : List α) (S : St), (reads F g S).All fun x => Ext S x.2 ∧ ∀ i ∈ g, Known F x.2 i
  | [], _ => ⟨fun _ _ h => h, fun _ h => (List.not_mem_nil h).elim⟩
  | i :: g, S => ((read_known (F i) S).and (read_ext (F i) S)).bind fun x hx => (reads_known g x.2).bind fun y hy => by
    refine ⟨fun j k h => hy.1 j k (hx.2 j k h), fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨x.1, known_ext _ hx.1 hy.1⟩
    · exact hy.2 l hl

theorem later_ask {e : Piece α} {i : α} {t : List α} {S : St} :
    later F (.ask i e) t S = ((F i).read S).bind fun x => later F e t x.2 := bind_bind _

theorem later_skip {e : Piece α} {i : α} {t : List α} {S : St} (h : Known F S i) : later F (.ask i e) t S = later F e t S := by
  obtain ⟨_, h⟩ := h
  rw [later_ask, h]
  rfl

/-! ## The form of a piece -/

/-- What the piece does if all fields are known. -/
def all : Piece α → Tree Bool
  | .out r => leaf r
  | .ask _ e => all e
  | .toss e₀ e₁ => node (all e₀) (all e₁)

variable [DecidableEq α]

/-- What it does if all fields but `i` are known: the coins before `i` is asked for, and those after. If it never asks for `i`,
then the client does so after the result. -/
def one (i : α) : Piece α → Tree (Tree Bool)
  | .out r => leaf (leaf r)
  | .ask j e => if j = i then leaf (all e) else one i e
  | .toss e₀ e₁ => node (one i e₀) (one i e₁)

/-- What it does if all fields but `a` and `b` are known: the coins before one of them is asked for, whether that is `a`, and
the rest. -/
def two (a b : α) : Piece α → Tree (Bool × Tree (Tree Bool))
  | .out r => leaf (true, leaf (leaf r))
  | .ask j e => if j = a then leaf (true, one b e) else if j = b then leaf (false, one a e) else two a b e
  | .toss e₀ e₁ => node (two a b e₀) (two a b e₁)

theorem all_one (i : α) : ∀ e : Piece α, all e = (one i e).bind id
  | .out _ => rfl
  | .ask j e => by
    show all e = (if j = i then leaf (all e) else one i e).bind id
    by_cases h : j = i
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; exact all_one i e
  | .toss e₀ e₁ => by
    show node _ _ = node _ _
    rw [all_one i e₀, all_one i e₁]

/-- The form for one field is part of the form for two. -/
theorem one_first {a b : α} : ∀ e : Piece α,
    one a e = (two a b e).bind fun y => if y.1 then leaf (y.2.bind id) else y.2
  | .out _ => rfl
  | .ask j e => by
    show (if j = a then leaf (all e) else one a e) =
      (if j = a then leaf (true, one b e) else if j = b then leaf (false, one a e) else two a b e).bind _
    by_cases h : j = a
    · rw [ite_eq_left h, ite_eq_left h, all_one b e]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases h' : j = b
      · rw [ite_eq_left h']; rfl
      · rw [ite_eq_right h']; exact one_first e
  | .toss e₀ e₁ => by
    show node _ _ = node _ _
    rw [one_first (b := b) e₀, one_first (b := b) e₁]

theorem one_second {a b : α} (hab : a ≠ b) : ∀ e : Piece α,
    one b e = (two a b e).bind fun y => if y.1 then y.2 else leaf (y.2.bind id)
  | .out _ => rfl
  | .ask j e => by
    show (if j = b then leaf (all e) else one b e) =
      (if j = a then leaf (true, one b e) else if j = b then leaf (false, one a e) else two a b e).bind _
    by_cases h : j = a
    · rw [ite_eq_left h, ite_eq_right fun h' => hab (h.symm.trans h')]; rfl
    · rw [ite_eq_right h]
      by_cases h' : j = b
      · rw [ite_eq_left h', ite_eq_left h', all_one a e]; rfl
      · rw [ite_eq_right h', ite_eq_right h']; exact one_second hab e
  | .toss e₀ e₁ => by
    show node _ _ = node _ _
    rw [one_second hab e₀, one_second hab e₁]

/-! ## What the client sees -/

omit [DecidableEq α] in
theorem later_all {S : St} {t : List α} {vs : List Bool} (hS : ∀ i, Known F S i) (ht : reads F t S = leaf (vs, S)) :
    ∀ e : Piece α, later F e t S = (all e).bind fun r => leaf (r :: vs)
  | .out r => by unfold later Piece.read; show (reads F t S).bind _ = _; rw [ht]; rfl
  | .ask i e => by rw [later_skip (hS i), later_all hS ht e]; rfl
  | .toss e₀ e₁ => by
    show node (later F e₀ t S) (later F e₁ t S) = node _ _
    rw [later_all hS ht e₀, later_all hS ht e₁]

/-- After the reading of `i` everything is known. -/
theorem known_all {S : St} {i : α} (hS : ∀ j, j ≠ i → Known F S j) :
    ((F i).read S).All fun x => (∀ j, Known F x.2 j) ∧ (F i).read x.2 = leaf (x.1, x.2) :=
  ((read_known (F i) S).and (read_ext (F i) S)).imp fun x hx => ⟨fun j => by
    by_cases hj : j = i
    · exact hj ▸ ⟨x.1, hx.1⟩
    · exact (hS j hj).ext hx.2, hx.1⟩

/-- One field is left, and the client asks for it after the result. `V` says what it notes. -/
theorem later_one {S : St} {i : α} {t : List α} {V : Bool → List Bool} (hS : ∀ j, j ≠ i → Known F S j)
    (ht : reads F t S = ((F i).read S).bind fun x => leaf (V x.1, x.2))
    (hk : ((F i).read S).All fun x => reads F t x.2 = leaf (V x.1, x.2)) :
    ∀ e : Piece α, later F e t S = show₁ (fun r x => r :: V x.1) ((F i).read S) (one i e)
  | .out r => by
    unfold later Piece.read
    show (reads F t S).bind _ = ((F i).read S).bind _
    rw [ht, bind_bind]
    rfl
  | .ask j e => by
    show _ = show₁ _ _ (if j = i then leaf (all e) else one i e)
    by_cases h : j = i
    · rw [ite_eq_left h, h, later_ask]
      exact bind_congr (((known_all hS).and hk).imp fun x hx => later_all hx.1.1 hx.2 e)
    · rw [ite_eq_right h, later_skip (hS j h), later_one hS ht hk e]
  | .toss e₀ e₁ => by
    show node (later F e₀ t S) (later F e₁ t S) = node _ _
    rw [later_one hS ht hk e₀, later_one hS ht hk e₁]
    rfl

omit [DecidableEq α] in
theorem reads_one (i : α) (S : St) : reads F [i] S = ((F i).read S).bind fun x => leaf ([x.1], x.2) := rfl

/-- The order that asks for the last field after the result. -/
theorem later_last {S : St} {i : α} (hS : ∀ j, j ≠ i → Known F S j) (e : Piece α) :
    later F e [i] S = show₁ (fun r x => r :: [x.1]) ((F i).read S) (one i e) :=
  later_one (V := fun v => [v]) hS rfl ((known_all hS).imp fun x hx => by rw [reads_one, hx.2]; rfl) e

/-- What the client sees that asks for `a` and `b` after the result, of a piece of this form. -/
def show₂ (F : α → Field) (a b : α) (S : St) (y : Bool × Tree (Tree Bool)) : Tree (List Bool) :=
  if y.1 then ((F a).read S).bind fun x => show₁ (fun r z => [r, x.1, z.1]) ((F b).read x.2) y.2
  else ((F b).read S).bind fun x => show₁ (fun r z => [r, z.1, x.1]) ((F a).read x.2) y.2

variable {a b : α} {S : St}

/-- All fields but `a` and `b` are known. -/
def Rest (F : α → Field) (a b : α) (S : St) : Prop := ∀ j, j ≠ a → j ≠ b → Known F S j

theorem Rest.after (h : Rest F a b S) :
    ((F a).read S).All fun x => (F a).read x.2 = leaf (x.1, x.2) ∧ ∀ j, j ≠ b → Known F x.2 j :=
  ((read_known (F a) S).and (read_ext (F a) S)).imp fun x hx => ⟨hx.1, fun j hj => by
    by_cases h' : j = a
    · exact h' ▸ ⟨x.1, hx.1⟩
    · exact (h j h' hj).ext hx.2⟩

omit [DecidableEq α] in
theorem Rest.symm (h : Rest F a b S) : Rest F b a S := fun j hb ha => h j ha hb

theorem later_two (hab : a ≠ b) (hS : Rest F a b S) : ∀ e : Piece α,
    later F e [a, b] S = (two a b e).bind (show₂ F a b S)
  | .out r => by
    show (reads F [a, b] S).bind _ = _
    unfold reads
    rw [bind_bind]
    show _ = ((F a).read S).bind _
    refine congrArg _ (funext fun x => ?_)
    rw [bind_bind, reads_one, bind_bind]
    rfl
  | .ask j e => by
    show _ = (if j = a then leaf (true, one b e) else if j = b then leaf (false, one a e) else two a b e).bind _
    by_cases h : j = a
    · rw [ite_eq_left h, h, later_ask]
      refine bind_congr (hS.after.imp fun x hx => later_one (V := fun v => [x.1, v]) hx.2 ?_ ?_ e)
      · unfold reads
        rw [hx.1]
        show ((((F b).read x.2).bind _).bind _) = _
        rw [bind_bind]
        rfl
      · refine ((read_known (F b) x.2).and (read_ext (F b) x.2)).imp fun z hz => ?_
        unfold reads
        rw [known_ext _ hx.1 hz.2]
        show ((((F b).read z.2).bind _).bind _) = _
        rw [hz.1]
        rfl
    · rw [ite_eq_right h]
      by_cases h' : j = b
      · rw [ite_eq_left h', h', later_ask]
        refine bind_congr (hS.symm.after.imp fun x hx => later_one (V := fun v => [v, x.1]) hx.2 ?_ ?_ e)
        · unfold reads
          refine bind_congr ((read_ext (F a) x.2).imp fun z hz => ?_)
          show (((F b).read z.2).bind _).bind _ = _
          rw [known_ext _ hx.1 hz]
          rfl
        · refine ((read_known (F a) x.2).and (read_ext (F a) x.2)).imp fun z hz => ?_
          unfold reads
          rw [hz.1]
          show (((F b).read z.2).bind _).bind _ = _
          rw [known_ext _ hx.1 hz.2]
          rfl
      · rw [ite_eq_right h', later_skip (hS j h h'), later_two hab hS e]
  | .toss e₀ e₁ => by
    show node (later F e₀ [a, b] S) (later F e₁ [a, b] S) = node _ _
    rw [later_two hab hS e₀, later_two hab hS e₁]

/-! ## Two fields that show both values -/

/-- The field shows both values in the state `S`. -/
def Shows (F : α → Field) (i : α) (S : St) : Prop := ¬ Const Prod.fst ((F i).read S)

/-- **Each of the two fields shows both values, and still does once the other one is known.** -/
structure Mutual (F : α → Field) (a b : α) (S : St) : Prop where
  first : Shows F a S
  second : Shows F b S
  first_left : ((F b).read S).All fun x => Shows F a x.2
  second_left : ((F a).read S).All fun x => Shows F b x.2

omit [DecidableEq α] in
theorem Mutual.symm (h : Mutual F a b S) : Mutual F b a S := ⟨h.second, h.first, h.second_left, h.first_left⟩

/-- The value of `a` in the client's notes, and that of `b`. -/
def atA : List Bool → Bool
  | _ :: x :: _ => x
  | _ => false

def atB : List Bool → Bool
  | _ :: _ :: x :: _ => x
  | _ => false

section Labels

variable {β γ : Type} {p : γ → Bool} {T : Tree β}

theorem show₁_all {mk : Bool → β → γ} {v : Bool} (h : ∀ r x, p (mk r x) = v) (k : Tree (Tree Bool)) :
    (show₁ mk T k).All fun y => p y = v :=
  all_bind.mpr (all_of (fun k₀ => all_bind.mpr (all_of (fun x => all_bind.mpr (all_of (fun r => h r x) k₀)) T)) k)

theorem show₁_open {mk : Bool → β → γ} {q : β → Bool} (hT : ¬ Const q T) (h : ∀ r x, p (mk r x) = q x) (k : Tree (Tree Bool)) :
    ¬ Const p (show₁ mk T k) :=
  open_bind (all_of (fun k₀ hc => hT ((const_bind (all_of (fun x => all_bind.mpr (all_of (fun r => h r x) k₀)) T)).mp hc)) k)

theorem noteA (v : Bool) (T : Tree (Bool × St)) (k : Tree (Tree Bool)) :
    (show₁ (fun r z => [r, v, z.1]) T k).All fun y => atA y = v :=
  show₁_all (p := atA) (mk := fun r (z : Bool × St) => [r, v, z.1]) (fun _ _ => rfl) k

theorem noteB (v : Bool) (T : Tree (Bool × St)) (k : Tree (Tree Bool)) :
    (show₁ (fun r z => [r, z.1, v]) T k).All fun y => atB y = v :=
  show₁_all (p := atB) (mk := fun r (z : Bool × St) => [r, z.1, v]) (fun _ _ => rfl) k

end Labels

omit [DecidableEq α] in
theorem starts_a (k : Tree (Tree Bool)) : Starts Prod.fst atA ((F a).read S) (show₂ F a b S (true, k)) :=
  ⟨_, all_of (fun _ => noteA _ _ k) _, rfl⟩

omit [DecidableEq α] in
theorem starts_b (k : Tree (Tree Bool)) : Starts Prod.fst atB ((F b).read S) (show₂ F a b S (false, k)) :=
  ⟨_, all_of (fun _ => noteB _ _ k) _, rfl⟩

omit [DecidableEq α] in
theorem early_a (h : Mutual F a b S) (k : Tree (Tree Bool)) : Early atA atB (show₂ F a b S (true, k)) :=
  .of_bind (r := Prod.fst) (all_of (fun _ => noteA _ _ k) _)
    (h.second_left.imp fun _ hx => show₁_open (p := atB) (q := Prod.fst) hx (fun _ _ => rfl) k)

omit [DecidableEq α] in
theorem early_b (h : Mutual F a b S) (k : Tree (Tree Bool)) : Early atB atA (show₂ F a b S (false, k)) :=
  .of_bind (r := Prod.fst) (all_of (fun _ => noteB _ _ k) _)
    (h.first_left.imp fun _ hx => show₁_open (p := atA) (q := Prod.fst) hx (fun _ _ => rfl) k)

omit [DecidableEq α] in
theorem not_early_a (h : Mutual F a b S) (k : Tree (Tree Bool)) : ¬ Early atA atB (show₂ F a b S (false, k)) := fun he =>
  any ((he.after.and h.first_left).imp fun x hx => show₁_open (p := atA) (q := Prod.fst) hx.2 (fun _ _ => rfl) k
    (hx.1.here ⟨x.1, noteB _ _ k⟩))

omit [DecidableEq α] in
theorem not_early_b (h : Mutual F a b S) (k : Tree (Tree Bool)) : ¬ Early atB atA (show₂ F a b S (true, k)) := fun he =>
  any ((he.after.and h.second_left).imp fun x hx => show₁_open (p := atB) (q := Prod.fst) hx.2 (fun _ _ => rfl) k
    (hx.1.here ⟨x.1, noteA _ _ k⟩))

omit [DecidableEq α] in
theorem no_toss₂ (h : Mutual F a b S) (y : Bool × Tree (Tree Bool)) (n₀ n₁ : Tree (Bool × Tree (Tree Bool))) :
    show₂ F a b S y ≠ node (n₀.bind (show₂ F a b S)) (n₁.bind (show₂ F a b S)) := by
  intro e
  obtain ⟨w, k⟩ := y
  cases w with
  | true =>
    have he := early_a h k
    rw [e] at he
    have start : ∀ {n : Tree (Bool × Tree (Tree Bool))}, Early atA atB (n.bind (show₂ F a b S)) →
        n.All fun y => Starts Prod.fst atA ((F a).read S) (show₂ F a b S y) := fun hn => hn.after.imp fun y hy => by
      obtain ⟨w, k'⟩ := y
      cases w with
      | true => exact starts_a k'
      | false => exact (not_early_a h k' hy).elim
    exact no_toss h.first (starts_a k) (start he.2.1) (start he.2.2) e
  | false =>
    have he := early_b h k
    rw [e] at he
    have start : ∀ {n : Tree (Bool × Tree (Tree Bool))}, Early atB atA (n.bind (show₂ F a b S)) →
        n.All fun y => Starts Prod.fst atB ((F b).read S) (show₂ F a b S y) := fun hn => hn.after.imp fun y hy => by
      obtain ⟨w, k'⟩ := y
      cases w with
      | true => exact (not_early_b h k' hy).elim
      | false => exact starts_b k'
    exact no_toss h.second (starts_b k) (start he.2.1) (start he.2.2) e

omit [DecidableEq α] in
/-- **The client sees the form of the piece.** -/
theorem form_inj (h : Mutual F a b S) : ∀ {n n' : Tree (Bool × Tree (Tree Bool))},
    n.bind (show₂ F a b S) = n'.bind (show₂ F a b S) → n = n'
  | leaf (true, k), leaf (true, k'), e => by
    have : k = k' := any (((Tree.bind_eq_iff.mp e).and h.second_left).imp fun x hx =>
      show₁_inj (p := atB) (q := Prod.fst) hx.2 (fun _ _ => rfl) (fun _ _ _ e => (List.cons.inj e).1) hx.1)
    rw [this]
  | leaf (false, k), leaf (false, k'), e => by
    have : k = k' := any (((Tree.bind_eq_iff.mp e).and h.first_left).imp fun x hx =>
      show₁_inj (p := atA) (q := Prod.fst) hx.2 (fun _ _ => rfl) (fun _ _ _ e => (List.cons.inj e).1) hx.1)
    rw [this]
  | leaf (true, k), leaf (false, k'), e =>
    (not_early_a h k' ((show show₂ F a b S (true, k) = show₂ F a b S (false, k') from e) ▸ early_a h k)).elim
  | leaf (false, k), leaf (true, k'), e =>
    (not_early_b h k' ((show show₂ F a b S (false, k) = show₂ F a b S (true, k') from e) ▸ early_b h k)).elim
  | leaf y, node n₀ n₁, e => (no_toss₂ h y n₀ n₁ e).elim
  | node n₀ n₁, leaf y, e => (no_toss₂ h y n₀ n₁ e.symm).elim
  | node _ _, node _ _, e => by
    obtain ⟨e₀, e₁⟩ := Tree.node.inj e
    rw [form_inj h e₀, form_inj h e₁]

variable {e e' : Piece α} {g : List α}

/-- **One state is enough.** All fields but `a` and `b` come before the result, and in some state that can come up then the two
show both values. If two pieces agree for the client that asks for both after the result, they have the same form. -/
theorem two_eq (hab : a ≠ b) (hg : ∀ i, i ≠ a → i ≠ b → i ∈ g) (hm : Some (fun x => Mutual F a b x.2) (reads F g St.none))
    (h : obs F e g [a, b] = obs F e' g [a, b]) : two a b e = two a b e' := by
  refine (hm.both ((reads_known g St.none).and (obs_eq_iff.mp h))).elim fun x hx => form_inj hx.1 ?_
  have hS : Rest F a b x.2 := fun i ha hb => hx.2.1.2 i (hg i ha hb)
  rw [← later_two hab hS, ← later_two hab hS]
  exact hx.2.2

/-- The order that asks for one field last depends on the form for this field only. -/
theorem last_of_one {i : α} (hi : one i e = one i e') (hg : ∀ j, j ≠ i → j ∈ g) : obs F e g [i] = obs F e' g [i] :=
  obs_eq_iff.mpr ((reads_known g St.none).imp fun x hx => by
    rw [later_last fun j hj => hx.2 j (hg j hj), later_last fun j hj => hx.2 j (hg j hj), hi])

/-- **Neither of the two orders is needed that ask for `a` last, or for `b`, after the result.** The orders `ga` and `gb` have
all other fields before it, in any order. -/
theorem both_last (hab : a ≠ b) (hg : ∀ i, i ≠ a → i ≠ b → i ∈ g) (hm : Some (fun x => Mutual F a b x.2) (reads F g St.none))
    (h : obs F e g [a, b] = obs F e' g [a, b]) {ga gb : List α} (ha : ∀ i, i ≠ a → i ∈ ga) (hb : ∀ i, i ≠ b → i ∈ gb) :
    obs F e ga [a] = obs F e' ga [a] ∧ obs F e gb [b] = obs F e' gb [b] := by
  have h := two_eq hab hg hm h
  exact ⟨last_of_one (by rw [one_first (b := b), one_first (b := b), h]) ha,
    last_of_one (by rw [one_second hab, one_second hab, h]) hb⟩

end Pieces

end Cleap.Trace.Obs.Coins.LastTwo
