import Cleap.Bridge.REP70Few

/-!
# Cleap.Bridge.REP80Trees: a piece as a tree, in an environment of two fields (step REP80)

doc/TASK-LEAN-AFTER-867.md; doc/DESIGN.md D24, D33, Q22. This module is about finite trees only. A piece tosses,
asks for a field, or ends. An environment says how each of the two fields is read from each state.

* `Tr`: a finite tree with labels at its nodes. `sum f`: the sum over its leaves.
* `World`: the two fields, `false` and `true`, with the laws of a shared value. A field that is known stays, and the
  numbers of ways to read both fields don't depend on the order (`swap`).
* `Pc`: a piece. `run`: its runs from a state.
* **`run_swap`**: a field may be read before a run or after it, and a sum over the ends is the same.
* **`size_run`**: with one field known, the number of runs follows from `skip`, the number of runs that never ask for
  the other field, and from `full`, the numbers for known fields.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

/-! ## Trees -/

theorem both₂ {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h : a = a') (h' : b = b') : f a b = f a' b' := by
  rw [h, h']

theorem other_of {l m : Bool} (h : ¬ m = l) : m = !l := by revert h; cases l <;> cases m <;> decide

/-- A finite tree. A node has the place of its choice. -/
inductive Tr (β : Type) where
  | leaf (y : β)
  | node (p : Option Nat) (l r : Tr β)

namespace Tr

variable {β γ δ : Type}

def bind : Tr β → (β → Tr γ) → Tr γ
  | leaf y, f => f y
  | node p l r, f => node p (l.bind f) (r.bind f)

/-- The same tree with other leaves. -/
def map (f : β → γ) (t : Tr β) : Tr γ := t.bind fun y => leaf (f y)

/-- A leaf of the tree. -/
def Mem (x : β) : Tr β → Prop
  | leaf y => x = y
  | node _ l r => l.Mem x ∨ r.Mem x

def sum (f : β → Nat) : Tr β → Nat
  | leaf y => f y
  | node _ l r => l.sum f + r.sum f

/-- The number of leaves. -/
def size (t : Tr β) : Nat := t.sum fun _ => 1

theorem sum_bind (g : γ → Nat) (f : β → Tr γ) : ∀ t : Tr β, (t.bind f).sum g = t.sum fun y => (f y).sum g
  | leaf _ => rfl
  | node _ l r => by show _ + _ = _ + _; rw [sum_bind g f l, sum_bind g f r]

theorem sum_map (g : γ → Nat) (f : β → γ) (t : Tr β) : (t.map f).sum g = t.sum fun y => g (f y) := sum_bind ..

theorem size_map (f : β → γ) (t : Tr β) : (t.map f).size = t.size := sum_map ..

theorem sum_congr {f g : β → Nat} : ∀ {t : Tr β}, (∀ x, t.Mem x → f x = g x) → t.sum f = t.sum g
  | leaf _, h => h _ rfl
  | node _ _ _, h => by
    show _ + _ = _ + _
    rw [sum_congr fun x hx => h x (.inl hx), sum_congr fun x hx => h x (.inr hx)]

theorem sum_le {f g : β → Nat} : ∀ {t : Tr β}, (∀ x, t.Mem x → f x ≤ g x) → t.sum f ≤ t.sum g
  | leaf _, h => h _ rfl
  | node _ _ _, h => Nat.add_le_add (sum_le fun x hx => h x (.inl hx)) (sum_le fun x hx => h x (.inr hx))

/-- **If each term is at most the other one, and the sums are the same, the terms are.** -/
theorem eq_of_sum {f g : β → Nat} : ∀ {t : Tr β}, (∀ x, t.Mem x → f x ≤ g x) → t.sum f = t.sum g →
    ∀ x, t.Mem x → f x = g x
  | leaf _, _, e, _, hx => by cases hx; exact e
  | node _ l r, h, e, x, hx => by
    have h₁ := sum_le fun x hx => h x (.inl hx)
    have h₂ := sum_le fun x hx => h x (.inr hx)
    change l.sum f + r.sum f = l.sum g + r.sum g at e
    rcases hx with hx | hx
    · exact eq_of_sum (fun x hx => h x (.inl hx)) (by omega) x hx
    · exact eq_of_sum (fun x hx => h x (.inr hx)) (by omega) x hx

theorem size_pos : ∀ t : Tr β, 1 ≤ t.size
  | leaf _ => Nat.le_refl 1
  | node _ l _ => Nat.le_trans l.size_pos (Nat.le_add_right ..)

theorem size_node (p : Option Nat) (l r : Tr β) : 2 ≤ (node p l r).size := Nat.add_le_add l.size_pos r.size_pos

theorem leaf_of_size : ∀ {t : Tr β}, t.size ≤ 1 → ∃ y, t = leaf y
  | leaf y, _ => ⟨y, rfl⟩
  | node p l r, h => (Nat.not_succ_le_self 1 (Nat.le_trans (size_node p l r) h)).elim

theorem exists_mem : ∀ t : Tr β, ∃ x, t.Mem x
  | leaf y => ⟨y, rfl⟩
  | node _ l _ => l.exists_mem.imp fun _ => .inl

theorem mem_bind {f : β → Tr γ} {z : γ} : ∀ {t : Tr β}, (t.bind f).Mem z ↔ ∃ y, t.Mem y ∧ (f y).Mem z
  | leaf _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | node _ l r => by
    show _ ∨ _ ↔ _
    rw [mem_bind (t := l), mem_bind (t := r)]
    exact ⟨fun h => h.elim (fun ⟨y, h, h'⟩ => ⟨y, .inl h, h'⟩) fun ⟨y, h, h'⟩ => ⟨y, .inr h, h'⟩,
      fun ⟨y, h, h'⟩ => h.imp (⟨y, ·, h'⟩) (⟨y, ·, h'⟩)⟩

theorem mem_map {f : β → γ} {z : γ} {t : Tr β} : (t.map f).Mem z ↔ ∃ y, t.Mem y ∧ z = f y := mem_bind

theorem bind_congr {f g : β → Tr γ} : ∀ {t : Tr β}, (∀ x, t.Mem x → f x = g x) → t.bind f = t.bind g
  | leaf _, h => h _ rfl
  | node _ _ _, h => by
    show node _ _ _ = node _ _ _
    rw [bind_congr fun x hx => h x (.inl hx), bind_congr fun x hx => h x (.inr hx)]

theorem bind_bind (f : β → Tr γ) (g : γ → Tr δ) : ∀ t : Tr β, (t.bind f).bind g = t.bind fun y => (f y).bind g
  | leaf _ => rfl
  | node _ l r => by show node _ _ _ = node _ _ _; rw [bind_bind f g l, bind_bind f g r]

/-- Two trees of one form, with `R` between the leaves. -/
def Rel (R : β → γ → Prop) : Tr β → Tr γ → Prop
  | leaf y, leaf z => R y z
  | node p l r, node q l' r' => p = q ∧ Rel R l l' ∧ Rel R r r'
  | _, _ => False

theorem Rel.imp {R R' : β → γ → Prop} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u →
    (∀ x y, t.Mem x → u.Mem y → R x y → R' x y) → Rel R' t u
  | leaf _, leaf _, h, hi => hi _ _ rfl rfl h
  | leaf _, node _ _ _, h, _ => h.elim
  | node _ _ _, leaf _, h, _ => h.elim
  | node _ _ _, node _ _ _, ⟨e, h₁, h₂⟩, hi =>
    ⟨e, h₁.imp fun x y hx hy => hi x y (.inl hx) (.inl hy), h₂.imp fun x y hx hy => hi x y (.inr hx) (.inr hy)⟩

theorem Rel.symm {R : β → γ → Prop} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u → Rel (fun y x => R x y) u t
  | leaf _, leaf _, h => h
  | leaf _, node _ _ _, h => h.elim
  | node _ _ _, leaf _, h => h.elim
  | node _ _ _, node _ _ _, ⟨e, h₁, h₂⟩ => ⟨e.symm, h₁.symm, h₂.symm⟩

/-- Leaves that belong together. -/
theorem Rel.partner {R : β → γ → Prop} {x : β} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u → t.Mem x → ∃ y, u.Mem y ∧ R x y
  | leaf _, leaf z, h, hx => ⟨z, rfl, by cases hx; exact h⟩
  | leaf _, node _ _ _, h, _ => h.elim
  | node _ _ _, leaf _, h, _ => h.elim
  | node _ _ _, node _ _ _, ⟨_, h₁, h₂⟩, hx => hx.elim
    (fun hx => let ⟨y, hy, h⟩ := h₁.partner hx; ⟨y, .inl hy, h⟩)
    fun hx => let ⟨y, hy, h⟩ := h₂.partner hx; ⟨y, .inr hy, h⟩

theorem Rel.sum {R : β → γ → Prop} {f : β → Nat} {g : γ → Nat} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u →
    (∀ x y, t.Mem x → u.Mem y → R x y → f x = g y) → t.sum f = u.sum g
  | leaf _, leaf _, h, hi => hi _ _ rfl rfl h
  | leaf _, node _ _ _, h, _ => h.elim
  | node _ _ _, leaf _, h, _ => h.elim
  | node _ _ _, node _ _ _, ⟨_, h₁, h₂⟩, hi => by
    show _ + _ = _ + _
    rw [h₁.sum fun x y hx hy => hi x y (.inl hx) (.inl hy), h₂.sum fun x y hx hy => hi x y (.inr hx) (.inr hy)]

theorem Rel.bind {R : β → γ → Prop} {f : β → Tr δ} {g : γ → Tr δ} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u →
    (∀ x y, t.Mem x → u.Mem y → R x y → f x = g y) → t.bind f = u.bind g
  | leaf _, leaf _, h, hi => hi _ _ rfl rfl h
  | leaf _, node _ _ _, h, _ => h.elim
  | node _ _ _, leaf _, h, _ => h.elim
  | node _ _ _, node _ _ _, ⟨e, h₁, h₂⟩, hi => by
    show node _ _ _ = node _ _ _
    rw [e, h₁.bind fun x y hx hy => hi x y (.inl hx) (.inl hy), h₂.bind fun x y hx hy => hi x y (.inr hx) (.inr hy)]

theorem Rel.and {R R' : β → γ → Prop} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u → Rel R' t u →
    Rel (fun x y => R x y ∧ R' x y) t u
  | leaf _, leaf _, h, h' => ⟨h, h'⟩
  | leaf _, node _ _ _, h, _ => h.elim
  | node _ _ _, leaf _, h, _ => h.elim
  | node _ _ _, node _ _ _, ⟨e, h₁, h₂⟩, ⟨_, h₃, h₄⟩ => ⟨e, h₁.and h₃, h₂.and h₄⟩

/-- **Equal trees that go on below trees of one form** are equal below each leaf. -/
theorem Rel.below {R : β → γ → Prop} {f : β → Tr δ} {g : γ → Tr δ} : ∀ {t : Tr β} {u : Tr γ}, Rel R t u →
    t.bind f = u.bind g → Rel (fun x y => f x = g y) t u
  | leaf _, leaf _, _, e => e
  | leaf _, node _ _ _, h, _ => h.elim
  | node _ _ _, leaf _, h, _ => h.elim
  | node _ _ _, node _ _ _, ⟨e, h₁, h₂⟩, e' => by
    injection e' with _ e₁ e₂
    exact ⟨e, h₁.below e₁, h₂.below e₂⟩

theorem rel_map {f : β → δ} {g : γ → δ} : ∀ {t : Tr β} {u : Tr γ}, t.map f = u.map g → Rel (fun x y => f x = g y) t u
  | leaf _, leaf _, e => by injection e
  | leaf _, node _ _ _, e => nomatch e
  | node _ _ _, leaf _, e => nomatch e
  | node _ _ _, node _ _ _, e => by
    injection e with e₀ e₁ e₂
    exact ⟨e₀, rel_map e₁, rel_map e₂⟩

theorem rel_refl {R : β → β → Prop} : ∀ {t : Tr β}, (∀ x, t.Mem x → R x x) → Rel R t t
  | leaf _, h => h _ rfl
  | node _ _ _, h => ⟨rfl, rel_refl fun x hx => h x (.inl hx), rel_refl fun x hx => h x (.inr hx)⟩

/-- Below one tree. -/
theorem same_below {t : Tr β} {f g : β → Tr δ} (e : t.bind f = t.bind g) : ∀ x, t.Mem x → f x = g x := by
  induction t with
  | leaf _ => intro x hx; cases hx; exact e
  | node _ _ _ h₁ h₂ =>
    injection e with _ e₁ e₂
    exact fun x hx => hx.elim (h₁ e₁ x) (h₂ e₂ x)

theorem map_inj {f : β → γ} (hf : ∀ x y, f x = f y → x = y) : ∀ {t u : Tr β}, t.map f = u.map f → t = u
  | leaf _, leaf _, e => by injection e with e; rw [hf _ _ e]
  | leaf _, node _ _ _, e => nomatch e
  | node _ _ _, leaf _, e => nomatch e
  | node _ _ _, node _ _ _, e => by
    injection e with e₀ e₁ e₂
    rw [e₀, map_inj hf e₁, map_inj hf e₂]

end Tr

open Tr

/-! ## The environment -/

/-- **Two fields that are shared.** `ask l s` reads the field `l` in the state `s`. -/
structure World (S : Type) where
  ask : Bool → S → Tr (Bool × S)
  /-- A field that has been read is known. -/
  again : ∀ {l s x}, (ask l s).Mem x → ask l x.2 = .leaf x
  /-- What is known stays. -/
  keep : ∀ {l m s v x}, ask l s = .leaf (v, s) → (ask m s).Mem x → ask l x.2 = .leaf (v, x.2)
  /-- To read what is known changes nothing. -/
  still : ∀ {l s x}, ask l s = .leaf x → x.2 = s
  /-- Both fields in either order: there are equally many ways, for anything that depends on the two values alone. -/
  swap : ∀ (l : Bool) (s : S) (F : S → Nat), (∀ {v w s s'}, ask l s = .leaf (v, s) → ask (!l) s = .leaf (w, s) →
      ask l s' = .leaf (v, s') → ask (!l) s' = .leaf (w, s') → F s = F s') →
    ((ask l s).sum fun x => (ask (!l) x.2).sum fun y => F y.2) =
      (ask (!l) s).sum fun x => (ask l x.2).sum fun y => F y.2

/-- **A piece**: it ends, tosses, or asks for a field. -/
inductive Pc where
  | done (b : Bool)
  | toss (p : Option Nat) (P Q : Pc)
  | ask (l : Bool) (P Q : Pc)

section Runs

variable {S : Type} (W : World S)

/-- The field `l` is known to be `v`. -/
def Kn (l v : Bool) (s : S) : Prop := W.ask l s = .leaf (v, s)
/-- The field `l` is known. -/
def Knows (l : Bool) (s : S) : Prop := ∃ v, Kn W l v s

/-- The runs of a piece from a state: the result, and the state then. -/
def run : Pc → S → Tr (Bool × S)
  | .done b, s => .leaf (b, s)
  | .toss p P Q, s => .node p (run P s) (run Q s)
  | .ask l P Q, s => (W.ask l s).bind fun x => cond x.1 (run Q x.2) (run P x.2)

/-- `F` depends only on the values of the fields, where both are known. -/
def ByValue (F : S → Nat) : Prop := ∀ {v w s s'}, Kn W false v s → Kn W true w s → Kn W false v s' → Kn W true w s' →
  F s = F s'

variable {W} {l m v w : Bool} {s s' : S} {F : S → Nat} {P : Pc} {x : Bool × S}

theorem Kn.unique (h : Kn W l v s) (h' : Kn W l w s) : v = w := by
  injection Eq.trans (Eq.symm h) h' with e
  exact congrArg Prod.fst e

theorem kn_of_mem (h : (W.ask l s).Mem x) : Kn W l x.1 x.2 := W.again h

theorem Kn.keep (h : Kn W l v s) (hx : (W.ask m s).Mem x) : Kn W l v x.2 := W.keep h hx

theorem Kn.mem (h : Kn W l v s) : (W.ask l s).Mem (v, s) := by rw [show W.ask l s = _ from h]; rfl

theorem Kn.only (h : Kn W l v s) (hx : (W.ask l s).Mem x) : x = (v, s) := by
  rw [show W.ask l s = _ from h] at hx; exact hx

theorem Kn.sum {f : Bool × S → Nat} (h : Kn W l v s) : (W.ask l s).sum f = f (v, s) := by
  rw [show W.ask l s = _ from h]; rfl

theorem knows_of_size (h : (W.ask l s).size ≤ 1) : Knows W l s := by
  obtain ⟨⟨v, s'⟩, h⟩ := leaf_of_size h
  cases W.still h
  exact ⟨v, h⟩

theorem Knows.size (h : Knows W l s) : (W.ask l s).size = 1 := by obtain ⟨v, h⟩ := h; exact h.sum

theorem Knows.keep (h : Knows W l s) (hx : (W.ask m s).Mem x) : Knows W l x.2 := h.imp fun _ h => h.keep hx

theorem two_of_not (h : ¬ Knows W l s) : 2 ≤ (W.ask l s).size :=
  Nat.lt_of_not_le fun h' => h (knows_of_size h')

theorem mem_ask {P Q : Pc} : (run W (.ask l P Q) s).Mem x ↔
    ∃ y, (W.ask l s).Mem y ∧ (run W (cond y.1 Q P) y.2).Mem x := by
  refine mem_bind.trans (exists_congr fun ⟨b, y⟩ => ?_)
  cases b <;> exact Iff.rfl

theorem sum_ask {P Q : Pc} {f : Bool × S → Nat} : (run W (.ask l P Q) s).sum f =
    (W.ask l s).sum fun y => (run W (cond y.1 Q P) y.2).sum f := by
  refine (sum_bind _ _ _).trans (sum_congr fun ⟨b, y⟩ _ => ?_)
  cases b <;> rfl

/-- What is known stays in a run. -/
theorem Kn.run (h : Kn W l v s) (hx : (run W P s).Mem x) : Kn W l v x.2 := by
  induction P generalizing s with
  | done b => cases hx; exact h
  | toss p P Q hP hQ => exact hx.elim (hP h) (hQ h)
  | ask m P Q hP hQ =>
    obtain ⟨⟨b, y⟩, hy, hx⟩ := mem_ask.mp hx
    cases b
    · exact hP (h.keep hy) hx
    · exact hQ (h.keep hy) hx

theorem Knows.run (h : Knows W l s) (hx : (Nine.run W P s).Mem x) : Knows W l x.2 := h.imp fun _ h => h.run hx

/-- **A run can be made again from where it has ended.** -/
theorem replay (hx : (run W P s).Mem x) : (run W P x.2).Mem x := by
  induction P generalizing s with
  | done b => cases hx; rfl
  | toss p P Q hP hQ => exact hx.imp hP hQ
  | ask m P Q hP hQ =>
    obtain ⟨⟨b, y⟩, hy, hx⟩ := mem_ask.mp hx
    refine mem_ask.mpr ⟨(b, x.2), ((kn_of_mem hy).run hx).mem, ?_⟩
    cases b
    · exact hP hx
    · exact hQ hx

theorem Kn.pair (h : Kn W l v s) (h' : Kn W (!l) w s) : Kn W false (cond l w v) s ∧ Kn W true (cond l v w) s := by
  cases l
  · exact ⟨h, h'⟩
  · exact ⟨h', h⟩

/-- With both fields known, the runs depend on the values. -/
theorem full_run (hF : ByValue W F) (h₁ : Kn W false v s) (h₂ : Kn W true w s) (h₁' : Kn W false v s')
    (h₂' : Kn W true w s') : ((run W P s).sum fun x => F x.2) = (run W P s').sum fun x => F x.2 := by
  induction P with
  | done b => exact hF h₁ h₂ h₁' h₂'
  | toss p P Q hP hQ => show _ + _ = _ + _; rw [hP, hQ]
  | ask m P Q hP hQ =>
    rw [sum_ask, sum_ask]
    cases m
    · rw [h₁.sum, h₁'.sum]; cases v <;> assumption
    · rw [h₂.sum, h₂'.sum]; cases w <;> assumption

theorem byValue_run (hF : ByValue W F) : ByValue W fun s => (run W P s).sum fun x => F x.2 := full_run hF

/-- **Read a field before a run or after it**: the sum over the ends is the same. -/
theorem run_swap (hF : ByValue W F) : ((W.ask l s).sum fun x => (run W P x.2).sum fun y => F y.2) =
    (run W P s).sum fun x => (W.ask l x.2).sum fun y => F y.2 := by
  induction P generalizing s with
  | done b => rfl
  | toss p P Q hP hQ =>
    refine Eq.trans ?_ (both₂ (· + ·) hP hQ)
    show (W.ask l s).sum (fun x => _ + _) = _
    induction W.ask l s with
    | leaf y => rfl
    | node p t u ht hu => show _ + _ = (_ + _) + (_ + _); rw [ht, hu]; exact Nat.add_add_add_comm ..
  | ask m P Q hP hQ =>
    have ih : ∀ b : Bool, ∀ s, ((W.ask l s).sum fun x => (run W (cond b Q P) x.2).sum fun y => F y.2) =
        (run W (cond b Q P) s).sum fun x => (W.ask l x.2).sum fun y => F y.2 := by
      intro b s
      cases b
      · exact hP
      · exact hQ
    rw [sum_ask]
    by_cases hm : m = l
    · subst hm
      refine sum_congr fun x hx => ?_
      rw [sum_ask, (kn_of_mem hx).sum]
      exact sum_congr fun y hy => (((kn_of_mem hx).run hy).sum (f := fun y => F y.2)).symm
    · have hm : m = !l := other_of hm
      subst hm
      let G : S → Nat := fun s => (run W (.ask (!l) P Q) s).sum fun y => F y.2
      have hG : ByValue W G := byValue_run hF
      have known : ∀ {b s}, Kn W (!l) b s → G s = (run W (cond b Q P) s).sum fun y => F y.2 := fun h => by
        show Tr.sum _ _ = _
        rw [sum_ask, h.sum]
      have e₁ : ((W.ask l s).sum fun x => (run W (.ask (!l) P Q) x.2).sum fun y => F y.2) =
          (W.ask l s).sum fun x => (W.ask (!l) x.2).sum fun y => G y.2 := sum_congr fun x _ => by
        rw [sum_ask]
        exact sum_congr fun y hy => (known (kn_of_mem hy)).symm
      rw [e₁, W.swap l s G fun h₁ h₂ h₁' h₂' => hG (Kn.pair h₁ h₂).1 (Kn.pair h₁ h₂).2 (Kn.pair h₁' h₂').1
        (Kn.pair h₁' h₂').2]
      refine sum_congr fun y hy => ?_
      rw [← ih y.1 y.2]
      exact sum_congr fun x hx => known ((kn_of_mem hy).keep hx)

/-! ## The number of runs -/

/-- **The runs that never ask for the field `l`**, if the other field is `v`. Only the tosses of the piece count. -/
def skip (l : Bool) (v : Bool) : Pc → Nat
  | .done _ => 1
  | .toss _ P Q => skip l v P + skip l v Q
  | .ask m P Q => if m = l then 0 else cond v (skip l v Q) (skip l v P)

/-- The runs of a piece that knows both fields. -/
def full (ρ : Bool → Bool) : Pc → Nat
  | .done _ => 1
  | .toss _ P Q => full ρ P + full ρ Q
  | .ask m P Q => cond (ρ m) (full ρ Q) (full ρ P)

/-- The field `l` is `w`, and the other one `v`. -/
def vals (l w v : Bool) (m : Bool) : Bool := if m = l then w else v

theorem size_full {ρ : Bool → Bool} (h : ∀ m, Kn W m (ρ m) s) : (run W P s).size = full ρ P := by
  induction P with
  | done b => rfl
  | toss p P Q hP hQ => exact both₂ (· + ·) hP hQ
  | ask m P Q hP hQ =>
    show Tr.sum _ _ = _
    rw [sum_ask, (h m).sum]
    show Tr.sum _ (run W (cond (ρ m) Q P) s) = cond (ρ m) _ _
    cases ρ m
    · exact hP
    · exact hQ

theorem vals_kn (h : Kn W (!l) v s) (h' : Kn W l w s) (m : Bool) : Kn W m (vals l w v m) s := by
  unfold vals
  by_cases hm : m = l
  · subst hm; rw [ite_eq_left rfl]; exact h'
  · rw [ite_eq_right hm]
    have hm : m = !l := other_of hm
    subst hm; exact h

/-- **The number of runs from a state that knows the other field.** With `χ` ways to read the field `l`, each run
without it stands for one end in place of `χ`. -/
theorem size_run (h : Kn W (!l) v s) : (run W P s).size + skip l v P * (W.ask l s).size =
    skip l v P + (W.ask l s).sum fun x => full (vals l x.1 v) P := by
  induction P with
  | done b =>
    show 1 + 1 * _ = 1 + _
    rw [Nat.one_mul]
    rfl
  | toss p P Q hP hQ =>
    have e : ((W.ask l s).sum fun x => full (vals l x.1 v) (.toss p P Q)) =
        ((W.ask l s).sum fun x => full (vals l x.1 v) P) + (W.ask l s).sum fun x => full (vals l x.1 v) Q := by
      induction W.ask l s with
      | leaf y => rfl
      | node p t u ht hu => show _ + _ = (_ + _) + (_ + _); rw [ht, hu]; exact Nat.add_add_add_comm ..
    rw [e]
    show ((run W P s).size + (run W Q s).size) + (skip l v P + skip l v Q) * _ = (skip l v P + skip l v Q) + _
    rw [Nat.add_mul, Nat.add_add_add_comm, hP, hQ, Nat.add_add_add_comm]
  | ask m P Q hP hQ =>
    by_cases hm : m = l
    · subst hm
      have : skip m v (.ask m P Q) = 0 := ite_eq_left rfl
      rw [this, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      refine Eq.trans sum_ask (sum_congr fun x hx => ?_)
      have k := vals_kn (h.keep hx) (kn_of_mem hx)
      refine (size_full k).trans ?_
      have : vals m x.1 v m = x.1 := ite_eq_left rfl
      show _ = cond (vals m x.1 v m) _ _
      rw [this]
      cases x.1 <;> rfl
    · have hs : skip l v (.ask m P Q) = cond v (skip l v Q) (skip l v P) := ite_eq_right hm
      have hv : ∀ w, vals l w v m = v := fun w => ite_eq_right hm
      have hf : ∀ w, full (vals l w v) (.ask m P Q) = cond v (full (vals l w v) Q) (full (vals l w v) P) := fun w => by
        show cond (vals l w v m) _ _ = _
        rw [hv]
      have hm : m = !l := other_of hm
      subst hm
      have hr : (run W (.ask (!l) P Q) s).size = (run W (cond v Q P) s).size := by
        show Tr.sum _ _ = _
        rw [sum_ask, h.sum]
        rfl
      simp only [hs, hf, hr]
      cases v
      · exact hP
      · exact hQ

/-- Where a run ends that doesn't know the field `l`: nothing has been decided but, maybe, the other field. -/
theorem skip_of (hx : (run W P s).Mem x) (hn : ¬ Knows W l x.2) : (x.2 = s ∧ ∀ v, 1 ≤ skip l v P) ∨
    ∃ y, (W.ask (!l) s).Mem y ∧ y.2 = x.2 ∧ 1 ≤ skip l y.1 P := by
  have known : ∀ {P : Pc} {s x v}, Kn W (!l) v s → (run W P s).Mem x → ¬ Knows W l x.2 → x.2 = s ∧ 1 ≤ skip l v P := by
    intro P
    induction P with
    | done b => intro s x v _ hx _; cases hx; exact ⟨rfl, Nat.le_refl 1⟩
    | toss p P Q hP hQ =>
      intro s x v h hx hn
      rcases hx with hx | hx
      · obtain ⟨e, i⟩ := hP h hx hn
        exact ⟨e, Nat.le_trans i (Nat.le_add_right ..)⟩
      · obtain ⟨e, i⟩ := hQ h hx hn
        exact ⟨e, Nat.le_trans i (Nat.le_add_left ..)⟩
    | ask m P Q hP hQ =>
      intro s x v h hx hn
      obtain ⟨y, hy, hx⟩ := mem_ask.mp hx
      by_cases hm : m = l
      · subst hm
        exact (hn ⟨_, (kn_of_mem hy).run hx⟩).elim
      · have hs : skip l v (.ask m P Q) = cond v (skip l v Q) (skip l v P) := ite_eq_right hm
        have hm : m = !l := other_of hm
        subst hm
        cases h.only hy
        rw [hs]
        cases v
        · exact hP h hx hn
        · exact hQ h hx hn
  induction P generalizing s with
  | done b => cases hx; exact .inl ⟨rfl, fun _ => Nat.le_refl 1⟩
  | toss p P Q hP hQ =>
    have weaken : ∀ {R : Pc}, (∀ v, skip l v R ≤ skip l v (.toss p P Q)) → ((x.2 = s ∧ ∀ v, 1 ≤ skip l v R) ∨
        ∃ y, (W.ask (!l) s).Mem y ∧ y.2 = x.2 ∧ 1 ≤ skip l y.1 R) → ((x.2 = s ∧ ∀ v, 1 ≤ skip l v (.toss p P Q)) ∨
        ∃ y, (W.ask (!l) s).Mem y ∧ y.2 = x.2 ∧ 1 ≤ skip l y.1 (.toss p P Q)) := fun hR h =>
      h.imp (fun ⟨e, i⟩ => ⟨e, fun v => Nat.le_trans (i v) (hR v)⟩)
        fun ⟨y, hy, e, i⟩ => ⟨y, hy, e, Nat.le_trans i (hR _)⟩
    exact hx.elim (fun hx => weaken (fun _ => Nat.le_add_right ..) (hP hx))
      fun hx => weaken (fun _ => Nat.le_add_left ..) (hQ hx)
  | ask m P Q hP hQ =>
    obtain ⟨y, hy, hz⟩ := mem_ask.mp hx
    by_cases hm : m = l
    · subst hm
      exact (hn ⟨_, (kn_of_mem hy).run hz⟩).elim
    · have hs : skip l y.1 (.ask m P Q) = cond y.1 (skip l y.1 Q) (skip l y.1 P) := ite_eq_right hm
      have hm : m = !l := other_of hm
      subst hm
      obtain ⟨e, i⟩ := known (P := cond y.1 Q P) (kn_of_mem hy) hz hn
      refine .inr ⟨y, hy, e.symm, ?_⟩
      rw [hs]
      revert i
      cases y.1 <;> exact id

/-- The same with the other field known at the end. -/
theorem skip_known (hx : (run W P s).Mem x) (hn : ¬ Knows W l x.2) (hk : Kn W (!l) v x.2) :
    (W.ask (!l) s).Mem (v, x.2) ∧ 1 ≤ skip l v P := by
  rcases skip_of hx hn with ⟨e, i⟩ | ⟨y, hy, e, i⟩
  · rw [e] at hk ⊢
    exact ⟨hk.mem, i v⟩
  · have := kn_of_mem hy
    rw [e] at this
    cases this.unique hk
    rw [← e]
    exact ⟨hy, i⟩

/-- A run that never asks for `l` ends where it starts, if the other field is known. -/
theorem mem_of_skip (h : Kn W (!l) v s) (hs : 1 ≤ skip l v P) : ∃ b, (run W P s).Mem (b, s) := by
  induction P with
  | done b => exact ⟨b, rfl⟩
  | toss p P Q hP hQ =>
    by_cases h₁ : 1 ≤ skip l v P
    · exact (hP h₁).imp fun _ => .inl
    · refine (hQ ?_).imp fun _ => .inr
      change 1 ≤ skip l v P + skip l v Q at hs
      omega
  | ask m P Q hP hQ =>
    by_cases hm : m = l
    · subst hm
      have : skip m v (.ask m P Q) = 0 := ite_eq_left rfl
      rw [this] at hs
      exact (Nat.not_succ_le_zero _ hs).elim
    · have e : skip l v (.ask m P Q) = cond v (skip l v Q) (skip l v P) := ite_eq_right hm
      have hm : m = !l := other_of hm
      subst hm
      rw [e] at hs
      cases v
      · exact (hP hs).imp fun _ hx => mem_ask.mpr ⟨_, h.mem, hx⟩
      · exact (hQ hs).imp fun _ hx => mem_ask.mpr ⟨_, h.mem, hx⟩

/-- Such a run from a state in which the other field may be open. -/
theorem start_of_skip (hy : (W.ask (!l) s).Mem (v, s')) (hs : 1 ≤ skip l v P) :
    ∃ b, (run W P s).Mem (b, s') ∨ (run W P s).Mem (b, s) := by
  induction P with
  | done b => exact ⟨b, .inr rfl⟩
  | toss p P Q hP hQ =>
    by_cases h₁ : 1 ≤ skip l v P
    · exact (hP h₁).imp fun _ => Or.imp .inl .inl
    · refine (hQ ?_).imp fun _ => Or.imp .inr .inr
      change 1 ≤ skip l v P + skip l v Q at hs
      omega
  | ask m P Q _ _ =>
    obtain ⟨b, hb⟩ := mem_of_skip (kn_of_mem hy) hs
    obtain ⟨y, hy', hb⟩ := mem_ask.mp hb
    by_cases hm : m = l
    · subst hm
      have : skip m v (.ask m P Q) = 0 := ite_eq_left rfl
      rw [this] at hs
      exact (Nat.not_succ_le_zero _ hs).elim
    · have hm : m = !l := other_of hm
      subst hm
      cases (kn_of_mem hy).only hy'
      exact ⟨b, .inl (mem_ask.mpr ⟨_, hy, hb⟩)⟩

/-- Where a run goes from a state that knows one field: it stays, or reads the other one. -/
theorem reach (h : Kn W (!l) v s) (hx : (run W P s).Mem x) : x.2 = s ∨ ∃ w, (W.ask l s).Mem (w, x.2) := by
  have both : ∀ {P : Pc} {s x v w}, Kn W (!l) v s → Kn W l w s → (run W P s).Mem x → x.2 = s := by
    intro P
    induction P with
    | done b => intro s x v w _ _ hx; cases hx; rfl
    | toss p P Q hP hQ => exact fun h h' hx => hx.elim (hP h h') (hQ h h')
    | ask m P Q hP hQ =>
      intro s x v w h h' hx
      obtain ⟨y, hy, hx⟩ := mem_ask.mp hx
      have e : y.2 = s := by
        by_cases hm : m = l
        · subst hm; rw [h'.only hy]
        · have hm : m = !l := other_of hm
          subst hm; rw [h.only hy]
      rw [e] at hx
      revert hx
      cases y.1
      · exact hP h h'
      · exact hQ h h'
  induction P with
  | done b => cases hx; exact .inl rfl
  | toss p P Q hP hQ => exact hx.elim hP hQ
  | ask m P Q hP hQ =>
    obtain ⟨y, hy, hx⟩ := mem_ask.mp hx
    by_cases hm : m = l
    · subst hm
      exact .inr ⟨y.1, both (h.keep hy) (kn_of_mem hy) hx ▸ hy⟩
    · have hm : m = !l := other_of hm
      subst hm
      cases h.only hy
      revert hx
      cases v
      · exact hP
      · exact hQ

/-- **The results of the runs from two states that know the same, and read the rest alike.** -/
theorem alike (h : Kn W (!l) v s) (h' : Kn W (!l) v s') (e : (W.ask l s).map Prod.fst = (W.ask l s').map Prod.fst) :
    (run W P s).map Prod.fst = (run W P s').map Prod.fst := by
  have both : ∀ {P : Pc} {s s' v w}, Kn W (!l) v s → Kn W l w s → Kn W (!l) v s' → Kn W l w s' →
      (run W P s).map Prod.fst = (run W P s').map Prod.fst := by
    intro P
    induction P with
    | done b => exact fun _ _ _ _ => rfl
    | toss p P Q hP hQ =>
      intro s s' v w h₁ h₂ h₃ h₄
      show Tr.node _ _ _ = Tr.node _ _ _
      exact both₂ _ (hP h₁ h₂ h₃ h₄) (hQ h₁ h₂ h₃ h₄)
    | ask m P Q hP hQ =>
      intro s s' v w h₁ h₂ h₃ h₄
      have go : ∀ {b}, Kn W m b s → Kn W m b s' →
          (run W (.ask m P Q) s).map Prod.fst = (run W (.ask m P Q) s').map Prod.fst := fun {b} k k' => by
        unfold run
        rw [show W.ask m s = _ from k, show W.ask m s' = _ from k']
        cases b
        · exact hP h₁ h₂ h₃ h₄
        · exact hQ h₁ h₂ h₃ h₄
      by_cases hm : m = l
      · subst hm; exact go h₂ h₄
      · have hm : m = !l := other_of hm
        subst hm; exact go h₁ h₃
  induction P with
  | done b => rfl
  | toss p P Q hP hQ =>
    show Tr.node _ _ _ = Tr.node _ _ _
    exact both₂ _ hP hQ
  | ask m P Q hP hQ =>
    by_cases hm : m = l
    · subst hm
      show ((W.ask m s).bind _).bind _ = ((W.ask m s').bind _).bind _
      rw [bind_bind, bind_bind]
      refine (rel_map e).bind fun x y hx hy hxy => ?_
      have kx := kn_of_mem hx
      have ky := kn_of_mem hy
      rw [← hxy] at ky ⊢
      cases hb : x.1
      · rw [hb] at kx ky; exact both (h.keep hx) kx (h'.keep hy) ky
      · rw [hb] at kx ky; exact both (h.keep hx) kx (h'.keep hy) ky
    · have hm : m = !l := other_of hm
      subst hm
      unfold run
      rw [show W.ask (!l) s = _ from h, show W.ask (!l) s' = _ from h']
      cases v
      · exact hP
      · exact hQ

end Runs

end Cleap.Trace.Obs.FieldsEnv.Nine
