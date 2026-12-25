import Cleap.Bridge.REP14Subst
import Cleap.Bridge.REP5Basis
library_module bridge

/-!
# Cleap.Bridge.REP14Insert: inserting a program is naming its code (step REP14.2)

doc/TASK-LEAN-PARALLEL-478.md, REP14. `let code x := e; t` runs `e` at each use of `x`. `inst t e` has `e` itself at
each use. **Both runs are the same**, at every list of alternatives (`inst_agree`): value, events with their places,
alternatives left, and the place where a run waits. `t` can use the name any number of times, below any binders, in a
branch that isn't taken, or in other named code.

**Why.** A use of named code makes no cell in the heap. So the two runs make the same cells in the same order, and
only what a cell's text looks like differs. `Like` says when two texts with their environments are alike: one comes
from the other by a substitution whose programs are alike to the code that the names stand for. The evaluators go step
by step (`eval_like`). The inserted program needs no more fuel, since it saves the step of the call.

`Place` is the grammar of programs with one hole, at any depth. `places_iff` extends step REP5's theorem to them.
-/

namespace Cleap.Trace.Insert

open Obs

/-! ## Programs that look different and run alike -/

/-- **Alike**: the right program is the left one with programs in the place of names. Shared names have the same cells.
A name of code that stays a name has code alike, and one that is replaced has code alike to what replaces it. -/
inductive Like : Susp → Susp → Prop where
  | sub {Γ Δ : Ctx} {a : Ty} (t : Tm Γ a) (σ : Sub Γ Δ) (ρ : Env Γ) (ρ' : Env Δ)
      (cells : ∀ {a : Ty} (x : Var Γ (.shared a)), ρ.cellOf x = ρ'.cellOf (σ x).var)
      (names : ∀ {a : Ty} (x : Var Γ (.code a)) (y : Var Δ (.code a)), σ x = .name y → Like (ρ.codeOf x) (ρ'.codeOf y))
      (terms : ∀ {a : Ty} (x : Var Γ (.code a)) (u : Tm Δ a), σ x = .term u → Like (ρ.codeOf x) ⟨u, ρ'⟩) :
      Like ⟨t, ρ⟩ ⟨subst σ t, ρ'⟩

theorem Like.of_eq {c : Susp} {Δ : Ctx} {a : Ty} {u u' : Tm Δ a} {ρ : Env Δ} (h : Like c ⟨u, ρ⟩) (e : u = u') :
    Like c ⟨u', ρ⟩ := e ▸ h

/-- To move past a new name changes nothing. -/
theorem Like.past {c c' : Susp} (h : Like c c') : ∀ {b : Bind} (ρ : Env (b :: c'.Γ)),
    (∀ {a : Ty} (x : Var c'.Γ (.shared a)), ρ.cellOf (.there x) = c'.env.cellOf x) →
    (∀ {a : Ty} (x : Var c'.Γ (.code a)), ρ.codeOf (.there x) = c'.env.codeOf x) →
    Like c ⟨rename .there c'.tm, ρ⟩ := by
  induction h with
  | @sub Γ Δ a t σ ρ₀ ρ₁ cells names terms _ ih =>
    intro b ρ hc hn
    refine Like.of_eq (Like.sub t (fun x => (σ x).rename .there) ρ₀ ρ ?_ ?_ ?_) (rename_subst σ .there t).symm
    · intro a x
      rw [cells x]
      cases σ x with
      | name y => exact (hc y).symm
    · intro a x y h
      cases hx : σ x with
      | name z =>
        rw [hx] at h
        cases h
        rw [hn z]
        exact names x z hx
      | term u => rw [hx] at h; cases h
    · intro a x u h
      cases hx : σ x with
      | name z => rw [hx] at h; cases h
      | term v =>
        rw [hx] at h
        cases h
        exact ih x v hx ρ hc hn

/-- Below a binder of a shared value, in the same cell. -/
theorem Like.cell {Γ Δ : Ctx} {a b : Ty} (t : Tm (.shared b :: Γ) a) (σ : Sub Γ Δ) (ρ : Env Γ) (ρ' : Env Δ) (p : Nat)
    (cells : ∀ {a : Ty} (x : Var Γ (.shared a)), ρ.cellOf x = ρ'.cellOf (σ x).var)
    (names : ∀ {a : Ty} (x : Var Γ (.code a)) (y : Var Δ (.code a)), σ x = .name y → Like (ρ.codeOf x) (ρ'.codeOf y))
    (terms : ∀ {a : Ty} (x : Var Γ (.code a)) (u : Tm Δ a), σ x = .term u → Like (ρ.codeOf x) ⟨u, ρ'⟩) :
    Like ⟨t, .cell p ρ⟩ ⟨subst (Sub.lift σ) t, .cell p ρ'⟩ := by
  refine Like.sub t (Sub.lift σ) (.cell p ρ) (.cell p ρ') ?_ ?_ ?_
  · intro a x
    cases x with
    | here => rfl
    | there x =>
      show ρ.cellOf x = Env.cellOf _ ((σ x).rename .there).var
      rw [cells x]
      cases σ x with
      | name y => rfl
  · intro a x y h
    cases x with
    | there x =>
      cases hx : σ x with
      | name z =>
        rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h
        cases h
        exact names x z hx
      | term u => rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h; cases h
  · intro a x u h
    cases x with
    | there x =>
      cases hx : σ x with
      | name z => rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h; cases h
      | term v =>
        rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h
        cases h
        exact (terms x v hx).past (.cell p ρ') (fun _ => rfl) (fun _ => rfl)

/-- Below a name of code, for code alike. -/
theorem Like.code {Γ Δ : Ctx} {a b : Ty} (t : Tm (.code b :: Γ) a) (e : Tm Γ b) (σ : Sub Γ Δ) (ρ : Env Γ) (ρ' : Env Δ)
    (cells : ∀ {a : Ty} (x : Var Γ (.shared a)), ρ.cellOf x = ρ'.cellOf (σ x).var)
    (names : ∀ {a : Ty} (x : Var Γ (.code a)) (y : Var Δ (.code a)), σ x = .name y → Like (ρ.codeOf x) (ρ'.codeOf y))
    (terms : ∀ {a : Ty} (x : Var Γ (.code a)) (u : Tm Δ a), σ x = .term u → Like (ρ.codeOf x) ⟨u, ρ'⟩) :
    Like ⟨t, .code e ρ⟩ ⟨subst (Sub.lift σ) t, .code (subst σ e) ρ'⟩ := by
  refine Like.sub t (Sub.lift σ) (.code e ρ) (.code (subst σ e) ρ') ?_ ?_ ?_
  · intro a x
    cases x with
    | there x =>
      show ρ.cellOf x = Env.cellOf _ ((σ x).rename .there).var
      rw [cells x]
      cases σ x with
      | name y => rfl
  · intro a x y h
    cases x with
    | here => cases h; exact Like.sub e σ ρ ρ' cells names terms
    | there x =>
      cases hx : σ x with
      | name z =>
        rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h
        cases h
        exact names x z hx
      | term u => rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h; cases h
  · intro a x u h
    cases x with
    | here => cases h
    | there x =>
      cases hx : σ x with
      | name z => rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h; cases h
      | term v =>
        rw [show Sub.lift σ (.there x) = (σ x).rename .there from rfl, hx] at h
        cases h
        exact (terms x v hx).past (.code (subst σ e) ρ') (fun _ => rfl) (fun _ => rfl)

theorem Like.codes : ∀ {Γ : Ctx} (ρ : Env Γ) {a : Ty} (x : Var Γ (.code a)), Like (ρ.codeOf x) (ρ.codeOf x)
  | _, .cell _ ρ, _, .there x => Like.codes ρ x
  | _, .code _ ρ, _, .there x => Like.codes ρ x
  | _, .code e ρ, _, .here =>
    Like.of_eq (Like.sub e (fun x => .name x) ρ ρ (fun _ => rfl) (fun x y h => by cases h; exact Like.codes ρ x)
      (fun _ _ h => by cases h)) (subst_id e)

theorem Like.refl {Γ : Ctx} {a : Ty} (e : Tm Γ a) (ρ : Env Γ) : Like ⟨e, ρ⟩ ⟨e, ρ⟩ :=
  Like.of_eq (Like.sub e (fun x => .name x) ρ ρ (fun _ => rfl) (fun x y h => by cases h; exact Like.codes ρ x)
    (fun _ _ h => by cases h)) (subst_id e)

/-- **The two forms are alike**, in any environment. -/
theorem Like.inst {Γ : Ctx} {a b : Ty} (t : Tm (.code a :: Γ) b) (e : Tm Γ a) (ρ : Env Γ) :
    Like ⟨t, .code e ρ⟩ ⟨inst t e, ρ⟩ := by
  refine Like.sub t (one e) (.code e ρ) ρ ?_ ?_ ?_
  · intro a x; cases x; rfl
  · intro a x y h
    cases x with
    | here => cases h
    | there z => cases h; exact Like.codes ρ _
  · intro a x u h
    cases x with
    | here => cases h; exact Like.refl e ρ
    | there x => cases h

/-! ## States and results alike -/

inductive LikeCell : Cell → Cell → Prop where
  | todo {c c' : Susp} : Like c c' → LikeCell (.todo c) (.todo c')
  | done (w : Whnf) : LikeCell (.done w) (.done w)

inductive LikeHeap : List Cell → List Cell → Prop where
  | nil : LikeHeap [] []
  | cons {c c' : Cell} {h h' : List Cell} : LikeCell c c' → LikeHeap h h' → LikeHeap (c :: h) (c' :: h')

/-- **The same cells**, with the same results and texts alike; the same alternatives left; the same events. -/
structure LikeState (s s' : State) : Prop where
  heap : LikeHeap s.heap s'.heap
  input : s.input = s'.input
  log : s.log = s'.log

/-- The right result is the left one, if the left one has enough fuel. -/
inductive Follows {α : Type} : Res α → Res α → Prop where
  | ok (x : α) {s s' : State} : LikeState s s' → Follows (.ok x s) (.ok x s')
  | need (i : Nat) : Follows (.need i) (.need i)
  | short (r : Res α) : Follows .stuck r

theorem Follows.bind {α β : Type} {r r' : Res α} {f f' : α → State → Res β} (h : Follows r r')
    (hf : ∀ x {s s'}, LikeState s s' → Follows (f x s) (f' x s')) : Follows (r.bind f) (r'.bind f') := by
  cases h with
  | ok x hs => exact hf x hs
  | need i => exact .need i
  | short r => exact .short _

namespace LikeHeap

theorem length {h h' : List Cell} (H : LikeHeap h h') : h.length = h'.length := by
  induction H with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem push {h h' : List Cell} (H : LikeHeap h h') {c c' : Cell} (hc : LikeCell c c') :
    LikeHeap (h ++ [c]) (h' ++ [c']) := by
  induction H with
  | nil => exact .cons hc .nil
  | cons h₁ _ ih => exact .cons h₁ ih

theorem set {h h' : List Cell} (H : LikeHeap h h') {c c' : Cell} (hc : LikeCell c c') :
    ∀ p, LikeHeap (h.set p c) (h'.set p c') := by
  induction H with
  | nil => exact fun _ => .nil
  | cons h₁ h₂ ih => exact fun | 0 => .cons hc h₂ | p + 1 => .cons h₁ (ih p)

theorem cellAt {h h' : List Cell} (H : LikeHeap h h') : ∀ p, (cellAt h p = none ∧ cellAt h' p = none) ∨
    ∃ c c', Trace.cellAt h p = some c ∧ Trace.cellAt h' p = some c' ∧ LikeCell c c' := by
  induction H with
  | nil => exact fun _ => .inl ⟨rfl, rfl⟩
  | cons h₁ _ ih => exact fun | 0 => .inr ⟨_, _, rfl, rfl, h₁⟩ | p + 1 => ih p

end LikeHeap

theorem LikeState.push {s s' : State} (h : LikeState s s') {c c' : Susp} (hc : Like c c') :
    LikeState (s.push c) (s'.push c') := ⟨h.heap.push (.todo hc), h.input, h.log⟩

theorem LikeState.put {s s' : State} (h : LikeState s s') (p : Nat) (w : Whnf) : LikeState (s.put p w) (s'.put p w) :=
  ⟨h.heap.set (.done w) p, h.input, h.log⟩

theorem Follows.take (i : Nat) {s s' : State} (h : LikeState s s') : Follows (s.take i) (s'.take i) := by
  obtain ⟨hp, ks, lg⟩ := s
  obtain ⟨hp', ks', lg'⟩ := s'
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases h₂
  cases h₃
  cases ks with
  | nil => exact .need i
  | cons k ks => exact .ok k ⟨h₁, rfl, rfl⟩

theorem Follows.force {ev ev' : Susp → State → Res Whnf}
    (hev : ∀ {c c'}, Like c c' → ∀ {s s'}, LikeState s s' → Follows (ev c s) (ev' c' s')) (p : Nat) {s s' : State}
    (h : LikeState s s') : Follows (forceWith ev p s) (forceWith ev' p s') := by
  unfold forceWith
  rcases h.heap.cellAt p with ⟨h₁, _⟩ | ⟨c, c', h₁, h₂, hc⟩
  · rw [h₁]; exact .short _
  · rw [h₁, h₂]
    cases hc with
    | todo hc => exact (hev hc h).bind fun w _ _ h => .ok w (h.put p w)
    | done w => exact .ok w h

/-- **The evaluators go step by step**: programs alike, in states alike, have the same results in states alike. -/
theorem eval_like : ∀ (f g : Nat), f ≤ g → ∀ {c c' : Susp}, Like c c' → ∀ {s s' : State}, LikeState s s' →
    Follows (eval f c.tm c.env s) (eval g c'.tm c'.env s')
  | 0, _, _, _, _, _, _, _, _ => .short _
  | f + 1, g + 1, hfg, _, _, .sub t σ ρ ρ' cells names terms, s, s', hs => by
    have hfg := Nat.le_of_succ_le_succ hfg
    have ih : ∀ {b : Ty} (u : Tm _ b) {s s' : State}, LikeState s s' →
        Follows (eval f u ρ s) (eval g (subst σ u) ρ' s') := fun u _ _ hs =>
      eval_like f g hfg (Like.sub u σ ρ ρ' cells names terms) hs
    have hev : ∀ {c c' : Susp}, Like c c' → ∀ {s s' : State}, LikeState s s' →
        Follows (eval f c.tm c.env s) (eval g c'.tm c'.env s') := fun h _ _ hs => eval_like f g hfg h hs
    cases t with
    | lit b => exact .ok _ hs
    | choice i e₀ e₁ =>
      refine (Follows.take i hs).bind fun k _ _ hs => ?_
      cases k
      · exact ih e₀ hs
      · exact ih e₁ hs
    | ite c e₀ e₁ =>
      refine (ih c hs).bind fun w _ _ hs => ?_
      rcases w with (_ | _) | _
      · exact ih e₀ hs
      · exact ih e₁ hs
      · exact .short _
    | pair e₁ e₂ =>
      have h := (hs.push (Like.sub e₁ σ ρ ρ' cells names terms)).push (Like.sub e₂ σ ρ ρ' cells names terms)
      show Follows (.ok (Whnf.pair s.heap.length (s.heap.length + 1)) _) (.ok (Whnf.pair s'.heap.length (s'.heap.length + 1)) _)
      rw [← hs.heap.length]
      exact .ok _ h
    | fst e =>
      refine (ih e hs).bind fun w _ _ hs => ?_
      cases w
      · exact .short _
      · exact Follows.force hev _ hs
    | snd e =>
      refine (ih e hs).bind fun w _ _ hs => ?_
      cases w
      · exact .short _
      · exact Follows.force hev _ hs
    | var x =>
      show Follows (forceWith _ (ρ.cellOf x) s) (forceWith _ (ρ'.cellOf (σ x).var) s')
      rw [← cells x]
      exact Follows.force hev _ hs
    | call x =>
      show Follows (eval f (ρ.codeOf x).tm (ρ.codeOf x).env s) (eval (g + 1) (σ x).call ρ' s')
      cases hx : σ x with
      | name y => exact hev (names x y hx) hs
      | term u => exact eval_like f (g + 1) (Nat.le_succ_of_le hfg) (terms x u hx) hs
    | letS e t =>
      show Follows (eval f t (.cell s.heap.length ρ) _) (eval g _ (.cell s'.heap.length ρ') _)
      rw [← hs.heap.length]
      exact hev (Like.cell t σ ρ ρ' _ cells names terms) (hs.push (Like.sub e σ ρ ρ' cells names terms))
    | letN e t => exact hev (Like.code t e σ ρ ρ' cells names terms) hs

theorem observe_like {f g : Nat} (hfg : f ≤ g) : ∀ (a : Ty) (w : Whnf) {s s' : State}, LikeState s s' →
    Follows (observe f a w s) (observe g a w s')
  | .bit, .lit _, _, _, h => .ok _ h
  | .bit, .pair _ _, _, _, _ => .short _
  | .pair _ _, .lit _, _, _, _ => .short _
  | .pair a b, .pair p q, _, _, h =>
    have hf := fun p {s s'} (h : LikeState s s') => Follows.force (fun hc _ _ hs => eval_like f g hfg hc hs) p h
    (hf p h).bind fun w _ _ h => (observe_like hfg a w h).bind fun _ _ _ h =>
      (hf q h).bind fun w _ _ h => (observe_like hfg b w h).bind fun _ _ _ h => .ok _ h

/-! ## Closed runs -/

theorem LikeState.start (ks : List Bool) : LikeState (.start ks) (.start ks) := ⟨.nil, rfl, rfl⟩

theorem Follows.outcome {α : Type} {r r' : Res α} (h : Follows r r') (hr : r ≠ .stuck) : outcome r = outcome r' := by
  cases h with
  | ok x hs => simp only [Obs.outcome, hs.input, hs.log]
  | need i => rfl
  | short r => exact (hr rfl).elim

/-- A run with fuel `f` that isn't stuck, and the run of another program with any more fuel. -/
theorem outcome_eq {a : Ty} {e e' : Tm [] a} {ks : List Bool} {M : Nat} (hM : e'.cost .nil ≤ M)
    (h : Follows (run e ks) ((eval M e' .nil (.start ks)).bind (observe M a))) :
    outcome (run e ks) = outcome (run e' ks) :=
  (h.outcome (run_not_stuck e ks)).trans <| Eq.symm <| Follows.outcome
    ((eval_like _ _ hM (Like.refl e' .nil) (.start ks)).bind fun w _ _ h => observe_like hM a w h) (run_not_stuck e' ks)

variable {Γ : Ctx} {a b c : Ty}

/-- **The evaluator equation**, in every environment and every state: `let code x := e; t` has the result of `inst t e`,
with the same cells, the same alternatives left and the same events. `e` can use the names of the environment. -/
theorem eval_inst (t : Tm (.code a :: Γ) b) (e : Tm Γ a) (ρ : Env Γ) {f g : Nat} (h : f ≤ g) {s s' : State}
    (hs : LikeState s s') : Follows (eval (f + 1) (.letN e t) ρ s) (eval g (inst t e) ρ s') :=
  eval_like f g h (Like.inst t e ρ) hs

/-- **Insertion agrees with naming the code first**, for closed programs: the same outcome at every list. `t` can use
the name any number of times and below any binders. -/
theorem inst_agree (t : Tm [.code a] b) (e : Tm [] a) : Agree (.letN e t) (inst t e) := fun ks => by
  obtain ⟨n, hn⟩ : ∃ n, (Tm.letN e t).cost .nil = n + 1 := ⟨_, Nat.add_comm ..⟩
  have hM := Nat.le_max_right (n + 1) ((inst t e).cost .nil)
  have hN := Nat.le_max_left (n + 1) ((inst t e).cost .nil)
  refine outcome_eq hM ?_
  unfold run
  rw [hn]
  exact (eval_inst t e .nil (Nat.le_of_succ_le hN) (.start ks)).bind fun w _ _ h => observe_like hN b w h

/-- **Below a shared binding**, which `e` and `t` can both use. -/
theorem inst_agree_below (d : Tm [] c) (t : Tm [.code a, .shared c] b) (e : Tm [.shared c] a) :
    Agree (.letS d (.letN e t)) (.letS d (inst t e)) := fun ks => by
  obtain ⟨n, hn⟩ : ∃ n, (Tm.letS d (.letN e t)).cost .nil = n + 2 :=
    ⟨(Tm.letS d (.letN e t)).cost .nil - 2, by simp only [Tm.cost]; omega⟩
  have hM := Nat.le_max_right (n + 2) ((Tm.letS d (inst t e)).cost .nil)
  have hN := Nat.le_max_left (n + 2) ((Tm.letS d (inst t e)).cost .nil)
  obtain ⟨m, hm⟩ : ∃ m, max (n + 2) ((Tm.letS d (inst t e)).cost .nil) = m + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [hm] at hM hN
  refine outcome_eq hM ?_
  unfold run
  rw [hn]
  exact (eval_inst t e _ (by omega) ((LikeState.start ks).push (Like.refl d .nil))).bind fun w _ _ h =>
    observe_like hN b w h

/-! ## Replacing the inserted program -/

/-- **Step REP5's tests decide every program with insertions**: any number of uses, below any binders. -/
theorem inst_clients {e e' : Tm [] a} (h : Tested e e') (t : Tm [.code a] b) : Agree (inst t e) (inst t e') :=
  (inst_agree t e).symm.trans ((code_clients h t).trans (inst_agree t e'))

/-- **A program with one hole** for a closed program of type `a`, at any depth. The context is that of the whole, and
not of the hole: the piece has no names. -/
inductive Place (a : Ty) : Ctx → Ty → Type where
  | hole {Γ : Ctx} : Place a Γ a
  | choice₀ {Γ : Ctx} {b : Ty} (i : Nat) (C : Place a Γ b) (e₁ : Tm Γ b) : Place a Γ b
  | choice₁ {Γ : Ctx} {b : Ty} (i : Nat) (e₀ : Tm Γ b) (C : Place a Γ b) : Place a Γ b
  | cond {Γ : Ctx} {b : Ty} (C : Place a Γ .bit) (e₀ e₁ : Tm Γ b) : Place a Γ b
  | ite₀ {Γ : Ctx} {b : Ty} (c : Tm Γ .bit) (C : Place a Γ b) (e₁ : Tm Γ b) : Place a Γ b
  | ite₁ {Γ : Ctx} {b : Ty} (c : Tm Γ .bit) (e₀ : Tm Γ b) (C : Place a Γ b) : Place a Γ b
  | pair₁ {Γ : Ctx} {b c : Ty} (C : Place a Γ b) (e : Tm Γ c) : Place a Γ (.pair b c)
  | pair₂ {Γ : Ctx} {b c : Ty} (e : Tm Γ b) (C : Place a Γ c) : Place a Γ (.pair b c)
  | fst {Γ : Ctx} {b c : Ty} (C : Place a Γ (.pair b c)) : Place a Γ b
  | snd {Γ : Ctx} {b c : Ty} (C : Place a Γ (.pair b c)) : Place a Γ c
  /-- The hole is in the value that is shared. -/
  | bound {Γ : Ctx} {b c : Ty} (C : Place a Γ b) (t : Tm (.shared b :: Γ) c) : Place a Γ c
  /-- The hole is below the binder of a shared value. -/
  | underS {Γ : Ctx} {b c : Ty} (e : Tm Γ b) (C : Place a (.shared b :: Γ) c) : Place a Γ c
  /-- The hole is in named code, which may run any number of times. -/
  | named {Γ : Ctx} {b c : Ty} (C : Place a Γ b) (t : Tm (.code b :: Γ) c) : Place a Γ c
  /-- The hole is below the binder of a name of code. -/
  | underN {Γ : Ctx} {b c : Ty} (e : Tm Γ b) (C : Place a (.code b :: Γ) c) : Place a Γ c

/-- The program with `e` in the hole. -/
def Place.plug : {Γ : Ctx} → {b : Ty} → Place a Γ b → Tm [] a → Tm Γ b
  | _, _, .hole, e => weak e
  | _, _, .choice₀ i C e₁, e => .choice i (C.plug e) e₁
  | _, _, .choice₁ i e₀ C, e => .choice i e₀ (C.plug e)
  | _, _, .cond C e₀ e₁, e => .ite (C.plug e) e₀ e₁
  | _, _, .ite₀ c C e₁, e => .ite c (C.plug e) e₁
  | _, _, .ite₁ c e₀ C, e => .ite c e₀ (C.plug e)
  | _, _, .pair₁ C e₂, e => .pair (C.plug e) e₂
  | _, _, .pair₂ e₁ C, e => .pair e₁ (C.plug e)
  | _, _, .fst C, e => .fst (C.plug e)
  | _, _, .snd C, e => .snd (C.plug e)
  | _, _, .bound C t, e => .letS (C.plug e) t
  | _, _, .underS d C, e => .letS d (C.plug e)
  | _, _, .named C t, e => .letN (C.plug e) t
  | _, _, .underN d C, e => .letN d (C.plug e)

/-- The program with the name `y` in the hole, and its other names renamed by `r`. -/
def Place.call : {Γ Δ : Ctx} → {b : Ty} → Place a Γ b → Ren Γ Δ → Var Δ (.code a) → Tm Δ b
  | _, _, _, .hole, _, y => .call y
  | _, _, _, .choice₀ i C e₁, r, y => .choice i (C.call r y) (rename r e₁)
  | _, _, _, .choice₁ i e₀ C, r, y => .choice i (rename r e₀) (C.call r y)
  | _, _, _, .cond C e₀ e₁, r, y => .ite (C.call r y) (rename r e₀) (rename r e₁)
  | _, _, _, .ite₀ c C e₁, r, y => .ite (rename r c) (C.call r y) (rename r e₁)
  | _, _, _, .ite₁ c e₀ C, r, y => .ite (rename r c) (rename r e₀) (C.call r y)
  | _, _, _, .pair₁ C e₂, r, y => .pair (C.call r y) (rename r e₂)
  | _, _, _, .pair₂ e₁ C, r, y => .pair (rename r e₁) (C.call r y)
  | _, _, _, .fst C, r, y => .fst (C.call r y)
  | _, _, _, .snd C, r, y => .snd (C.call r y)
  | _, _, _, .bound C t, r, y => .letS (C.call r y) (rename (Ren.lift r) t)
  | _, _, _, .underS d C, r, y => .letS (rename r d) (C.call (Ren.lift r) (.there y))
  | _, _, _, .named C t, r, y => .letN (C.call r y) (rename (Ren.lift r) t)
  | _, _, _, .underN d C, r, y => .letN (rename r d) (C.call (Ren.lift r) (.there y))

/-- To give the names back is to change nothing. -/
theorem subst_back {Γ Δ : Ctx} {b : Ty} (r : Ren Γ Δ) (σ : Sub Δ Γ) (h : ∀ {b : Bind} (x : Var Γ b), σ (r x) = .name x)
    (t : Tm Γ b) : subst σ (rename r t) = t :=
  (subst_rename r σ t).trans <| (congrArg (fun q : Sub Γ Γ => subst q t) (by funext b x; exact h x)).trans (subst_id t)

theorem lift_back {Γ Δ : Ctx} (r : Ren Γ Δ) (σ : Sub Δ Γ) (h : ∀ {b : Bind} (x : Var Γ b), σ (r x) = .name x)
    {c : Bind} : ∀ {b : Bind} (x : Var (c :: Γ) b), Sub.lift σ (Ren.lift r x) = .name x
  | _, .here => rfl
  | _, .there x => congrArg (Image.rename .there) (h x)

/-- A closed program goes below a binder unchanged. -/
theorem lift_term {Γ Δ : Ctx} {e : Tm [] a} (σ : Sub Δ Γ) (y : Var Δ (.code a)) (hy : σ y = .term (weak e)) {c : Bind} :
    @Sub.lift Δ Γ σ c _ (.there y) = .term (weak e) :=
  (congrArg (Image.rename .there) hy).trans (congrArg Image.term (rename_weak _ e))

/-- **To put `e` for the name in the hole is to put `e` in the hole.** -/
theorem Place.subst_call (e : Tm [] a) : ∀ {Γ Δ : Ctx} {b : Ty} (C : Place a Γ b) (r : Ren Γ Δ) (y : Var Δ (.code a))
    (σ : Sub Δ Γ), (∀ {b : Bind} (x : Var Γ b), σ (r x) = .name x) → σ y = .term (weak e) →
    subst σ (C.call r y) = C.plug e
  | _, _, _, .hole, _, _, _, _, hy => congrArg Image.call hy
  | _, _, _, .choice₀ i C e₁, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back r σ h]
  | _, _, _, .choice₁ i e₀ C, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back r σ h]
  | _, _, _, .cond C e₀ e₁, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back r σ h]
  | _, _, _, .ite₀ c C e₁, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back r σ h]
  | _, _, _, .ite₁ c e₀ C, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back r σ h]
  | _, _, _, .pair₁ C e₂, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back r σ h]
  | _, _, _, .pair₂ e₁ C, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back r σ h]
  | _, _, _, .fst C, r, y, σ, h, hy => by simp only [call, plug, subst, C.subst_call e r y σ h hy]
  | _, _, _, .snd C, r, y, σ, h, hy => by simp only [call, plug, subst, C.subst_call e r y σ h hy]
  | _, _, _, .bound C t, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back _ _ (lift_back r σ h) t]
  | _, _, _, .named C t, r, y, σ, h, hy => by
    simp only [call, plug, subst, C.subst_call e r y σ h hy, subst_back _ _ (lift_back r σ h) t]
  | _, _, _, .underS d C, r, y, σ, h, hy => by
    simp only [call, plug, subst, subst_back r σ h,
      C.subst_call e _ (.there y) (Sub.lift σ) (lift_back r σ h) (lift_term σ y hy)]
  | _, _, _, .underN d C, r, y, σ, h, hy => by
    simp only [call, plug, subst, subst_back r σ h,
      C.subst_call e _ (.there y) (Sub.lift σ) (lift_back r σ h) (lift_term σ y hy)]

/-- The hole as the use of a name. -/
def Place.client (C : Place a [] b) : Tm [.code a] b := C.call (fun x => .there x) .here

/-- **One hole at any depth**: to put `e` in it agrees with naming the code of `e` in front of everything. -/
theorem Place.agree (C : Place a [] b) (e : Tm [] a) : Agree (.letN e C.client) (C.plug e) :=
  C.subst_call e (fun x => .there x) .here (one e) (fun _ => rfl) (congrArg Image.term (weak_closed e).symm) ▸
    inst_agree C.client e

/-- **Step REP5's theorem for a hole at any depth**, in both directions: the tests decide whether `e'` can stand
wherever `e` does. -/
theorem places_iff {e e' : Tm [] a} : Tested e e' ↔ ∀ {b : Ty} (C : Place a [] b), Agree (C.plug e) (C.plug e') := by
  constructor
  · exact fun h b C => (C.agree e).symm.trans ((code_clients h C.client).trans (C.agree e'))
  · intro h l ls _
    have := h (.bound .hole (tup l ls))
    simp only [Place.plug, weak_closed] at this
    exact this

/-- For a pair of bits, the four tests of step REP5. -/
theorem places_bits {e e' : Tm [] (.pair .bit .bit)} :
    (Agree e e' ∧ Agree (.fst e) (.fst e') ∧ Agree (.snd e) (.snd e') ∧
      Agree (.letS e backward) (.letS e' backward)) ↔
    ∀ {b : Ty} (C : Place (.pair .bit .bit) [] b), Agree (C.plug e) (C.plug e') :=
  bits_iff.trans (tested_iff.symm.trans places_iff)

/-! ## In the translation, up to places -/

/-- **The translated programs**: their readings of the whole value give the same value, the same alternatives left, and
decisions at the same places in the same order. The identities of the decisions aren't compared, and they differ. -/
theorem inst_target (t : Tm [.code a] b) (e : Tm [] a) (lvl : Nat) (ks : List Bool) :
    LikeLog (placeOf (.letN e t)) (placeOf (inst t e)) (whole b (target (.letN e t) lvl) [] ks)
      (whole b (target (inst t e) lvl) [] ks) :=
  (outcome_iff (run_log _ lvl ks) (run_log _ lvl ks)).mp (inst_agree t e ks)

end Cleap.Trace.Insert
