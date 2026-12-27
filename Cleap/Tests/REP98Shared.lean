import Cleap.Bridge.REP98Pair
import Cleap.Tests.REP75Gap

/-!
# Cleap.Tests.REP98Shared: two environments that share coins differently and look the same (step REP98)

doc/TASK-LEAN-AFTER-976.md; results in doc/reports/REPORT-REP98.md. The fields `0` and `1` look at the coins `0` and `1`. In both
environments the field `1` shows nothing. In one it always looks at both coins, in the other one only sometimes (`env`). The fields `2`
and `3` wait for coins of their own.

* **`same_zero`**: whoever asks for the field `0` first sees the same in both, for each piece. So does a client that asks for all
  four fields.
* `left` is one left piece, and there are nine changes to it (`comps`). `comps_only`: in which orders each change shows. `quiet`: in which
  orders the left piece looks the same in both environments. `first_fields`: the same by the first field of an order.
* **`eight_exact`, `nine_exact`**: for these pieces eight orders are exactly enough if the environment is known, and nine if it is one of
  the two. The decision tree is `tree`.
* **`wasted`**: why it is one more. Each order that can tell the two apart is of no use for eight of the changes in the second one.
-/

namespace Cleap.Tests.REP98Shared

open Cleap.REP66
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins
open Cleap.Tests.REP38Four Cleap.Tests.REP47Groups Cleap.Tests.REP58Join Cleap.Tests.REP66Adaptive

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The environments and the pieces -/

/-- The field `1` looks at the coin `1`, and at the coin `0` only if that one shows `true`. It shows nothing. -/
def lazy : Field := .see 1 (.out false) (.see 0 (.out false) (.out false))
/-- The field `1` looks at both coins. It shows nothing. -/
def eager : Field := .see 0 (.see 1 (.out false) (.out false)) (.see 1 (.out false) (.out false))

/-- **The two environments.** The field `0` looks at the coin `0`, and at the coin `1` if that one shows `true`. -/
def env (b : Bool) : Fin 4 → Field :=
  four (.see 0 (.out true) (.see 1 (.out true) (.out false))) (if b then eager else lazy) (.wait 2) (.wait 3)

/-- A change to the left piece. `at_ s k` shows only if exactly the fields `s` of `2`, `3` come before the result. -/
inductive Comp : Type
  | at_ (s : List (Fin 4)) (k : Fin 2)
  | probe
  deriving DecidableEq

def yes : Piece (Fin 4) := .out true

/-- The two pieces, once the fields `2` and `3` are known. -/
def base : Fin 2 → Piece (Fin 4) × Piece (Fin 4)
  | 0 => (.ask 0 yes, yes)
  | 1 => (.ask 0 (.ask 1 (.toss no no)), .toss (.ask 0 (.ask 1 no)) (.ask 0 (.ask 1 no)))

/-- The fields of `2`, `3` that don't come before the result. -/
def others (s : List (Fin 4)) : List (Fin 4) := [2, 3].filter fun i => !decide (i ∈ s)

/-- The two pieces of a component: as they are on the left, and changed. -/
def Comp.pair : Comp → Piece (Fin 4) × Piece (Fin 4)
  | .at_ s k => veiled (others s) (hidden s (base k))
  | .probe => (.ask 0 (.toss (.ask 1 yes) (.ask 1 no)), .ask 1 (.toss (.ask 0 yes) (.ask 0 no)))

/-- Whether the two pieces agree in this order. -/
def Comp.agrees (b : Bool) : Comp → Label → Bool
  | .at_ s k, o => !((others s).all fun i => !decide (i ∈ o.1)) || !(s.all fun i => decide (i ∈ o.1 ++ others s)) ||
      decide (obs (env b) (base k).1 (o.1 ++ others s) o.2 = obs (env b) (base k).2 (o.1 ++ others s) o.2)
  | .probe, o => decide (obs (env b) Comp.probe.pair.1 o.1 o.2 = obs (env b) Comp.probe.pair.2 o.1 o.2)

/-- The 168 orders over the labels: some fields in their order, the result, and any others in any order. -/
def orders : List Label := (parts [0, 1, 2, 3]).flatMap fun g =>
  (seqs ([0, 1, 2, 3].filter fun i => !decide (i ∈ g)) 4).map (g, ·)

/-- **The nine components.** -/
def comps : List Comp := .probe :: (parts [2, 3]).flatMap fun s => [.at_ s 0, .at_ s 1]

/-- **The left piece**, the same in both environments: toss coins, and go on as one of the components. -/
def left : Piece (Fin 4) := mix (comps.map fun x => x.pair.1)

/-- The right piece in which the components `ys` are changed. -/
def right (ys : List Comp) : Piece (Fin 4) := mix (comps.map fun x => if x ∈ ys then x.pair.2 else x.pair.1)

/-- What an order says about the fields `0` and `1`: before the result, and after it. -/
def kind (o : Label) : List (Fin 4) × List (Fin 4) :=
  (o.1.filter fun i => decide (i = 0 ∨ i = 1), o.2.filter fun i => decide (i = 0 ∨ i = 1))

/-- Whether exactly the fields `s` of `2`, `3` come before the result. -/
def alikeOn (s : List (Fin 4)) (o : Label) : Bool := [2, 3].all fun i => decide (i ∈ o.1) == decide (i ∈ s)

/-- The kinds of orders in which the two pieces of a component differ. -/
def kinds : Bool → Fin 2 → List (List (Fin 4) × List (Fin 4))
  | false, 0 => [([], []), ([], [1]), ([1], [])]
  | true, 0 => [([], [])]
  | _, 1 => [([], [0]), ([], [0, 1]), ([], [1, 0])]

/-- In which orders a component should show the change. -/
def Comp.sees (b : Bool) : Comp → Label → Bool
  | .at_ s k, o => alikeOn s o && decide (kind o ∈ kinds b k)
  | .probe, o => if b then decide (kind o ∉ [([1], []), ([1], [0]), ([0, 1], [])])
      else decide (kind o ∈ [([0], []), ([0], [1]), ([1], []), ([1], [0])])

/-- **What each component shows**, in both environments. -/
theorem comps_only : ∀ b, ∀ x ∈ comps, ∀ o ∈ orders, x.agrees b o = !x.sees b o := by decide +kernel

theorem owns : ∀ b, ∀ i ∈ [2, 3], Own (env b) i i := by
  have : ∀ b, ∀ i ∈ [2, 3], env b i = .wait i ∧ ∀ j, j ≠ i → (env b j).Avoids i := by decide
  exact fun b i hi => ⟨(this b i hi).1, (this b i hi).2⟩

theorem comps_fine : ∀ x ∈ comps, match x with
    | .probe => True
    | .at_ s _ => (∀ i ∈ s, i ∈ [2, 3]) ∧ (others s).Nodup ∧ ∀ i ∈ others s, i ∈ [2, 3] := by
  have : ∀ s ∈ parts [2, 3], (∀ i ∈ s, i ∈ [2, 3]) ∧ (others s).Nodup ∧ ∀ i ∈ others s, i ∈ [2, 3] := by decide
  intro x hx
  match x with
  | .probe => trivial
  | .at_ s k =>
    rcases List.mem_cons.mp hx with h | h
    · cases h
    · obtain ⟨s', hs, h⟩ := List.mem_flatMap.mp h
      have e : s = s' := by
        rcases List.mem_cons.mp h with h | h
        · exact (Comp.at_.inj h).1
        · exact (Comp.at_.inj (List.mem_singleton.mp h)).1
      exact e ▸ this s' hs

theorem agrees_iff (b : Bool) {x : Comp} (hx : x ∈ comps) (o : Label) :
    x.agrees b o = true ↔ obs (env b) x.pair.1 o.1 o.2 = obs (env b) x.pair.2 o.1 o.2 := by
  match x, comps_fine x hx with
  | .probe, _ => exact decide_eq_true_iff
  | .at_ s k, ⟨h₁, h₂, h₃⟩ =>
    unfold Comp.pair Comp.agrees
    rw [veiled_iff (own := id) _ _ _ (fun j hj => owns b j (h₃ j hj)) h₂,
      hidden_iff (κ := id) _ _ _ _ fun i hi => owns b i (h₁ i hi)]
    rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, Bool.not_eq_true', Bool.not_eq_true']
    constructor
    · rintro ((h | h) | h) h₁ h₂
      · rw [List.all_eq_true.mpr fun i hi => by rw [decide_eq_false (h₁ i hi)]; rfl] at h; cases h
      · rw [List.all_eq_true.mpr fun i hi => decide_eq_true (h₂ i hi)] at h; cases h
      · exact h
    · intro h
      cases h₁ : (others s).all fun i => !decide (i ∈ o.1) with
      | false => exact .inl (.inl rfl)
      | true =>
        cases h₂ : s.all fun i => decide (i ∈ o.1 ++ others s) with
        | false => exact .inl (.inr rfl)
        | true =>
          refine .inr (h (fun i hi hi' => ?_) fun i hi => of_decide_eq_true (List.all_eq_true.mp h₂ i hi))
          have := List.all_eq_true.mp h₁ i hi
          rw [decide_eq_true hi'] at this
          cases this

/-- **What the two pieces agree on.** -/
theorem left_right (b : Bool) (ys : List Comp) {o : Label} (ho : o ∈ orders) :
    obs (env b) left o.1 o.2 = obs (env b) (right ys) o.1 o.2 ↔ ∀ x ∈ comps, x ∈ ys → x.sees b o = false := by
  unfold left right
  rw [mix_iff]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  by_cases hy : x ∈ ys
  · rw [ite_eq_left hy, ← agrees_iff b hx, comps_only b x hx o ho, Bool.not_eq_true']
    exact ⟨fun h _ => h, fun h => h hy⟩
  · rw [ite_eq_right hy]
    exact ⟨fun _ h => (hy h).elim, fun _ => rfl⟩

/-! ## The two environments look the same, and where they don't -/

theorem env_other {i : Fin 4} (h : i ≠ 1) : env false i = env true i := by
  match i with
  | 0 => rfl
  | 1 => exact (h rfl).elim
  | 2 => rfl
  | 3 => rfl

/-- Once the coin `0` is known, the field `1` does the same in both. -/
theorem read_same (i : Fin 4) {S : St} (h : S 0 ≠ none) : (env false i).read S = (env true i).read S := by
  by_cases hi : i = 1
  · subst hi
    show lazy.read S = eager.read S
    unfold lazy eager
    unfold Field.read Field.read
    cases h₀ : S 0 with
    | none => exact (h h₀).elim
    | some a =>
      have at0 : ∀ k, S.set 1 k 0 = some a := fun k => h₀
      cases h₁ : S 1 with
      | none =>
        dsimp only
        rw [at0]
        cases a <;> (unfold Field.read; rfl)
      | some b => cases a <;> cases b <;> (unfold Field.read; rfl)
  · rw [env_other hi]

theorem ext_known {S S' : St} (h : Ext S S') (h₀ : S 0 ≠ none) : S' 0 ≠ none := by
  cases e : S 0 with
  | none => exact (h₀ e).elim
  | some k => rw [h 0 k e]; nofun

/-- Two readings of the same tree, with what follows the same at each end. -/
theorem bind_same {β γ : Type} {t : Coins.Tree β} {f f' : β → Coins.Tree γ} (h : t.All fun y => f y = f' y) : t.bind f = t.bind f' :=
  Tree.bind_eq_iff.mpr h

theorem piece_known : ∀ (e : Piece (Fin 4)) {S : St}, S 0 ≠ none → e.read (env false) S = e.read (env true) S
  | .out _, _, _ => rfl
  | .toss e₀ e₁, _, h => by unfold Piece.read; rw [piece_known e₀ h, piece_known e₁ h]
  | .ask i e, S, h => by
    unfold Piece.read
    rw [read_same i h]
    exact bind_same ((read_ext (env true i) S).imp fun x hx => piece_known e (ext_known hx h))

theorem reads_known_same : ∀ (g : List (Fin 4)) {S : St}, S 0 ≠ none → reads (env false) g S = reads (env true) g S
  | [], _, _ => rfl
  | i :: g, S, h => by
    unfold reads
    rw [read_same i h]
    exact bind_same ((read_ext (env true i) S).imp fun x hx => by rw [reads_known_same g (ext_known hx h)])

theorem piece_ext (F : Fin 4 → Field) : ∀ (e : Piece (Fin 4)) (S : St), (e.read F S).All fun x => Ext S x.2
  | .out _, _ => fun _ _ h => h
  | .toss e₀ e₁, S => ⟨piece_ext F e₀ S, piece_ext F e₁ S⟩
  | .ask i e, S => (read_ext (F i) S).bind fun x hx => (piece_ext F e x.2).imp fun _ hy j k h => hy j k (hx j k h)

/-- **Once the coin `0` is known, the environments are the same** for each piece and each client. -/
theorem later_known_same (e : Piece (Fin 4)) (t : List (Fin 4)) {S : St} (h : S 0 ≠ none) :
    later (env false) e t S = later (env true) e t S := by
  unfold later
  rw [piece_known e h]
  exact bind_same ((piece_ext (env true) e S).imp fun x hx => by rw [reads_known_same t (ext_known hx h)])

/-- The field `0` always looks at the coin `0`. -/
theorem zero_known (b : Bool) (S : St) : ((env b 0).read S).All fun x => x.2 0 ≠ none := by
  have key : ∀ k, (S.set 0 k) 0 ≠ none := fun k => nofun
  show ((Field.see 0 _ _).read S).All _
  unfold Field.read
  cases h : S 0 with
  | none => exact ⟨(read_ext _ _).imp fun x hx => ext_known hx (key _), (read_ext _ _).imp fun x hx => ext_known hx (key _)⟩
  | some k => cases k with
    | false => exact (read_ext _ _).imp fun x hx => ext_known hx (by rw [h]; nofun)
    | true => exact (read_ext _ _).imp fun x hx => ext_known hx (by rw [h]; nofun)

/-- **A client that asks for the field `0` first** sees the same in both environments, for each piece. So does the one that asks for all
four fields. -/
theorem same_zero (e : Piece (Fin 4)) (g t : List (Fin 4)) : obs (env false) e (0 :: g) t = obs (env true) e (0 :: g) t := by
  have start : reads (env false) (0 :: g) St.none = reads (env true) (0 :: g) St.none := by
    unfold reads
    exact bind_same ((zero_known true St.none).imp fun x hx => by rw [reads_known_same g hx])
  unfold obs
  rw [start]
  refine bind_same ?_
  have : (reads (env true) (0 :: g) St.none).All fun x => x.2 0 ≠ none :=
    (zero_known true St.none).bind fun x hx => (reads_known g x.2).bind fun y hy => by
      show y.2 0 ≠ none
      exact ext_known hy.1 hx
  exact this.imp fun x hx => by rw [later_known_same e t hx]

/-! ### The left piece, before anything is known of the coins `0` and `1` -/

/-- **The pieces that ask for the field `1` only after the field `0`.** -/
inductive Over : Piece (Fin 4) → Prop
  | out (b) : Over (.out b)
  | zero (e) : Over (.ask 0 e)
  | ask {i e} (hi : i ∈ [2, 3]) (h : Over e) : Over (.ask i e)
  | toss {e₀ e₁} (h₀ : Over e₀) (h₁ : Over e₁) : Over (.toss e₀ e₁)

/-- Nothing is known of the coins `0` and `1`. -/
def open_ (u v : Option Bool) : St := four none none u v

/-- The orders that can tell the two environments apart: the field `1` is asked for, and the field `0` doesn't hide this (`quiet`). -/
def tells (o : Label) : Bool := decide (kind o ∈ [([], [1]), ([1], []), ([1], [0])])

theorem out_same : ∀ t ∈ seqs [0, 1, 2, 3] 4, (t.filter fun i => decide (i = 0 ∨ i = 1)) ≠ [1] →
    ∀ u ∈ [none, some false, some true], ∀ v ∈ [none, some false, some true], ∀ b,
      later (env false) (.out b) t (open_ u v) = later (env true) (.out b) t (open_ u v) := by decide +kernel

theorem Over.hidden {p : Piece (Fin 4) × Piece (Fin 4)} (h : Over p.1 ∧ Over p.2) : ∀ {s : List (Fin 4)}, (∀ i ∈ s, i ∈ [2, 3]) →
    Over (Coins.hidden s p).1 ∧ Over (Coins.hidden s p).2
  | [], _ => h
  | i :: s, hs => by
    have hi := hs i List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := Over.hidden h (s := s) fun j hj => hs j (List.mem_cons_of_mem _ hj)
    exact ⟨.ask hi (.toss (.toss h₁ h₁) (.toss h₂ h₂)), .toss (.toss (.ask hi h₁) (.ask hi h₂)) (.toss (.ask hi h₁) (.ask hi h₂))⟩

theorem Over.veiled {p : Piece (Fin 4) × Piece (Fin 4)} (h : Over p.1 ∧ Over p.2) : ∀ {s : List (Fin 4)}, (∀ i ∈ s, i ∈ [2, 3]) →
    Over (Coins.veiled s p).1 ∧ Over (Coins.veiled s p).2
  | [], _ => h
  | i :: s, hs => by
    have hi := hs i List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := Over.veiled h (s := s) fun j hj => hs j (List.mem_cons_of_mem _ hj)
    exact ⟨.ask hi (.toss (.toss h₁ h₁) (.toss h₂ h₂)), .toss (.toss (.ask hi h₁) (.ask hi h₁)) (.toss (.ask hi h₂) (.ask hi h₂))⟩

theorem left_over : Over left := by
  have two : ∀ k, Over (base k).1 ∧ Over (base k).2 := fun k => match k with
    | 0 => ⟨.zero _, .out _⟩
    | 1 => ⟨.zero _, .toss (.zero _) (.zero _)⟩
  have all : ∀ x ∈ comps, Over x.pair.1 := fun x hx => by
    match x, comps_fine x hx with
    | .probe, _ => exact .zero _
    | .at_ s k, ⟨h₁, _, h₃⟩ => exact (Over.veiled (Over.hidden (two k) h₁) h₃).1
  unfold left
  revert all
  induction comps with
  | nil => exact fun _ => .out _
  | cons x xs ih => exact fun h => .toss (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem every_option (u : Option Bool) : u ∈ [none, some false, some true] := by
  match u with
  | none => exact .head _
  | some false => exact .tail _ (.head _)
  | some true => exact .tail _ (.tail _ (.head _))

/-- Reading a field `2` or `3` leaves the coins `0` and `1` open. -/
theorem open_read (b : Bool) {i : Fin 4} (hi : i ∈ [2, 3]) (u v : Option Bool) :
    ((env b i).read (open_ u v)).All fun x => ∃ u v, x.2 = open_ u v := by
  have two : ∀ k, (open_ u v).set 2 k = open_ (some k) v := fun k => funext fun j => match j with | 0 | 1 | 2 | 3 => rfl
  have three : ∀ k, (open_ u v).set 3 k = open_ u (some k) := fun k => funext fun j => match j with | 0 | 1 | 2 | 3 => rfl
  rcases List.mem_cons.mp hi with rfl | hi
  · match u with
    | none => exact ⟨⟨_, _, two false⟩, ⟨_, _, two true⟩⟩
    | some false => exact ⟨_, _, rfl⟩
    | some true => exact ⟨_, _, rfl⟩
  · cases List.mem_singleton.mp hi
    match v with
    | none => exact ⟨⟨_, _, three false⟩, ⟨_, _, three true⟩⟩
    | some false => exact ⟨_, _, rfl⟩
    | some true => exact ⟨_, _, rfl⟩

theorem env_wait {i : Fin 4} (hi : i ∈ [2, 3]) : env false i = env true i := by
  rcases List.mem_cons.mp hi with rfl | hi
  · rfl
  · cases List.mem_singleton.mp hi; rfl

theorem open_same {t : List (Fin 4)} (ht : t ∈ seqs [0, 1, 2, 3] 4) (h1 : (t.filter fun i => decide (i = 0 ∨ i = 1)) ≠ [1]) :
    ∀ {e : Piece (Fin 4)}, Over e → ∀ u v, later (env false) e t (open_ u v) = later (env true) e t (open_ u v) := by
  intro e he
  induction he with
  | out b => exact fun u v => out_same t ht h1 u (every_option u) v (every_option v) b
  | zero e =>
    intro u v
    rw [later_ask, later_ask, env_other (by decide)]
    exact bind_same ((zero_known true _).imp fun x hx => later_known_same e t hx)
  | @toss e₀ e₁ _ _ h₀ h₁ =>
    intro u v
    show Coins.Tree.node (later _ e₀ t _) (later _ e₁ t _) = .node (later _ e₀ t _) (later _ e₁ t _)
    rw [h₀ u v, h₁ u v]
  | ask hi _ ih =>
    intro u v
    rw [later_ask, later_ask, env_wait hi]
    exact bind_same ((open_read true hi u v).imp fun x ⟨u', v', hx⟩ => by rw [hx]; exact ih u' v')

/-- **Without such an order the two environments look the same**: the left piece gives the same tree in both. -/
theorem quiet : ∀ o ∈ orders, tells o = false → obs (env false) left o.1 o.2 = obs (env true) left o.1 o.2 := by
  have cases_ : ∀ o ∈ orders, o.1.head? = some 0 ∨ tells o = true ∨ (∀ i ∈ o.1, i ∈ [2, 3]) ∧ o.2 ∈ seqs [0, 1, 2, 3] 4 ∧
      (o.2.filter fun i => decide (i = 0 ∨ i = 1)) ≠ [1] := by decide +kernel
  have before : ∀ (g : List (Fin 4)), (∀ i ∈ g, i ∈ [2, 3]) → ∀ u v,
      reads (env false) g (open_ u v) = reads (env true) g (open_ u v) ∧
        (reads (env true) g (open_ u v)).All fun x => ∃ u v, x.2 = open_ u v := by
    intro g
    induction g with
    | nil => exact fun _ u v => ⟨rfl, u, v, rfl⟩
    | cons i g ih =>
      intro hg u v
      have hi := hg i List.mem_cons_self
      have ih := ih fun j hj => hg j (List.mem_cons_of_mem _ hj)
      unfold reads
      rw [env_wait hi]
      refine ⟨bind_same ((open_read true hi u v).imp fun x ⟨u', v', hx⟩ => by rw [hx, (ih u' v').1]), ?_⟩
      exact (open_read true hi u v).bind fun x ⟨u', v', hx⟩ => by rw [hx]; exact (ih u' v').2.bind fun y hy => hy
  intro o ho hn
  rcases cases_ o ho with h | h | ⟨h, ht, h1⟩
  · match o, h with
    | (i :: g, t), h => cases Option.some.inj h; exact same_zero _ _ _
  · rw [hn] at h; cases h
  · have e : St.none = open_ none none := funext fun j => match j with | 0 | 1 | 2 | 3 => rfl
    unfold obs
    rw [e, (before o.1 h _ _).1]
    exact bind_same ((before o.1 h _ _).2.imp fun x ⟨u, v, hx⟩ => by rw [hx, open_same ht h1 left_over])

/-- One such order: the field `1`, and then the result. -/
theorem one_tells : obs (env false) left [1] [] ≠ obs (env true) left [1] [] := by decide +kernel

/-! ## Testers for these pieces -/

abbrev Report : Type := Coins.Tree (List Bool) × Coins.Tree (List Bool)

/-- What the tester sees of the left piece and the right piece for `ys`. -/
def view (b : Bool) (ys : List Comp) (o : Label) : Report := (obs (env b) left o.1 o.2, obs (env b) (right ys) o.1 o.2)

/-- **The tester is right for the selected pieces**, in each of the environments `bs`. It doesn't have to know which one it is. -/
structure Judges (bs : List Bool) (T : Tester Label Report) : Prop where
  asks : ∀ b ∈ bs, ∀ ys, ∀ o ∈ T.path (view b ys), o ∈ orders
  right : ∀ b ∈ bs, ∀ ys, T.run (view b ys) = true ↔ ∀ o ∈ orders, (view b ys o).1 = (view b ys o).2

theorem left_eq : right [] = left := by
  unfold right left
  exact congrArg mix (List.map_congr_left fun x _ => ite_eq_right List.not_mem_nil)

theorem comps_seen : ∀ b, ∀ x ∈ comps, ∃ o ∈ orders, x.sees b o = true := by decide +kernel

/-- **The path for two equal pieces has an order for each component.** -/
theorem meets {bs : List Bool} {T : Tester Label Report} (hT : Judges bs T) {b : Bool} (hb : b ∈ bs) {x : Comp} (hx : x ∈ comps) :
    ∃ o ∈ T.path (view b []), x.sees b o = true := by
  obtain ⟨q, hq, hs⟩ := comps_seen b x hx
  refine T.meets_block (w := view b [x]) (b := fun o => x.sees b o = true) (fun o ho hn => ?_) fun e => ?_
  · have := (left_right b [x] (hT.asks b hb _ o ho)).mpr fun y _ hy => by
      cases List.mem_singleton.mp hy; exact Bool.eq_false_iff.mpr hn
    show (_, _) = (_, _)
    rw [← this, left_eq]
  · have all := (hT.right b hb [x]).mp (e.trans ((hT.right b hb []).mpr fun o _ => by
      show _ = obs (env b) (right []) o.1 o.2
      rw [left_eq]; rfl)) q hq
    have := (left_right b [x] hq).mp all x hx (List.mem_singleton.mpr rfl)
    rw [hs] at this; cases this

/-- The eight components that have no order in common. -/
def eight : List Comp := (parts [2, 3]).flatMap fun s => [.at_ s 0, .at_ s 1]

/-- The orders for one component. -/
def block (b : Bool) (x : Comp) : List Label := orders.filter (x.sees b)

theorem eight_apart : eight.length = 8 ∧ (∀ x ∈ eight, x ∈ comps) ∧ ∀ b, ((eight.map (block b)).flatten).Nodup := by decide +kernel

/-- What is left of the ninth block in each of the environments. In the first one these are the orders for `probe` that don't tell the
environments apart. In the second one these are all orders that do: none of them helps with any of the eight. -/
def ninth (b : Bool) : List Label := orders.filter fun o => if b then tells o else Comp.probe.sees false o && !tells o

theorem ninth_apart : ∀ b, ((ninth b :: eight.map (block b)).flatten).Nodup := by decide +kernel

theorem eight_least {bs : List Bool} {T : Tester Label Report} (hT : Judges bs T) {b : Bool} (hb : b ∈ bs) :
    8 ≤ (T.path (view b [])).length := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (hits (eight_apart.2.2 b) fun l hl => ?_)
  · rw [List.length_map]; exact eight_apart.1.symm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨o, ho, hs⟩ := meets hT hb (eight_apart.2.1 x hx)
    exact ⟨o, List.mem_filter.mpr ⟨hT.asks b hb _ o ho, hs⟩, ho⟩

/-- **Nine orders in one of the two environments**, for each tester that is right in both. -/
theorem nine_least {T : Tester Label Report} (hT : Judges [false, true] T) : ∃ b, 9 ≤ (T.path (view b [])).length := by
  have mem : ∀ b : Bool, b ∈ [false, true] := by decide
  have count : ∀ b, (∃ o ∈ T.path (view b []), o ∈ ninth b) → 9 ≤ (T.path (view b [])).length := by
    intro b ⟨o, ho, hn⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) (hits (ninth_apart b) fun l hl => ?_)
    · rw [List.length_cons, List.length_map, eight_apart.1]
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨o, hn, ho⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
        obtain ⟨o, ho, hs⟩ := meets hT (mem b) (eight_apart.2.1 x hx)
        exact ⟨o, List.mem_filter.mpr ⟨hT.asks b (mem b) _ o ho, hs⟩, ho⟩
  by_cases h : ∃ o ∈ T.path (view false []), tells o = true
  · -- The first order that tells the two apart is asked in both, and it is of no use in the second one.
    obtain ⟨o, ho, _, ht⟩ := T.first_common (v := view false []) (w := view true []) (b := fun o => tells o = true)
      (fun o ho hn => by
        have := quiet o (hT.asks false (mem _) _ o ho) (Bool.eq_false_iff.mpr hn)
        show (_, _) = (_, _)
        rw [left_eq, this]) h
    exact ⟨true, count true ⟨o, ho, List.mem_filter.mpr ⟨hT.asks true (mem _) _ o ho, ht⟩⟩⟩
  · obtain ⟨o, ho, hs⟩ := meets hT (mem false) (x := .probe) (.head _)
    have hn : tells o = false := Bool.eq_false_iff.mpr fun ht => h ⟨o, ho, ht⟩
    refine ⟨false, count false ⟨o, ho, List.mem_filter.mpr ⟨hT.asks false (mem _) _ o ho, ?_⟩⟩⟩
    show (Comp.probe.sees false o && !tells o) = true
    rw [hs, hn]; rfl

/-! ## The orders that are enough -/

/-- Eight orders for each environment. In the first one the field `1` comes before the result in four of them, in the second one in
none. -/
def known (b : Bool) : List Label := (parts [2, 3]).flatMap fun s => [(if b then s else 1 :: s, []), (s, [0])]

theorem known_enough : ∀ b, (known b).length = 8 ∧ (∀ o ∈ known b, o ∈ orders) ∧
    ∀ x ∈ comps, ∃ o ∈ known b, x.sees b o = true := by decide +kernel

/-- **What these eight show is all there is**, for the selected pieces. -/
theorem known_right (b : Bool) (ys : List Comp) : (∀ o ∈ known b, (view b ys o).1 = (view b ys o).2) ↔
    ∀ o ∈ orders, (view b ys o).1 = (view b ys o).2 := by
  obtain ⟨_, h, hx⟩ := known_enough b
  refine ⟨fun hs o ho => (left_right b ys ho).mpr fun x hxc hxy => ?_, fun hs o ho => hs o (h o ho)⟩
  obtain ⟨q, hq, hs'⟩ := hx x hxc
  have := (left_right b ys (h q hq)).mp (hs q hq) x hxc hxy
  rw [hs'] at this; cases this

def good (p : Report) : Bool := decide (p.1 = p.2)

/-- **Eight orders are exactly enough if the environment is known**, for each of the two. -/
theorem eight_exact (b : Bool) : (∃ T, Judges [b] T ∧ ∀ v, (T.path v).length ≤ 8) ∧
    ∀ T, Judges [b] T → 8 ≤ (T.path (view b [])).length := by
  refine ⟨⟨.inOrder good (known b), ⟨fun _ _ ys o ho => (known_enough b).2.1 o ((Tester.inOrder_path good _ _).2 o ho),
    fun b' hb ys => ?_⟩, fun v => (known_enough b).1 ▸ (Tester.inOrder_path good v _).1⟩, fun T hT => eight_least hT (.head _)⟩
  cases List.mem_singleton.mp hb
  rw [← known_right]
  exact (Tester.inOrder_run ..).trans (forall_congr' fun o => forall_congr' fun _ => decide_eq_true_iff)

/-- **The decision tree**: ask for the field `1` and then the result, see which environment it is, and ask the rest for this one. -/
def tree : Tester Label Report :=
  .either good (fun p => decide (p.1 = obs (env false) left [1] [])) ([1], []) ((known false).drop 1) (known true)

theorem tree_right : Judges [false, true] tree := by
  have first : known false = ([1], []) :: (known false).drop 1 := by decide
  have one : ([1], []) ∈ orders := by decide +kernel
  constructor
  · intro b _ ys o ho
    rcases (Tester.either_path _ _ _ _ _ _).2 o ho with rfl | h | h
    · exact one
    · exact (known_enough false).2.1 o (List.mem_of_mem_drop h)
    · exact (known_enough true).2.1 o h
  · intro b _ ys
    refine Tester.either_run.trans ?_
    rw [← known_right b ys]
    unfold good
    match b with
    | false =>
      rw [ite_eq_left (show decide ((view false ys ([1], [])).1 = obs (env false) left [1] []) = true from decide_eq_true rfl),
        decide_eq_true_iff]
      conv => rhs; rw [first, List.forall_mem_cons]
      exact and_congr Iff.rfl (forall_congr' fun o => forall_congr' fun _ => decide_eq_true_iff)
    | true =>
      rw [ite_eq_right (show ¬ decide ((view true ys ([1], [])).1 = obs (env false) left [1] []) = true from fun h =>
        one_tells (of_decide_eq_true h).symm), decide_eq_true_iff]
      refine ⟨fun h o ho => of_decide_eq_true (h.2 o ho), fun h => ⟨?_, fun o ho => decide_eq_true (h o ho)⟩⟩
      exact (known_right true ys).mp h _ one

/-- **Nine is the exact number for the two together.** -/
theorem nine_exact : (Judges [false, true] tree ∧ ∀ v, (tree.path v).length ≤ 9) ∧
    ∀ T, Judges [false, true] T → ∃ b, 9 ≤ (T.path (view b [])).length := by
  refine ⟨⟨tree_right, fun v => Nat.le_trans (Tester.either_path _ _ _ _ _ v).1 ?_⟩, fun T => nine_least⟩
  decide

/-! ## Every possible first field -/

/-- The field that a client asks for first, before the result or after it. -/
def firstField (o : Label) : Option (Fin 4) := (o.1 ++ o.2).head?

/-- **No order that begins with the field `0` tells them apart.** With another first field only those can that have `1` before the
result without `0`, or after it alone. For each of `1`, `2`, `3` there are orders of both sorts. -/
theorem first_fields : (∀ o ∈ orders, firstField o = some 0 → tells o = false) ∧ (∀ o ∈ orders, firstField o = none → tells o = false) ∧
    ∀ i ∈ [1, 2, 3], ∀ k, ∃ o ∈ orders, firstField o = some i ∧ tells o = k := by decide +kernel

/-- **No order that can tell the two apart helps in the second environment**, with any of the eight components. -/
theorem wasted : ∀ o ∈ orders, tells o = true → ∀ x ∈ eight, x.sees true o = false := by decide +kernel

/-! ## Controls -/

/-- The eight orders for one environment aren't enough in the other one. -/
theorem swapped : ∀ b, ∃ x ∈ comps, ∀ o ∈ known b, x.sees (!b) o = false := by decide +kernel

/-- The left piece must not ask for the field `1` first: such a piece shows the environment to every client, also to the one that asks for
nothing. -/
theorem asks_one : obs (env false) (.ask 1 no) [] [] ≠ obs (env true) (.ask 1 no) [] [] := by decide +kernel

/-- What a client sees that asks for the field `1` first and then for `0`: the two trees have the coins in a different order, and are the
same. So sharing a coin differently need not show even then. -/
theorem one_zero : obs (env false) no [1, 0] [] = obs (env true) no [1, 0] [] := by decide +kernel

end Cleap.Tests.REP98Shared

/-! ## Axioms -/

/-- info: 'Cleap.REP66.Tester.either_run' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.REP66.Tester.either_run
/-- info: 'Cleap.REP66.Tester.either_path' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.REP66.Tester.either_path
/-- info: 'Cleap.Tests.REP98Shared.comps_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.comps_only
/-- info: 'Cleap.Tests.REP98Shared.owns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.owns
/-- info: 'Cleap.Tests.REP98Shared.comps_fine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.comps_fine
/-- info: 'Cleap.Tests.REP98Shared.agrees_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.agrees_iff
/-- info: 'Cleap.Tests.REP98Shared.left_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.left_right
/-- info: 'Cleap.Tests.REP98Shared.env_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.env_other
/-- info: 'Cleap.Tests.REP98Shared.read_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.read_same
/-- info: 'Cleap.Tests.REP98Shared.ext_known' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.ext_known
/-- info: 'Cleap.Tests.REP98Shared.bind_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.bind_same
/-- info: 'Cleap.Tests.REP98Shared.piece_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.piece_known
/-- info: 'Cleap.Tests.REP98Shared.reads_known_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.reads_known_same
/-- info: 'Cleap.Tests.REP98Shared.piece_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.piece_ext
/-- info: 'Cleap.Tests.REP98Shared.later_known_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.later_known_same
/-- info: 'Cleap.Tests.REP98Shared.zero_known' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.zero_known
/-- info: 'Cleap.Tests.REP98Shared.same_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.same_zero
/-- info: 'Cleap.Tests.REP98Shared.out_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.out_same
/-- info: 'Cleap.Tests.REP98Shared.Over.hidden' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.Over.hidden
/-- info: 'Cleap.Tests.REP98Shared.Over.veiled' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.Over.veiled
/-- info: 'Cleap.Tests.REP98Shared.left_over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.left_over
/-- info: 'Cleap.Tests.REP98Shared.every_option' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.every_option
/-- info: 'Cleap.Tests.REP98Shared.open_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.open_read
/-- info: 'Cleap.Tests.REP98Shared.env_wait' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.env_wait
/-- info: 'Cleap.Tests.REP98Shared.open_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.open_same
/-- info: 'Cleap.Tests.REP98Shared.quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.quiet
/-- info: 'Cleap.Tests.REP98Shared.one_tells' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.one_tells
/-- info: 'Cleap.Tests.REP98Shared.left_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.left_eq
/-- info: 'Cleap.Tests.REP98Shared.comps_seen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.comps_seen
/-- info: 'Cleap.Tests.REP98Shared.meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.meets
/-- info: 'Cleap.Tests.REP98Shared.eight_apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.eight_apart
/-- info: 'Cleap.Tests.REP98Shared.ninth_apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.ninth_apart
/-- info: 'Cleap.Tests.REP98Shared.eight_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.eight_least
/-- info: 'Cleap.Tests.REP98Shared.nine_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.nine_least
/-- info: 'Cleap.Tests.REP98Shared.known_enough' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.known_enough
/-- info: 'Cleap.Tests.REP98Shared.known_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.known_right
/-- info: 'Cleap.Tests.REP98Shared.eight_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.eight_exact
/-- info: 'Cleap.Tests.REP98Shared.tree_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.tree_right
/-- info: 'Cleap.Tests.REP98Shared.nine_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.nine_exact
/-- info: 'Cleap.Tests.REP98Shared.first_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.first_fields
/-- info: 'Cleap.Tests.REP98Shared.wasted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.wasted
/-- info: 'Cleap.Tests.REP98Shared.swapped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.swapped
/-- info: 'Cleap.Tests.REP98Shared.asks_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.asks_one
/-- info: 'Cleap.Tests.REP98Shared.one_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP98Shared.one_zero
