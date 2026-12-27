import Cleap.Bridge.REP38Link
import Cleap.Bridge.REP66Shared
import Cleap.Bridge.REP66Tester

/-!
# Cleap.Bridge.REP75Last: a last field with one value needs no test of its own (step REP75)

doc/TASK-LEAN-AFTER-867.md, "REP75"; doc/DESIGN.md D24, Q22. Step REP66 proves `LastField.Piece.last_field` in a small model of
its own.
Here it is lifted to the trees of step REP38, and so to programs of the source language (`same_iff`).

* `Field.val`: the value of a field if all coins are given. `reads_val`, `reads_find`: the readings of the fields are these
  values.
* **`last_obs`**: only the field `a` is left after the fields `g`, and in each state after `g` it has one value. It may toss
  any number of
  coins. Then two pieces that agree after `g`, and after `g` and `a`, agree also if the client asks for `a` after the result.
* **`last_same`**: the same for the programs.
* `Tester.first_common`: a tester can't tell two environments apart before the first question whose reports differ.
-/

namespace Cleap.Trace.Obs.Coins

open KicsLean
open FieldsEnv
open Cleap.REP66

/-! ## Values -/

namespace Tree

variable {β γ δ : Type}

theorem bind_bind {f : β → Tree γ} {k : γ → Tree δ} : ∀ t : Tree β, (t.bind f).bind k = t.bind fun x => (f x).bind k
  | leaf _ => rfl
  | node t₀ t₁ => by
    show node _ _ = node _ _
    rw [bind_bind t₀, bind_bind t₁]

theorem All.of {p : β → Prop} (h : ∀ y, p y) : ∀ t : Tree β, t.All p
  | leaf _ => h _
  | node t₀ t₁ => ⟨All.of h t₀, All.of h t₁⟩

/-- What holds at each result holds, if it doesn't speak of the result. -/
theorem All.any {P : Prop} : ∀ {t : Tree β}, (t.All fun _ => P) → P
  | leaf _, h => h
  | node _ _, h => h.1.any

theorem bind_congr {f f' : β → Tree γ} : ∀ {t : Tree β}, (t.All fun y => f y = f' y) → t.bind f = t.bind f' :=
  fun h => bind_eq_iff.mpr h

end Tree

/-- The value of a field if all coins are given. -/
def Field.val (ρ : Fin 4 → Bool) : Field → Bool
  | .out b => b
  | .see j f₀ f₁ => if ρ j then f₁.val ρ else f₀.val ρ

theorem Field.val_false {ρ : Fin 4 → Bool} {j : Fin 4} {f₀ f₁ : Field} (h : ρ j = false) : (Field.see j f₀ f₁).val ρ = f₀.val
    ρ := by
  show (if ρ j then f₁.val ρ else f₀.val ρ) = _
  rw [h]; rfl

theorem Field.val_true {ρ : Fin 4 → Bool} {j : Fin 4} {f₀ f₁ : Field} (h : ρ j = true) : (Field.see j f₀ f₁).val ρ = f₁.val ρ
    := by
  show (if ρ j then f₁.val ρ else f₀.val ρ) = _
  rw [h]; rfl

/-- The coins `ρ` are as the state says. -/
def St.Fits (S : St) (ρ : Fin 4 → Bool) : Prop := ∀ j k, S j = some k → ρ j = k

theorem St.fits_none (ρ : Fin 4 → Bool) : St.none.Fits ρ := fun _ _ h => nomatch h

theorem St.exists_fits (S : St) : ∃ ρ, S.Fits ρ := ⟨fun j => (S j).getD false, fun j _ h => by
  show (S j).getD false = _
  rw [h]; rfl⟩

theorem St.Fits.of_set {S : St} {ρ : Fin 4 → Bool} {j : Fin 4} {k : Bool} (hj : S j = .none) (h : (S.set j k).Fits ρ) :
    S.Fits ρ ∧ ρ j = k := by
  refine ⟨fun i b hi => h i b ?_, h j k ?_⟩
  · unfold St.set
    rw [ite_eq_right (fun e => by rw [e, hj] at hi; cases hi)]
    exact hi
  · unfold St.set
    exact ite_eq_left rfl

theorem St.Fits.set {S : St} {ρ : Fin 4 → Bool} (h : S.Fits ρ) (j : Fin 4) : (S.set j (ρ j)).Fits ρ := by
  intro i b hi
  unfold St.set at hi
  by_cases e : i = j
  · rw [ite_eq_left e] at hi
    exact e ▸ Option.some.inj hi
  · rw [ite_eq_right e] at hi
    exact h i b hi

theorem read_val : ∀ (f : Field) (S : St), (f.read S).All fun x => ∀ ρ, x.2.Fits ρ → S.Fits ρ ∧ x.1 = f.val ρ
  | .out _, _ => fun _ h => ⟨h, rfl⟩
  | .see j f₀ f₁, S => by
    unfold Field.read
    cases hj : S j with
    | none =>
      constructor
      · refine (read_val f₀ _).imp fun x hx ρ hρ => ?_
        obtain ⟨h, e⟩ := (hx ρ hρ).1.of_set hj
        exact ⟨h, (hx ρ hρ).2.trans (Field.val_false e).symm⟩
      · refine (read_val f₁ _).imp fun x hx ρ hρ => ?_
        obtain ⟨h, e⟩ := (hx ρ hρ).1.of_set hj
        exact ⟨h, (hx ρ hρ).2.trans (Field.val_true e).symm⟩
    | some k =>
      cases k with
      | false => exact (read_val f₀ S).imp fun x hx ρ hρ =>
          ⟨(hx ρ hρ).1, (hx ρ hρ).2.trans (Field.val_false ((hx ρ hρ).1 j _ hj)).symm⟩
      | true => exact (read_val f₁ S).imp fun x hx ρ hρ =>
          ⟨(hx ρ hρ).1, (hx ρ hρ).2.trans (Field.val_true ((hx ρ hρ).1 j _ hj)).symm⟩

/-- Each choice of the coins is in one of the readings. -/
theorem read_find {p : Bool × St → Prop} {ρ : Fin 4 → Bool} : ∀ (f : Field) {S : St}, S.Fits ρ → (f.read S).All p →
    ∃ x, p x ∧ x.2.Fits ρ ∧ x.1 = f.val ρ
  | .out _, _, h, hp => ⟨_, hp, h, rfl⟩
  | .see j f₀ f₁, S, h, hp => by
    unfold Field.read at hp
    have hs := h.set j
    cases hj : S j with
    | none =>
      rw [hj] at hp
      cases e : ρ j with
      | false => rw [e] at hs; rw [Field.val_false e]; exact read_find f₀ hs hp.1
      | true => rw [e] at hs; rw [Field.val_true e]; exact read_find f₁ hs hp.2
    | some k =>
      rw [hj] at hp
      cases k with
      | false => rw [Field.val_false (h j _ hj)]; exact read_find f₀ h hp
      | true => rw [Field.val_true (h j _ hj)]; exact read_find f₁ h hp

section Reads

variable {α : Type} {F : α → Field}

theorem reads_val : ∀ (g : List α) (S : St),
    (reads F g S).All fun x => ∀ ρ, x.2.Fits ρ → S.Fits ρ ∧ x.1 = g.map fun i => (F i).val ρ
  | [], _ => fun _ h => ⟨h, rfl⟩
  | i :: g, S => (read_val (F i) S).bind fun x hx => (reads_val g x.2).bind fun y hy => by
    show ∀ ρ, y.2.Fits ρ → S.Fits ρ ∧ (x.1 :: y.1) = _ :: _
    intro ρ hρ
    obtain ⟨h, e⟩ := hy ρ hρ
    exact ⟨(hx ρ h).1, by rw [e, (hx ρ h).2]⟩

theorem reads_find {ρ : Fin 4 → Bool} : ∀ (g : List α) {S : St} {p : List Bool × St → Prop}, S.Fits ρ → (reads F g S).All p →
    ∃ x, p x ∧ x.2.Fits ρ ∧ x.1 = g.map fun i => (F i).val ρ
  | [], _, _, h, hp => ⟨_, hp, h, rfl⟩
  | i :: g, _, _, h, hp => by
    obtain ⟨x, hx, hf, e⟩ := read_find (F i) h (all_bind.mp hp)
    obtain ⟨y, hy, hf', e'⟩ := reads_find g hf (all_bind.mp hx)
    exact ⟨_, hy, hf', by show _ :: _ = _ :: _; rw [e, e']⟩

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

theorem reads_known : ∀ (g : List α) (S : St),
    (reads F g S).All fun x => Ext S x.2 ∧ ∀ i ∈ g, ∃ v, (F i).read x.2 = .leaf (v, x.2)
  | [], _ => ⟨fun _ _ h => h, fun _ h => (List.not_mem_nil h).elim⟩
  | i :: g, S => ((read_known (F i) S).and (read_ext (F i) S)).bind fun x hx => (reads_known g x.2).bind fun y hy => by
    refine ⟨fun j k h => hy.1 j k (hx.2 j k h), fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨x.1, known_ext _ hx.1 hy.1⟩
    · exact hy.2 l hl

end Reads

/-! ## The small model of step REP66 -/

section Last

variable {α : Type} [DecidableEq α] {F : α → Field} {a : α}

/-- What the piece still does if all fields but `a` are known. -/
def rem (a : α) : Piece α → LastField.Piece
  | .out b => .out b
  | .ask i e => if i = a then .ask (rem a e) else rem a e
  | .toss e₀ e₁ => .toss (rem a e₀) (rem a e₁)

/-- The choices of a tree. -/
def shape {β : Type} : Tree β → LastField.Tree Unit
  | .leaf _ => .leaf ()
  | .node t₀ t₁ => .node (shape t₀) (shape t₁)

/-- A tree of the small model as a tree of step REP38. -/
def big {β γ : Type} (k : β → γ) : LastField.Tree β → Tree γ
  | .leaf y => .leaf (k y)
  | .node t₀ t₁ => .node (big k t₀) (big k t₁)

theorem big_inj {β γ : Type} {k : β → γ} (hk : ∀ y y', k y = k y' → y = y') : ∀ {t s : LastField.Tree β}, big k t = big k s →
    t = s
  | .leaf _, .leaf _, h => congrArg _ (hk _ _ (Tree.leaf.inj h))
  | .leaf _, .node _ _, h => nomatch h
  | .node _ _, .leaf _, h => nomatch h
  | .node _ _, .node _ _, h => by
    obtain ⟨h₀, h₁⟩ := Tree.node.inj h
    rw [big_inj hk h₀, big_inj hk h₁]

theorem bind_big {β γ δ : Type} {k : γ → δ} {f : β → Tree δ} {s : LastField.Tree γ} : ∀ {t : Tree β},
    (t.All fun x => f x = big k s) → t.bind f = big k (s.before (shape t))
  | .leaf _, h => h
  | .node _ _, h => by
    show Tree.node _ _ = Tree.node _ _
    rw [bind_big h.1, bind_big h.2]

/-- All fields but `a` are known. -/
def Rest (F : α → Field) (a : α) (S : St) : Prop := ∀ i, i ≠ a → ∃ v, (F i).read S = .leaf (v, S)

omit [DecidableEq α] in
theorem later_ask {e : Piece α} {i : α} {t : List α} {S : St} :
    later F (.ask i e) t S = ((F i).read S).bind fun x => later F e t x.2 := Tree.bind_bind _

omit [DecidableEq α] in
theorem later_skip {e : Piece α} {i : α} {t : List α} {S : St} (h : ∃ v, (F i).read S = .leaf (v, S)) :
    later F (.ask i e) t S = later F e t S := by
  obtain ⟨_, h⟩ := h
  rw [later_ask, h]
  rfl

omit [DecidableEq α] in
theorem Rest.ext {S S' : St} (h : Rest F a S) (hS : Ext S S') : Rest F a S' := fun i hi =>
  let ⟨v, hv⟩ := h i hi; ⟨v, known_ext _ hv hS⟩

/-- Everything is known, and the client asks for fields after the result. -/
theorem later_known {S : St} {t : List α} {vs : List Bool} (hS : ∀ i, ∃ v, (F i).read S = .leaf (v, S))
    (ht : reads F t S = .leaf (vs, S)) : ∀ e : Piece α, later F e t S = big (· :: vs) (rem a e).known
  | .out b => by unfold later Piece.read; show (reads F t S).bind _ = _; rw [ht]; rfl
  | .ask i e => by
    rw [later_skip (hS i), later_known hS ht e]
    show _ = big _ (if i = a then LastField.Piece.ask (rem a e) else rem a e).known
    by_cases h : i = a
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | .toss e₀ e₁ => by
    show Tree.node (later F e₀ t S) (later F e₁ t S) = Tree.node _ _
    rw [later_known hS ht e₀, later_known hS ht e₁]

theorem all_known {S : St} (hS : Rest F a S) : ((F a).read S).All fun x => (∀ i, ∃ v, (F i).read x.2 = .leaf (v, x.2)) ∧
    (F a).read x.2 = .leaf (x.1, x.2) :=
  ((read_known (F a) S).and (read_ext (F a) S)).imp fun x hx => ⟨fun i => by
    by_cases hi : i = a
    · exact hi ▸ ⟨x.1, hx.1⟩
    · exact hS.ext hx.2 i hi, hx.1⟩

theorem later_fresh {S : St} (hS : Rest F a S) : ∀ e : Piece α,
    later F e [] S = big (· :: []) ((rem a e).fresh (shape ((F a).read S)))
  | .out _ => rfl
  | .ask i e => by
    show _ = big _ ((if i = a then LastField.Piece.ask (rem a e) else rem a e).fresh _)
    by_cases h : i = a
    · rw [ite_eq_left h, h, later_ask]
      exact bind_big ((all_known hS).imp fun x hx => later_known hx.1 rfl e)
    · rw [ite_eq_right h, later_skip (hS i h), later_fresh hS e]
  | .toss e₀ e₁ => by
    show Tree.node (later F e₀ [] S) (later F e₁ [] S) = Tree.node _ _
    rw [later_fresh hS e₀, later_fresh hS e₁]

theorem later_field {S : St} {v : Bool} (hS : Rest F a S) (hv : ((F a).read S).All fun x => x.1 = v) : ∀ e : Piece α,
    later F e [a] S = big (· :: [v]) ((rem a e).andField (shape ((F a).read S)))
  | .out y => by
    show (((F a).read S).bind fun x => .leaf ([x.1], x.2)).bind _ = _
    rw [Tree.bind_bind]
    exact bind_big (s := .leaf y) (hv.imp fun x hx => congrArg (fun v => Tree.leaf [y, v]) hx)
  | .ask i e => by
    show _ = big _ ((if i = a then LastField.Piece.ask (rem a e) else rem a e).andField _)
    by_cases h : i = a
    · rw [ite_eq_left h, h, later_ask]
      refine bind_big (((all_known hS).and hv).imp fun x hx => later_known hx.1.1 ?_ e)
      show ((F a).read x.2).bind _ = _
      rw [hx.1.2, hx.2]
      rfl
    · rw [ite_eq_right h, later_skip (hS i h), later_field hS hv e]
  | .toss e₀ e₁ => by
    show Tree.node (later F e₀ [a] S) (later F e₁ [a] S) = Tree.node _ _
    rw [later_field hS hv e₀, later_field hS hv e₁]

/-- **In a state where only `a` is left, with one value.** -/
theorem last_later {S : St} {v : Bool} (hS : Rest F a S) (hv : ((F a).read S).All fun x => x.1 = v) {e e' : Piece α}
    (h : later F e [] S = later F e' [] S) (hk : ((F a).read S).All fun x => later F e [] x.2 = later F e' [] x.2) :
    later F e [a] S = later F e' [a] S := by
  have inj : ∀ y y' : Bool, [y] = [y'] → y = y' := fun _ _ h => (List.cons.inj h).1
  rw [later_fresh hS, later_fresh hS] at h
  have k : (rem a e).known = (rem a e').known := ((all_known hS).and hk).imp (q := fun _ => _) (fun x hx => by
    have := hx.2
    rw [later_known (a := a) hx.1.1 rfl, later_known (a := a) hx.1.1 rfl] at this
    exact big_inj inj this) |>.any
  rw [later_field hS hv, later_field hS hv, LastField.Piece.last_field _ (big_inj inj h) k]

/-- **A last field with one value needs no test of its own.** After the fields `g` only `a` is left, and there it has one
value, though it
may toss coins. Agreement after `g`, and after `g` and `a`, gives agreement if the client asks for `a` after the result. -/
theorem last_obs {e e' : Piece α} {g : List α} (hg : ∀ i, i ≠ a → i ∈ g)
    (hv : (reads F g St.none).All fun x => ∃ v, ((F a).read x.2).All fun y => y.1 = v)
    (h : obs F e g [] = obs F e' g []) (hk : obs F e (g ++ [a]) [] = obs F e' (g ++ [a]) []) :
    obs F e g [a] = obs F e' g [a] := by
  rw [obs_eq_iff] at h hk ⊢
  rw [all_reads_append (p := fun S => later F e [] S = later F e' [] S)] at hk
  refine (((reads_known g St.none).and hv).and (h.and hk)).imp fun x hx => ?_
  obtain ⟨⟨⟨_, hr⟩, v, hv⟩, h, hk⟩ := hx
  exact last_later (fun i hi => hr i (hg i hi)) hv h hk

end Last

/-- **The same for programs of the source language**, with an environment and two pieces of step REP38. -/
theorem last_same {c : Ty} {F : Leaf c → Field} {a : Leaf c} {e e' : Piece (Leaf c)} {g : List (Leaf c)} (hg : ∀ i, i ≠ a → i ∈ g)
    (hv : (reads F g St.none).All fun x => ∃ v, ((F a).read x.2).All fun y => y.1 = v)
    (h : SameOn (env F) e.tm e'.tm (order g [])) (hk : SameOn (env F) e.tm e'.tm (order (g ++ [a]) [])) :
    SameOn (env F) e.tm e'.tm (order g [a]) :=
  (same_iff ..).mpr (last_obs hg hv ((same_iff ..).mp h) ((same_iff ..).mp hk))

/-- A field with one value for all coins has one value in each state. -/
theorem one_value {α : Type} {F : α → Field} {a : α} {v : Bool} (h : ∀ ρ, (F a).val ρ = v) (S : St) :
    ((F a).read S).All fun x => x.1 = v :=
  (read_val (F a) S).imp fun x hx => let ⟨ρ, hρ⟩ := x.2.exists_fits; (hx ρ hρ).2.trans (h ρ)

end Cleap.Trace.Obs.Coins

/-- **Two reports that differ only on some questions share the first of these.** If the path for `v` has a question with `b`,
the path for
`w` has one too, and both have it. -/
theorem Cleap.REP66.Tester.first_common {Q α : Type} {b : Q → Prop} [DecidablePred b] {v w : Q → α} : ∀ (T : Tester Q α),
    (∀ q ∈ T.path v, ¬ b q → w q = v q) → (∃ q ∈ T.path v, b q) → ∃ q ∈ T.path w, q ∈ T.path v ∧ b q
  | .done _, _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | .ask q next, hv, h => by
    by_cases hq : b q
    · exact ⟨q, List.mem_cons_self, List.mem_cons_self, hq⟩
    · have e := hv q List.mem_cons_self hq
      obtain ⟨q', hq', hb⟩ := h
      have hq' : q' ∈ (next (v q)).path v := by
        rcases List.mem_cons.mp hq' with rfl | h
        · exact (hq hb).elim
        · exact h
      obtain ⟨r, h₁, h₂, h₃⟩ := first_common (w := w) (next (v q)) (fun q hq => hv q (List.mem_cons_of_mem _ hq)) ⟨q', hq', hb⟩
      refine ⟨r, ?_, List.mem_cons_of_mem _ h₂, h₃⟩
      show r ∈ q :: (next (w q)).path w
      rw [e]
      exact List.mem_cons_of_mem _ h₁
