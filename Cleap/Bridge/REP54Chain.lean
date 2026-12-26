import Cleap.Bridge.REP45Need
import Cleap.Bridge.REP46Bound

/-!
# Cleap.Bridge.REP54Chain: an environment in which one tail alone tells two programs apart (step REP54)

doc/TASK-LEAN-AFTER-754.md; doc/DESIGN.md D24, Q22. An order asks for some fields, the result, and more fields: the
tail. Given any list `u` of fields and another field `m`, this module has two pieces that differ after the result in the
tails that are `u` up to `m`, and in no others. There may be any number of further fields.

The fields always answer `true`, so only the number of tosses in each branch counts. The coins are `p₀`, pairs
`p₁, q₁` to `pₗ₋₁, qₗ₋₁`, and `x`. The pieces of `swap` leave `p₀` known with both values, and the client must find out
which.

* `link`: the field number `j` of `u` waits for `p₀` and the pairs before `j`. Then it tosses the pair `j`, `p` or `q`
  first as `pⱼ₋₁` says. The last field of `u` tosses `x` instead, if `pₗ₋₁` says so, and this is what a client can see.
* `extra`: every other field waits for all coins. After it nothing is left to see.
* `m` waits for `p₀`, which is known after the result.
* **`chain`**: so the value of `p₀` becomes visible by the fields of `u`, in their order and without another one between
  them. A field that comes too early tosses all pairs before it in a fixed order.
-/

namespace Cleap.Trace.Obs.Coins.Any.Chain

open FieldsEnv (without mem_without)

variable {α : Type} {N : Nat}

/-! ## Reading fields from two states -/

/-- The field answers `true`, and only the values of the coins `D` make a difference to it. -/
def Dep (D : Fin N → Prop) : Field N → Prop
  | .out b => b = true
  | .see j f₀ f₁ => Dep D f₀ ∧ Dep D f₁ ∧ (f₀ = f₁ ∨ D j)

/-- The field looks only at coins of this kind. -/
def Within (P : Fin N → Prop) : Field N → Prop
  | .out _ => True
  | .see j f₀ f₁ => P j ∧ Within P f₀ ∧ Within P f₁

theorem Within.imp {P Q : Fin N → Prop} (h : ∀ v, P v → Q v) : ∀ {f : Field N}, Within P f → Within Q f
  | .out _, _ => trivial
  | .see _ _ _, ⟨h₁, h₂, h₃⟩ => ⟨h _ h₁, h₂.imp h, h₃.imp h⟩

/-- The same coins are known. -/
def Open (S S' : St N) : Prop := ∀ v, S v = none ↔ S' v = none

theorem Open.symm {S S' : St N} (h : Open S S') : Open S' S := fun v => (h v).symm

theorem set_eq (S : St N) (j : Fin N) (k : Bool) : S.set j k j = some k := by unfold St.set; exact ite_eq_left rfl
theorem set_ne {S : St N} {j v : Fin N} {k : Bool} (h : v ≠ j) : S.set j k v = S v := by
  unfold St.set; exact ite_eq_right h

/-- `T` and `T'` come from `S` and `S'` by the same new tosses. -/
structure Grow (S S' T T' : St N) : Prop where
  old : ∀ v, S v ≠ none → T v = S v ∧ T' v = S' v
  new : ∀ v, S v = none → T v = T' v

theorem Grow.open {S S' T T' : St N} (g : Grow S S' T T') (h : Open S S') : Open T T' := fun v => by
  cases hv : S v with
  | none => rw [g.new v hv]
  | some k =>
    have := g.old v (by rw [hv]; nofun)
    rw [this.1, this.2]
    exact h v

theorem Grow.eq {S S' T T' : St N} (g : Grow S S' T T') {v : Fin N} (h : S v = S' v) : T v = T' v := by
  cases hv : S v with
  | none => exact g.new v hv
  | some k =>
    have := g.old v (by rw [hv]; nofun)
    rw [this.1, this.2, h]

theorem rel_imp {β γ : Type} {r q : β → γ → Prop} (h : ∀ x y, r x y → q x y) : ∀ {t : Tree β} {s : Tree γ},
    t.Rel r s → t.Rel q s
  | .leaf _, .leaf _, ht => h _ _ ht
  | .node _ _, .node _ _, ht => ⟨rel_imp h ht.1, rel_imp h ht.2⟩

theorem rel_and {β γ : Type} {r : β → γ → Prop} {p : β → Prop} : ∀ {t : Tree β} {s : Tree γ}, t.Rel r s → t.All p →
    t.Rel (fun x y => r x y ∧ p x) s
  | .leaf _, .leaf _, h, h' => ⟨h, h'⟩
  | .node _ _, .node _ _, h, h' => ⟨rel_and h.1 h'.1, rel_and h.2 h'.2⟩

/-- **What a field shows from two states** that differ only in coins that make no difference to it. -/
theorem read_grow {D : Fin N → Prop} : ∀ {f : Field N}, Dep D f → ∀ {S S' : St N}, Open S S' →
    (∀ v, D v → S v = S' v) →
    (f.read S).Rel (fun x y => (x.1 = true ∧ y.1 = true) ∧ Grow S S' x.2 y.2) (f.read S')
  | .out _, hf, _, _, _, _ => ⟨⟨hf, hf⟩, fun _ _ => ⟨rfl, rfl⟩, fun v hv => hv.trans (((‹Open _ _› v).mp hv)).symm⟩
  | .see j f₀ f₁, ⟨h₀, h₁, hj⟩, S, S', ho, hD => by
    unfold Field.read
    cases hS : S j with
    | none =>
      rw [(ho j).mp hS]
      have ho' : ∀ k, Open (S.set j k) (S'.set j k) := fun k v => by
        by_cases e : v = j
        · subst e; rw [set_eq, set_eq]
        · rw [set_ne e, set_ne e]; exact ho v
      have hD' : ∀ k v, D v → S.set j k v = S'.set j k v := fun k v hv => by
        by_cases e : v = j
        · subst e; rw [set_eq, set_eq]
        · rw [set_ne e, set_ne e]; exact hD v hv
      have back : ∀ {f : Field N} (k : Bool), (f.read (S.set j k)).Rel (fun x y => (x.1 = true ∧ y.1 = true) ∧
          Grow (S.set j k) (S'.set j k) x.2 y.2) (f.read (S'.set j k)) → (f.read (S.set j k)).Rel
          (fun x y => (x.1 = true ∧ y.1 = true) ∧ Grow S S' x.2 y.2) (f.read (S'.set j k)) := fun {f} k => by
        refine rel_imp fun x y h => ⟨h.1, fun v hv => ?_, fun v hv => ?_⟩
        · have ne : v ≠ j := fun e => hv (e ▸ hS)
          have := h.2.old v (by rw [set_ne ne]; exact hv)
          rwa [set_ne ne, set_ne ne] at this
        · by_cases e : v = j
          · subst e
            have := h.2.old v (by rw [set_eq]; nofun)
            rw [this.1, this.2, set_eq, set_eq]
          · exact h.2.new v (by rw [set_ne e]; exact hv)
      exact ⟨back false (read_grow h₀ (ho' _) (hD' _)), back true (read_grow h₁ (ho' _) (hD' _))⟩
    | some k =>
      cases hS' : S' j with
      | none => rw [(ho j).mpr hS'] at hS; cases hS
      | some k' =>
        rcases hj with rfl | hj
        · cases k <;> cases k' <;> exact read_grow h₀ ho hD
        · have := hD j hj
          rw [hS, hS'] at this
          cases this
          cases k
          · exact read_grow h₀ ho hD
          · exact read_grow h₁ ho hD

theorem read_none {j : Fin N} {f₀ f₁ : Field N} {S : St N} (h : S j = none) :
    (Field.see j f₀ f₁).read S = .node (f₀.read (S.set j false)) (f₁.read (S.set j true)) := by
  rw [Field.read, h]

theorem read_false {j : Fin N} {f₀ f₁ : Field N} {S : St N} (h : S j = some false) :
    (Field.see j f₀ f₁).read S = f₀.read S := by rw [Field.read, h]
theorem read_true {j : Fin N} {f₀ f₁ : Field N} {S : St N} (h : S j = some true) :
    (Field.see j f₀ f₁).read S = f₁.read S := by rw [Field.read, h]

/-- What was known stays known, and the field changes only the coins that it looks at. -/
theorem read_keeps {P : Fin N → Prop} : ∀ {f : Field N}, Within P f → ∀ S : St N,
    (f.read S).All fun x => (∀ v, S v ≠ none → x.2 v = S v) ∧ ∀ v, ¬ P v → x.2 v = S v
  | .out _, _, _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | .see j f₀ f₁, ⟨hj, h₀, h₁⟩, S => by
    unfold Field.read
    cases hS : S j with
    | none =>
      have back : ∀ {f : Field N} (k : Bool), ((f.read (S.set j k)).All fun x =>
          (∀ v, S.set j k v ≠ none → x.2 v = S.set j k v) ∧ ∀ v, ¬ P v → x.2 v = S.set j k v) →
          (f.read (S.set j k)).All fun x => (∀ v, S v ≠ none → x.2 v = S v) ∧ ∀ v, ¬ P v → x.2 v = S v :=
        fun {f} k => by
        refine Tree.All.imp fun x h => ⟨fun v hv => ?_, fun v hv => ?_⟩
        · have ne : v ≠ j := fun e => hv (e ▸ hS)
          rw [h.1 v (by rw [set_ne ne]; exact hv), set_ne ne]
        · rw [h.2 v hv, set_ne fun e : v = j => hv (e ▸ hj)]
      exact ⟨back false (read_keeps h₀ _), back true (read_keeps h₁ _)⟩
    | some k => cases k with
      | false => exact read_keeps h₀ S
      | true => exact read_keeps h₁ S

theorem within_all : ∀ f : Field N, Within (fun _ => True) f
  | .out _ => trivial
  | .see _ f₀ f₁ => ⟨trivial, within_all f₀, within_all f₁⟩

/-- A field whose coins are known makes no choice. -/
theorem read_known {D : Fin N → Prop} : ∀ {f : Field N}, Dep D f → ∀ {S : St N}, Within (fun v => S v ≠ none) f →
    f.read S = .leaf (true, S)
  | .out _, h, _, _ => by cases h; rfl
  | .see j f₀ f₁, ⟨h₀, h₁, _⟩, S, ⟨hj, w₀, w₁⟩ => by
    unfold Field.read
    cases hS : S j with
    | none => exact (hj hS).elim
    | some k => cases k with
      | false => exact read_known h₀ w₀
      | true => exact read_known h₁ w₁

/-! ## Several fields -/

/-- What the fields `t` show from a state. -/
def show_ (F : α → Field N) (t : List α) (S : St N) : Tree (List Bool) := (reads F t S).bind fun y => .leaf y.1

section Show

variable {F : α → Field N}

theorem show_cons (a : α) (t : List α) (S : St N) :
    show_ F (a :: t) S = ((F a).read S).bind fun x => (show_ F t x.2).bind fun y => .leaf ([x.1] ++ y) := by
  show (((F a).read S).bind _).bind _ = _
  rw [assoc]
  refine congrArg _ (funext fun x => ?_)
  show ((reads F t x.2).bind _).bind _ = ((reads F t x.2).bind _).bind _
  rw [assoc, assoc]
  rfl
where
  assoc {β γ δ : Type} {f : β → Tree γ} {g : γ → Tree δ} : ∀ t : Tree β,
      (t.bind f).bind g = t.bind fun x => (f x).bind g
    | .leaf _ => rfl
    | .node t₀ t₁ => by show Tree.node _ _ = Tree.node _ _; rw [assoc t₀, assoc t₁]

/-- After the result `false` the client sees what the fields show. -/
theorem later_iff {t : List α} {S S' : St N} :
    later F (.out false) t S = later F (.out false) t S' ↔ show_ F t S = show_ F t S' := by
  have : ∀ S, later F (.out false) t S = (show_ F t S).bind fun y => .leaf ([false] ++ y) := fun S => by
    unfold show_
    rw [show_cons.assoc]
    rfl
  rw [this, this]
  exact cancel [false]

/-- A field that makes no choice in either state can be left out of the comparison. -/
theorem show_skip {a : α} {t : List α} {S S' : St N} (h : (F a).read S = .leaf (true, S))
    (h' : (F a).read S' = .leaf (true, S')) :
    show_ F (a :: t) S = show_ F (a :: t) S' ↔ show_ F t S = show_ F t S' := by
  rw [show_cons, show_cons, h, h']
  exact cancel [true]

/-- The choices of the field depend on some coins, which are the same in the two states or all known. -/
def Alike_ (S S' : St N) (f : Field N) : Prop := ∃ D : Fin N → Prop, Dep D f ∧
  ((∀ v, D v → S v = S' v) ∨ Within (fun v => S v ≠ none) f)

/-- **Two states that no field of `t` tells apart.** -/
theorem show_same : ∀ {t : List α} {S S' : St N}, Open S S' → (∀ a ∈ t, Alike_ S S' (F a)) → show_ F t S = show_ F t S'
  | [], _, _, _, _ => rfl
  | a :: t, S, S', ho, h => by
    have ih : ∀ {T T' : St N}, Grow S S' T T' → show_ F t T = show_ F t T' := fun {T T'} g =>
      show_same (g.open ho) fun b hb => (h b (List.mem_cons_of_mem _ hb)).imp fun D hD =>
        ⟨hD.1, hD.2.imp (fun h v hv => g.eq (h v hv)) (Within.imp fun v hv => by rw [(g.old v hv).1]; exact hv)⟩
    obtain ⟨D, hD, h | h⟩ := h a List.mem_cons_self
    · rw [show_cons, show_cons]
      refine Tree.Rel.eq ((read_grow hD ho h).bind fun x y ⟨⟨e, e'⟩, g⟩ => ?_)
      rw [e, e', ih g]
      exact rel_refl _
    · exact (show_skip (read_known hD h) (read_known hD (h.imp fun v hv => fun e => hv ((ho v).mpr e)))).mpr
        (ih ⟨fun _ _ => ⟨rfl, rfl⟩, fun v hv => hv.trans ((ho v).mp hv).symm⟩)
where
  rel_refl {β : Type} : ∀ t : Tree β, t.Rel Eq t
    | .leaf _ => rfl
    | .node t₀ t₁ => ⟨rel_refl t₀, rel_refl t₁⟩

/-- A field that looks at known coins only. -/
def Still (S : St N) (f : Field N) : Prop := ∃ D : Fin N → Prop, Dep D f ∧ Within (fun v => S v ≠ none) f

theorem Still.read {S : St N} {f : Field N} : Still S f → f.read S = .leaf (true, S)
  | ⟨_, h, h'⟩ => read_known h h'

theorem show_still : ∀ {t : List α} {S : St N}, (∀ a ∈ t, Still S (F a)) → show_ F t S = .leaf (t.map fun _ => true)
  | [], _, _ => rfl
  | a :: t, S, h => by
    rw [show_cons, (h a List.mem_cons_self).read]
    show (show_ F t S).bind _ = _
    rw [show_still fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

end Show

/-! ## Waiting for coins -/

/-- Wait for these coins, and go on. -/
def waits : List (Fin N) → Field N → Field N
  | [], f => f
  | v :: vs, f => .see v (waits vs f) (waits vs f)

theorem waits_dep {D : Fin N → Prop} {f : Field N} (h : Dep D f) : ∀ vs : List (Fin N), Dep D (waits vs f)
  | [] => h
  | _ :: vs => ⟨waits_dep h vs, waits_dep h vs, .inl rfl⟩

theorem waits_within {P : Fin N → Prop} {f : Field N} (h : Within P f) : ∀ {vs : List (Fin N)}, (∀ v ∈ vs, P v) →
    Within P (waits vs f)
  | [], _ => h
  | v :: _, hv => ⟨hv v List.mem_cons_self, waits_within h fun w hw => hv w (List.mem_cons_of_mem _ hw),
      waits_within h fun w hw => hv w (List.mem_cons_of_mem _ hw)⟩

/-- Coins that are known aren't waited for. -/
theorem waits_known {f : Field N} {S : St N} : ∀ {vs : List (Fin N)}, (∀ v ∈ vs, S v ≠ none) →
    (waits vs f).read S = f.read S
  | [], _ => rfl
  | v :: vs, h => by
    have ih : (waits vs f).read S = f.read S := waits_known fun w hw => h w (List.mem_cons_of_mem _ hw)
    cases hS : S v with
    | none => exact (h v List.mem_cons_self hS).elim
    | some k => cases k with
      | false => exact (read_false hS).trans ih
      | true => exact (read_true hS).trans ih

/-- Afterwards all of them are known. -/
theorem waits_all {f : Field N} : ∀ {vs : List (Fin N)} (S : St N),
    ((waits vs f).read S).All fun x => ∀ v ∈ vs, x.2 v ≠ none
  | [], S => (read_keeps (within_all f) S).imp fun _ _ _ h => (List.not_mem_nil h).elim
  | v :: vs, S => by
    have step : ∀ T : St N, T v ≠ none → ((waits vs f).read T).All fun x => ∀ w ∈ v :: vs, x.2 w ≠ none := fun T hT =>
      ((read_keeps (within_all _) T).and (waits_all T)).imp fun x h w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · rw [h.1.1 w hT]; exact hT
        · exact h.2 w hw
    show ((Field.see v (waits vs f) (waits vs f)).read S).All _
    unfold Field.read
    cases hS : S v with
    | none => exact ⟨step _ (by rw [set_eq]; nofun), step _ (by rw [set_eq]; nofun)⟩
    | some k => cases k <;> exact step S (by rw [hS]; nofun)

/-! ## The chain -/

section Links

variable [NeZero N]

/-- The coins by number: `p₀` is 0, `x` is 1, and `pⱼ`, `qⱼ` are `2 j` and `2 j + 1`. -/
def coin (v : Nat) : Fin N := ⟨v % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩

theorem coin_inj {v w : Nat} (hv : v < N) (hw : w < N) (h : (coin v : Fin N) = coin w) : v = w := by
  have h : v % N = w % N := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at h

/-- `p₀` and the pairs before the pair `j`. -/
def before_ (j : Nat) : List (Fin N) := ((List.range (2 * j)).filter fun v => !decide (v = 1)).map coin

theorem mem_before {j : Nat} {v : Fin N} : v ∈ (before_ j : List (Fin N)) ↔ ∃ w, w < 2 * j ∧ w ≠ 1 ∧ coin w = v := by
  unfold before_
  rw [List.mem_map]
  refine exists_congr fun w => ?_
  rw [List.mem_filter, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]

/-- The field number `j` of a list of `l` fields. -/
def link (l j : Nat) : Field N := waits (before_ j) (.see (coin (2 * (j - 1)))
  (if j = l then .out true else waits [coin (2 * j), coin (2 * j + 1)] (.out true))
  (if j = l then .wait (coin 1) else waits [coin (2 * j + 1), coin (2 * j)] (.out true)))

/-- A field that isn't in the list. -/
def extra (l : Nat) : Field N := waits ((List.range (2 * l)).map coin) (.out true)

theorem link_dep (l j : Nat) : Dep (fun v : Fin N => v = coin (2 * (j - 1))) (link l j) := by
  have out : ∀ D : Fin N → Prop, Dep D (.out true) := fun _ => rfl
  refine waits_dep (show Dep (fun v => v = _) (.see _ _ _) from ⟨?_, ?_, .inr rfl⟩) _
  · split
    · exact out _
    · exact waits_dep (out _) _
  · split
    · exact ⟨rfl, rfl, .inl rfl⟩
    · exact waits_dep (out _) _

theorem extra_dep (l : Nat) : Dep (fun _ : Fin N => False) (extra l) :=
  waits_dep (show Dep _ (.out true) from rfl) _

/-- The coins of a field in the list but the last. -/
theorem link_within {l j : Nat} (hj : j ≠ l) (h₁ : 1 ≤ j) {P : Fin N → Prop}
    (h : ∀ v, v < 2 * (j + 1) → v ≠ 1 → P (coin v)) : Within P (link l j) := by
  refine waits_within (show Within P (.see _ _ _) from ⟨h _ (by omega) (by omega), ?_, ?_⟩) fun v hv => ?_
  · rw [ite_eq_right hj]
    exact ⟨h _ (by omega) (by omega), ⟨h _ (by omega) (by omega), trivial, trivial⟩,
      ⟨h _ (by omega) (by omega), trivial, trivial⟩⟩
  · rw [ite_eq_right hj]
    exact ⟨h _ (by omega) (by omega), ⟨h _ (by omega) (by omega), trivial, trivial⟩,
      ⟨h _ (by omega) (by omega), trivial, trivial⟩⟩
  · obtain ⟨w, hw, h₁, rfl⟩ := mem_before.mp hv
    exact h w (by omega) h₁

/-- The coins of the last one. -/
theorem last_within {l : Nat} (h₁ : 1 ≤ l) {P : Fin N → Prop} (h : ∀ v, v < 2 * l → P (coin v)) :
    Within P (link l l) := by
  refine waits_within (show Within P (.see _ _ _) from ⟨h _ (by omega), ?_, ?_⟩) fun v hv => ?_
  · rw [ite_eq_left rfl]; trivial
  · rw [ite_eq_left rfl]; exact ⟨h _ (by omega), trivial, trivial⟩
  · obtain ⟨w, hw, _, rfl⟩ := mem_before.mp hv
    exact h w hw

theorem extra_within {l : Nat} {P : Fin N → Prop} (h : ∀ v, v < 2 * l → P (coin v)) : Within P (extra l) :=
  waits_within (show Within P (.out true) from trivial) fun v hv => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact h w (List.mem_range.mp hw)

/-- The fields `w` have the numbers from `i + 1` to `l`. -/
def Linked (F : α → Field N) (l : Nat) : Nat → List α → Prop
  | i, [] => i = l
  | i, a :: w => F a = link l (i + 1) ∧ Linked F l (i + 1) w

theorem Linked.le {F : α → Field N} {l : Nat} : ∀ {w : List α} {i : Nat}, Linked F l i w → i + w.length = l
  | [], _, h => h
  | _ :: w, i, h => by have := h.2.le; rw [List.length_cons]; omega

theorem Linked.mem {F : α → Field N} {l : Nat} : ∀ {w : List α} {i : Nat}, Linked F l i w → ∀ b ∈ w,
    ∃ j, i < j ∧ j ≤ l ∧ F b = link l j
  | a :: w, i, h, b, hb => by
    have := h.2.le
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨i + 1, Nat.lt_succ_self i, by omega, h.1⟩
    · obtain ⟨j, h₁, h₂, h₃⟩ := h.2.mem b hb
      exact ⟨j, by omega, h₂, h₃⟩

/-- Of the coins of the chain, `p₀` and the pairs up to `i` are known. -/
def Upto (l i : Nat) (S : St N) : Prop := ∀ v, v < 2 * l → (S (coin v) ≠ none ↔ v < 2 * (i + 1) ∧ v ≠ 1)

theorem Upto.known {l i : Nat} {S : St N} (h : Upto l i S) {v : Nat} (hv : v < 2 * (i + 1)) (h₁ : v ≠ 1) (hl : i < l) :
    S (coin v) ≠ none := (h v (by omega)).mpr ⟨hv, h₁⟩

theorem Upto.unknown {l i : Nat} {S : St N} (h : Upto l i S) {v : Nat} (hv : v < 2 * l) (h₁ : 2 * (i + 1) ≤ v ∨ v = 1) :
    S (coin v) = none := by
  cases hS : S (coin v) with
  | none => rfl
  | some k => have := (h v hv).mp (by rw [hS]; nofun); omega

/-- Two more tosses, of the next pair. -/
theorem Upto.next {l i : Nat} {S : St N} (h : Upto l i S) (hN : 2 * l ≤ N) (hi : i + 1 < l) {v w : Nat} {k k' : Bool}
    (hv : (v = 2 * (i + 1) ∧ w = 2 * (i + 1) + 1) ∨ (v = 2 * (i + 1) + 1 ∧ w = 2 * (i + 1))) :
    Upto l (i + 1) ((S.set (coin v) k).set (coin w) k') := fun u hu => by
  have ne : ∀ {a}, a < 2 * l → u ≠ a → (coin u : Fin N) ≠ coin a := fun ha h e =>
    h (coin_inj (Nat.lt_of_lt_of_le hu hN) (Nat.lt_of_lt_of_le ha hN) e)
  by_cases e₁ : u = w
  · subst e₁
    rw [set_eq]
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => nofun⟩
  by_cases e₂ : u = v
  · subst e₂
    rw [set_ne (ne (by omega) e₁), set_eq]
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => nofun⟩
  · rw [set_ne (ne (by omega) e₁), set_ne (ne (by omega) e₂), h u hu]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by have := h.1; omega, h.2⟩⟩

theorem Upto.open {l i : Nat} {S S' : St N} (h : Upto l i S) (h' : Upto l i S') {v : Nat} (hv : v < 2 * l) :
    S (coin v) = none ↔ S' (coin v) = none := by
  have := (h v hv).trans (h' v hv).symm
  exact Decidable.not_iff_not.mp this

/-! ### What the chain shows -/

/-- The fields: `m` waits for `p₀`, the fields `w` go on from the number `i`, and all others wait for everything. -/
structure Env (F : α → Field N) (m : α) (l i : Nat) (w t : List α) : Prop where
  size : 2 * l ≤ N
  m_wait : F m = .wait (coin 0)
  linked : Linked F l i w
  nodup : w.Nodup
  m_not : m ∉ w
  kinds : ∀ b ∈ t, b = m ∨ b ∈ w ∨ F b = extra l

theorem Env.rest {F : α → Field N} {m : α} {l i : Nat} {w t : List α} {b : α} (h : Env F m l i w (b :: t)) :
    Env F m l i w t := { h with kinds := fun a ha => h.kinds a (List.mem_cons_of_mem _ ha) }

omit [NeZero N] in
theorem dep_mono {D D' : Fin N → Prop} (hD : ∀ v, D v → D' v) : ∀ {f : Field N}, Dep D f → Dep D' f
  | .out _, h => h
  | .see j _ _, ⟨h₀, h₁, h₂⟩ => ⟨dep_mono hD h₀, dep_mono hD h₁, h₂.imp id (hD j)⟩

omit [NeZero N] in
/-- Waiting for coins of which one isn't known. -/
theorem waits_one {x : Fin N} {S : St N} (hx : S x = none) : ∀ {vs : List (Fin N)}, x ∈ vs →
    (∀ v ∈ vs, v ≠ x → S v ≠ none) →
    (waits vs (.out true)).read S = .node (.leaf (true, S.set x false)) (.leaf (true, S.set x true))
  | [], h, _ => (List.not_mem_nil h).elim
  | v :: vs, h, hv => by
    by_cases e : v = x
    · subst e
      have : ∀ k, (waits vs (.out true)).read (S.set v k) = .leaf (true, S.set v k) := fun k =>
        waits_known fun w hw => by
          by_cases e : w = v
          · subst e; rw [set_eq]; nofun
          · rw [set_ne e]; exact hv w (List.mem_cons_of_mem _ hw) e
      exact (read_none hx).trans (by rw [this, this])
    · have ih := waits_one hx ((List.mem_cons.mp h).resolve_left (Ne.symm e)) fun w hw =>
        hv w (List.mem_cons_of_mem _ hw)
      cases hS : S v with
      | none => exact (hv v List.mem_cons_self e hS).elim
      | some k => cases k with
        | false => exact (read_false hS).trans ih
        | true => exact (read_true hS).trans ih

omit [NeZero N] in
theorem waits_two {v w : Fin N} {S : St N} (hv : S v = none) (hw : S w = none) (h : w ≠ v) :
    (waits [v, w] (.out true)).read S =
      .node (.node (.leaf (true, (S.set v false).set w false)) (.leaf (true, (S.set v false).set w true)))
        (.node (.leaf (true, (S.set v true).set w false)) (.leaf (true, (S.set v true).set w true))) := by
  have : ∀ k, (waits [w] (.out true)).read (S.set v k) =
      .node (.leaf (true, (S.set v k).set w false)) (.leaf (true, (S.set v k).set w true)) := fun k =>
    read_none (by rw [set_ne h]; exact hw)
  exact (read_none hv).trans (by rw [this, this])

omit [NeZero N] in
theorem set_known {S : St N} {v w : Fin N} {k : Bool} (h : S v ≠ none) : S.set w k v ≠ none := by
  by_cases e : v = w
  · subst e; rw [set_eq]; nofun
  · rw [set_ne e]; exact h

/-- **Only `x` is left**: once a field asks for everything, there is one more toss. -/
theorem show_x {F : α → Field N} {l : Nat} (hN : 2 * l ≤ N) (hl : 1 ≤ l) : ∀ {t : List α} {S : St N},
    S (coin 1) = none → (∀ v, v < 2 * l → v ≠ 1 → S (coin v) ≠ none) → (∀ b ∈ t, Still S (F b) ∨ F b = extra l) →
    (∃ b ∈ t, F b = extra l) → show_ F t S = .node (.leaf (t.map fun _ => true)) (.leaf (t.map fun _ => true))
  | [], _, _, _, _, ⟨_, h, _⟩ => (List.not_mem_nil h).elim
  | b :: t, S, hx, hS, h, he => by
    rw [show_cons]
    have use : F b = extra l → ((F b).read S).bind (fun x => (show_ F t x.2).bind fun y => .leaf ([x.1] ++ y)) =
        .node (.leaf ((b :: t).map fun _ => true)) (.leaf ((b :: t).map fun _ => true)) := fun e => by
      have still : ∀ k, show_ F t (S.set (coin 1) k) = .leaf (t.map fun _ => true) := fun k =>
        show_still fun a ha => by
          have all : ∀ v, v < 2 * l → S.set (coin 1) k (coin v) ≠ none := fun v hv => by
            by_cases e : v = 1
            · subst e; rw [set_eq]; nofun
            · exact set_known (hS v hv e)
          rcases h a (List.mem_cons_of_mem _ ha) with ⟨D, h₁, h₂⟩ | e
          · exact ⟨D, h₁, h₂.imp fun v hv => set_known hv⟩
          · exact ⟨_, e ▸ extra_dep l, e ▸ extra_within all⟩
      have hb : (F b).read S = .node (.leaf (true, S.set (coin 1) false)) (.leaf (true, S.set (coin 1) true)) := by
        rw [e]
        refine waits_one hx (List.mem_map_of_mem (List.mem_range.mpr (by omega))) fun v hv hne => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact hS u (List.mem_range.mp hu) fun e => hne (e ▸ rfl)
      rw [hb]
      show Tree.node ((show_ F t _).bind _) ((show_ F t _).bind _) = _
      rw [still, still]
      rfl
    rcases h b List.mem_cons_self with hb | hb
    · by_cases ex : ∃ a ∈ t, F a = extra l
      · rw [hb.read]
        show (show_ F t S).bind _ = _
        rw [show_x hN hl hx hS (fun a ha => h a (List.mem_cons_of_mem _ ha)) ex]
        rfl
      · obtain ⟨a, ha, e⟩ := he
        rcases List.mem_cons.mp ha with rfl | ha
        · exact use e
        · exact (ex ⟨a, ha, e⟩).elim
    · exact use hb

theorem without_cons {β : Type} [DecidableEq β] {m a : β} {t : List β} (h : a ≠ m) :
    without m (a :: t) = a :: without m t := by
  unfold without
  rw [List.filter_cons, decide_eq_false h]; rfl
theorem without_head {β : Type} [DecidableEq β] {m : β} {t : List β} : without m (m :: t) = without m t := by
  unfold without
  rw [List.filter_cons, decide_eq_true rfl]; rfl

/-- **Which tails show the value of `pᵢ`**: the fields `w`, in their order, and no others but `m`. -/
theorem chain [DecidableEq α] {F : α → Field N} {m : α} {l : Nat} : ∀ {t w : List α} {i : Nat} {S S' : St N},
    Env F m l i w t → i < l → t.Nodup → Upto l i S → Upto l i S' → Open S S' → S (coin (2 * i)) = some false →
    S' (coin (2 * i)) = some true → (show_ F t S = show_ F t S' ↔ without m t ≠ w)
  | [], w, i, S, S', h, hi, _, _, _, _, _, _ => ⟨fun _ e => by
      have := h.linked.le
      rw [← e] at this
      exact Nat.ne_of_lt hi this, fun _ => rfl⟩
  | b :: t, [], i, S, S', h, hi, _, _, _, _, _, _ => (Nat.ne_of_lt hi h.linked).elim
  | b :: t, a :: w, i, S, S', h, hi, hn, hS, hS', ho, h₀, h₁ => by
    obtain ⟨hb, hn⟩ := List.nodup_cons.mp hn
    have hla := h.linked.1
    have hw := h.linked.2
    have hN := h.size
    have known₀ : ∀ {T : St N}, T (coin 0) ≠ none → Still T (F m) := fun {T} hT =>
      ⟨fun _ => False, h.m_wait ▸ ⟨rfl, rfl, .inl rfl⟩, h.m_wait ▸ ⟨hT, trivial, trivial⟩⟩
    -- The other fields don't depend on `pᵢ`.
    have indep : ∀ c ∈ b :: t, c ≠ a → Alike_ S S' (F c) := fun c hc hca => by
      rcases h.kinds c hc with rfl | hc | e
      · obtain ⟨D, h₁, h₂⟩ := known₀ (hS.known (by omega) (by omega) hi)
        exact ⟨D, h₁, .inr h₂⟩
      · obtain ⟨j, h₁, h₂, e⟩ := hw.mem c ((List.mem_cons.mp hc).resolve_left hca)
        refine ⟨_, e ▸ link_dep l j, .inl fun v hv => ?_⟩
        subst hv
        rw [hS.unknown (by omega) (.inl (by omega)), hS'.unknown (by omega) (.inl (by omega))]
      · exact ⟨_, e ▸ extra_dep l, .inl fun _ h => h.elim⟩
    by_cases hbm : b = m
    · subst hbm
      rw [without_head, show_skip (known₀ (hS.known (by omega) (by omega) hi)).read
        (known₀ (hS'.known (by omega) (by omega) hi)).read]
      exact chain h.rest hi hn hS hS' ho h₀ h₁
    by_cases hba : b = a
    · subst hba
      rw [without_cons hbm]
      have go : ∀ {T : St N}, Upto l i T → (F b).read T = (Field.see (coin (2 * i))
          (if i + 1 = l then .out true else waits [coin (2 * (i + 1)), coin (2 * (i + 1) + 1)] (.out true))
          (if i + 1 = l then .wait (coin 1) else waits [coin (2 * (i + 1) + 1), coin (2 * (i + 1))] (.out true)) :
            Field N).read T := fun {T} hT => by
        rw [hla]
        refine waits_known fun v hv => ?_
        obtain ⟨v, hv, h₁, rfl⟩ := mem_before.mp hv
        exact hT.known (by omega) h₁ hi
      have left : ∀ c ∈ t, c ≠ b := fun c hc e => hb (e ▸ hc)
      have kinds : ∀ c ∈ t, c = m ∨ c ∈ w ∨ F c = extra l := fun c hc =>
        (h.kinds c (List.mem_cons_of_mem _ hc)).imp id
          (Or.imp (fun h => (List.mem_cons.mp h).resolve_left (left c hc)) id)
      by_cases hl : i + 1 = l
      · -- The last field: it tosses `x`, or not.
        have hw₀ : w = [] := List.length_eq_zero_iff.mp (by have := hw.le; omega)
        subst hw₀
        have r₀ : (F b).read S = .leaf (true, S) := by rw [go hS, read_false h₀, ite_eq_left hl]; rfl
        have r₁ : (F b).read S' = .node (.leaf (true, S'.set (coin 1) false)) (.leaf (true, S'.set (coin 1) true)) := by
          rw [go hS', read_true h₁, ite_eq_left hl]
          exact read_none (hS'.unknown (by omega) (.inr rfl))
        have all : ∀ k v, v < 2 * l → S'.set (coin 1) k (coin v) ≠ none := fun k v hv => by
          by_cases e : v = 1
          · subst e; rw [set_eq]; nofun
          · exact set_known (hS'.known (by omega) e hi)
        have still : ∀ k, show_ F t (S'.set (coin 1) k) = .leaf (t.map fun _ => true) := fun k =>
            show_still fun c hc => by
          rcases kinds c hc with rfl | hc | e
          · exact known₀ (all k 0 (by omega))
          · exact (List.not_mem_nil hc).elim
          · exact ⟨_, e ▸ extra_dep l, e ▸ extra_within (all k)⟩
        have right : show_ F (b :: t) S' =
            .node (.leaf ((b :: t).map fun _ => true)) (.leaf ((b :: t).map fun _ => true)) := by
          rw [show_cons, r₁]
          show Tree.node ((show_ F t _).bind _) ((show_ F t _).bind _) = _
          rw [still, still]
          rfl
        have m_still : Still S (F m) := known₀ (hS.known (by omega) (by omega) hi)
        rw [right, show_cons, r₀]
        show (show_ F t S).bind _ = _ ↔ _
        by_cases ex : ∃ c ∈ t, F c = extra l ∧ c ≠ m
        · obtain ⟨c, hc, e, hcm⟩ := ex
          rw [show_x hN (by omega) (hS.unknown (by omega) (.inr rfl)) (fun v hv h₁ => hS.known (by omega) h₁ hi)
            (fun c hc => by
              rcases kinds c hc with rfl | hc | e
              · exact .inl m_still
              · exact (List.not_mem_nil hc).elim
              · exact .inr e) ⟨c, hc, e⟩]
          refine iff_of_true rfl fun e => ?_
          have : c ∈ without m t := mem_without.mpr ⟨hc, hcm⟩
          rw [(List.cons.inj e).2] at this
          exact List.not_mem_nil this
        · have only : ∀ c ∈ t, c = m := fun c hc => Decidable.byContradiction fun hcm => by
            rcases kinds c hc with e | hc' | e
            · exact hcm e
            · exact List.not_mem_nil hc'
            · exact ex ⟨c, hc, e, hcm⟩
          rw [show_still fun c hc => only c hc ▸ m_still]
          refine iff_of_false nofun fun e => e (congrArg (b :: ·) ?_)
          cases ht : without m t with
          | nil => rfl
          | cons c r =>
            have hc : c ∈ without m t := ht ▸ List.mem_cons_self
            exact ((mem_without.mp hc).2 (only c (mem_without.mp hc).1)).elim
      · -- Another one: it tosses the next pair, in one order or in the other.
        have hi' : i + 1 < l := by omega
        have ne : (coin (2 * (i + 1) + 1) : Fin N) ≠ coin (2 * (i + 1)) := fun e => by
          have := coin_inj (by omega) (by omega) e; omega
        have r₀ := ((go hS).trans ((read_false h₀).trans (congrArg (Field.read · S) (ite_eq_right hl)))).trans
          (waits_two (hS.unknown (by omega) (.inl (by omega))) (hS.unknown (by omega) (.inl (by omega))) ne)
        have r₁ := ((go hS').trans ((read_true h₁).trans (congrArg (Field.read · S') (ite_eq_right hl)))).trans
          (waits_two (hS'.unknown (by omega) (.inl (by omega))) (hS'.unknown (by omega) (.inl (by omega))) ne.symm)
        let T := fun k k' => (S.set (coin (2 * (i + 1))) k).set (coin (2 * (i + 1) + 1)) k'
        let T' := fun k k' => (S'.set (coin (2 * (i + 1) + 1)) k).set (coin (2 * (i + 1))) k'
        have hT : ∀ k k', Upto l (i + 1) (T k k') := fun k k' => hS.next hN hi' (.inl ⟨rfl, rfl⟩)
        have hT' : ∀ k k', Upto l (i + 1) (T' k k') := fun k k' => hS'.next hN hi' (.inr ⟨rfl, rfl⟩)
        have p : ∀ k k', T k k' (coin (2 * (i + 1))) = some k := fun k k' => (set_ne ne.symm).trans (set_eq ..)
        have p' : ∀ k k', T' k k' (coin (2 * (i + 1))) = some k' := fun k k' => set_eq ..
        have o : ∀ k k', Open (T k k') (T' k k') := fun k k' v => by
          by_cases e₁ : v = coin (2 * (i + 1))
          · subst e₁; rw [p, p']; exact ⟨nofun, nofun⟩
          by_cases e₂ : v = coin (2 * (i + 1) + 1)
          · subst e₂
            rw [show T k k' _ = some k' from set_eq .., show T' k k' _ = some k from (set_ne ne).trans (set_eq ..)]
            exact ⟨nofun, nofun⟩
          · show (St.set _ _ _) v = _ ↔ (St.set _ _ _) v = _
            rw [set_ne e₂, set_ne e₁, set_ne e₁, set_ne e₂]
            exact ho v
        have E : Env F m l (i + 1) w t := ⟨hN, h.m_wait, hw, (List.nodup_cons.mp h.nodup).2,
          fun hm => h.m_not (List.mem_cons_of_mem _ hm), kinds⟩
        have same : ∀ k, show_ F t (T k k) = show_ F t (T' k k) := fun k => show_same (o k k) fun c hc => by
          rcases kinds c hc with rfl | hc | e
          · obtain ⟨D, h₁, h₂⟩ := known₀ ((hT k k).known (v := 0) (by omega) (by omega) hi')
            exact ⟨D, h₁, .inr h₂⟩
          · obtain ⟨j, h₁, h₂, e⟩ := hw.mem c hc
            refine ⟨_, e ▸ link_dep l j, .inl fun v hv => ?_⟩
            subst hv
            by_cases ej : j = i + 1 + 1
            · subst ej; exact (p k k).trans (p' k k).symm
            · rw [(hT k k).unknown (by omega) (.inl (by omega)), (hT' k k).unknown (by omega) (.inl (by omega))]
          · exact ⟨_, e ▸ extra_dep l, .inl fun _ h => h.elim⟩
        have ft := chain E hi' hn (hT false true) (hT' false true) (o _ _) (p _ _) (p' _ _)
        have tf := chain E hi' hn (hT' true false) (hT true false) (o _ _).symm (p' _ _) (p _ _)
        have key : show_ F (b :: t) S = show_ F (b :: t) S' ↔
            (show_ F t (T false false) = show_ F t (T' false false) ∧
              show_ F t (T false true) = show_ F t (T' false true)) ∧
            (show_ F t (T true false) = show_ F t (T' true false) ∧
              show_ F t (T true true) = show_ F t (T' true true)) := by
          rw [show_cons, show_cons, r₀, r₁]
          show Tree.node (.node _ _) (.node _ _) = Tree.node (.node _ _) (.node _ _) ↔ _
          rw [Tree.node.injEq, Tree.node.injEq, Tree.node.injEq]
          exact and_congr (and_congr (cancel [true]) (cancel [true])) (and_congr (cancel [true]) (cancel [true]))
        rw [key]
        constructor
        · exact fun h e => ft.mp h.1.2 (List.cons.inj e).2
        · intro h
          have h : without m t ≠ w := fun e => h (e ▸ rfl)
          exact ⟨⟨same _, ft.mpr h⟩, (tf.mpr h).symm, same _⟩
    -- A field that comes too early, or that isn't in the list at all.
    · refine iff_of_true ?_ (by rw [without_cons hbm]; exact fun e => hba (List.cons.inj e).1)
      -- After it nothing depends on `pᵢ`: the coins of the field `a` are known.
      obtain ⟨D, hD, hsame, hall⟩ : ∃ D : Fin N → Prop, Dep D (F b) ∧ (∀ v, D v → S v = S' v) ∧
          ((F b).read S).All fun x => ∀ v, v < 2 * l → v < 2 * (i + 2) → (v = 1 → i + 1 = l) → x.2 (coin v) ≠ none := by
        rcases h.kinds b List.mem_cons_self with e | hb' | e
        · exact (hbm e).elim
        · obtain ⟨j, h₁, h₂, e⟩ := hw.mem b ((List.mem_cons.mp hb').resolve_left hba)
          refine ⟨_, e ▸ link_dep l j, fun v hv => ?_, ?_⟩
          · subst hv
            rw [hS.unknown (by omega) (.inl (by omega)), hS'.unknown (by omega) (.inl (by omega))]
          · rw [e]
            exact (waits_all S).imp fun x hx v _ hv h₁ =>
              hx _ (mem_before.mpr ⟨v, by omega, fun e => by have := h₁ e; omega, rfl⟩)
        · refine ⟨_, e ▸ extra_dep l, fun _ h => h.elim, ?_⟩
          rw [e]
          refine (waits_all S).imp fun x hx v hv _ _ => hx (coin v) ?_
          exact List.mem_map_of_mem (List.mem_range.mpr hv)
      rw [show_cons, show_cons]
      refine Tree.Rel.eq ((rel_and (read_grow hD ho hsame) hall).bind fun x y ⟨⟨⟨e, e'⟩, g⟩, hk⟩ => ?_)
      have : show_ F t x.2 = show_ F t y.2 := show_same (g.open ho) fun c hc => by
        by_cases hca : c = a
        · subst hca
          refine ⟨_, hla ▸ link_dep l (i + 1), .inr ?_⟩
          rw [hla]
          by_cases hl : i + 1 = l
          · rw [hl]
            exact last_within (by omega) fun v hv => hk v hv (by omega) fun _ => hl
          · exact link_within hl (by omega) fun v hv h₁ => hk v (by omega) hv fun e => (h₁ e).elim
        · exact (indep c (List.mem_cons_of_mem _ hc) hca).imp fun D hD =>
            ⟨hD.1, hD.2.imp (fun h v hv => g.eq (h v hv)) (Within.imp fun v hv => by rw [(g.old v hv).1]; exact hv)⟩
      rw [e, e', this]
      exact show_same.rel_refl _

/-! ## The environment, behind other fields -/

section Whole

variable {α : Type} [DecidableEq α]

/-- The coins: two for each field of `u`, one for each field of `g`, and one more. -/
abbrev size (g u : List α) : Nat := 2 * u.length + g.length + 1

/-- The fields `g` have a coin of their own each. `m` waits for `p₀`, the fields `u` are linked, and the others are
extra. -/
def fields (g u : List α) (m : α) (a : α) : Field (size g u) :=
  if a ∈ g then .wait (coin (2 * u.length + g.idxOf a)) else if a = m then .wait (coin 0) else
    if a ∈ u then link u.length (u.idxOf a + 1) else extra u.length

/-- The two pieces: `swap m`, behind the fields `g`. -/
def pieces (g : List α) (m : α) : Piece α × Piece α := hidden g (swap m)

variable {g u : List α} {m : α}

theorem fields_own {a : α} (h : a ∈ g) : fields g u m a = .wait (coin (2 * u.length + g.idxOf a)) := by
  unfold fields; exact ite_eq_left h
theorem fields_m (h : m ∉ g) : fields g u m m = .wait (coin 0) := by
  unfold fields; rw [ite_eq_right h, ite_eq_left rfl]
theorem fields_link (hg : ∀ a ∈ u, a ∉ g) (hm : m ∉ u) {a : α} (h : a ∈ u) :
    fields g u m a = link u.length (u.idxOf a + 1) := by
  unfold fields; rw [ite_eq_right (hg a h), ite_eq_right fun e : a = m => hm (e ▸ h), ite_eq_left h]
theorem fields_extra {a : α} (h₁ : a ∉ g) (h₂ : a ≠ m) (h₃ : a ∉ u) : fields g u m a = extra u.length := by
  unfold fields; rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]

/-- The library's proof uses the axiom of choice. -/
theorem idxOf_after {a : α} {w : List α} : ∀ {pre : List α}, a ∉ pre → (pre ++ a :: w).idxOf a = pre.length
  | [], _ => List.idxOf_cons_self
  | b :: pre, h => by
    have hb : (b == a) = false := beq_eq_false_iff_ne.mpr fun e => h (e ▸ List.mem_cons_self)
    rw [List.cons_append, List.idxOf_cons, hb, idxOf_after fun h' => h (List.mem_cons_of_mem _ h')]
    rfl

theorem linked_from (hg : ∀ a ∈ u, a ∉ g) (hm : m ∉ u) (hu : u.Nodup) : ∀ (w pre : List α), pre ++ w = u →
    Linked (fields g u m) u.length pre.length w
  | [], pre, h => by rw [← h, List.append_nil]; rfl
  | a :: w, pre, h => by
    have ha : a ∈ u := h ▸ List.mem_append_right _ List.mem_cons_self
    have hpre : a ∉ pre := fun hp => (List.nodup_append.mp (h ▸ hu)).2.2 a hp a List.mem_cons_self rfl
    refine ⟨?_, ?_⟩
    · rw [fields_link hg hm ha]
      refine congrArg (fun n => link u.length (n + 1)) ?_
      rw [← h, idxOf_after hpre]
    · have := linked_from hg hm hu w (pre ++ [a]) (by rw [List.append_assoc]; exact h)
      rwa [List.length_append] at this

/-- Every field but those of `g` looks at `p₀` first. -/
theorem looks (hg : ∀ a ∈ u, a ∉ g) (hm : m ∉ u) (hu : u ≠ []) {a : α} (ha : a ∉ g) :
    ∀ S, ((fields g u m a).read S).All fun x => x.2 (coin 0) ≠ none := fun S => by
  have pos := List.length_pos_iff.mpr hu
  by_cases h₁ : a = m
  · subst h₁
    rw [fields_m ha]
    exact (waits_all (f := .out true) (vs := [coin 0]) S).imp fun _ h => h _ List.mem_cons_self
  by_cases h₂ : a ∈ u
  · rw [fields_link hg hm h₂]
    exact (waits_all S).imp fun _ h => h _ (mem_before.mpr ⟨0, by omega, by omega, rfl⟩)
  · rw [fields_extra ha h₁ h₂]
    exact (waits_all S).imp fun _ h => h _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))

omit [NeZero N] in
/-- **The fields `g'` before the result**: with one that isn't in `g`, `p₀` is known. -/
theorem reads_known {F : α → Field N} {v : Fin N} {a : α} (h : ∀ S, ((F a).read S).All fun x => x.2 v ≠ none) :
    ∀ {g' : List α} (S : St N), a ∈ g' ∨ S v ≠ none → (reads F g' S).All fun x => x.2 v ≠ none
  | [], _, hS => hS.resolve_left List.not_mem_nil
  | b :: g', S, hS => by
    refine Tree.All.bind (p := fun x => a ∈ g' ∨ x.2 v ≠ none) (fun x hx => ?_) ?_
    · exact (reads_known h x.2 hx).bind fun y hy => (show (Tree.leaf (x.1 :: y.1, y.2)).All _ from hy)
    · by_cases e : a = b
      · subst e; exact (h S).imp fun _ => .inr
      · rcases hS with hS | hS
        · exact (read_keeps (within_all _) S).imp fun _ _ => .inl ((List.mem_cons.mp hS).resolve_left e)
        · exact (read_keeps (within_all _) S).imp fun x hx => .inr (by rw [hx.1 v hS]; exact hS)

omit [NeZero N] [DecidableEq α] in
/-- Fields that don't look at a coin leave it as it is. -/
theorem reads_keeps {F : α → Field N} {P : Fin N → Prop} : ∀ {g' : List α} (S : St N), (∀ a ∈ g', Within P (F a)) →
    (reads F g' S).All fun x => ∀ v, ¬ P v → x.2 v = S v
  | [], _, _ => fun _ _ => rfl
  | b :: g', S, h => by
    refine Tree.All.bind (p := fun x => ∀ v, ¬ P v → x.2 v = S v) (fun x hx => ?_)
      ((read_keeps (h b List.mem_cons_self) S).imp fun _ h => h.2)
    show ((reads F g' x.2).bind fun y => Tree.leaf (x.1 :: y.1, y.2)).All _
    refine Tree.All.bind ?_ (reads_keeps x.2 fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact fun y hy v hv => (hy v hv).trans (hx v hv)

theorem all_false {β : Type} {p : β → Prop} : ∀ {t : Tree β}, t.All p → t.All (fun y => ¬ p y) → False
  | .leaf _, h, h' => h' h
  | .node _ _, h, h' => all_false h.1 h'.1

/-- **The orders in which the two pieces differ**: the fields `g` before the result, in any order, and after it `u`,
with or without `m`. -/
theorem split (hmg : m ∉ g) (hu : u.Nodup) (hg : ∀ a ∈ u, a ∉ g) (hm : m ∉ u) (hne : u ≠ [])
    {g' t : List α} (ht : t.Nodup) (hd : ∀ a ∈ t, a ∉ g') :
    obs (fields g u m) (pieces g m).1 g' t = obs (fields g u m) (pieces g m).2 g' t ↔
      ¬ ((∀ a, a ∈ g' ↔ a ∈ g) ∧ without m t = u) := by
  have pos := List.length_pos_iff.mpr hne
  have big : ∀ {v}, v < 2 * u.length → v < size g u := fun h => by unfold size; omega
  have own : ∀ a ∈ g, 2 * u.length + g.idxOf a < size g u := fun a ha => by
    have := List.idxOf_lt_length_of_mem ha
    unfold size; omega
  -- The hidden fields.
  have hid : ∀ i ∈ g, Own (fields g u m) i (coin (2 * u.length + g.idxOf i)) := fun i hi => by
    refine ⟨fields_own hi, fun j hj => ?_⟩
    have av : ∀ {f : Field (size g u)}, Within (fun v => v ≠ coin (2 * u.length + g.idxOf i)) f →
        f.Avoids (coin (2 * u.length + g.idxOf i)) := fun {f} hf => by
      induction f with
      | out b => trivial
      | see j f₀ f₁ ih₀ ih₁ => exact ⟨hf.1, ih₀ hf.2.1, ih₁ hf.2.2⟩
    have low : ∀ v, v < 2 * u.length → (coin v : Fin (size g u)) ≠ coin (2 * u.length + g.idxOf i) := fun v hv e => by
      have := coin_inj (big hv) (own i hi) e
      omega
    refine av ?_
    by_cases h₁ : j ∈ g
    · rw [fields_own h₁]
      refine ⟨fun e => hj ?_, trivial, trivial⟩
      have := coin_inj (own j h₁) (own i hi) e
      have e : g.idxOf j = g.idxOf i := by omega
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem h₁), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)]
      exact getElem_congr rfl e _
    by_cases h₂ : j = m
    · subst h₂; rw [fields_m h₁]; exact ⟨low 0 (by omega), trivial, trivial⟩
    by_cases h₃ : j ∈ u
    · have hl := List.idxOf_lt_length_of_mem h₃
      rw [fields_link hg hm h₃]
      by_cases e : u.idxOf j + 1 = u.length
      · rw [e]; exact last_within pos low
      · exact link_within e (by omega) fun v hv _ => low v (by omega)
    · rw [fields_extra h₁ h₂ h₃]; exact extra_within low
  refine (hidden_iff (swap m) g' t g hid).trans ?_
  rw [show (obs (fields g u m) (swap m).1 g' t = obs (fields g u m) (swap m).2 g' t) = _ from
    propext ((swap_iff (fields_m hmg) g' t).trans blind_iff)]
  by_cases hsub : ∀ i ∈ g, i ∈ g'
  case neg => exact iff_of_true (fun h => (hsub h).elim) fun h => hsub fun i hi => (h.1 i).mpr hi
  by_cases hsup : ∃ i ∈ g', i ∉ g
  · -- Another field comes before the result, so `p₀` is known.
    obtain ⟨a, ha, hag⟩ := hsup
    exact iff_of_true (fun _ => (reads_known (looks hg hm hne hag) _ (.inl ha)).imp fun x hx h => (hx h).elim)
      fun h => hag ((h.1 a).mp ha)
  have hsup : ∀ i ∈ g', i ∈ g := fun i hi => Decidable.byContradiction fun h => hsup ⟨i, hi, h⟩
  -- Nothing is known of the chain.
  have clean : (reads (fields g u m) g' St.none).All fun x => ∀ v, v < 2 * u.length → x.2 (coin v) = none := by
    refine (reads_keeps (P := fun w => ∀ v, v < 2 * u.length → coin v ≠ w) St.none fun a ha => ?_).imp
      fun x hx v hv => hx _ fun h => h v hv rfl
    rw [fields_own (hsup a ha)]
    exact ⟨fun v hv e => by have := coin_inj (big hv) (own a (hsup a ha)) e; omega, trivial, trivial⟩
  have key : ∀ S : St (size g u), (∀ v, v < 2 * u.length → S (coin v) = none) →
      (later (fields g u m) (.out false) t (S.set (coin 0) false) =
        later (fields g u m) (.out false) t (S.set (coin 0) true) ↔ without m t ≠ u) := fun S hS => by
    have upto : ∀ k, Upto u.length 0 (S.set (coin 0) k) := fun k v hv => by
      by_cases e : v = 0
      · subst e; rw [set_eq]; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => nofun⟩
      · rw [set_ne fun h => e (coin_inj (big hv) (big (v := 0) (by omega)) h), hS v hv]
        exact ⟨fun h => (h rfl).elim, fun h => by omega⟩
    refine later_iff.trans (chain (i := 0) ⟨by unfold size; omega, fields_m hmg, linked_from hg hm hu u [] rfl, hu, hm,
      fun b hb => ?_⟩ pos ht (upto _) (upto _) (fun v => ?_) (set_eq ..) (set_eq ..))
    · by_cases h₂ : b = m
      · exact .inl h₂
      by_cases h₃ : b ∈ u
      · exact .inr (.inl h₃)
      · exact .inr (.inr (fields_extra (fun h => hd b hb (hsub b h)) h₂ h₃))
    · by_cases e : v = coin 0
      · subst e; rw [set_eq, set_eq]; exact ⟨nofun, nofun⟩
      · rw [set_ne e, set_ne e]
  constructor
  · intro h ⟨_, e⟩
    refine all_false (clean.imp fun x hx (h : _ → _) => (key _ hx).mp (h (hx 0 (by omega))) e) ?_
    exact Tree.All.imp (fun _ h h' => h' h) (h hsub)
  · exact fun h _ => clean.imp fun x hx (_ : x.2 (coin 0) = none) => (key _ hx).mpr fun e =>
      h ⟨fun a => ⟨hsup a, hsub a⟩, e⟩

end Whole

end Links

end Cleap.Trace.Obs.Coins.Any.Chain
