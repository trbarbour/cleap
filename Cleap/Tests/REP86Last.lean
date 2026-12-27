import Cleap.Bridge.REP86Form
import Cleap.Tests.REP58Join

/-!
# Cleap.Tests.REP86Last: which of two last fields needs a test of its own (step REP86)

doc/TASK-LEAN-AFTER-928.md, "REP86"; results in doc/reports/REPORT-REP86.md. The environment is known. The order `lastOf a` asks
for all other fields, the result, and `a`. Each family that decides for all environments has these four orders.

* `pair_in`: each family of 57 orders asks for any two fields together after the result.
* **`saves`**: if each field of a list `D` has a partner, so that in some state both show both values, then one order less for
  each field of `D` decides. `four_open`: 53 orders for four coins that are shown. `mixed`: 55 orders, where one of the two
  fields has one value in one state and both in the other.
* `alone`: if only one field shows its coin, the order for this field is needed.
* **`apart`**: it isn't enough that each of the two fields shows both values in some state, if these are different states.
  This is an environment with six coins, in a copy of the model of step REP38 (`Wide`).
-/

namespace Cleap.Tests.REP86Last

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.Coins
open Cleap.Trace.Obs.Coins.LastTwo
open Cleap.Tests.REP38Four Cleap.Tests.REP47Groups Cleap.Tests.REP58Join

attribute [-instance] Fin.instLinearOrderPackage

variable {c : Ty}

/-! ## The orders -/

/-- All fields but `a`, the result, and `a`. -/
def lastOf (a : Leaf c) : Order c := ((Leaf.all c).filter fun l => !decide (l = a), [a])

/-- All fields but these two. -/
def others (a b : Leaf c) : List (Leaf c) := (Leaf.all c).filter fun l => !decide (l = a) && !decide (l = b)

theorem mem_last {a i : Leaf c} (h : i ≠ a) : i ∈ (lastOf a).1 :=
  List.mem_filter.mpr ⟨i.mem_all, by rw [decide_eq_false h]; rfl⟩

theorem mem_others {a b i : Leaf c} (ha : i ≠ a) (hb : i ≠ b) : i ∈ others a b :=
  List.mem_filter.mpr ⟨i.mem_all, by rw [decide_eq_false ha, decide_eq_false hb]; rfl⟩

theorem last_inj {a b : Leaf c} (h : lastOf a = lastOf b) : a = b := (List.cons.inj (congrArg Prod.snd h)).1

theorem last_needed (h : Four c) : ∀ a ∈ Leaf.all c, (⟨(lastOf a).1, [a], none⟩ : Req c) ∈ requirements c :=
  shapes (M := fun c => ∀ a ∈ Leaf.all c, (⟨(lastOf a).1, [a], none⟩ : Req c) ∈ requirements c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- What the groups say of two fields after the result. -/
theorem pair_facts (h : Four c) : ∀ a ∈ Leaf.all c, ∀ b ∈ Leaf.all c, a ≠ b →
    (others a b, [a, b]) ∈ full c ∧ (⟨others a b, [a], some b⟩ : Req c) ∈ requirements c ∧
    (∀ o ∈ full c, (⟨others a b, [a], some b⟩ : Req c).sees o = true →
      o = (others a b, [a]) ∨ o = (others a b, [a, b]) ∨ o = (others a b, [b, a])) ∧
    (∀ r ∈ requirements c, r.sees (others a b, [a]) = true ∨ r.sees (others a b, [b]) = true →
      r.sees (others a b, [a, b]) = true) ∧ others b a = others a b :=
  shapes (M := fun c => ∀ a ∈ Leaf.all c, ∀ b ∈ Leaf.all c, a ≠ b →
      (others a b, [a, b]) ∈ full c ∧ (⟨others a b, [a], some b⟩ : Req c) ∈ requirements c ∧
      (∀ o ∈ full c, (⟨others a b, [a], some b⟩ : Req c).sees o = true →
        o = (others a b, [a]) ∨ o = (others a b, [a, b]) ∨ o = (others a b, [b, a])) ∧
      (∀ r ∈ requirements c, r.sees (others a b, [a]) = true ∨ r.sees (others a b, [b]) = true →
        r.sees (others a b, [a, b]) = true) ∧ others b a = others a b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- The list without the elements of `D`. -/
def minus {α : Type} [DecidableEq α] (F D : List α) : List α := F.filter fun o => !decide (o ∈ D)

theorem mem_minus {α : Type} [DecidableEq α] {F D : List α} {o : α} : o ∈ minus F D ↔ o ∈ F ∧ o ∉ D := by
  unfold minus
  rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem minus_one {α : Type} [DecidableEq α] {x : α} : ∀ {F : List α}, x ∈ F → (minus F [x]).length + 1 ≤ F.length
  | y :: F, h => by
    unfold minus
    rw [List.filter_cons]
    by_cases hy : y = x
    · rw [hy, decide_eq_true List.mem_cons_self]
      exact Nat.succ_le_succ (List.length_filter_le _ F)
    · rw [decide_eq_false fun h => hy (List.mem_singleton.mp h)]
      have hx : x ∈ F := (List.mem_cons.mp h).resolve_left fun e => hy e.symm
      exact Nat.succ_le_succ (minus_one hx)

theorem minus_length {α : Type} [DecidableEq α] : ∀ {D F : List α}, D.Nodup → (∀ x ∈ D, x ∈ F) →
    (minus F D).length + D.length ≤ F.length
  | [], F, _, _ => List.length_filter_le _ F
  | x :: D, F, hn, hD => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    have e : minus F (x :: D) = minus (minus F [x]) D := by
      unfold minus
      rw [List.filter_filter]
      refine List.filter_congr fun o _ => Bool.eq_iff_iff.mpr ?_
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_false_iff_not, decide_eq_false_iff_not, List.mem_cons, List.mem_singleton, not_or]
      exact and_comm
    rw [e]
    have h := minus_length (F := minus F [x]) hn fun y hy => mem_minus.mpr ⟨hD y (List.mem_cons_of_mem _ hy), fun h =>
      hx (List.mem_singleton.mp h ▸ hy)⟩
    exact Nat.le_trans (Nat.succ_le_succ h) (minus_one (hD x List.mem_cons_self))

/-- **Each least family asks for two fields together after the result**, in one of the two orders. If it asked for one field at
a time, then one order could take the place of two. -/
theorem pair_in (h : Four c) {F : List (Order c)} (hF : ∀ o ∈ F, o ∈ full c) (hd : Decides F) (hl : F.length ≤ 57)
    {a b : Leaf c} (hab : a ≠ b) : (others a b, [a, b]) ∈ F ∨ (others a b, [b, a]) ∈ F := by
  refine Decidable.byContradiction fun hn => ?_
  obtain ⟨h₁, h₂⟩ := not_or.mp hn
  obtain ⟨hf, ha, only_a, both, e⟩ := pair_facts h a a.mem_all b b.mem_all hab
  obtain ⟨_, hb, only_b, _, _⟩ := pair_facts h b b.mem_all a a.mem_all (Ne.symm hab)
  rw [e] at hb only_b
  have hits := (decides_iff h hF).mp hd
  have ina : (others a b, [a]) ∈ F := by
    obtain ⟨o, ho, hs⟩ := hits _ ha
    rcases only_a o (hF o ho) hs with rfl | rfl | rfl
    · exact ho
    · exact (h₁ ho).elim
    · exact (h₂ ho).elim
  have inb : (others a b, [b]) ∈ F := by
    obtain ⟨o, ho, hs⟩ := hits _ hb
    rcases only_b o (hF o ho) hs with rfl | rfl | rfl
    · exact ho
    · exact (h₂ ho).elim
    · exact (h₁ ho).elim
  let D : List (Order c) := [(others a b, [a]), (others a b, [b])]
  have hD : D.Nodup := List.nodup_cons.mpr ⟨fun h => hab (by cases List.mem_singleton.mp h; rfl),
    List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩
  have short := minus_length hD fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ina
    · cases List.mem_singleton.mp hx; exact inb
  have hF' : ∀ o ∈ (others a b, [a, b]) :: minus F D, o ∈ full c := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hf
    · exact hF o (mem_minus.mp ho).1
  have := least h hF' ((decides_iff h hF').mpr fun r hr => by
    obtain ⟨o, ho, hs⟩ := hits r hr
    by_cases hD : o ∈ D
    · refine ⟨_, List.mem_cons_self, both r hr ?_⟩
      rcases List.mem_cons.mp hD with rfl | hD
      · exact .inl hs
      · cases List.mem_singleton.mp hD; exact .inr hs
    · exact ⟨o, List.mem_cons_of_mem _ (mem_minus.mpr ⟨ho, hD⟩), hs⟩)
  have : 57 + 1 ≤ 57 := Nat.le_trans (Nat.succ_le_succ this) (Nat.le_trans short hl)
  exact absurd this (by decide)

/-! ## A known environment -/

section Known

variable {f : Leaf c → Field}

/-- **In some state both fields show both values**, and still do once the other one is known. All other fields are known. -/
def Partners (f : Leaf c → Field) (a b : Leaf c) : Prop := Some (fun x => Mutual f a b x.2) (reads f (others a b) St.none)

/-- **A family without the last orders of the fields `D`**, if each of these has a partner. It must ask for the two together. -/
theorem fewer_decide {F : List (Order c)} (hd : Decides F) {D : List (Leaf c)} (hD : ∀ a ∈ D, ∃ b, a ≠ b ∧ Partners f a b ∧
    ((others a b, [a, b]) ∈ F ∨ (others a b, [b, a]) ∈ F)) {e e' : Piece (Leaf c)}
    (he : ∀ o ∈ minus F (D.map lastOf), SameOn (env f) e.tm e'.tm (order o.1 o.2)) {t : Ty}
    (cl : Tm [.shared .bit, .shared c] t) : Agree (.letS (env f) (.letS e.tm cl)) (.letS (env f) (.letS e'.tm cl)) := by
  refine hd (env f) e.tm e'.tm (fun o ho => ?_) cl
  by_cases hm : o ∈ D.map lastOf
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨b, hab, hp, hF⟩ := hD a ha
    have two_ : ∀ {x y : Leaf c}, x ≠ y → (others a b, [x, y]) ∈ F → obs f e (others a b) [x, y] = obs f e' (others a b) [x, y] :=
      fun hxy h => (same_iff ..).mp (he _ (mem_minus.mpr ⟨h, fun h => by
        obtain ⟨_, _, h⟩ := List.mem_map.mp h
        cases congrArg (fun o => List.length (Prod.snd o)) h⟩))
    refine (same_iff ..).mpr ?_
    rcases hF with h | h
    · exact (both_last hab (fun i => mem_others) hp (two_ hab h) (fun i => mem_last) (fun i => mem_last (a := b))).1
    · exact (both_last (Ne.symm hab) (fun i hb ha => mem_others ha hb)
        (hp.imp_ fun _ h => h.symm) (two_ (Ne.symm hab) h) (fun i => mem_last (a := b))
        (fun i => mem_last)).2
  · exact he o (mem_minus.mpr ⟨ho, hm⟩)

/-- **One order less for each field with a partner.** -/
theorem saves (h : Four c) {D : List (Leaf c)} (hn : D.Nodup) (hD : ∀ a ∈ D, ∃ b, a ≠ b ∧ Partners f a b) :
    ∃ F : List (Order c), F.length + D.length ≤ 57 ∧ ∀ e e' : Piece (Leaf c),
      (∀ o ∈ F, SameOn (env f) e.tm e'.tm (order o.1 o.2)) → ∀ {t : Ty} (cl : Tm [.shared .bit, .shared c] t),
        Agree (.letS (env f) (.letS e.tm cl)) (.letS (env f) (.letS e'.tm cl)) := by
  obtain ⟨F, hl, hF, hd⟩ := (minimum h).1
  refine ⟨minus F (D.map lastOf), ?_, fun e e' he _ cl => fewer_decide hd (fun a ha => ?_) he cl⟩
  · have := minus_length (D := D.map lastOf) (F := F) (nodup_last hn) fun o ho => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ho
      exact always h hF hd (last_needed h a a.mem_all)
    rwa [List.length_map, hl] at this
  · obtain ⟨b, hab, hp⟩ := hD a ha
    exact ⟨b, hab, hp, pair_in h hF hd (Nat.le_of_eq hl) hab⟩
where
  nodup_last : ∀ {D : List (Leaf c)}, D.Nodup → (D.map lastOf).Nodup
    | [], _ => .nil
    | a :: D, h => by
      obtain ⟨ha, h⟩ := List.nodup_cons.mp h
      exact List.nodup_cons.mpr ⟨fun hm => by
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
        exact ha (last_inj e ▸ hb), nodup_last h⟩

end Known

/-! ## Environments -/

instance decAll {β : Type} (p : β → Prop) [DecidablePred p] : (t : Tree β) → Decidable (t.All p)
  | .leaf y => inferInstanceAs (Decidable (p y))
  | .node t₀ t₁ =>
    have := decAll p t₀
    have := decAll p t₁
    inferInstanceAs (Decidable (_ ∧ _))

instance decSome {β : Type} (p : β → Prop) [DecidablePred p] : (t : Tree β) → Decidable (Some p t)
  | .leaf y => inferInstanceAs (Decidable (p y))
  | .node t₀ t₁ =>
    have := decSome p t₀
    have := decSome p t₁
    inferInstanceAs (Decidable (_ ∨ _))

instance decConst {β : Type} (p : β → Bool) (t : Tree β) : Decidable (Const p t) :=
  decidable_of_iff ((t.All fun y => p y = false) ∨ t.All fun y => p y = true)
    ⟨fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩), fun ⟨v, h⟩ => by cases v; exact .inl h; exact .inr h⟩

instance {α : Type} (F : α → Field) (i : α) (S : St) : Decidable (Shows F i S) := inferInstanceAs (Decidable (¬ _))

instance {α : Type} (F : α → Field) (a b : α) (S : St) : Decidable (Mutual F a b S) :=
  decidable_of_iff (Shows F a S ∧ Shows F b S ∧ (((F b).read S).All fun x => Shows F a x.2) ∧
      ((F a).read S).All fun x => Shows F b x.2)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.first, h.second, h.first_left, h.second_left⟩⟩

instance (f : Leaf c → Field) (a b : Leaf c) : Decidable (Partners f a b) := decSome _ _

/-- Each field of `D` has a partner, by evaluation. -/
theorem partners {f : Leaf c → Field} {D : List (Leaf c)}
    (h : ∀ a ∈ D, ((Leaf.all c).filter fun b => decide (a ≠ b ∧ Partners f a b)) ≠ []) :
    ∀ a ∈ D, ∃ b, a ≠ b ∧ Partners f a b := fun a ha =>
  let ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (h a ha)
  ⟨b, of_decide_eq_true (List.mem_filter.mp hb).2⟩

/-- The fields of `Row` by their numbers. -/
def by4 (f : Fin 4 → Field) (l : Leaf Row) : Field :=
  if l = x₁ then f 0 else if l = x₂ then f 1 else if l = x₃ then f 2 else f 3

/-- **Each field shows a coin of its own: 53 orders decide.** -/
theorem four_open : ∃ F : List (Order Row), F.length ≤ 53 ∧ ∀ e e' : Piece (Leaf Row),
    (∀ o ∈ F, SameOn (env (by4 shows)) e.tm e'.tm (order o.1 o.2)) → ∀ {t : Ty} (cl : Tm [.shared .bit, .shared Row] t),
      Agree (.letS (env (by4 shows)) (.letS e.tm cl)) (.letS (env (by4 shows)) (.letS e'.tm cl)) := by
  obtain ⟨F, hl, hF⟩ := saves (f := by4 shows) (c := Row) rfl (D := Leaf.all Row) (by decide) (partners (by decide +kernel))
  exact ⟨F, Nat.le_of_add_le_add_right hl, hF⟩

/-- The third field shows the coin 3. If it is `false`, the first two show coins of their own. Otherwise the first one has one
value, and the second one waits. -/
def mixedFields : Fin 4 → Field := four (.see 3 (shows 0) (.out true)) (.see 3 (shows 1) (.wait 1)) (shows 3) (.wait 2)

/-- **One value in one state and both in the other: 55 orders decide.** -/
theorem mixed : ∃ F : List (Order Row), F.length ≤ 55 ∧ ∀ e e' : Piece (Leaf Row),
    (∀ o ∈ F, SameOn (env (by4 mixedFields)) e.tm e'.tm (order o.1 o.2)) → ∀ {t : Ty} (cl : Tm [.shared .bit, .shared Row] t),
      Agree (.letS (env (by4 mixedFields)) (.letS e.tm cl)) (.letS (env (by4 mixedFields)) (.letS e'.tm cl)) := by
  obtain ⟨F, hl, hF⟩ := saves (f := by4 mixedFields) (c := Row) rfl (D := [x₁, x₂]) (by decide) (partners (by decide +kernel))
  exact ⟨F, Nat.le_of_add_le_add_right hl, hF⟩

/-! ## Controls -/

/-- **One field shows its coin, and the others wait: then the order for this field is needed.** Two pieces agree in all other
orders. The field `3` has no partner. -/
theorem alone : (∀ o ∈ every, w31.agrees o = false ↔ (∀ i ∈ [0, 1, 2], i ∈ o.1) ∧ o.2 = [3]) ∧
    ∀ b ∈ [0, 1, 2], ¬ Some (fun x => Mutual w31.field 3 b x.2) (reads w31.field ([0, 1, 2].filter (· ≠ b)) St.none) := by
  decide +kernel

/-- Two fields that show the same coin show both values, but not once the other one is known. -/
theorem same_coin : Shows (four (shows 0) (shows 0) (.wait 1) (.wait 2)) 0 St.none ∧
    ¬ Mutual (four (shows 0) (shows 0) (.wait 1) (.wait 2)) 0 1 St.none := by decide +kernel

end Cleap.Tests.REP86Last

/-! ## Each field in another state -/

namespace Cleap.Tests.REP86Last.Wide

open Cleap.Trace.Obs.Coins (Tree Piece)
open Cleap.Trace.Obs.Coins.LastTwo (Some Const)
open Cleap.Tests.REP47Groups (every)

attribute [-instance] Fin.instLinearOrderPackage

/-- A field as in step REP38, but with any number of coins. -/
inductive Field : Type where
  | out (b : Bool)
  | see (j : Nat) (f₀ f₁ : Field)

/-- The coins that are known, and those of them that show `true`, as the bits of two numbers. -/
abbrev St : Type := Nat × Nat

def Field.read : Field → St → Tree (Bool × St)
  | .out b, S => .leaf (b, S)
  | .see j f₀ f₁, S =>
    bif S.1.testBit j then bif S.2.testBit j then f₁.read S else f₀.read S
    else .node (f₀.read (S.1 ||| 2 ^ j, S.2)) (f₁.read (S.1 ||| 2 ^ j, S.2 ||| 2 ^ j))

def pieceRead (F : Fin 4 → Field) : Piece (Fin 4) → St → Tree (Bool × St)
  | .out b, S => .leaf (b, S)
  | .ask i e, S => ((F i).read S).bind fun x => pieceRead F e x.2
  | .toss e₀ e₁, S => .node (pieceRead F e₀ S) (pieceRead F e₁ S)

def reads (F : Fin 4 → Field) : List (Fin 4) → St → Tree (List Bool × St)
  | [], S => .leaf ([], S)
  | i :: g, S => ((F i).read S).bind fun x => (reads F g x.2).bind fun y => .leaf (x.1 :: y.1, y.2)

/-- What a client sees that asks for the fields `g`, the result, and the fields `t`. -/
def obs (F : Fin 4 → Field) (e : Piece (Fin 4)) (g t : List (Fin 4)) : Tree (List Bool) :=
  (reads F g (0, 0)).bind fun x => (pieceRead F e x.2).bind fun y => (reads F t y.2).bind fun z =>
    .leaf (x.1 ++ y.1 :: z.1)

/-- The coin `j`, whatever it shows. -/
def also (j : Nat) (f : Field) : Field := .see j f f
def shows (j : Nat) : Field := .see j (.out false) (.out true)
def differs (j : Nat) : Field := .see j (.out true) (.out false)

/-- The coins `1`, `2`, `3`, `4` in this order. The value is whether `2` and `4` differ. -/
def parity : Field := also 1 (.see 2 (also 3 (shows 4)) (also 3 (differs 4)))

/-- The field `2` hides the coin `0`, which says what the first two do. If it is `false`, the field `0` shows `parity`, and the
field `1` tosses the coins `4` and `1` and shows nothing. If it is `true`, the field `0` has one value, and the field `1` shows a
coin. The field `3` waits for a coin of its own. -/
def fields : Fin 4 → Field
  | 0 => .see 0 parity (.out true)
  | 1 => .see 0 (also 4 (also 1 (.out true))) (shows 1)
  | 2 => also 0 (.out true)
  | 3 => also 5 (.out true)

/-- Toss a coin, and ask for the field `1` and then `0`. -/
def tossFirst : Piece (Fin 4) := let e := .ask 1 (.ask 0 (.out true)); .ask 2 (.toss e e)
/-- Ask for the field `0`, toss a coin, and ask for the field `1`. -/
def askFirst : Piece (Fin 4) := let e := .ask 1 (.out true); .ask 2 (.ask 0 (.toss e e))

/-- The field `i` shows both values in this state. -/
def Shows (i : Fin 4) (S : St) : Prop := ¬ Const Prod.fst ((fields i).read S)

instance (i : Fin 4) (S : St) : Decidable (Shows i S) := inferInstanceAs (Decidable (¬ _))

/-- **Each field in another state isn't enough.** Once all others are known, the field `0` shows both values in some state, and
so does the field `1`. The two pieces agree if the client asks for both fields after the result. They differ exactly for those who
ask for `1` before the result and for `0` after it. So the last order for `0` can only be left out if another such
order is there. -/
theorem apart : Some (fun x => Shows 0 x.2) (reads fields [1, 2, 3] (0, 0)) ∧
    Some (fun x => Shows 1 x.2) (reads fields [0, 2, 3] (0, 0)) ∧
    ∀ o ∈ every, obs fields tossFirst o.1 o.2 = obs fields askFirst o.1 o.2 ↔ ¬ (1 ∈ o.1 ∧ 0 ∈ o.2) := by
  decide +kernel

end Cleap.Tests.REP86Last.Wide

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.bind_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.bind_bind
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.bind_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.bind_congr
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.all_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.all_of
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.all_leaf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.all_leaf
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.any' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.any
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Some.both' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Some.both
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Some.elim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Some.elim
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Some.imp_' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Some.imp_
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Const.left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Const.left
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.const_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.const_bind
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.fixed_some' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.fixed_some
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.fixed_up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.fixed_up
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.fixed_down' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.fixed_down
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.fixed_tosses' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.fixed_tosses
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.no_toss' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.no_toss
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Early.here' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Early.here
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Early.of_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Early.of_const
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Early.after' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Early.after
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.open_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.open_bind
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Early.of_bind' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Early.of_bind
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.results_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.results_inj
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.starts₁' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.starts₁
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.show₁_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.show₁_inj
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Ext.set' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Ext.set
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.read_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.read_ext
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.known_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.known_ext
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.read_known' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.read_known
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Known.ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Known.ext
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.reads_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.reads_known
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.later_ask' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.later_ask
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.later_skip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.later_skip
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.all_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.all_one
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.one_first' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.one_first
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.one_second' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.one_second
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.later_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.later_all
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.known_all' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.known_all
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.later_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.later_one
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.reads_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.reads_one
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.later_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.later_last
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Rest.after' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Rest.after
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Rest.symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Rest.symm
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.later_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.later_two
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.Mutual.symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.Mutual.symm
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.show₁_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.show₁_all
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.show₁_open' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.show₁_open
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.noteA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.noteA
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.noteB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.noteB
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.starts_a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.starts_a
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.starts_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.starts_b
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.early_a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.early_a
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.early_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.early_b
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.not_early_a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.not_early_a
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.not_early_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.not_early_b
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.no_toss₂' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.no_toss₂
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.form_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.form_inj
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.two_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.two_eq
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.last_of_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.last_of_one
/-- info: 'Cleap.Trace.Obs.Coins.LastTwo.both_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.Coins.LastTwo.both_last
/-- info: 'Cleap.Tests.REP86Last.mem_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.mem_last
/-- info: 'Cleap.Tests.REP86Last.mem_others' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.mem_others
/-- info: 'Cleap.Tests.REP86Last.last_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.last_inj
/-- info: 'Cleap.Tests.REP86Last.last_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.last_needed
/-- info: 'Cleap.Tests.REP86Last.pair_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.pair_facts
/-- info: 'Cleap.Tests.REP86Last.mem_minus' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.mem_minus
/-- info: 'Cleap.Tests.REP86Last.minus_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.minus_one
/-- info: 'Cleap.Tests.REP86Last.minus_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.minus_length
/-- info: 'Cleap.Tests.REP86Last.pair_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.pair_in
/-- info: 'Cleap.Tests.REP86Last.fewer_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.fewer_decide
/-- info: 'Cleap.Tests.REP86Last.saves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.saves
/-- info: 'Cleap.Tests.REP86Last.partners' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.partners
/-- info: 'Cleap.Tests.REP86Last.four_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.four_open
/-- info: 'Cleap.Tests.REP86Last.mixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.mixed
/-- info: 'Cleap.Tests.REP86Last.alone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.alone
/-- info: 'Cleap.Tests.REP86Last.same_coin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.same_coin
/-- info: 'Cleap.Tests.REP86Last.Wide.apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP86Last.Wide.apart
