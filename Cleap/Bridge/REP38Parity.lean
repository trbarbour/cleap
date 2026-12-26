import Cleap.Bridge.REP32Fields

/-!
# Cleap.Bridge.REP38Parity: every second length after the result needs no test (step REP38)

doc/TASK-LEAN-AFTER-654.md; doc/DESIGN.md D24, D33, Q22. An order asks for some fields `g`, the result, and more fields
`t`. Step REP32 left out the orders with one field after the result. The same argument leaves out more.

After the result either the environment is in one state in both programs, or a field `m` is known in both
(`one_known`, from `follow`). In the second case `m` can be put into a later order, or taken out of it, and nothing
changes (`Known.put`, `Known.take`). So an order whose length after the result is `k` follows from orders with the lengths
`k - 1` and `k + 1`.

* **`parity_iff`**: with `n` fields that aren't in `g`, the lengths `n - 1`, `n - 3`, … decide every client, together with
  the result alone. This holds for bits in any nesting.
* **`mixed`**: where four or more fields are left, the lengths one and two may also be mixed: for any two fields `a` and
  `m` one of the orders `a`; `a, m`; `m, a` is enough, beside those with three.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-! ## Two states after the result -/

/-- The fields `t` tell nothing apart from the maps `D` and `E`. -/
def At (d : Tm [] c) (P P' : ID → Option Nat) (D E : DecisionMap) (t : List (Leaf c)) : Prop :=
  ∀ r, LikeLog P P' (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r)

/-- The field `m` is known in both, with one value. -/
def Known (d : Tm [] c) (D E : DecisionMap) (m : Leaf c) : Prop :=
  ∃ v, Settled (copy d 0 []) m v D ∧ Settled (copy d 0 []) m v E

theorem putAt_inj {v w : Bool} : ∀ {n : Nat} {vs ws : List Bool}, putAt v n vs = putAt w n ws →
    (n ≤ vs.length → n ≤ ws.length → v = w) ∧ (v = w → vs = ws)
  | 0, _, _, h => ⟨fun _ _ => (List.cons.inj h).1, fun _ => (List.cons.inj h).2⟩
  | _ + 1, [], [], _ => ⟨fun h => (Nat.not_succ_le_zero _ h).elim, fun _ => rfl⟩
  | n + 1, [], y :: ys, h => by
    cases n <;> cases ys <;> exact nomatch (List.cons.inj h).2
  | n + 1, x :: xs, [], h => by
    cases n <;> cases xs <;> exact nomatch (List.cons.inj h).2
  | n + 1, x :: xs, y :: ys, h => by
    obtain ⟨hx, h⟩ := List.cons.inj h
    have ih := putAt_inj h
    exact ⟨fun h₁ h₂ => ih.1 (Nat.le_of_succ_le_succ h₁) (Nat.le_of_succ_le_succ h₂), fun hv => by rw [hx, ih.2 hv]⟩

theorem demands_length {a : Ty} {x : L a} : ∀ {g : List (Leaf a)} {D D' : DecisionMap} {ks r vs : List Bool},
    demands g x D ks = .ok vs D' r → vs.length = g.length
  | [], _, _, _, _, _, h => by cases h; rfl
  | l :: g, D, D', ks, r, vs, h => by
    change (demand l x D ks).bind _ = _ at h
    cases hr : demand l x D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok v D₁ r₁ =>
      rw [hr] at h
      change (demands g x D₁ r₁).bind _ = _ at h
      cases hr' : demands g x D₁ r₁ with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok ws D₂ r₂ =>
        rw [hr'] at h
        cases h
        exact congrArg (· + 1) (demands_length hr')

section State

variable {P P' : ID → Option Nat} {D E : DecisionMap} {m : Leaf c}

/-- **A field that is known in both can be put into an order.** -/
theorem Known.put (h : Known d D E m) {g t : List (Leaf c)} (hs : At d P P' D E (g ++ t)) :
    At d P P' D E (g ++ m :: t) := fun r =>
  let ⟨_, h₁, h₂⟩ := h
  like_skip h₁ h₂ (hs r)

/-- **It can be taken out of an order.** -/
theorem Known.take (h : Known d D E m) {g t : List (Leaf c)} (hs : At d P P' D E (g ++ m :: t)) :
    At d P P' D E (g ++ t) := fun r => by
  obtain ⟨v, h₁, h₂⟩ := h
  have T := hs r
  rw [demands_skip g t h₁, demands_skip g t h₂] at T
  revert T
  cases demands (g ++ t) (copy d 0 []) D r <;> cases demands (g ++ t) (copy d 0 []) E r <;> intro T <;>
    first | exact T.elim | exact T | exact ⟨T.1, (putAt_inj T.2.1).2 rfl, T.2.2⟩

/-- Two values of a field that both programs know are one value, if any order with it has a test. -/
theorem known_of (hT : TwoMap D) {v w : Bool} (h₁ : Settled (copy d 0 []) m v D) (h₂ : Settled (copy d 0 []) m w E)
    {s : List (Leaf c)} (hm : m ∈ s) (hs : At d P P' D E s) : Known d D E m := by
  obtain ⟨g, t, rfl⟩ := List.append_of_mem hm
  obtain ⟨n, W⟩ := demands_within (g ++ t) (copy d 0 []) (D := D) fun ks =>
    (env_local (E := D) hT (fun _ _ => rfl) (g ++ t) ks).left
  obtain ⟨q, vs, D', hq⟩ := W.run (demands_reading (g ++ t) (copy d 0 []))
  have T := hs q
  rw [demands_skip g t h₁, demands_skip g t h₂, hq] at T
  cases hq' : demands (g ++ t) (copy d 0 []) E q with
  | need i => rw [hq'] at T; exact T.elim
  | bad => rw [hq'] at T; exact T.elim
  | ok ws E' r' =>
    rw [hq'] at T
    have len : ∀ {vs : List Bool}, vs.length = (g ++ t).length → g.length ≤ vs.length := fun h => by
      rw [h, List.length_append]; exact Nat.le_add_right ..
    cases (putAt_inj T.2.1).1 (len (demands_length hq)) (len (demands_length hq'))
    exact ⟨v, h₁, h₂⟩

end State

/-- **After the result nothing more tells the programs apart, or a field is known in both.** This is what steps REP29 and
REP32 say of the runs: if the result agrees after `g`, and after `g` and any other field, then a later order `t` agrees
as soon as it does at all pairs of states in which a field that isn't in `g` is known. -/
theorem one_known {g t : List (Leaf c)} (h₀ : SameOn d e e' (order g []))
    (first : ∀ l, l ∉ g → SameOn d e e' (order (g ++ [l]) []))
    (known : ∀ {D E : DecisionMap} {m : Leaf c}, m ∉ g → TwoMap D → (∃ v, Settled (copy d 0 []) m v D) →
      (∃ v, Settled (copy d 0 []) m v E) →
      (∀ s, SameOn d e e' (order g s) → At d (placeOf (pack d e)) (placeOf (pack d e')) D E s) →
      At d (placeOf (pack d e)) (placeOf (pack d e')) D E t) : SameOn d e e' (order g t) := by
  have split : ∀ t : List (Leaf c), order g t = (g.map field ++ [res]) ++ t.map field := fun t => by
    rw [List.append_assoc]; rfl
  rw [split]
  refine extend (g := g.map field ++ [res]) (t := t.map field) (x := both d e) (x' := both d e') h₀
    fun {u vs D E} h₁ h₂ hlog r => ?_
  have aft : ∀ s, SameOn d e e' (order g s) → At d (placeOf (pack d e)) (placeOf (pack d e')) D E s := fun s hs r => by
    rw [split] at hs
    have := after (g := g.map field ++ [res]) (t := s.map field) (x := both d e) (x' := both d e') hs h₁ h₂ r
    rwa [both_env, both_env] at this
  -- The state after the fields `g`, and the run of each piece from there.
  have state : ∀ {e : Tm [.shared c] .bit} {D : DecisionMap} {ws : List Bool},
      demands (g.map field ++ [res]) (both d e) [] u = .ok ws D [] →
      ∃ D₀ s us y, demands g (copy d 0 []) [] u = .ok us D₀ s ∧ get d e D₀ s = .ok y D [] := by
    intro e D ws h
    rw [demands_append, both_env] at h
    cases hr : demands g (copy d 0 []) [] u with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok us D₀ s =>
      rw [hr] at h
      change (((get d e D₀ s).bind _).bind _) = _ at h
      cases hr' : get d e D₀ s with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok y D₁ s₁ =>
        rw [hr'] at h
        cases h
        exact ⟨D₀, s, us, y, rfl, hr'⟩
  obtain ⟨D₀, s, us, y, k, hy⟩ := state h₁
  obtain ⟨_, _, _, y', k', hy'⟩ := state h₂
  rw [k] at k'
  cases k'
  have hT := env_two k
  obtain ⟨⟨w, _, hw⟩, _, _⟩ := demands_ends g _ k
  have hw := hw []
  have from₀ : ∀ {t : List (Leaf (.pair c .bit))}, SameOn d e e' (g.map field ++ t) → ∀ r,
      LikeLog (placeOf (pack d e)) (placeOf (pack d e')) (demands t (both d e) D₀ r) (demands t (both d e') D₀ r) :=
    fun ht => after ht ((both_env ..).trans hw) ((both_env ..).trans hw)
  have G : ∀ m ∈ g, Done (ask d m) D₀ := fun m hm =>
    let ⟨v, hv⟩ := settled_of_ok k m hm
    ⟨v, hv D₀ (Ext.refl _)⟩
  have F := follow (g := g) s hT hT (fun _ _ => rfl) G (LikeLog.pace (pace_res (from₀ h₀)))
    (fun m hm => askGet_pace (LikeLog.pace (from₀ (t := [field m, res]) (by
      have := first m hm
      rwa [order, List.map_append, List.append_assoc] at this)))) hy hy'
  have twoD : TwoMap D := (piece_touches e hT (fun l hl => settled_of_ok k l hl) hy).1
  rw [both_env, both_env]
  rcases F with hDE | ⟨m, hm, ⟨v, kD⟩, ⟨w, kE⟩⟩
  · exact like_env env_place twoD hDE hlog t r
  · exact known hm twoD ⟨v, (demand_ends m _ (kD [])).settled⟩ ⟨w, (demand_ends m _ (kE [])).settled⟩ aft r

/-! ## Every second length -/

/-- **The orders that remain**: after the result nothing, or one field less than there are, or three less, and so on.
If only one field is left it is asked for too. -/
def chosen (c : Ty) : List (List (Leaf c) × List (Leaf c)) := (orders c).filter fun o =>
  decide (o.2.length = 0) || (decide ((rest o.1).length ≤ 1) || decide (((rest o.1).length - o.2.length) % 2 = 1))

/-- Some field that isn't in `g` or `s`. -/
theorem another {g s : List (Leaf c)} (h : s.length < (rest g).length) : ∃ b, b ∉ g ∧ b ∉ s := by
  cases hf : (rest g).filter fun b => !decide (b ∈ s) with
  | nil =>
    refine (Nat.not_le.mpr h (length_le_of_nodup ((nodup_all c).sublist List.filter_sublist) fun b hb => ?_)).elim
    refine Decidable.byContradiction fun hbs => ?_
    have : b ∈ (rest g).filter fun b => !decide (b ∈ s) :=
      List.mem_filter.mpr ⟨hb, by rw [decide_eq_false hbs]; rfl⟩
    rw [hf] at this
    cases this
  | cons b l =>
    have hb : b ∈ (rest g).filter fun b => !decide (b ∈ s) := hf ▸ List.mem_cons_self
    obtain ⟨hb, hs⟩ := List.mem_filter.mp hb
    refine ⟨b, mem_rest.mp hb, fun h => ?_⟩
    rw [decide_eq_true h] at hs
    cases hs

/-- An order that isn't one of those left out, with the fields before the result in any order. -/
theorem order_use {F : List (Leaf c) × List (Leaf c) → Prop} (h : ∀ o ∈ orders c, F o → SameOn d e e' (order o.1 o.2))
    {g t : List (Leaf c)} (ht : t.Nodup) (hr : ∀ l ∈ t, l ∉ g) (hl : t.length ≤ 1 ∨ t.length < (rest g).length)
    (hF : ∀ s, rest s = rest g → F (s, t)) : SameOn d e e' (order g t) := by
  let s := (Leaf.all c).filter fun l => decide (l ∈ g)
  have hs : ∀ l, l ∈ s ↔ l ∈ g := fun l =>
    ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2, fun h => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true h⟩⟩
  have e : rest s = rest g := List.filter_congr fun l _ => congrArg _ (decide_eq_decide.mpr (hs l))
  have mem : ∀ l ∈ t, l ∈ rest s := fun l hl => mem_rest.mpr fun h => hr l hl ((hs l).mp h)
  refine before (fun l => (hs l).mp) (fun l => (hs l).mpr) (h (s, t) ?_ (hF s e))
  refine List.mem_flatMap.mpr ⟨s, filter_parts _ _, List.mem_map.mpr ⟨t, List.mem_filter.mpr
    ⟨mem_seqs_of ht mem (length_le_of_nodup ht mem), ?_⟩, rfl⟩⟩
  rw [e]
  rcases hl with hl | hl
  · rw [decide_eq_true hl]; rfl
  · rw [decide_eq_true hl]; exact Bool.or_true _

theorem mem_orders {g t : List (Leaf c)} (h : (g, t) ∈ orders c) : t.Nodup ∧ (∀ l ∈ t, l ∉ g) ∧
    (t.length ≤ 1 ∨ t.length < (rest g).length) := by
  obtain ⟨g', _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t', ht, e⟩ := List.mem_map.mp h
  cases e
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp ht
  refine ⟨nodup_of_mem_seqs h₁, fun l hl => mem_rest.mp (of_mem_seqs h₁ l hl), ?_⟩
  rcases Bool.or_eq_true_iff.mp h₂ with h | h
  · exact .inl (of_decide_eq_true h)
  · exact .inr (of_decide_eq_true h)

theorem nodup_snoc {α : Type} {t : List α} {b : α} (ht : t.Nodup) (hb : b ∉ t) : (t ++ [b]).Nodup :=
  List.nodup_append.mpr ⟨ht, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, fun x hx y hy e => by
    cases List.mem_singleton.mp hy
    exact hb (e ▸ hx)⟩

/-- **They decide the orders of step REP29.** -/
theorem chosen_orders (h : ∀ o ∈ chosen c, SameOn d e e' (order o.1 o.2)) :
    ∀ o ∈ orders c, SameOn d e e' (order o.1 o.2) := by
  have use : ∀ {g t : List (Leaf c)}, t.Nodup → (∀ l ∈ t, l ∉ g) → t.length ≤ 1 ∨ t.length < (rest g).length →
      (t.length = 0 ∨ ((rest g).length - t.length) % 2 = 1) → SameOn d e e' (order g t) := fun {g t} ht hr hl hF =>
    order_use (F := fun o => o.2.length = 0 ∨ ((rest o.1).length - o.2.length) % 2 = 1)
      (fun o ho hF => h o (List.mem_filter.mpr ⟨ho, by
        rcases hF with hF | hF
        · rw [decide_eq_true hF]; rfl
        · rw [decide_eq_true hF, Bool.or_true, Bool.or_true]⟩)) ht hr hl fun s hs => by
      show _ ∨ ((rest s).length - _) % 2 = 1
      rw [hs]
      exact hF
  rintro ⟨g, t⟩ ho
  by_cases hf : (g, t) ∈ chosen c
  · exact h _ hf
  have hn : ¬ _ := fun hb => hf (List.mem_filter.mpr ⟨ho, hb⟩)
  rw [Bool.or_eq_true_iff, Bool.or_eq_true_iff, not_or, not_or, decide_eq_true_iff, decide_eq_true_iff,
    decide_eq_true_iff] at hn
  obtain ⟨ht, hr, hl⟩ := mem_orders ho
  obtain ⟨h₁, h₂, h₃⟩ := hn
  change ¬ t.length = 0 at h₁
  change ¬ (rest g).length ≤ 1 at h₂
  change ¬ ((rest g).length - t.length) % 2 = 1 at h₃
  have h₄ : t.length + 2 ≤ (rest g).length := by omega
  have none_ : ∀ g : List (Leaf c), SameOn d e e' (order g []) := fun g =>
    use .nil (fun _ h => (List.not_mem_nil h).elim) (.inl (Nat.zero_le _)) (.inl rfl)
  -- The order with one field more.
  have more : ∀ b, b ∉ g → b ∉ t → SameOn d e e' (order g (t ++ [b])) := fun b hb hbt =>
    use (nodup_snoc ht hbt) (fun l hl => by
      rcases List.mem_append.mp hl with hl | hl
      · exact hr l hl
      · cases List.mem_singleton.mp hl; exact hb)
      (.inr (by rw [List.length_append, List.length_singleton]; omega))
      (.inr (by rw [List.length_append, List.length_singleton]; omega))
  show SameOn d e e' (order g t)
  refine one_known (none_ g) (fun l _ => none_ _) fun {D E m} hm hT ⟨v, hv⟩ ⟨w, hw⟩ aft => ?_
  by_cases hmt : m ∈ t
  · obtain ⟨b, hb, hbt⟩ := another (g := g) (s := t) (by omega)
    have K := known_of hT hv hw (List.mem_append_left [b] hmt) (aft _ (more b hb hbt))
    obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hmt
    have sub : (t₁ ++ t₂).Sublist (t₁ ++ m :: t₂) := (List.sublist_cons_self m t₂).append_left t₁
    rw [List.length_append, List.length_cons] at h₃ h₄
    have h₅ : (t₁ ++ t₂).length = t₁.length + t₂.length := List.length_append
    exact K.put (aft _ (use (ht.sublist sub) (fun l hl => hr l (sub.subset hl)) (.inr (by omega)) (.inr (by omega))))
  · have T := aft _ (more m hm hmt)
    have := (known_of hT hv hw (List.mem_append_right t List.mem_cons_self) T).take T
    rwa [List.append_nil] at this

/-- **Every second length decides every client** that shares the result of a piece in this environment. -/
theorem parity_iff : (∀ o ∈ chosen c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  Iff.trans ⟨chosen_orders, fun h o ho => h o (List.mem_filter.mp ho).1⟩ fields_iff

/-! ## Mixed lengths -/

/-- **One or two fields after the result**, while four or more are left: the orders with three fields are enough, and for
any two fields `a` and `m` one order of three. -/
theorem mixed {g : List (Leaf c)} (h₄ : 4 ≤ (rest g).length) (h₀ : SameOn d e e' (order g []))
    (first : ∀ l, l ∉ g → SameOn d e e' (order (g ++ [l]) []))
    (three : ∀ {k l m : Leaf c}, k ∉ g → l ∉ g → m ∉ g → k ≠ l → k ≠ m → l ≠ m → SameOn d e e' (order g [k, l, m]))
    (hit : ∀ {a m : Leaf c}, a ∉ g → m ∉ g → a ≠ m →
      SameOn d e e' (order g [a]) ∨ SameOn d e e' (order g [a, m]) ∨ SameOn d e e' (order g [m, a])) :
    (∀ {a : Leaf c}, a ∉ g → SameOn d e e' (order g [a])) ∧
      ∀ {a b : Leaf c}, a ∉ g → b ∉ g → a ≠ b → SameOn d e e' (order g [a, b]) := by
  -- From two states in which `m` is known.
  have key : ∀ {D E : DecisionMap} {m : Leaf c}, m ∉ g → TwoMap D → (∃ v, Settled (copy d 0 []) m v D) →
      (∃ v, Settled (copy d 0 []) m v E) →
      (∀ s, SameOn d e e' (order g s) → At d (placeOf (pack d e)) (placeOf (pack d e')) D E s) →
      Known d D E m ∧ ∀ a, a ∉ g → At d (placeOf (pack d e)) (placeOf (pack d e')) D E [a] := by
    intro D E m hm hT ⟨v, hv⟩ ⟨w, hw⟩ aft
    obtain ⟨k, hk, hkm⟩ := another (g := g) (s := [m]) (Nat.lt_of_lt_of_le (Nat.lt_of_sub_eq_succ rfl) h₄)
    obtain ⟨l, hl, hlm⟩ := another (g := g) (s := [m, k]) (Nat.lt_of_lt_of_le (Nat.lt_of_sub_eq_succ rfl) h₄)
    have K := known_of hT hv hw List.mem_cons_self (aft _ (three hm hk hl
      (fun h => hkm (h ▸ List.mem_cons_self)) (fun h => hlm (h ▸ List.mem_cons_self))
      (fun h => hlm (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))))
    refine ⟨K, fun a ha => ?_⟩
    by_cases ham : a = m
    · subst ham
      exact K.put (g := []) (t := []) (aft _ h₀)
    rcases hit ha hm ham with h | h | h
    · exact aft _ h
    · exact K.take (g := [a]) (t := []) (aft _ h)
    · exact K.take (g := []) (t := [a]) (aft _ h)
  refine ⟨fun {a} ha => one_known h₀ first fun hm hT hv hw aft => (key hm hT hv hw aft).2 a ha,
    fun {a b} ha hb hab => one_known h₀ first fun {D E m} hm hT hv hw aft => ?_⟩
  obtain ⟨K, one⟩ := key hm hT hv hw aft
  by_cases hma : m = a
  · subst hma
    exact K.put (g := []) (t := [b]) (one b hb)
  by_cases hmb : m = b
  · subst hmb
    exact K.put (g := [a]) (t := []) (one a ha)
  exact K.take (g := []) (t := [a, b]) (aft _ (three hm ha hb hma hmb hab))

end Cleap.Trace.Obs.FieldsEnv
