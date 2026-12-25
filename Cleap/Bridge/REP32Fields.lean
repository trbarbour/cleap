import Cleap.Bridge.REP32Inside
library_module bridge

/-!
# Cleap.Bridge.REP32Fields: one field after the result needs no test (step REP32)

doc/TASK-LEAN-AFTER-625.md; doc/DESIGN.md D24, D33, Q22. Of the orders of step REP29 (`fields_iff`), those that ask for
some fields `g`, the result, and **one** field more follow from the others, if at least three fields aren't in `g`.

Two pieces run beside each other from one state of the environment (`follow`). As long as they wait for the same
choices of the environment, its state stays the same. Suppose they part, and one of them is inside the field `m`.

* **`pace_fix`** (the restriction): if the orders `m`, `y` are at one pace from two maps, they still are when both maps
  get the next decision that `y` makes. The order `m`, `y` may make this decision earlier, inside `m`, or later.
* **`parted`** (the average): where the pieces part, `y` costs the same in both, and `m`, `y` costs the same in both. In
  the piece inside `m` these are one number, so they are in the other. No weight is zero, so `m` is known after every
  run of the other piece too.

So after the result either the environment is in the same state in both programs, or one more field is known in both.
`one_left` draws the conclusion for the tests, and `fewer_iff` says which orders remain.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean
open PairEnv (Two)

section Follow

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit} {D E : DecisionMap} {i j : ID} {m : Leaf c}

/-- The field `m` of the environment. -/
abbrev ask (d : Tm [] c) (m : Leaf c) : DecisionMap → List Bool → Walk Bool := demand m (copy d 0 [])
/-- The result. -/
abbrev get (d : Tm [] c) (e : Tm [.shared c] .bit) : DecisionMap → List Bool → Walk Bool := demand .bit (piece d e)
/-- The field `m` and then the result. -/
def askGet (d : Tm [] c) (m : Leaf c) (e : Tm [.shared c] .bit) (D : DecisionMap) (ks : List Bool) : Walk Bool :=
  (ask d m D ks).bind fun _ => get d e

theorem twoMap_two (h : TwoMap D) : Two D := fun _ _ hi => two_look h hi

theorem ask_reading (d : Tm [] c) (m : Leaf c) : Reading (ask d m) := demand_reading ..
theorem get_reading (d : Tm [] c) (e : Tm [.shared c] .bit) : Reading (get d e) := demand_reading ..
theorem askGet_reading (d : Tm [] c) (m : Leaf c) (e : Tm [.shared c] .bit) : Reading (askGet d m e) :=
  .bind (ask_reading d m) fun _ => get_reading d e

theorem ask_within (hT : TwoMap D) : ∃ n, Within (ask d m) n D :=
  within_shape (ask_reading d m) (bitOf m (copy d 0 []) D) (demand_run m _ D) fun ks => ((inside_env m D hT).1 ks).not_bad

theorem get_within (hT : TwoMap D) : ∃ n, Within (get d e) n D :=
  within_shape (get_reading d e) (bitOf .bit (piece d e) D) (demand_run .bit _ D) fun ks =>
    ((piece_inside e hT).1 ks).not_bad

theorem askGet_within (hT : TwoMap D) : ∃ n, Within (askGet d m e) n D := by
  refine within_shape (askGet_reading d m e)
    ((bitOf m (copy d 0 []) D).bind fun _ D => bitOf .bit (piece d e) D) (fun ks => ?_) fun ks => ?_
  · rw [Shape.run_bind, ← demand_run]
    exact congrArg _ (funext fun _ => funext fun D => funext fun ks => demand_run ..)
  · exact (((inside_env m D hT).1 ks).bind fun _ D ks hT => (piece_inside e hT).1 ks).not_bad

/-- A field reads the environment only. -/
theorem ask_local (hT : TwoMap D) (h : LookOn (Env d) D E) : (Done (ask d m) D → Done (ask d m) E) ∧
    ∀ i, ask d m D [] = .need i → ask d m E [] = .need i ∧ Env d i := by
  have h := copy_local d 0 [] hT h m D E (PairEnv.beside_refl ..) []
  change Like _ _ (ask d m D []) (ask d m E []) at h
  refine ⟨fun ⟨y, hd⟩ => ?_, fun i hi => ?_⟩
  · rw [hd] at h
    cases hr : ask d m E [] with
    | need i => rw [hr] at h; exact h.elim
    | bad => rw [hr] at h; exact h.elim
    | ok y' E' r => exact .of_ok (ask_reading d m) hr
  · rw [hi] at h
    cases hr : ask d m E [] with
    | need j => rw [hr] at h; cases h.1; exact ⟨rfl, h.2⟩
    | bad => rw [hr] at h; exact h.elim
    | ok y' E' r => rw [hr] at h; exact h.elim

theorem askGet_known (h : Done (ask d m) D) (ks : List Bool) : askGet d m e D ks = get d e D ks := by
  obtain ⟨y, h⟩ := h
  unfold askGet
  rw [h]
  rfl

theorem askGet_done (h : Done (askGet d m e) D) : Done (ask d m) D ∧ Done (get d e) D := by
  obtain ⟨y, h⟩ := h
  have h := h []
  unfold askGet at h
  cases hr : ask d m D [] with
  | need i => rw [hr] at h; cases h
  | bad => rw [hr] at h; cases h
  | ok z D' r =>
    have hd := Done.of_ok (ask_reading d m) hr
    rw [(ask_reading d m).done hr (Ext.refl D)] at h
    exact ⟨hd, .of_ok (get_reading d e) h⟩

theorem askGet_need (h : ask d m D [] = .need i) : askGet d m e D [] = .need i := by
  unfold askGet
  rw [h]
  rfl

/-- Whether a choice is the environment's is decided. -/
theorem env_or (d : Tm [] c) : ∀ i : ID, Env d i ∨ ¬ Env d i
  | .arg _ _ => .inr fun ⟨_, _, h, _⟩ => nomatch h
  | .prog p => by
    have hp : p = p.reverse.reverse := (List.reverse_reverse (as := p)).symm
    cases hr : p.reverse with
    | nil =>
      rw [hr] at hp
      subst hp
      refine .inr fun ⟨q, k, h, _⟩ => ?_
      have := congrArg List.length (ID.prog.inj h)
      rw [List.length_append] at this
      exact nomatch this
    | cons k q =>
      rw [hr, List.reverse_cons] at hp
      subst hp
      by_cases hk : k < 0 + d.sites
      · exact .inl ⟨q.reverse, k, rfl, Nat.zero_le _, hk⟩
      · refine .inr fun ⟨q', k', h, _, hk'⟩ => hk ?_
        have := List.append_inj_right' (ID.prog.inj h) rfl
        cases this
        exact hk'

/-- The next choices of the two pieces: the same one of the environment, or both the pieces' own. -/
def Match (d : Tm [] c) (i j : ID) : Prop := i = j ∨ ¬ Env d i ∧ ¬ Env d j

/-- **The next decision of the result may be fixed.** The field `m` may ask for it before the result does; then it is a
choice of the environment, the same in both programs, and it has the same position in both runs. -/
theorem pace_fix : ∀ {n : Nat} {D E : DecisionMap}, Within (ask d m) n D → TwoMap D → TwoMap E → LookOn (Env d) D E →
    get d e D [] = .need i → get d e' E [] = .need j → Match d i j → Pace (askGet d m e) (askGet d m e') D E →
    ∀ k, Pace (askGet d m e) (askGet d m e') ((i, dec k) :: D) ((j, dec k) :: E) := by
  have known : ∀ {D E : DecisionMap}, Done (ask d m) D → TwoMap D → LookOn (Env d) D E → get d e D [] = .need i →
      get d e' E [] = .need j → Pace (askGet d m e) (askGet d m e') D E →
      ∀ k, Pace (askGet d m e) (askGet d m e') ((i, dec k) :: D) ((j, dec k) :: E) := fun {D E} hd hT hDE hi hj h => by
    have ri := (askGet_known (e := e) hd []).trans hi
    have rj := (askGet_known (e := e') ((ask_local hT hDE).1 hd) []).trans hj
    rcases h.cases (askGet_reading ..) (askGet_reading ..) with ⟨hd, _⟩ | ⟨i', j', hi', hj', h⟩
    · exact (hd.not_need ri).elim
    · cases ri.symm.trans hi'
      cases rj.symm.trans hj'
      exact h
  intro n
  induction n with
  | zero => exact fun hw hT _ hDE hi hj _ h => known hw hT hDE hi hj h
  | succ n ih =>
    intro D E hw hT hT' hDE hi hj hij h k
    rcases hw with hd | ⟨l, hl, hw⟩
    · exact known hd hT hDE hi hj h k
    obtain ⟨hl', hR⟩ := (ask_local hT hDE).2 l hl
    have rl := askGet_need (e := e) hl
    have rl' := askGet_need (e := e') hl'
    rcases h.cases (askGet_reading ..) (askGet_reading ..) with ⟨hd, _⟩ | ⟨i', j', hi', hj', h⟩
    · exact (hd.not_need rl).elim
    cases rl.symm.trans hi'
    cases rl'.symm.trans hj'
    by_cases hli : l = i
    · subst hli
      rcases hij with rfl | ⟨hn, _⟩
      · exact h k
      · exact (hn hR).elim
    · have hlj : l ≠ j := by
        rcases hij with rfl | ⟨_, hn⟩
        · exact hli
        · rintro rfl
          exact hn hR
      have iD := ((get_reading d e).step hi).1
      have jE := ((get_reading d e').step hj).1
      have lD := ((ask_reading d m).step hl).1
      have lE := ((ask_reading d m).step hl').1
      refine .of_need (askGet_reading ..) (askGet_reading ..)
        ((askGet_reading ..).later rl (Ext.cons iD _) ((Grows.lookup_cons_ne hli _ _).trans lD))
        ((askGet_reading ..).later rl' (Ext.cons jE _) ((Grows.lookup_cons_ne hlj _ _).trans lE)) fun b => ?_
      have := ih (hw b) (hT.cons l b) (hT'.cons l b) (hDE.cons _)
        ((get_reading d e).later hi (Ext.cons lD _) ((Grows.lookup_cons_ne (Ne.symm hli) _ _).trans iD))
        ((get_reading d e').later hj (Ext.cons lE _) ((Grows.lookup_cons_ne (Ne.symm hlj) _ _).trans jE)) hij (h b) k
      obtain ⟨n₁, w₁⟩ := askGet_within (d := d) (m := m) (e := e) ((hT.cons i k).cons l b)
      obtain ⟨n₂, w₂⟩ := askGet_within (d := d) (m := m) (e := e') ((hT'.cons l b).cons j k)
      exact ((Pace.look (askGet_reading ..) (lookup_swap hli _ _ D) w₁).trans this).trans
        (Pace.look (askGet_reading ..) (lookup_swap (Ne.symm hlj) _ _ E) w₂)

/-- **Where the pieces part**: if every run of one piece makes the field `m` known, so does every run of the other. The
average number of choices that `m` adds to the result is zero in one, so it is zero in the other. -/
theorem parted (hT : TwoMap D) (hT' : TwoMap E) (h : Pace (get d e) (get d e') D E)
    (hm : Pace (askGet d m e) (askGet d m e') D E)
    (hd : ∀ {u y D' r}, get d e D u = .ok y D' r → Done (ask d m) D') {u r : List Bool} {y : Bool} {E' : DecisionMap}
    (hu : get d e' E u = .ok y E' r) : Done (ask d m) E' := by
  obtain ⟨n₁, w₁⟩ := get_within (d := d) (e := e) hT
  obtain ⟨n₂, w₂⟩ := askGet_within (d := d) (m := m) (e := e) hT
  have w₁ := w₁.le (Nat.le_max_left n₁ n₂)
  have w₂ := w₂.le (Nat.le_max_right n₁ n₂)
  generalize max n₁ n₂ = n at w₁ w₂
  have w₁' := h.within (get_reading ..) (get_reading ..) w₁
  have w₂' := hm.within (askGet_reading ..) (askGet_reading ..) w₂
  -- In the first piece the field costs nothing after the result.
  have none_ : cost (askGet d m e) n D ≤ cost (get d e) n D := by
    refine (cost_le (askGet_reading ..) (get_reading ..) (twoMap_two hT) w₂ w₁ fun F hF hDF hG => ?_).1
    obtain ⟨z, hz⟩ := hG
    obtain ⟨w, D', hD', hw⟩ := (PairEnv.demand_traced .bit (piece d e)).follow hF hDF
      (fun ks => ((piece_inside e hT).1 ks).not_bad) (hz [])
    obtain ⟨x, hx⟩ := (hd (hw [])).mono (ask_reading d m) hD'
    exact ⟨z, fun ks => (askGet_known ⟨x, hx⟩ ks).trans (hz ks)⟩
  have some_ := cost_le (get_reading d e') (askGet_reading d m e') (twoMap_two hT') w₁' w₂' fun F _ _ hG =>
    (askGet_done hG).2
  refine (askGet_done (some_.2 (Nat.le_antisymm some_.1 ?_) hu)).1
  rw [← hm.cost (askGet_reading ..) (askGet_reading ..) n, ← h.cost (get_reading ..) (get_reading ..) n]
  exact none_

/-- **Two pieces beside each other**, from one state of the environment in which the fields `g` are known: after the
result it is in one state in both, or a field that isn't in `g` is known in both. -/
theorem follow {g : List (Leaf c)} : ∀ (u : List Bool) {D E : DecisionMap}, TwoMap D → TwoMap E →
    LookOn (Env d) D E → (∀ m ∈ g, Done (ask d m) D) → Pace (get d e) (get d e') D E →
    (∀ m, m ∉ g → Pace (askGet d m e) (askGet d m e') D E) →
    ∀ {y y' D' E'}, get d e D u = .ok y D' [] → get d e' E u = .ok y' E' [] →
      LookOn (Env d) D' E' ∨ ∃ m, m ∉ g ∧ Done (ask d m) D' ∧ Done (ask d m) E' := by
  intro u
  induction u with
  | nil =>
    intro D E _ _ hDE _ _ _ y y' D' E' h h'
    cases h.symm.trans ((get_reading d e).done h (Ext.refl D) [])
    cases h'.symm.trans ((get_reading d e').done h' (Ext.refl E) [])
    exact .inl hDE
  | cons k u ih =>
    intro D E hT hT' hDE hg hy hm y y' D' E' h h'
    rcases hy.cases (get_reading ..) (get_reading ..) with ⟨⟨z, hd⟩, _⟩ | ⟨i, j, hi, hj, hn⟩
    · rw [hd] at h; cases h
    have fresh : ∀ {D : DecisionMap} {i : ID} {m : Leaf c}, (∀ m ∈ g, Done (ask d m) D) → ask d m D [] = .need i →
        m ∉ g := fun hg h hm => (hg _ hm).not_need h
    have hg' : ∀ m ∈ g, Done (ask d m) E := fun m h => (ask_local hT hDE).1 (hg m h)
    have go : Match d i j → LookOn (Env d) D' E' ∨ ∃ m, m ∉ g ∧ Done (ask d m) D' ∧ Done (ask d m) E' := fun hij => by
      refine ih (hT.cons i k) (hT'.cons j k) ?_
        (fun m h => (hg m h).mono (ask_reading d m) (Ext.cons ((get_reading d e).step hi).1 _)) (hn k)
        (fun m h => ?_) (((get_reading d e).step hi).2 k u ▸ h) (((get_reading d e').step hj).2 k u ▸ h')
      · rcases hij with rfl | ⟨a, b⟩
        · exact hDE.cons _
        · intro l hl
          exact ((Grows.lookup_cons_ne (fun e => a (by cases e; exact hl)) _ _).trans (hDE l hl)).trans
            (Grows.lookup_cons_ne (fun e => b (by cases e; exact hl)) _ _).symm
      · obtain ⟨n, w⟩ := ask_within (d := d) (m := m) hT
        exact pace_fix w hT hT' hDE hi hj hij (hm m h) k
    by_cases hij : i = j
    · exact go (.inl hij)
    rcases env_or d i with a | a
    · obtain ⟨m, hmD, hd⟩ := (piece_inside e hT).2 i hi a
      have hmg := fresh hg hmD
      exact .inr ⟨m, hmg, hd h, parted hT hT' hy (hm m hmg) hd h'⟩
    rcases env_or d j with b | b
    · obtain ⟨m, hmE, hd⟩ := (piece_inside e' hT').2 j hj b
      have hmg := fresh hg' hmE
      exact .inr ⟨m, hmg, parted hT' hT hy.symm (hm m hmg).symm hd h, hd h'⟩
    exact go (.inr ⟨a, b⟩)

end Follow

/-! ## The tests -/

section Tests

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- Two demands lists that agree are at one pace. -/
theorem pace_res {P P' : ID → Option Nat} {D E : DecisionMap}
    (h : ∀ r, LikeLog P P' (demands [res] (both d e) D r) (demands [res] (both d e') E r)) :
    ∀ r, LikeLog P P' (get d e D r) (get d e' E r) := fun r => by
  have h := h r
  change LikeLog _ _ ((get d e D r).bind _) ((get d e' E r).bind _) at h
  revert h
  cases get d e D r <;> cases get d e' E r <;> intro h <;>
    first | exact h.elim | exact h | exact ⟨h.1, List.singleton_inj.mp h.2.1, h.2.2⟩

theorem LikeLog.pace {β : Type} {P P' : ID → Option Nat} {o o' : DecisionMap → List Bool → Walk β}
    {D E : DecisionMap} (h : ∀ r, LikeLog P P' (o D r) (o' E r)) : Pace o o' D E := fun r => by
  have h := h r
  revert h
  cases o D r <;> cases o' E r <;> intro h <;> first | exact h.elim | trivial | exact ⟨h.1, trivial⟩

theorem askGet_pace {m : Leaf c} {D E : DecisionMap}
    (h : Pace (demands [field m, res] (both d e)) (demands [field m, res] (both d e')) D E) :
    Pace (askGet d m e) (askGet d m e') D E := fun r => by
  have key : ∀ (e : Tm [.shared c] .bit) (D : DecisionMap), Like (fun i j => i = j) (fun _ _ _ _ => True)
      (askGet d m e D r) (demands [field m, res] (both d e) D r) ∨ demands [field m, res] (both d e) D r = .bad :=
    fun e D => by
      show Like _ _ ((ask d m D r).bind _) ((ask d m D r).bind _) ∨ (ask d m D r).bind _ = _
      cases ask d m D r with
      | need i => exact .inl rfl
      | bad => exact .inr rfl
      | ok v D₁ r₁ =>
        show Like _ _ (get d e D₁ r₁) (((get d e D₁ r₁).bind _).bind _) ∨ ((get d e D₁ r₁).bind _).bind _ = _
        cases get d e D₁ r₁ with
        | need i => exact .inl rfl
        | bad => exact .inr rfl
        | ok w D₂ r₂ => exact .inl ⟨rfl, trivial⟩
  have h := h r
  rcases key e D with k | k
  · rcases key e' E with k' | k'
    · revert h k k'
      cases askGet d m e D r <;> cases demands [field m, res] (both d e) D r <;> cases askGet d m e' E r <;>
        cases demands [field m, res] (both d e') E r <;> intro h k k' <;>
        first | exact h.elim | exact k.elim | exact k'.elim | trivial | exact ⟨(k.1.trans h.1).trans k'.1.symm, trivial⟩
    · exact (h.right k').elim
  · exact (h.left k).elim

/-- **One field after the result needs no test of its own**, if there is one for the result, for each other field before
it, and for the field with each other one after it, and at least two others are left. -/
theorem one_left {g : List (Leaf c)} {a b : Leaf c} (hab : a ≠ b) (h₀ : SameOn d e e' (order g []))
    (first : ∀ l, l ∉ g → SameOn d e e' (order (g ++ [l]) []))
    (two : ∀ l, l ∉ g → l ≠ a → SameOn d e e' (order g [l, a])) (hb : SameOn d e e' (order g [a, b])) :
    SameOn d e e' (order g [a]) := by
  have split : ∀ t : List (Leaf c), order g t = (g.map field ++ [res]) ++ t.map field := fun t => by
    rw [List.append_assoc]; rfl
  rw [split]
  refine extend (g := g.map field ++ [res]) (t := [field a]) (x := both d e) (x' := both d e') h₀
    fun {u vs D E} h₁ h₂ hlog r => ?_
  have aft : ∀ t, SameOn d e e' (order g t) → ∀ r, LikeLog (placeOf (pack d e)) (placeOf (pack d e'))
      (demands t (copy d 0 []) D r) (demands t (copy d 0 []) E r) := fun t ht r => by
    rw [split] at ht
    have := after (g := g.map field ++ [res]) (t := t.map field) (x := both d e) (x' := both d e') ht h₁ h₂ r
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
  rw [show ([field a] : List (Leaf (.pair c .bit))) = [a].map field from rfl, both_env, both_env]
  rcases F with hDE | ⟨m, hm, ⟨v, kD⟩, ⟨w', kE⟩⟩
  · exact like_env env_place twoD hDE hlog [a] r
  by_cases hma : m = a
  · -- The field itself is known. Its value is in the test with one more field.
    subst hma
    obtain ⟨n, w⟩ := ask_within (d := d) (m := b) twoD
    obtain ⟨q, z, D', hq⟩ := w.run (ask_reading d b)
    have T := aft [m, b] hb q
    change LikeLog _ _ ((ask d m D q).bind _) ((ask d m E q).bind _) at T
    rw [kD, kE] at T
    change LikeLog _ _ (((demands [b] (copy d 0 []) D q)).bind _) (((demands [b] (copy d 0 []) E q)).bind _) at T
    change LikeLog _ _ ((((ask d b D q).bind _)).bind _) ((((ask d b E q).bind _)).bind _) at T
    rw [hq] at T
    show LikeLog _ _ ((ask d m D r).bind _) ((ask d m E r).bind _)
    rw [kD, kE]
    cases hq' : ask d b E q with
    | need i => rw [hq'] at T; exact T.elim
    | bad => rw [hq'] at T; exact T.elim
    | ok z' E' s' =>
      rw [hq'] at T
      have hv : v = w' := (List.cons.inj T.2.1).1
      exact ⟨rfl, by rw [hv], hlog⟩
  · -- Another field is known: it can be left out.
    have T := aft [m, a] (two m hm hma) r
    change LikeLog _ _ ((ask d m D r).bind _) ((ask d m E r).bind _) at T
    rw [kD, kE] at T
    change LikeLog _ _ ((demands [a] (copy d 0 []) D r).bind _) ((demands [a] (copy d 0 []) E r).bind _) at T
    revert T
    cases demands [a] (copy d 0 []) D r <;> cases demands [a] (copy d 0 []) E r <;> intro T <;>
      first | exact T.elim | exact T | exact ⟨T.1, (List.cons.inj T.2.1).2, T.2.2⟩

end Tests

/-! ## The orders that remain -/

section Main

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

theorem of_mem_seqs {α : Type} [DecidableEq α] {xs : List α} : ∀ {n : Nat} {l : List α}, l ∈ seqs xs n → ∀ x ∈ l, x ∈ xs
  | 0, _, h, x, hx => by cases List.mem_singleton.mp h; cases hx
  | n + 1, _, h, x, hx => by
    rcases List.mem_cons.mp h with rfl | h
    · cases hx
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact of_mem_seqs (List.mem_filter.mp hl).1 x hx

theorem nodup_all : ∀ a : Ty, (Leaf.all a).Nodup
  | .bit => List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  | .pair a b => by
    refine List.nodup_append.mpr ⟨List.pairwise_map.mpr ((nodup_all a).imp fun h e => h (by cases e; rfl)),
      List.pairwise_map.mpr ((nodup_all b).imp fun h e => h (by cases e; rfl)), fun x hx y hy e => ?_⟩
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
    cases e

/-- **The orders without those that `one_left` gives**: with exactly one field after the result while three or more
aren't before it. -/
def fewer (c : Ty) : List (List (Leaf c) × List (Leaf c)) :=
  (orders c).filter fun o => !decide (o.2.length = 1) || decide ((rest o.1).length ≤ 2)

/-- An order that isn't one of those, with the fields before the result in any order. -/
theorem fewer_use (h : ∀ o ∈ fewer c, SameOn d e e' (order o.1 o.2)) {g t : List (Leaf c)} (ht : t.Nodup)
    (hr : ∀ l ∈ t, l ∉ g) (h₁ : t.length ≠ 1) (h₂ : t = [] ∨ t.length < (rest g).length) :
    SameOn d e e' (order g t) := by
  let s := (Leaf.all c).filter fun l => decide (l ∈ g)
  have hs : ∀ l, l ∈ s ↔ l ∈ g := fun l =>
    ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2, fun h => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true h⟩⟩
  have e : rest s = rest g := List.filter_congr fun l _ => congrArg _ (decide_eq_decide.mpr (hs l))
  have mem : ∀ l ∈ t, l ∈ rest s := fun l hl => mem_rest.mpr fun h => hr l hl ((hs l).mp h)
  refine before (fun l => (hs l).mp) (fun l => (hs l).mpr) (h (s, t) (List.mem_filter.mpr ⟨?_, ?_⟩))
  · refine List.mem_flatMap.mpr ⟨s, filter_parts _ _, List.mem_map.mpr ⟨t, List.mem_filter.mpr
      ⟨mem_seqs_of ht mem (length_le_of_nodup ht mem), ?_⟩, rfl⟩⟩
    rw [e]
    rcases h₂ with rfl | h₂
    · rfl
    · rw [decide_eq_true h₂]; exact Bool.or_true _
  · show (!decide (t.length = 1) || _) = true
    rw [decide_eq_false h₁]
    rfl

/-- **They decide the orders of step REP29.** -/
theorem fewer_orders (h : ∀ o ∈ fewer c, SameOn d e e' (order o.1 o.2)) :
    ∀ o ∈ orders c, SameOn d e e' (order o.1 o.2) := by
  rintro ⟨g, t⟩ ho
  by_cases hf : (g, t) ∈ fewer c
  · exact h _ hf
  have hn : ¬ ((!decide (t.length = 1) || decide ((rest g).length ≤ 2)) = true) := fun hb =>
    hf (List.mem_filter.mpr ⟨ho, hb⟩)
  rw [Bool.or_eq_true_iff, not_or, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff] at hn
  obtain ⟨h₁, h₂⟩ := hn
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (Decidable.not_not.mp h₁)
  have h₂ := Nat.lt_of_not_le h₂
  -- The field after the result isn't one of those before it.
  have ha : a ∉ g := by
    obtain ⟨g', _, ho⟩ := List.mem_flatMap.mp ho
    obtain ⟨t', ht', e⟩ := List.mem_map.mp ho
    cases e
    exact mem_rest.mp (of_mem_seqs (List.mem_filter.mp ht').1 a List.mem_cons_self)
  -- There is another.
  have hb : ∃ b ∈ rest g, b ≠ a := by
    have nd : (rest g).Nodup := (nodup_all c).sublist List.filter_sublist
    match hr : rest g, nd, h₂ with
    | x :: y :: _, nd, _ =>
      by_cases hx : x = a
      · exact ⟨y, .tail _ (.head _), fun hy => (List.nodup_cons.mp nd).1 (by rw [hx, ← hy]; exact .head _)⟩
      · exact ⟨x, .head _, hx⟩
  obtain ⟨b, hb, hba⟩ := hb
  have pair : ∀ {l m : Leaf c}, l ∉ g → m ∉ g → l ≠ m → SameOn d e e' (order g [l, m]) := fun hl hm hlm =>
    fewer_use h (List.nodup_cons.mpr ⟨fun h => hlm (List.mem_singleton.mp h), List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl
        · cases List.mem_singleton.mp hx; exact hm) (fun h => nomatch h) (.inr h₂)
  have none_ : ∀ g : List (Leaf c), SameOn d e e' (order g []) := fun g =>
    fewer_use h .nil (fun _ h => (List.not_mem_nil h).elim) (fun h => nomatch h) (.inl rfl)
  exact one_left (Ne.symm hba) (none_ g) (fun l _ => none_ _) (fun l hl hla => pair hl ha hla)
    (pair ha (mem_rest.mp hb) (Ne.symm hba))

/-- **The orders that remain decide every client** that shares the result of a piece in this environment. -/
theorem fewer_iff : (∀ o ∈ fewer c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  Iff.trans ⟨fewer_orders, fun h o ho => h o (List.mem_filter.mp ho).1⟩ fields_iff

end Main

end Cleap.Trace.Obs.FieldsEnv
