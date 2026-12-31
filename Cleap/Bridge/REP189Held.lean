import Cleap.Bridge.REP189Balance

/-!
# Cleap.Bridge.REP189Held: trees of one piece that can't be balanced (step REP189)

Brief REP189 of the work packages after #1508 (#1570); doc/DESIGN.md D24, D33, Q22. A tree that goes on where the other
piece ends has to be that of one piece behind a part `t` of `x₂` (`Held`, step REP164). So on each way through it one
passes a run in `t`, then the choices of the piece, and then what the run leaves. This fixes the length of the first
and of the last way, which `Balanced` fixes too.

* `Single q t`: one run in `t` waits, and it leaves `q`. **`Balanced.rim`**: then `q` and the whole tree have a first
  way of the same length, and a last one.
* `own_rim`, **`common_rim`**: the length of these ways in the tree of one piece.
* **`edge_unbalanced`**: if one run of `x₂` waits and it is the first or the last one of `t`, the tree isn't balanced.
* **`alone_unbalanced`**: nor is it if `t` is a single run, whichever.
* **`env_balanced`**: balanced trees of an environment. `Edged`, **`held_unbalanced`**,
  `shallow_unbalanced`: the results for them.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {κ : Type} {ω : Wt}

/-! ## One run that waits -/

/-- No end waits. -/
def Still {β : Type} (t : Tr (Tr β)) : Prop := ∀ u ∈ leafs t, ¬ 2 ≤ u.size
instance {β : Type} (t : Tr (Tr β)) : Decidable (Still t) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- One end waits, and it shows `q`. -/
def Single (q : Tr κ) : Tr (Tr κ) → Prop
  | .leaf u => u = q
  | .node _ l r => Single q l ∧ Still r ∨ Still l ∧ Single q r

instance decSingle [DecidableEq κ] : ∀ (q : Tr κ) (t : Tr (Tr κ)), Decidable (Single q t)
  | _, .leaf _ => inferInstanceAs (Decidable (_ = _))
  | q, .node _ l r => have := decSingle q l; have := decSingle q r; inferInstanceAs (Decidable (_ ∨ _))

section Count

variable {q : Tr κ} {X D : Tr (Tr κ)}

theorem Still.marked [DecidableEq κ] (h : Still X) (w : 2 ≤ q.size) : marked ω q X = 0 :=
  wsum_zero fun u hu => ite_eq_right fun e => h u (mem_leafs hu) (by rw [e]; exact w)

theorem Still.waits (h : Still X) : waits ω X = 0 := wsum_zero fun u hu => by
  obtain ⟨y, rfl⟩ := leaf_of_size (Nat.le_of_not_lt (h u (mem_leafs hu)))
  rfl

theorem Single.only : ∀ {X : Tr (Tr κ)}, Single q X → ∀ u, X.Mem u → 2 ≤ u.size → u = q
  | .leaf _, h, _, m, _ => Eq.trans m h
  | .node _ _ _, h, u, m, w => by
    rcases h with ⟨h, n⟩ | ⟨n, h⟩ <;> rcases m with m | m
    · exact h.only u m w
    · exact (n u (mem_leafs m) w).elim
    · exact (n u (mem_leafs m) w).elim
    · exact h.only u m w

variable [DecidableEq κ]

theorem Single.waits (w : 2 ≤ q.size) : ∀ {X : Tr (Tr κ)}, Single q X → waits ω X = marked ω q X * (wsize ω q - 1)
  | .leaf u, h => by
    obtain rfl : u = q := h
    show wsize ω u - 1 = (if u = u then 1 else 0) * _
    rw [ite_eq_left rfl, Nat.one_mul]
  | .node p l r, h => by
    show ω p false * Nine.waits ω l + ω p true * Nine.waits ω r =
      (ω p false * Nine.marked ω q l + ω p true * Nine.marked ω q r) * _
    rcases h with ⟨h, n⟩ | ⟨n, h⟩
    · rw [n.waits, n.marked w, h.waits w, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.mul_assoc]
    · rw [n.waits, n.marked w, h.waits w, Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.mul_assoc]

/-- The weight of this end is one power of each weight. -/
theorem Single.power (w : 2 ≤ q.size) (b : Bool) : ∀ {X : Tr (Tr κ)}, Single q X → ∃ i j, ∀ x M, 1 ≤ x → 1 ≤ M →
    marked (heavy (tilt b x M)) q X = x ^ i * M ^ j
  | .leaf u, h => ⟨0, 0, fun _ _ _ _ => ite_eq_left h⟩
  | .node o l r, h => by
    have go : (Single q (cond b l r) ∧ Still (cond b r l)) ∨ (Still (cond b l r) ∧ Single q (cond b r l)) := by
      cases b
      · exact h.elim (fun h => .inr h.symm) fun h => .inl h.symm
      · exact h
    have sub : ∀ t, t = l ∨ t = r → Single q t → ∃ i j, ∀ x M, 1 ≤ x → 1 ≤ M →
        marked (heavy (tilt b x M)) q t = x ^ i * M ^ j := fun t e g => by
      rcases e with rfl | rfl <;> exact Single.power w b g
    rcases go with ⟨h, n⟩ | ⟨n, h⟩
    · obtain ⟨i, j, e⟩ := sub _ (by cases b <;> simp) h
      refine ⟨i + 1, j, fun x M hx hM => (tilt_node hx hM _ o l r).trans ?_⟩
      show x * marked _ q _ + M * marked _ q _ = _
      rw [e x M hx hM, n.marked w, Nat.mul_zero, Nat.add_zero, Nat.pow_succ', Nat.mul_assoc]
    · obtain ⟨i, j, e⟩ := sub _ (by cases b <;> simp) h
      refine ⟨i, j + 1, fun x M hx hM => (tilt_node hx hM _ o l r).trans ?_⟩
      show x * marked _ q _ + M * marked _ q _ = _
      rw [e x M hx hM, n.marked w, Nat.mul_zero, Nat.zero_add, Nat.pow_succ', Nat.mul_left_comm]

/-- **The ends that show `q` have a lowest power of `M`**, and its factor is a polynomial in the other weight. -/
theorem marked_lowest (b : Bool) (q : Tr κ) : ∀ D : Tr (Tr κ),
    (∀ x M, 1 ≤ x → 1 ≤ M → marked (heavy (tilt b x M)) q D = 0) ∨
      ∃ m P, 1 ≤ ev P 1 ∧ ∀ x, 1 ≤ x → Starts m (ev P x) fun M => marked (heavy (tilt b x M)) q D
  | .leaf u => by
    by_cases e : u = q
    · exact .inr ⟨0, [1], Nat.le_refl 1, fun x _ => (Starts.const (ev [1] x)).congr fun M _ => ite_eq_left e⟩
    · exact .inl fun _ _ _ _ => ite_eq_right e
  | .node o l r => by
    have sub : ∀ t, t = l ∨ t = r → (∀ x M, 1 ≤ x → 1 ≤ M → marked (heavy (tilt b x M)) q t = 0) ∨
        ∃ m P, 1 ≤ ev P 1 ∧ ∀ x, 1 ≤ x → Starts m (ev P x) fun M => marked (heavy (tilt b x M)) q t := fun t e => by
      rcases e with rfl | rfl <;> exact marked_lowest b q _
    have node : ∀ x M, 1 ≤ x → 1 ≤ M → marked (heavy (tilt b x M)) q (.node o l r) =
        x * marked (heavy (tilt b x M)) q (cond b l r) + M ^ 1 * marked (heavy (tilt b x M)) q (cond b r l) :=
      fun x M hx hM => by rw [Nat.pow_one]; exact tilt_node hx hM _ o l r
    have up : ∀ {P : Pol} {x m : Nat} {F : Nat → Nat}, Starts m (ev P x) F →
        Starts m (ev (0 :: P) x) fun M => x * F M := fun {P x m F} h => by
      have := (Starts.const x).mul h
      rw [Nat.zero_add] at this
      show Starts m (0 + x * ev P x) _
      rw [Nat.zero_add]; exact this
    have on : ∀ {P : Pol} {x m : Nat} {F : Nat → Nat}, Starts m (ev P x) F →
        Starts (m + 1) (ev P x) fun M => M ^ 1 * F M := fun {P x m F} h => by
      have := (Starts.power 1).mul h
      rw [Nat.one_mul, Nat.add_comm] at this
      exact this
    have pos : ∀ {P : Pol}, 1 ≤ ev P 1 → 1 ≤ ev (0 :: P) 1 := fun {P} h => by
      show 1 ≤ 0 + 1 * ev P 1
      omega
    rcases sub (cond b l r) (by cases b <;> simp) with z | ⟨m, P, i, h⟩ <;>
      rcases sub (cond b r l) (by cases b <;> simp) with z' | ⟨n, Q, j, h'⟩
    · exact .inl fun x M hx hM => by rw [node x M hx hM, z x M hx hM, z' x M hx hM, Nat.mul_zero, Nat.mul_zero]
    · exact .inr ⟨n + 1, Q, j, fun x hx => (on (h' x hx)).congr fun M hM => by
        rw [node x M hx hM, z x M hx hM, Nat.mul_zero, Nat.zero_add]⟩
    · exact .inr ⟨m, 0 :: P, pos i, fun x hx => (up (h x hx)).congr fun M hM => by
        rw [node x M hx hM, z' x M hx hM, Nat.mul_zero, Nat.add_zero]⟩
    · rcases Nat.lt_trichotomy m (n + 1) with c | rfl | c
      · exact .inr ⟨m, 0 :: P, pos i, fun x hx => ((up (h x hx)).add ((on (h' x hx)).up c)).congr fun M hM =>
          node x M hx hM⟩
      · exact .inr ⟨n + 1, add (0 :: P) Q, by rw [ev_add]; exact Nat.le_trans j (Nat.le_add_left ..), fun x hx => by
          rw [ev_add]
          exact ((up (h x hx)).add (on (h' x hx))).congr fun M hM => node x M hx hM⟩
      · refine .inr ⟨n + 1, Q, j, fun x hx => ?_⟩
        have s := ((up (h x hx)).up c).add (on (h' x hx))
        rw [Nat.zero_add] at s
        exact s.congr fun M hM => node x M hx hM

/-- With one run that waits, the square is one of the ends that show `q`. -/
theorem Balanced.square (h : Balanced X D) (two : 2 ≤ D.size) (w : 2 ≤ q.size) (s : Single q X) (p : Nat × Nat)
    (one : 1 ≤ marked (heavy p) q X) : marked (heavy p) q X * (wsize (heavy p) (X.bind id) - 1) =
      marked (heavy p) q D * marked (heavy p) q D * (wsize (heavy p) q - 1) := by
  have e := h.sums p
  have f := h.even q w p
  have g := balance_square h p
  have n := Nat.le_trans two (sum_le_wsum (f := fun _ => 1) (heavy_counts p) D)
  have t := Nat.le_trans w (sum_le_wsum (f := fun _ => 1) (heavy_counts p) q)
  change 2 ≤ wsize _ D at n
  change 2 ≤ wsize _ q at t
  rw [s.waits w] at e g
  generalize marked (heavy p) q X = k at *
  generalize marked (heavy p) q D = c at *
  generalize er : wsize (heavy p) q - 1 = r at *
  have pos := Nat.mul_le_mul one (show 1 ≤ wsize (heavy p) D - 1 by omega)
  rw [f] at pos
  have nz : 0 < wsize (heavy p) X - wsize (heavy p) D := Nat.pos_of_ne_zero fun z => by
    rw [z, Nat.mul_zero] at pos; omega
  have u : waits (heavy p) D = c * r := Nat.eq_of_mul_eq_mul_right nz (by
    rw [← e, Nat.mul_right_comm, f, Nat.mul_right_comm])
  rw [u, Nat.mul_right_comm, Nat.mul_mul_mul_comm, ← Nat.mul_assoc] at g
  exact Nat.eq_of_mul_eq_mul_right (show 0 < r by omega) g

/-- **Then `q` and the whole tree have a first way of the same length**, and a last one. -/
theorem Balanced.rim (h : Balanced X D) (two : 2 ≤ D.size) (w : 2 ≤ q.size) (s : Single q X) (b : Bool) :
    rim b q = rim b (X.bind id) := by
  obtain ⟨i, j, k⟩ := s.power w b
  have sq : ∀ x M, 1 ≤ x → 1 ≤ M → _ := fun x M hx hM => h.square two w s (tilt b x M) (by
    rw [k x M hx hM]
    exact Nat.mul_le_mul (Nat.pow_pos hx) (Nat.pow_pos hM))
  have whole : 1 ≤ Nine.rim b (X.bind id) := by
    have e := (size_rim b (Nat.le_succ 1) (X.bind id)).uniq
      ((size_rim b (Nat.le_succ 1) (D.bind id)).congr fun M _ => h.same _)
    have r : 1 ≤ Nine.rim b (D.bind id) := by
      match D, two with
      | .leaf _, two => exact absurd two (Nat.lt_irrefl 1)
      | .node _ _ _, _ => exact Nat.succ_pos _
    rw [two_inj e]
    exact r
  rcases marked_lowest b q D with z | ⟨m, P, nz, hP⟩
  · have e := sq 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
    have t := Nat.le_trans two (sum_le_wsum (f := fun _ => 1) (heavy_counts (tilt b 1 1)) D)
    have f := h.even q w (tilt b 1 1)
    rw [z 1 1 (Nat.le_refl 1) (Nat.le_refl 1), k 1 1 (Nat.le_refl 1) (Nat.le_refl 1), Nat.one_pow, Nat.one_pow,
      Nat.zero_mul] at f
    change 2 ≤ wsize _ D at t
    omega
  refine square_powers (P := P) (i := i) (rim_node b w) whole nz fun x hx => ?_
  have a := Nat.pow_pos (n := Nine.rim b q) hx
  have c := Nat.pow_pos (n := Nine.rim b (X.bind id)) hx
  by_cases one : x = 1
  · subst one
    simp only [Nat.one_pow, Nat.mul_one]
    exact Nat.add_comm ..
  have pp := ((hP x hx).mul (hP x hx)).mul (open_rim b hx q)
  have kk := ((Starts.const (x ^ i)).mul (Starts.power j)).mul (open_rim b hx (X.bind id))
  have large : ∀ {n}, 1 ≤ n → 1 ≤ x ^ n - 1 := fun {n} l => by
    have := Nat.pow_le_pow_right hx l
    rw [Nat.pow_one] at this
    omega
  have pos : 1 ≤ ev P x := by
    have := (hP x hx)
    rcases Nat.eq_zero_or_pos (ev P x) with z | z
    · have mono : ∀ P : Pol, ev P 1 ≤ ev P x := fun P => by
        induction P with
        | nil => exact Nat.le_refl 0
        | cons a P ih => exact Nat.add_le_add_left (Nat.mul_le_mul hx ih) a
      exact Nat.le_trans nz (mono P)
    · exact z
  have e := (pp.same (kk.congr fun M hM => by rw [← sq x M hx hM, k x M hx hM])
    (Nat.mul_le_mul (Nat.mul_le_mul pos pos) (large (rim_node b w)))
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_pos hx) (Nat.le_refl 1)) (large whole))).2
  rw [Nat.mul_one, Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at e
  have a' := Nat.mul_le_mul_left (ev P x * ev P x) a
  have c' := Nat.mul_le_mul_left (x ^ i) c
  omega

end Count

/-! ## The tree of one piece -/

section Own

variable {S : Type} {W : World S} {s : S} {b : Bool} {q : Tr (Bool × Bool)} {M : Tr Unit}

/-- The end of the way that never takes the side `b`. -/
def tip {β : Type} (b : Bool) : Tr β → β
  | .leaf y => y
  | .node _ l r => cond b (tip b l) (tip b r)

theorem tip_mem {β : Type} (b : Bool) : ∀ t : Tr β, t.Mem (tip b t)
  | .leaf _ => rfl
  | .node _ l r => by
    cases b
    · exact .inr (tip_mem false r)
    · exact .inl (tip_mem true l)

theorem bare_rim (b : Bool) : ∀ {D : Tr (Tr (Bool × Bool))} {f : Tr Unit}, bare D = some f →
    rim b (D.bind id) = rim b f ∧ Still D
  | .leaf (.leaf _), _, e => by
    cases e
    exact ⟨rfl, fun u hu => by cases List.mem_singleton.mp hu; exact Nat.lt_irrefl 1⟩
  | .node p l r, f, e => by
    obtain ⟨a, ha, e⟩ := Option.bind_eq_some_iff.mp (show (bare l).bind _ = _ from e)
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp e
    have ⟨x, n⟩ := bare_rim b ha
    have ⟨y, n'⟩ := bare_rim b hc
    refine ⟨?_, fun u hu => (List.mem_append.mp hu).elim (n u) (n' u)⟩
    cases b
    · exact congrArg (· + 1) y
    · exact congrArg (· + 1) x

theorem strip_rim {β : Type} (b : Bool) : ∀ {q : Tr β} {f : Tr Unit}, M ∈ strip q f → rim b f = rim b M + rim b q
  | .leaf _, _, h => by cases List.mem_singleton.mp h; rfl
  | .node p a c, .node o l r, h => by
    unfold strip at h
    split at h
    · obtain ⟨h, h'⟩ := List.mem_filter.mp h
      cases b
      · exact congrArg (· + 1) (strip_rim false (of_decide_eq_true h'))
      · exact congrArg (· + 1) (strip_rim true h)
    · exact nomatch h
  | .node _ _ _, .leaf _, h => nomatch h

/-- **Behind one run**: first the choices of the piece, then what the run leaves. -/
theorem own_rim (b : Bool) : ∀ {D : Tr (Tr (Bool × Bool))} {M : Tr Unit}, M ∈ own q D →
    rim b (D.bind id) = rim b M + rim b q
  | .leaf t, M, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
      exact (bare_rim b (Option.mem_toList.mp hf)).1.trans (strip_rim b h)
    · split at h
      · rename_i e
        cases List.mem_singleton.mp h
        rw [e]; exact (Nat.zero_add _).symm
      · exact nomatch h
  | .node p l r, M, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
      exact (bare_rim b (Option.mem_toList.mp hf)).1.trans (strip_rim b h)
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      cases b
      · exact (congrArg (· + 1) (own_rim false hc)).trans (Nat.add_right_comm ..)
      · exact (congrArg (· + 1) (own_rim true ha)).trans (Nat.add_right_comm ..)

/-- A piece without own choices ends there, or it asks for `x₁` and then no end waits. -/
theorem own_leaf {D : Tr (Tr (Bool × Bool))} (h : Tr.leaf () ∈ own q D) (two : 2 ≤ D.size) : Still D := by
  match D with
  | .leaf _ => exact absurd two (Nat.lt_irrefl 1)
  | .node p l r =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨f, hf, _⟩ := List.mem_flatMap.mp h
      exact (bare_rim true (Option.mem_toList.mp hf)).2
    · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨c, _, e⟩ := List.mem_map.mp h
      exact nomatch e

/-- Behind a run that doesn't wait no end waits. -/
theorem own_still (n : ¬ 2 ≤ q.size) : ∀ {D : Tr (Tr (Bool × Bool))} {M : Tr Unit}, M ∈ own q D → Still D
  | .leaf t, M, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨f, hf, _⟩ := List.mem_flatMap.mp h
      exact (bare_rim true (Option.mem_toList.mp hf)).2
    · split at h
      · rename_i e
        exact fun u hu => by cases List.mem_singleton.mp hu; rw [e]; exact n
      · exact nomatch h
  | .node p l r, M, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨f, hf, _⟩ := List.mem_flatMap.mp h
      exact (bare_rim true (Option.mem_toList.mp hf)).2
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      obtain ⟨c, hc, _⟩ := List.mem_map.mp h
      exact fun u hu => (List.mem_append.mp hu).elim (own_still n ha u) (own_still n hc u)

/-- **Behind a part of `x₂`**: first a run of it. -/
theorem common_rim (b : Bool) : ∀ {t : Tr (Bool × S)} {D : Tr (Tr (Bool × Bool))}, M ∈ common W t D →
    rim b (D.bind id) = rim b t + rim b M + rim b (look W (tip b t).2)
  | .leaf _, _, h => (own_rim b h).trans (congrArg (· + _) (Nat.zero_add _).symm)
  | .node _ a c, .node _ l r, h => by
    obtain ⟨h, h'⟩ := List.mem_filter.mp h
    have x := common_rim (b := b) h
    have y := common_rim (b := b) (of_decide_eq_true h')
    cases b
    · show rim false (r.bind id) + 1 = rim false c + 1 + _ + rim false (look W (tip false c).2)
      rw [y]; omega
    · show rim true (l.bind id) + 1 = rim true a + 1 + _ + rim true (look W (tip true a).2)
      rw [x]; omega
  | .node _ _ _, .leaf _, h => nomatch h

theorem leaf_of_rim {β : Type} : ∀ {t : Tr β}, rim b t = 0 → ∃ y, t = .leaf y
  | .leaf y, _ => ⟨y, rfl⟩

theorem mem_pieces {β : Type} {t : Tr β} {y : β} (m : t.Mem y) : ∀ {u : Tr β}, t ∈ pieces u → u.Mem y
  | .leaf _, h => by cases List.mem_singleton.mp h; exact m
  | .node _ _ _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact m
    · exact (List.mem_append.mp h).imp (mem_pieces m) (mem_pieces m)

/-! ## Such trees aren't balanced -/

variable {D : Tr (Tr (Bool × Bool))} {t : Tr (Bool × S)}

/-- A balanced tree shows a run that waits. -/
theorem Balanced.shown {X : Tr (Tr (Bool × Bool))} (h : Balanced X D) (two : 2 ≤ D.size) (w : 2 ≤ q.size)
    (g : Single q X) : ¬ Still D := fun n => by
  obtain ⟨i, j, k⟩ := g.power w true
  have e := h.even q w (tilt true 1 1)
  have t := Nat.le_trans two (sum_le_wsum (f := fun _ => 1) (heavy_counts (tilt true 1 1)) D)
  change 2 ≤ wsize _ D at t
  rw [n.marked w, k 1 1 (Nat.le_refl 1) (Nat.le_refl 1), Nat.one_pow, Nat.one_pow, Nat.zero_mul] at e
  omega

/-- **If the run that waits is the first or the last one of the part, the tree isn't balanced.** The first way of the
whole tree is as long as that of `q`, so the part has one run and the piece has no choices of its own. -/
theorem edge_unbalanced (g : Single q (shows W (W.ask true s))) (two : 2 ≤ D.size) (i : t ∈ pieces (W.ask true s))
    (m : ¬ common W t D = []) (b : Bool) (e : 2 ≤ (look W (tip b t).2).size) : ¬ Balanced (shows W (W.ask true s)) D :=
  fun h => by
  obtain ⟨M, hM⟩ := List.exists_mem_of_ne_nil _ m
  have q' := g.only _ (mem_map.mpr ⟨_, mem_pieces (tip_mem b t) i, rfl⟩) e
  have w := q' ▸ e
  have a := h.rim two w g b
  have c : rim b ((shows W (W.ask true s)).bind id) = rim b (D.bind id) := two_inj
    ((size_rim b (Nat.le_succ 1) _).uniq ((size_rim b (Nat.le_succ 1) _).congr fun M _ => h.same _))
  rw [c, common_rim b hM, q'] at a
  obtain ⟨y, rfl⟩ := leaf_of_rim (b := b) (t := t) (by omega)
  obtain ⟨⟨⟩, rfl⟩ := leaf_of_rim (b := b) (t := M) (by omega)
  exact h.shown two w g (own_leaf hM two)

/-- **A tree of one piece behind a single run isn't balanced**, if one run of `x₂` waits. -/
theorem alone_unbalanced {y : Bool × S} (w : 2 ≤ q.size) (g : Single q (shows W (W.ask true s))) (two : 2 ≤ D.size)
    (i : .leaf y ∈ pieces (W.ask true s)) (m : ¬ common W (.leaf y) D = []) :
    ¬ Balanced (shows W (W.ask true s)) D := by
  by_cases e : 2 ≤ (look W y.2).size
  · exact edge_unbalanced g two i m true e
  · obtain ⟨M, hM⟩ := List.exists_mem_of_ne_nil _ m
    exact fun h => h.shown two w g (own_still e hM)

/-! ## In an environment -/

variable {w : Bool}

theorem tiles_open {κ : Type} {one : Tr κ → List (Tr (Tr κ))} (h : ∀ t, ∀ D ∈ one t, D.bind id = t) :
    ∀ (t : Tr κ) (D : Tr (Tr κ)), D ∈ tiles one .node t → D.bind id = t
  | .leaf _, D, m => h _ D m
  | .node p l r, D, m => by
    rcases List.mem_append.mp m with m | m
    · exact h _ D m
    · obtain ⟨a, ha, m⟩ := List.mem_flatMap.mp m
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp m
      exact both₂ (Tr.node p) (tiles_open h l a ha) (tiles_open h r c hc)

/-- The trees that go on have the ends of the start, if what waits is opened. -/
theorem onward_open (h : D ∈ onward W s w) : D.bind id = look W s :=
  tiles_open (fun t D m => by
    split at m
    · cases List.mem_singleton.mp m; rfl
    · exact nomatch m) _ _ (List.mem_filter.mp h).1

theorem look_weight {u : S} (h : ∀ z, (W.ask false u).Mem z → Knows W true z.2) :
    wsize ω (look W u) = wsize ω (W.ask false u) :=
  (wsum_bind _ _ _).trans (wsum_congr fun z hz => (wsize_map _ _).trans (h z hz).wsize)

/-- So have the runs of `x₂`, by weight. -/
theorem runs_open (l : Late W s) (f : Fair W s ω) :
    wsize ω ((shows W (W.ask true s)).bind id) = wsize ω (look W s) := by
  rw [look_weight l.settle]
  refine (wsum_bind _ _ _).trans ((wsum_map _ _ _).trans (Eq.trans (wsum_congr fun y hy => ?_) (f.sum fun _ => 1)))
  exact look_weight fun z hz => ⟨_, (kn_of_mem hy).keep hz⟩

/-- **Both sides of `Alone` are equal for all weights**: a balanced tree of the environment. -/
theorem env_balanced (l : Late W s) (f : ∀ p, Fair W s (heavy p)) (m : D ∈ onward W s w)
    (e : ∀ q, Waits q → ∀ p, wsum (heavy p) (hits W q) (W.ask true s) * (wsize (heavy p) D - 1) =
      wmarks (heavy p) q D * (wsize (heavy p) (W.ask true s) - wsize (heavy p) D)) :
    Balanced (shows W (W.ask true s)) D where
  same p := (runs_open l (f p)).trans (congrArg _ (onward_open m).symm)
  even q w p := by
    have := e q w p
    rw [hits_wmarks fun y hy => ⟨_, kn_of_mem hy⟩, ← wsize_map (ω := heavy p) (fun y : Bool × S => look W y.2)] at this
    exact this

/-- Each part of `x₂` behind which `D` is the tree of one piece is a single run, or its first or last run waits. -/
def Edged (W : World S) (s : S) (D : Tr (Tr (Bool × Bool))) : Prop := ∀ t ∈ pieces (W.ask true s), ¬ common W t D = [] →
  t.size ≤ 1 ∨ ∃ b, 2 ≤ (look W (tip b t).2).size
instance : DecidablePred (Edged W s) := fun _ => inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- **The two sides of `Alone` differ for some weights**, if `D` is `Held` and `Edged` and one run of `x₂` waits. -/
theorem held_unbalanced (l : Late W s) (f : ∀ p, Fair W s (heavy p)) (m : D ∈ onward W s w) (big : Waits q)
    (g : Single q (shows W (W.ask true s))) (h : Held W s D) (e : Edged W s D) :
    ¬ ∀ q, Waits q → ∀ p, wsum (heavy p) (hits W q) (W.ask true s) * (wsize (heavy p) D - 1) =
      wmarks (heavy p) q D * (wsize (heavy p) (W.ask true s) - wsize (heavy p) D) := fun a => by
  have two := of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨t, i, c⟩ := h
  rcases e t i c with one | ⟨b, e⟩
  · obtain ⟨y, rfl⟩ := leaf_of_size one
    exact alone_unbalanced big g two i c (env_balanced l f m a)
  · exact edge_unbalanced g two i c b e (env_balanced l f m a)

/-- **So do they for each tree that goes on, `Held` or not**, if some run of `x₂` that waits takes one side of its
choices less than twice. -/
theorem shallow_unbalanced (l : Late W s) (f : ∀ p, Fair W s (heavy p)) (m : D ∈ onward W s w)
    (two : 2 ≤ (W.ask true s).size) {b : Bool} (n : ¬ Turns b (shows W (W.ask true s)) 2) :
    ¬ ∀ q, Waits q → ∀ p, wsum (heavy p) (hits W q) (W.ask true s) * (wsize (heavy p) D - 1) =
      wmarks (heavy p) q D * (wsize (heavy p) (W.ask true s) - wsize (heavy p) D) := fun a =>
  n ((env_balanced l f m a).turns (Nat.le_trans two (Nat.le_of_eq (size_map _ _).symm)) b)

end Own

end Cleap.Trace.Obs.FieldsEnv.Nine
