import Cleap.Bridge.REP212Client

/-!
# Cleap.Bridge.REP212Balance: a balanced tree of one piece in a client's environment (step REP212)

Brief REP212 of the work packages after #1635 (#1702); doc/DESIGN.md D24, D33, Q22.

* **`three_mirror`**: the two fields of the program `three N t q` are step REP199's environment of two trees. This holds
  for any three trees, with each choice at the place 0.
* `Even₃`, `inner₃`: one equation between three polynomials makes the tree of one piece balanced there.
* **`client_of_tables`**: two small tables and a piece give a program with such a tree.
* `client_places`: a choice that a client's environment asks for always has a place. Step REP199's trees have none.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr KicsLean

/-! ## Two trees for the two fields -/

section Trees

variable (A : Tr (Bool × Bool)) (B : Tr Bool) (C : Tr Unit)

/-- **The runs of `x₂`**: the choices of `A`, then those of `B`, then those of `C` if `B` says so. But where `A` says
`here`, the last part waits for `x₁`. -/
def runs₃ : Tr Bool := A.bind fun x => B.bind fun w => cond w (cond x.2 (.leaf true) (C.map fun _ => false))
    (.leaf false)

/-- The piece: the choices of `A`, and whether it stops. -/
def own₃ : Tr Bool := A.map Prod.fst

theorem bind_map {β γ δ : Type} (f : β → γ) (g : γ → Tr δ) (t : Tr β) : (t.map f).bind g = t.bind fun x => g (f x) :=
  bind_bind _ _ _

theorem map_bind' {β γ δ : Type} (f : γ → δ) (g : β → Tr γ) (t : Tr β) : (t.bind g).map f = t.bind fun x =>
    (g x).map f :=
  bind_bind _ _ _

theorem map_map' {β γ δ : Type} (f : β → γ) (g : γ → δ) (t : Tr β) : (t.map f).map g = t.map fun x => g (f x) :=
  bind_bind _ _ _

/-- What the first field asks for in step REP199's environment. -/
theorem first₃ : (fill C () (behind₁ B (own₃ A) C)).map (fun _ => (false, Stage.known)) =
    B.bind fun w => A.bind fun _ => cond w (C.map fun _ => (false, .known)) (.leaf (false, .known)) := by
  unfold fill behind₁ goes own₃
  rw [map_bind', bind_bind]
  refine bind_congr fun w _ => ?_
  rw [bind_map, bind_bind]
  refine bind_congr fun x _ => ?_
  cases w
  · rfl
  · cases x.1
    · show ((C.map _).bind _) = _
      rw [bind_map]; rfl
    · rfl

theorem second₃ : (runs₃ A B C).map Stage.after = A.bind fun x => B.bind fun w =>
    cond w (cond x.2 (.leaf (false, .wait)) (C.map fun _ => (false, .known))) (.leaf (false, .known)) := by
  unfold runs₃
  rw [map_bind']
  refine bind_congr fun x _ => ?_
  rw [map_bind']
  refine bind_congr fun w _ => ?_
  cases w
  · rfl
  · cases x.2
    · show (C.map _).map _ = _
      rw [map_map']; rfl
    · rfl

theorem part₃ (h : ∃ b, A.Mem (b, true)) : In B (runs₃ A B C) := by
  have go : ∀ {A : Tr (Bool × Bool)}, (∃ b, A.Mem (b, true)) → In B (runs₃ A B C) := fun {A} => by
    induction A with
    | leaf x =>
      rintro ⟨b, rfl⟩
      have : runs₃ (.leaf (b, true)) B C = B :=
        (bind_congr (t := B) (g := Tr.leaf) fun w _ => by cases w <;> rfl).trans (bind_leaf B)
      rw [this]
      exact in_self B
    | node p l r hl hr =>
      rintro ⟨b, h | h⟩
      · exact .inr (.inl (hl ⟨b, h⟩))
      · exact .inr (.inr (hr ⟨b, h⟩))
  exact go h

end Trees

/-! ## The program is that environment -/

theorem mark_map {β γ : Type} (f : β → γ) : ∀ T : Tr β, mark (T.map f) = (mark T).map f
  | .leaf _ => rfl
  | .node _ l r => by show Tr.node _ (mark (l.map f)) (mark (r.map f)) = _; rw [mark_map f l, mark_map f r]; rfl

section Mirror

variable (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit)

/-- **The program for a piece with a mark, a part and a rest.** -/
def prog₃ : Tm [] Duo := three (M.map Prod.snd) t (q.map fun _ => false)

theorem asks_reads (l : Bool) (s : Stage) : asks₃ (M.map Prod.snd) t (q.map fun _ => false) l s =
    reads (runs₃ (mark M) (mark t) (mark q)) (behind₁ (mark t) (own₃ (mark M)) (mark q)) (mark q) l s := by
  have e : (mark (q.map fun _ => false)).map (fun _ => (false, Stage.known)) = (mark q).map fun _ => (false, .known) :=
      by
    rw [mark_map, map_map']
  cases s with
  | start => cases l with
    | false =>
      refine Eq.trans ?_ (first₃ ..).symm
      show (mark t).bind _ = _
      refine bind_congr fun w _ => ?_
      rw [e, mark_map, bind_map]
    | true =>
      refine Eq.trans ?_ (second₃ ..).symm
      show (mark (M.map _)).bind _ = _
      rw [e, mark_map, bind_map]
  | wait => cases l with
    | false => exact e
    | true => rfl
  | known => cases l <;> rfl

variable {M t q}

/-- **The fields of the program are step REP199's environment**, whatever the three trees are. -/
theorem three_mirror {hT : 2 ≤ (runs₃ (mark M) (mark t) (mark q)).size}
    {hU : 2 ≤ (behind₁ (mark t) (own₃ (mark M)) (mark q)).size} {hq : 2 ≤ (mark q).size}
    {same : (fill (mark q) () (runs₃ (mark M) (mark t) (mark q))).size =
      (fill (mark q) () (behind₁ (mark t) (own₃ (mark M)) (mark q))).size} :
    Mirror (world₂ (prog₃ M t q)) (world _ _ _ hT hU hq same)
      fun d s => At₃ (M.map Prod.snd) t (q.map fun _ => false) s d.1 := fun d s h l => by
  have a := askF_sees (d := prog₃ M t q) (P := placeOf (prog₃ M t q)) l d
  have b := three_sees (N := M.map Prod.snd) (t := t) (q := q.map fun _ => false)
    (fun b hb => by obtain ⟨_, _, e⟩ := mem_map.mp hb; exact e) l s h
  rw [asks_reads] at b
  exact (a.unique b).imp fun x y _ _ ⟨v, D, ⟨e, e'⟩, f, f'⟩ => ⟨e.symm.trans f, by
    show At₃ _ _ _ _ _
    rw [← e']; exact f'⟩

/-- Both fields always show `false`. -/
theorem three_false {s : Stage} {d : State} (h : At₃ (M.map Prod.snd) t (q.map fun _ => false) s d.1) {l : Bool}
    {x : Bool × State} (hx : ((world₂ (prog₃ M t q)).ask l d).Mem x) :
    x.1 = false ∧ ∃ s, At₃ (M.map Prod.snd) t (q.map fun _ => false) s x.2.1 := by
  have a := askF_sees (d := prog₃ M t q) (P := placeOf (prog₃ M t q)) l d
  have b := three_sees (N := M.map Prod.snd) (t := t) (q := q.map fun _ => false)
    (fun b hb => by obtain ⟨_, _, e⟩ := mem_map.mp hb; exact e) l s h
  rw [asks_reads] at b
  obtain ⟨y, hy, v, D, ⟨e, e'⟩, f, f'⟩ := (a.unique b).partner hx
  refine ⟨e.symm.trans (f.trans ?_), y.2, by rw [← e']; exact f'⟩
  rcases reads_ends l s hy with rfl | ⟨_, rfl⟩ <;> rfl

end Mirror

/-! ## Weights -/

section Weights

variable (p : Nat × Nat) (A : Tr (Bool × Bool)) (B : Tr Bool) (C : Tr Unit)

/-- The weight of the ends of the piece that stop, of those that ask for `x₁`, and of those with the mark. -/
def stops₃ : Nat := wsum (heavy p) (fun x : Bool × Bool => cond x.1 1 0) A
def asking₃ : Nat := wsum (heavy p) (fun x : Bool × Bool => cond x.1 0 1) A
def here₃ : Nat := wsum (heavy p) (fun x : Bool × Bool => cond x.2 1 0) A

variable {p A B C}

theorem split₃ (f : Bool × Bool → Bool) (n m : Nat) : wsum (heavy p) (fun x => cond (f x) n m) A +
    wsum (heavy p) (fun x => cond (f x) 1 0) A * m = wsize (heavy p) A * m + wsum (heavy p)
        (fun x => cond (f x) 1 0) A * n := by
  have h := wsum_split (p := p) n m (A.map f)
  unfold wait at h
  rw [wsum_map, wsum_map, wsize_map] at h
  exact h

theorem stop_ask : stops₃ p A + asking₃ p A = wsize (heavy p) A :=
  (wsum_add _ _ _).symm.trans (wsum_congr fun x _ => by cases x.1 <;> rfl)

/-- **Both ways to read `x₁` weigh the same**, for any three trees. -/
theorem same₃ : wsize (heavy p) (fill C () (runs₃ A B C)) = wsize (heavy p) (fill C () (behind₁ B (own₃ A) C)) := by
  let g := wsum (heavy p) (fun w => cond w (wsize (heavy p) C) 1) B
  have a : wsize (heavy p) (fill C () (runs₃ A B C)) = g * wsize (heavy p) A := by
    rw [wsize_fill]
    unfold runs₃
    rw [wsum_bind, ← wsum_const]
    refine wsum_congr fun x _ => (wsum_bind _ _ _).trans (wsum_congr fun w _ => ?_)
    cases w
    · rfl
    · cases x.2
      · exact wsum_map _ _ _
      · rfl
  have b : wsize (heavy p) (fill C () (behind₁ B (own₃ A) C)) = wsize (heavy p) A * g := by
    rw [wsize_fill]
    unfold behind₁
    rw [wsum_bind, ← wsum_mul]
    refine wsum_congr fun w _ => (wsum_bind _ _ _).trans ((wsum_map _ _ _).trans ?_)
    rw [Nat.mul_comm, ← wsum_const]
    refine wsum_congr fun x _ => ?_
    cases w
    · rfl
    · show wsum _ _ (cond x.1 _ _) = _
      cases x.1
      · exact wsum_map _ _ _
      · rfl
  rw [a, b, Nat.mul_comm]

/-- **The equation of the balance**, for one pair of weights. -/
def Even₃ (p : Nat × Nat) (A : Tr (Bool × Bool)) (B : Tr Bool) (C : Tr Unit) : Prop :=
  here₃ p A * (wsize (heavy p) B * wsize (heavy p) A + wait p B * asking₃ p A * wsize (heavy p) C) +
      stops₃ p A * wait p B * (wsize (heavy p) C * here₃ p A + stops₃ p A) =
    stops₃ p A * wait p B * (wsize (heavy p) C * stops₃ p A + here₃ p A) + here₃ p A +
      here₃ p A * (wait p B * asking₃ p A)

theorem balance_eq {a c π κ sA sB C' d K g h : Nat} (e : a + c = sA) (hg : g + κ * 1 = sB * 1 + κ * (C' + 1))
    (hK : K + π * g = sA * g + π * sB) (hh : h + a * (C' + 1) = sA * (C' + 1) + a * 1)
        (hd : d + κ * sA = sB * sA + κ * h)
    (ev : π * (sB * sA + κ * c * (C' + 1)) + a * κ * ((C' + 1) * π + a) =
      a * κ * ((C' + 1) * a + π) + π + π * (κ * c)) : π * κ * (d - 1) = a * κ * (K - d) := by
  subst e
  obtain rfl : g = sB + κ * C' := by rw [Nat.mul_add κ] at hg; omega
  obtain rfl : h = a + c + c * C' := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at hh ⊢
    omega
  obtain rfl : d = sB * (a + c) + κ * c * C' := by
    rw [Nat.mul_add κ (a + c)] at hd
    simp only [← Nat.mul_assoc] at hd ⊢
    omega
  generalize hd' : sB * (a + c) + κ * c * C' = d at *
  have k₁ : K + π * κ * C' = d + a * κ * C' := by
    have x₁ : (a + c) * (sB + κ * C') = sB * (a + c) + κ * c * C' + a * κ * C' := by
      simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]; omega
    have x₂ : π * (sB + κ * C') = π * sB + π * κ * C' := by rw [Nat.mul_add, Nat.mul_assoc]
    rw [x₁, x₂, hd'] at hK
    omega
  have k₂ : π * d + a * (π * κ * C') = a * (a * κ * C') + π := by
    have x₁ : π * (sB * (a + c) + κ * c * (C' + 1)) = π * d + π * (κ * c) := by
      rw [← hd']
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
    have x₂ : a * κ * ((C' + 1) * π + a) = a * (π * κ * C') + a * κ * (π + a) := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm]; omega
    have x₃ : a * κ * ((C' + 1) * a + π) = a * (a * κ * C') + a * κ * (π + a) := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm]; omega
    rw [x₁, x₂, x₃] at ev
    omega
  have k₃ : a * K + π = a * d + π * d := by
    have x := congrArg (a * ·) k₁
    simp only [Nat.mul_add] at x
    omega
  have k₄ : π * (d - 1) = a * (K - d) := by rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]; omega
  rw [Nat.mul_right_comm, k₄, Nat.mul_right_comm]

theorem wait_runs : wait p (runs₃ A B C) = here₃ p A * wait p B := by
  unfold runs₃ wait
  rw [wsum_bind, Nat.mul_comm]
  refine Eq.trans ?_ (wsum_mul _ _ _)
  refine wsum_congr fun x _ => (wsum_bind _ _ _).trans ?_
  cases x.2
  · refine (wsum_zero fun w _ => ?_).trans (Nat.mul_zero _).symm
    cases w
    · rfl
    · exact (wsum_map _ _ _).trans (wsum_zero fun _ _ => rfl)
  · exact (wsum_congr fun w _ => by cases w <;> rfl).trans (Nat.mul_one _).symm

theorem wait_behind : wait p (behind₁ B (own₃ A) C) = stops₃ p A * wait p B := by
  unfold behind₁ wait
  rw [wsum_bind, ← wsum_mul]
  refine wsum_congr fun w _ => (wsum_bind _ _ _).trans ((wsum_map _ _ _).trans ?_)
  cases w
  · exact (wsum_zero fun _ _ => rfl).trans (Nat.mul_zero _).symm
  · refine Eq.trans (wsum_congr fun x _ => ?_) (Nat.mul_one _).symm
    show wsum _ _ (cond x.1 _ _) = _
    cases x.1
    · exact (wsum_map _ _ _).trans (wsum_zero fun _ _ => rfl)
    · rfl

/-- The equation gives both sides of the count of step REP177. -/
theorem even₃ (h : Even₃ p A B C) : wait p (runs₃ A B C) * (wsize (heavy p) (behind₁ B (own₃ A) C) - 1) =
    wait p (behind₁ B (own₃ A) C) * (wsize (heavy p) (runs₃ A B C) - wsize (heavy p) (behind₁ B (own₃ A) C)) := by
  obtain ⟨C', hC⟩ : ∃ n, wsize (heavy p) C = n + 1 := ⟨wsize (heavy p) C - 1, by
    have := wsize_pos (ω := heavy p) (fun _ b => by cases b <;> exact Nat.le_add_left 1 _) C; omega⟩
  unfold Even₃ at h
  rw [hC] at h
  rw [wait_runs, wait_behind]
  refine balance_eq (stop_ask (p := p) (A := A)) (wsum_split (C' + 1) 1 B) ?_
    (split₃ Prod.fst 1 (C' + 1)) ?_ h
  · have e : wsize (heavy p) (runs₃ A B C) = wsum (heavy p) (fun x => cond x.2 (wsize (heavy p) B)
        (wsum (heavy p) (fun w => cond w (C' + 1) 1) B)) A := by
      refine (wsum_bind _ _ _).trans (wsum_congr fun x _ => (wsum_bind _ _ _).trans ?_)
      cases x.2
      · exact wsum_congr fun w _ => by
          cases w
          · rfl
          · exact (wsum_map _ _ _).trans hC
      · exact wsum_congr fun w _ => by cases w <;> rfl
    rw [e]
    exact split₃ Prod.snd _ _
  · have e : wsize (heavy p) (behind₁ B (own₃ A) C) = wsum (heavy p) (fun w => cond w
        (wsum (heavy p) (fun x => cond x.1 1 (C' + 1)) A) (wsize (heavy p) A)) B := by
      refine (wsum_bind _ _ _).trans (wsum_congr fun w _ => (wsum_bind _ _ _).trans ((wsum_map _ _ _).trans ?_))
      cases w
      · exact wsum_congr fun _ _ => rfl
      · refine wsum_congr fun x _ => ?_
        show wsum _ _ (cond x.1 _ _) = _
        cases x.1
        · exact (wsum_map _ _ _).trans hC
        · rfl
    rw [e]
    exact wsum_split _ _ B

end Weights

/-! ## The balanced tree -/

section Result

variable {M : Tr (Bool × Bool)} {t : Tr Bool} {q : Tr Unit}

theorem mark_sum {β : Type} (p : Nat × Nat) (f : β → Nat) : ∀ T : Tr β, wsum (heavy p) f (mark T) = wsum (heavy p) f T
  | .leaf _ => rfl
  | .node _ l r => by
    show (p.1 + 1) * _ + (p.2 + 1) * _ = (p.1 + 1) * _ + (p.2 + 1) * _
    rw [mark_sum p f l, mark_sum p f r]

theorem mark_size {β : Type} : ∀ T : Tr β, (mark T).size = T.size
  | .leaf _ => rfl
  | .node _ l r => by show (mark l).size + (mark r).size = l.size + r.size; rw [mark_size l, mark_size r]

theorem to_mark {β : Type} {y : β} : ∀ {T : Tr β}, T.Mem y → (mark T).Mem y
  | .leaf _, h => h
  | .node _ _ _, h => h.imp to_mark to_mark

/-- At the start nothing is decided. -/
theorem start₃ (N t q : Tr Bool) : At₃ N t q .start empty.1 := rfl

/-- What the piece shows behind the part. -/
def tree₃ (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) : Tr (Tr (Bool × Bool)) :=
  (behind₁ (mark t) (own₃ (mark M)) (mark q)).map (paint (mark q))

/-- **The balanced tree of one piece, in the environment of a program.** One end of the piece has the mark, one run of
the part waits, and `Even₃` holds for all weights. -/
theorem inner₃ (here : here₃ (0, 0) M = 1) (one : wait (0, 0) t = 1) (ht : 2 ≤ t.size) (hq : 2 ≤ q.size)
    (even : ∀ p, Even₃ p M t q) : ∃ r : Tr (Bool × Bool), r.size = q.size ∧
      InnerRun (world₂ (prog₃ M t q)) empty false r (tree₃ M t q) ∧
      ∃ P ∈ pieces ((world₂ (prog₃ M t q)).ask true empty),
        shows (world₂ (prog₃ M t q)) (P.bind fun y => run (world₂ (prog₃ M t q)) (piece (own₃ (mark M))) y.2) =
          tree₃ M t q := by
  have ends : ∃ b, (mark M).Mem (b, true) := by
    have go : ∀ M : Tr (Bool × Bool), 1 ≤ here₃ (0, 0) M → ∃ b, M.Mem (b, true) := fun M => by
      induction M with
      | leaf x =>
        obtain ⟨b, c⟩ := x
        cases c
        · exact fun h => absurd h (Nat.not_succ_le_zero 0)
        · exact fun _ => ⟨b, rfl⟩
      | node _ l r hl hr =>
        intro h
        have h : 1 ≤ (0 + 1) * here₃ (0, 0) l + (0 + 1) * here₃ (0, 0) r := h
        by_cases e : 1 ≤ here₃ (0, 0) l
        · have ⟨b, h⟩ := hl e; exact ⟨b, .inl h⟩
        · have ⟨b, h⟩ := hr (by omega); exact ⟨b, .inr h⟩
    have ⟨b, h⟩ := go M (Nat.le_of_eq here.symm)
    exact ⟨b, to_mark h⟩
  have part := part₃ (mark M) (mark t) (mark q) ends
  have hT : 2 ≤ (runs₃ (mark M) (mark t) (mark q)).size := by
    have two : 2 ≤ (mark t).size := by rw [mark_size]; exact ht
    refine Nat.le_trans two ?_
    have go : ∀ {a b : Tr Bool}, In a b → a.size ≤ b.size := fun {a b} => by
      induction b with
      | leaf y => intro h; rw [show a = _ from h]; exact Nat.le_refl _
      | node _ l r hl hr =>
        rintro (rfl | h | h)
        · exact Nat.le_refl _
        · exact Nat.le_trans (hl h) (Nat.le_add_right ..)
        · exact Nat.le_trans (hr h) (Nat.le_add_left ..)
    exact go part
  have single : ((runs₃ (mark M) (mark t) (mark q)).sum fun b => cond b 1 0) = 1 := by
    rw [← sum_heavy]
    show wait (0, 0) _ = 1
    rw [wait_runs]
    unfold here₃ wait
    rw [mark_sum, mark_sum]
    show here₃ (0, 0) M * wait (0, 0) t = 1
    rw [here, one]
  have hU : 2 ≤ (behind₁ (mark t) (own₃ (mark M)) (mark q)).size :=
    Nat.le_trans (by rw [mark_size]; exact ht) (grown_by _ _)
  obtain ⟨e, r⟩ := inner_of (T := runs₃ (mark M) (mark t) (mark q)) (t := mark t) (N := own₃ (mark M)) (q := mark q)
    part hT hU (by rw [mark_size]; exact hq) single (fun _ => same₃) fun p => even₃ (by
      have h := even p
      unfold Even₃ here₃ stops₃ asking₃ wait wsize at h ⊢
      simp only [mark_sum]
      exact h)
  have m := three_mirror (M := M) (t := t) (q := q) (hT := hT) (hU := hU) (hq := by rw [mark_size]; exact hq)
      (same := e)
  refine ⟨paint (mark q) true, (size_map (fun _ => (false, false)) (mark q)).trans (mark_size _),
    InnerRun.mirror m (start₃ ..) r, ?_⟩
  have ⟨P, hP, l⟩ := Rel.piece (m (start₃ ..) true) _ (pieces_mem (in_image Stage.after part))
  exact ⟨P, hP, (m.shows_of (Rel.both l fun _ _ h => m.runs _ h.2)).trans (shows_behind _ _)⟩

/-- What the tables and the piece have to satisfy: `Q` for the rest, `T` for the part, with the run that waits behind
`k` choices. -/
structure Suits₃ (M : Tr (Bool × Bool)) (Q T : Pol₂) (k : Nat × Nat) : Prop where
  choices : Fits [1] Q ∧ Fits [1] T
  large : 2 ≤ ev₂ (spare [1] Q) 1 1 ∧ 2 ≤ ev₂ (spare [1] T) 1 1
  room : 1 ≤ ((spare [1] T).getD k.1 []).getD k.2 0
  here : here₃ (0, 0) M = 1
  even : let s := poly (fun _ => 1) M; let a := poly (fun x => cond x.1 1 0) M; let c := poly (fun x => cond x.1 0 1) M
    let π := poly (fun x => cond x.2 1 0) M; let κ := term k.1 k.2; let t := spare [1] T; let q := spare [1] Q
    Same₂ (add₂ (mul₂ π (add₂ (mul₂ t s) (mul₂ (mul₂ κ c) q))) (mul₂ (mul₂ a κ) (add₂ (mul₂ q π) a)))
      (add₂ (add₂ (mul₂ (mul₂ a κ) (add₂ (mul₂ q a) π)) π) (mul₂ π (mul₂ κ c)))

/-- **Two tables and a piece give a program** with a balanced tree of one piece, and with these numbers of runs. -/
theorem client_of_tables {Q T : Pol₂} {k : Nat × Nat} (h : Suits₃ M Q T k) : ∃ (t : Tr Bool) (q : Tr Unit)
    (r : Tr (Bool × Bool)), InnerRun (world₂ (prog₃ M t q)) empty false r (tree₃ M t q) ∧
      q.size = ev₂ (spare [1] Q) 1 1 ∧ t.size = ev₂ (spare [1] T) 1 1 ∧ r.size = q.size ∧
      ∃ P ∈ pieces ((world₂ (prog₃ M t q)).ask true empty),
        shows (world₂ (prog₃ M t q)) (P.bind fun y => run (world₂ (prog₃ M t q)) (piece (own₃ (mark M))) y.2) =
          tree₃ M t q := by
  obtain ⟨⟨fQ, fT⟩, ⟨lQ, lT⟩, room, here, even⟩ := h
  obtain ⟨q, _, wq, _⟩ := of_table () fQ
  obtain ⟨t₀, one₀, w₀, e₀⟩ := of_table false fT
  obtain ⟨t, _, _, wt, _⟩ := graft (.leaf true) t₀ k.1 k.2 one₀ (Nat.le_trans room (e₀ _ _))
  have kt : ∀ p, wait p t = at_ p k.1 k.2 := fun p => by
    have := wt p fun b => cond b 1 0
    change wait p t + at_ p k.1 k.2 * 0 = wait p t₀ + at_ p k.1 k.2 * 1 at this
    rw [show wait p t₀ = 0 from wsum_zero fun b hb => by rw [one₀ b hb]; rfl] at this
    omega
  have st : ∀ p, wsize (heavy p) t = ev₂ (spare [1] T) (p.1 + 1) (p.2 + 1) := fun p => by
    have := wt p fun _ => 1
    change wsize _ t + _ * 1 = wsize _ t₀ + _ * 1 at this
    rw [w₀] at this
    omega
  have sq : q.size = ev₂ (spare [1] Q) 1 1 := (size_heavy q).symm.trans (wq (0, 0))
  have sz : t.size = ev₂ (spare [1] T) 1 1 := (size_heavy t).symm.trans (st (0, 0))
  have ⟨r, e, i, l⟩ := inner₃ (M := M) (t := t) (q := q) here (by
    rw [kt]; show (0 + 1) ^ _ * (0 + 1) ^ _ = 1; rw [Nat.zero_add, Nat.one_pow, Nat.one_pow]) (sz ▸ lT)
        (sq ▸ lQ) fun p => by
      have h := even.ev (p.1 + 1) (p.2 + 1)
      simp only [ev_add₂, ev_mul₂, ev_poly] at h
      rw [show ev₂ (term k.1 k.2) (p.1 + 1) (p.2 + 1) = at_ p k.1 k.2 from ev_term _ _ _ _, ← kt, ← st, ← wq] at h
      exact h
  exact ⟨t, q, r, i, sq, sz, e, l⟩

/-- **Nine tests tell two pieces apart if one of them tosses where both fields are known and the other one ends.** So
that a tree is balanced doesn't make them alike: here the first piece ends after `x₂`, and the second one goes on with
`N`. -/
theorem told_apart {S : Type} {W : World S} {s : S} {v w : Bool} (o : One W s w) (one : OneFirst W s v) {N : Tr Bool}
    (two : 2 ≤ N.size) : ¬ ∀ ds ∈ nine, seen W (.ask true (.done false) (.done false)) ds s =
      seen W (.ask true (piece N) (piece N)) ds s := fun h => by
  have some_ : ∀ {β : Type} (T : Tr β), ∃ x, T.Mem x := fun T => by
    induction T with
    | leaf y => exact ⟨y, rfl⟩
    | node _ _ _ h _ => have ⟨x, h⟩ := h; exact ⟨x, .inl h⟩
  obtain ⟨t, ht⟩ := some_ (W.ask true s)
  obtain ⟨u, hu⟩ := some_ (W.ask false t.2)
  have e := twoone_of_nine h t ht u hu
  have k : Kn W true w u.2 := (show Kn W true w t.2 from o t ht ▸ kn_of_mem ht).keep hu
  have k' : Kn W false v u.2 := one t (mem_leafs ht) u (mem_leafs hu) ▸ kn_of_mem hu
  have sizes : ∀ N : Tr Bool, N.size ≤ (run W (piece N) u.2).size := fun N => by
    induction N with
    | leaf b => exact size_pos _
    | node _ _ _ h h' => exact Nat.add_le_add h h'
  have a := congrArg Tr.size e
  have both : ∀ R, run W (.ask true R R) u.2 = run W R u.2 := fun R => by
    show (W.ask true u.2).bind _ = _
    rw [show W.ask true u.2 = _ from k]
    show cond w _ _ = _
    cases w <;> rfl
  rw [both, both] at a
  have b : (res (run W (.done false) u.2)).size = 1 := rfl
  rw [b, show (res (run W (piece N) u.2)).size = (run W (piece N) u.2).size from size_map _ _] at a
  have := sizes N
  omega

end Result

/-! ## Places -/

/-- Each choice of the tree has the place 0. -/
def Labelled {β : Type} (T : Tr β) : Prop := mark T = T

theorem mark_mark {β : Type} : ∀ T : Tr β, mark (mark T) = mark T
  | .leaf _ => rfl
  | .node _ l r => by show Tr.node _ (mark (mark l)) (mark (mark r)) = _; rw [mark_mark l, mark_mark r]; rfl

theorem Labelled.bind {β γ : Type} {f : β → Tr γ} (hf : ∀ x, Labelled (f x)) : ∀ {T : Tr β}, Labelled T → Labelled
    (T.bind f)
  | .leaf _, _ => hf _
  | .node p l r, h => by
    injection (show Tr.node (some 0) (mark l) (mark r) = .node p l r from h) with h₀ h₁ h₂
    show Tr.node (some 0) (mark (l.bind f)) (mark (r.bind f)) = .node p (l.bind f) (r.bind f)
    rw [show mark (l.bind f) = _ from Labelled.bind hf h₁, show mark (r.bind f) = _ from Labelled.bind hf h₂, h₀]

theorem labelled_rel {β γ : Type} {R : β → γ → Prop} : ∀ {T : Tr β} {T' : Tr γ}, Rel R T T' → Labelled T' → Labelled T
  | .leaf _, .leaf _, _, _ => rfl
  | .leaf _, .node _ _ _, h, _ => h.elim
  | .node _ _ _, .leaf _, h, _ => h.elim
  | .node p l r, .node p' l' r', ⟨e, h₁, h₂⟩, h => by
    injection (show Tr.node (some 0) (mark l') (mark r') = .node p' l' r' from h) with a b c
    show Tr.node (some 0) (mark l) (mark r) = .node p l r
    rw [show mark l = l from labelled_rel h₁ b, show mark r = r from labelled_rel h₂ c, e, a]

theorem asks_labelled (N t q : Tr Bool) (l : Bool) (s : Stage) : Labelled (asks₃ N t q l s) := by
  have m : ∀ {β γ : Type} (T : Tr β) (f : β → γ), Labelled ((mark T).map f) := fun T f =>
    Labelled.bind (f := fun y => .leaf (f y)) (fun _ => rfl) (mark_mark T)
  cases s <;> cases l
  · refine Labelled.bind (fun w => Labelled.bind (fun b => ?_) (mark_mark _)) (mark_mark _)
    cases w
    · rfl
    · exact m q _
  · refine Labelled.bind (fun b => Labelled.bind (fun w => ?_) (mark_mark _)) (mark_mark _)
    cases w
    · rfl
    · cases b
      · exact m q _
      · rfl
  · exact m q _
  · rfl
  · rfl
  · rfl

/-- **A necessary condition**: in the environment of a program with three shared bits each choice has a place. -/
theorem three_labelled {N t q : Tr Bool} (hq : ∀ b, q.Mem b → b = false) (l : Bool) :
    Labelled ((world₂ (three N t q)).ask l empty) :=
  labelled_rel ((askF_sees (P := placeOf (three N t q)) l empty).unique (three_sees hq l .start (start₃ ..)))
    (asks_labelled ..)

/-- **So an environment whose first choice has no place is none of these**, as the trees of step REP199. -/
theorem unplaced {S : Type} {W : World S} {R : State → S → Prop} {s : S} {N t q : Tr Bool}
    (hq : ∀ b, q.Mem b → b = false)
    {l : Bool} {a b : Tr (Bool × S)} (h : W.ask l s = .node none a b) (r : R empty s) : ¬ Mirror
        (world₂ (three N t q)) W R :=
  fun m => by
    have k := three_labelled (N := N) (t := t) hq l
    have e := m r l
    rw [h] at e
    cases c : (world₂ (three N t q)).ask l empty with
    | leaf _ => rw [c] at e; exact e
    | node p x y =>
      rw [c] at e k
      injection (show Tr.node (some 0) (mark x) (mark y) = .node p x y from k) with k
      exact nomatch k.trans e.1

end Cleap.Trace.Obs.FieldsEnv.Nine
