import Cleap.Bridge.REP212Balance
import Cleap.Bridge.REP177Crowd

/-!
# Cleap.Bridge.REP225Two: what two pieces need that nine tests confuse (step REP225)

Brief REP225 of the work packages after #1702 (#1763); results in doc/reports/REPORT-REP225.md. Nine tests of two fields
and one result are known to do for many environments. Here a pair of pieces is supposed that agrees on the nine and
differs in `y` or `2y`, and the module says what the pair and its environment must be like.

* **`gives_of_y`**: in any environment, pieces that agree on the nine tests and in `y` agree in `2y` too. So such a pair
  differs in `y`.
* `form`: the own tree of a piece, if its two fields show `v` and `w`. `Steady`: they always do.
* **`same_form`**: the two pieces have the same own tree. **`two_ends`**: it has two ends or more.
* `runs_x₂`, `Mixed₃`, **`pair_mixed`**: in the environment of step REP212's program `prog₃ M t q`, the rest `q` has two
  runs or more, some end of the piece has the mark, some run of the part waits, it isn't so for all of them, and `x₂`
  has four runs or more.
* **`pair_needs`**: all of this together, for two pieces of any size.
* `Settled`, **`Settled.gives`**, `Settled.same`: where earlier steps prove that nine tests do, for trees and programs.
* `shapes`, `mem_shapes`, `bare_prog`: the trees up to a size, without places. A program `prog₃` depends on no more.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

section Pairs

variable {S : Type} {W : World S} {s : S} {R R' : Pc} {v w : Bool}

/-! ## The result alone decides -/

/-- Two trees with the same results show the same at their ends. -/
theorem Cmp.like : ∀ {D D' : Tr (Bool × S)}, Cmp W s R R' D D' → res D = res D' → Rel (Like₂ W) D D'
  | .leaf _, .leaf _, c, _ => c.1
  | .node _ _ _, .node _ _ _, ⟨e, c₁, c₂⟩, h => by
    injection h with _ h₁ h₂
    exact ⟨e, c₁.like h₁, c₂.like h₂⟩
  | .leaf _, .node _ _ _, _, h => nomatch h
  | .node _ _ _, .leaf _, _, h => nomatch h

/-- **Two pieces that agree on the nine tests and in `y` agree in `2y`**, in any environment. So a pair that nine tests
confuse differs in `y`. -/
theorem gives_of_y (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) (e : res (run W R s) = res (run W R' s)) :
    Gives W R R' s := by
  rcases leaves_or W s with l | l
  · exact nine_give l h
  have hR := loc_of_nine h
  have r := (cmp l hR hR id).like e
  exact gives_of e fun t ht => (after_ends l (fun _ _ c => c.apart e) (fun _ _ c => c.apart e.symm) r hR ht hR
    id).elim id id

/-! ## The own tree of a piece -/

/-- **The own tree of a piece**, if `x₁` shows `v` and `x₂` shows `w`: its tosses, and what it gives at the ends. -/
def form (v w : Bool) : Pc → Tr Bool
  | .done b => .leaf b
  | .toss p P Q => .node p (form v w P) (form v w Q)
  | .ask false P Q => cond v (form v w Q) (form v w P)
  | .ask true P Q => cond w (form v w Q) (form v w P)

/-- Where both fields are known, a piece gives its own tree. -/
theorem res_form {t : S} (k : Kn W false v t) (k' : Kn W true w t) : ∀ N : Pc, res (run W N t) = form v w N
  | .done _ => rfl
  | .toss p A B => by
    show Tr.node p (res (run W A t)) (res (run W B t)) = _
    rw [res_form k k' A, res_form k k' B]; rfl
  | .ask false A B => by
    have a := res_form k k' A
    have b := res_form k k' B
    show res ((W.ask false t).bind _) = _
    rw [show W.ask false t = _ from k]
    cases v
    · exact a
    · exact b
  | .ask true A B => by
    have a := res_form k k' A
    have b := res_form k k' B
    show res ((W.ask true t).bind _) = _
    rw [show W.ask true t = _ from k']
    cases w
    · exact a
    · exact b

/-- **The fields always show `v` and `w`** in the states with `I`, and no other states are reached from there. -/
def Steady (W : World S) (v w : Bool) (I : S → Prop) : Prop := ∀ {s l x}, I s → (W.ask l s).Mem x →
  x.1 = cond l w v ∧ I x.2

variable {I : S → Prop}

theorem mem_some {β : Type} : ∀ t : Tr β, ∃ x, t.Mem x
  | .leaf y => ⟨y, rfl⟩
  | .node _ l _ => (mem_some l).imp fun _ h => .inl h

/-- **Two pieces that agree on the nine tests have the same own tree.** -/
theorem same_form (st : Steady W v w I) (i : I s) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) :
    form v w R = form v w R' := by
  obtain ⟨t, ht⟩ := mem_some (W.ask true s)
  obtain ⟨u, hu⟩ := mem_some (W.ask false t.2)
  have a := st i ht
  have b := st a.2 hu
  have k : Kn W false v u.2 := (show u.1 = v from b.1) ▸ kn_of_mem hu
  have k' : Kn W true w u.2 := ((show t.1 = w from a.1) ▸ kn_of_mem ht).keep hu
  rw [← res_form k k', ← res_form k k']
  exact twoone_of_nine h t ht u hu

/-- A piece whose own tree is one end `b` gives `b`, and gives it again without a choice. -/
theorem again_one (st : Steady W v w I) {b : Bool} : ∀ (N : Pc), form v w N = .leaf b → ∀ {s : S}, I s →
    ∀ x, (run W N s).Mem x → x.1 = b ∧ res (run W N x.2) = .leaf b
  | .done _, h, _, _, _, hx => by
    injection h with h
    cases hx
    exact ⟨h, congrArg Tr.leaf h⟩
  | .toss _ _ _, h, _, _, _, _ => nomatch h
  | .ask l P Q, h, s, i, x, hx => by
    obtain ⟨y, hy, hx⟩ := mem_ask.mp hx
    obtain ⟨e, j⟩ := st i hy
    have f : form v w (cond y.1 Q P) = .leaf b := by
      rw [e, ← h]
      cases l
      · show form v w (cond v Q P) = cond v _ _; cases v <;> rfl
      · show form v w (cond w Q P) = cond w _ _; cases w <;> rfl
    have k : Kn W l y.1 x.2 := (kn_of_mem hy).run hx
    have g : (form v w (cond y.1 Q P) = .leaf b → ∀ {s : S}, I s → ∀ x, (run W (cond y.1 Q P) s).Mem x →
        x.1 = b ∧ res (run W (cond y.1 Q P) x.2) = .leaf b) := by
      cases y.1
      · exact again_one st P
      · exact again_one st Q
    obtain ⟨a, r⟩ := g f j x hx
    refine ⟨a, ?_⟩
    show res ((W.ask l x.2).bind _) = _
    rw [show W.ask l x.2 = _ from k, ← r]
    show res (cond y.1 _ _) = _
    cases y.1 <;> rfl

/-- **With one end in the own tree nine tests give `y` and `2y`**: a second result, which one of them asks for, then
repeats the first one without a choice. -/
theorem one_end (st : Steady W v w I) (i : I s) {b : Bool} (f : form v w R = .leaf b)
    (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) : Gives W R R' s := by
  have f' := (same_form st i h).symm.trans f
  have hR := loc_of_nine h
  have to_ : ∀ {P : Pc}, form v w P = .leaf b →
      (run W P s).bind (rerun W P) = (res (run W P s)).map fun _ => [b, b] := fun {P} f => by
    show _ = ((run W P s).map Prod.fst).map _
    rw [map_map']
    refine bind_congr fun x hx => ?_
    obtain ⟨e, r⟩ := again_one st P f i x hx
    show (((run W P x.2).bind fun y => Tr.leaf [y.1])).map (x.1 :: ·) = Tr.leaf [b, b]
    obtain ⟨y, hy⟩ := leaf_of_size (t := run W P x.2) (Nat.le_of_eq ((size_map Prod.fst _).symm.trans
      (congrArg Tr.size r)))
    rw [hy] at r ⊢
    injection r with r
    show Tr.leaf [x.1, y.1] = _
    rw [e, show y.1 = b from r]
  have all : ∀ {P : Pc}, form v w P = .leaf b → res (run W P s) = (res (run W P s)).map fun _ => b := fun {P} f => by
    show (run W P s).map Prod.fst = ((run W P s).map Prod.fst).map _
    rw [map_map']
    exact bind_congr fun x hx => congrArg Tr.leaf (again_one st P f i x hx).1
  refine gives_of_y h ?_
  have e := hR.reruns
  rw [to_ f, to_ f'] at e
  rw [all f, all f']
  exact (rel_map e).bind fun _ _ _ _ _ => rfl

/-! ## The environment -/

/-- Nine tests do if runs of `x₂` with the same value leave equally many runs of `x₁`. -/
theorem gives_even (e : ∀ t t', (W.ask true s).Mem t → (W.ask true s).Mem t' → t.1 = t'.1 →
    (W.ask false t.2).size = (W.ask false t'.2).size) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) :
    Gives W R R' s :=
  (leaves_or W s).elim (nine_give · h) fun l => nine_wide l (wide_even e) h

/-- Nine tests do if `x₂` has at most three runs. -/
theorem gives_three (e : (W.ask true s).size ≤ 3) (h : ∀ ds ∈ nine, seen W R ds s = seen W R' ds s) :
    Gives W R R' s :=
  (leaves_or W s).elim (nine_give · h) fun l => nine_ends l h fun hR => ⟨enough_three l e hR, enough_three l e hR.symm⟩

end Pairs

section Programs

variable {M : Tr (Bool × Bool)} {t : Tr Bool} {q : Tr Unit} {R R' : Pc}

/-- What a field of the program reads. -/
theorem reads₃ {s : Stage} {d : State} (h : At₃ (M.map Prod.snd) t (q.map fun _ => false) s d.1) (l : Bool) :
    Rel (fun x y => x.1 = y.1 ∧ At₃ (M.map Prod.snd) t (q.map fun _ => false) y.2 x.2.1)
      ((world₂ (prog₃ M t q)).ask l d) (asks₃ (M.map Prod.snd) t (q.map fun _ => false) l s) :=
  ((askF_sees (d := prog₃ M t q) (P := placeOf (prog₃ M t q)) l d).unique
    (three_sees (N := M.map Prod.snd) (t := t) (q := q.map fun _ => false)
      (fun b hb => by obtain ⟨_, _, e⟩ := mem_map.mp hb; exact e) l s h)).imp
    fun _ _ _ _ ⟨_, _, ⟨e, e'⟩, f, f'⟩ => ⟨e.symm.trans f, e' ▸ f'⟩

/-- Both fields of the program always show `false`. -/
theorem steady₃ : Steady (world₂ (prog₃ M t q)) false false fun d =>
    ∃ s, At₃ (M.map Prod.snd) t (q.map fun _ => false) s d.1 := fun {_ l _} ⟨_, h⟩ hx => by
  have ⟨e, h⟩ := three_false h hx
  exact ⟨by rw [e]; cases l <;> rfl, h⟩

/-- The number of runs of `x₂`: each end of the piece goes on with each run of the part. If that one waits and the end
has no mark, the rest is read as well. -/
def runs_x₂ (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) : Nat :=
  M.sum fun x => t.sum fun w => cond w (cond x.2 1 q.size) 1

theorem sum_mark {β : Type} (f : β → Nat) : ∀ T : Tr β, (mark T).sum f = T.sum f
  | .leaf _ => rfl
  | .node _ l r => by show _ + _ = _ + _; rw [sum_mark f l, sum_mark f r]

theorem size_x₂ : ((world₂ (prog₃ M t q)).ask true empty).size = runs_x₂ M t q := by
  refine ((reads₃ (M := M) (t := t) (q := q) (start₃ ..) true).sum (g := fun _ => 1) fun _ _ _ _ _ => rfl).trans ?_
  show ((mark (M.map Prod.snd)).bind _).sum _ = _
  rw [sum_bind, sum_mark, sum_map]
  refine sum_congr fun x _ => ?_
  rw [sum_bind, sum_mark]
  refine sum_congr fun w _ => ?_
  cases w
  · rfl
  cases x.2
  · show ((mark _).map _).size = q.size
    rw [size_map, mark_size, size_map]
  · rfl

/-- What a run of `x₂` leaves: `x₁` still reads the rest if the end of the piece has the mark and the run of the part
waits, and else it is known. -/
theorem left₃ {x : Bool × State} (hx : ((world₂ (prog₃ M t q)).ask true empty).Mem x) :
    ((∃ b, M.Mem (b, true)) ∧ t.Mem true ∧ ((world₂ (prog₃ M t q)).ask false x.2).size = q.size) ∨
      (((∃ b, M.Mem (b, false)) ∨ t.Mem false) ∧ ((world₂ (prog₃ M t q)).ask false x.2).size = 1) := by
  obtain ⟨y, hy, _, a⟩ := (reads₃ (M := M) (t := t) (q := q) (start₃ ..) true).partner hx
  have sz : ((world₂ (prog₃ M t q)).ask false x.2).size =
      (asks₃ (M.map Prod.snd) t (q.map fun _ => false) false y.2).size :=
    (reads₃ a false).sum fun _ _ _ _ _ => rfl
  obtain ⟨m, hm, hy⟩ := mem_bind.mp hy
  obtain ⟨⟨b, m'⟩, hM, rfl⟩ := mem_map.mp (mark_mem hm)
  obtain ⟨w, hw, hy⟩ := mem_bind.mp hy
  have hw := mark_mem hw
  cases w
  · obtain rfl : y = (false, .known) := hy
    exact .inr ⟨.inr hw, sz⟩
  cases m
  · obtain ⟨_, _, rfl⟩ := mem_map.mp hy
    exact .inr ⟨.inl ⟨b, hM⟩, sz⟩
  · obtain rfl : y = (false, .wait) := hy
    refine .inl ⟨⟨b, hM⟩, hw, sz.trans ?_⟩
    show ((mark _).map _).size = _
    rw [size_map, mark_size, size_map]

/-- **The environment of a pair**: the rest has two runs or more, some end of the piece has the mark, some run of the
part waits, this isn't so for all ends and runs, and `x₂` has four runs or more. -/
structure Mixed₃ (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) : Prop where
  rest : 2 ≤ q.size
  marked : ∃ b, M.Mem (b, true)
  waits : t.Mem true
  other : (∃ b, M.Mem (b, false)) ∨ t.Mem false
  four : 4 ≤ runs_x₂ M t q

theorem pair_mixed (h : ∀ ds ∈ nine, seen (world₂ (prog₃ M t q)) R ds empty = seen (world₂ (prog₃ M t q)) R' ds empty)
    (no : ¬ Gives (world₂ (prog₃ M t q)) R R' empty) : Mixed₃ M t q := by
  have four : 4 ≤ runs_x₂ M t q := Nat.lt_of_not_le fun g => no (gives_three (Nat.le_trans (Nat.le_of_eq size_x₂) g) h)
  -- some two runs of `x₂` leave different numbers of runs of `x₁`
  have two : ∃ x x', ((world₂ (prog₃ M t q)).ask true empty).Mem x ∧ ((world₂ (prog₃ M t q)).ask true empty).Mem x' ∧
      ¬ ((world₂ (prog₃ M t q)).ask false x.2).size = ((world₂ (prog₃ M t q)).ask false x'.2).size := by
    obtain ⟨x, hx⟩ := mem_some ((world₂ (prog₃ M t q)).ask true empty)
    rcases all_or (fun y => ((world₂ (prog₃ M t q)).ask false x.2).size = ((world₂ (prog₃ M t q)).ask false y.2).size)
      ((world₂ (prog₃ M t q)).ask true empty) with a | ⟨y, hy, n⟩
    · exact (no (gives_even (fun t t' ht ht' _ => (a t ht).symm.trans (a t' ht')) h)).elim
    · exact ⟨x, y, hx, hy, n⟩
  obtain ⟨x, x', hx, hx', n⟩ := two
  have pos := size_pos q
  rcases left₃ hx with ⟨a, b, e⟩ | ⟨o, e⟩ <;> rcases left₃ hx' with ⟨a', b', e'⟩ | ⟨o', e'⟩
  · exact (n (e.trans e'.symm)).elim
  · exact ⟨by omega, a, b, o', four⟩
  · exact ⟨by omega, a', b', o, four⟩
  · exact (n (e.trans e'.symm)).elim

/-- **What a pair needs that nine tests confuse**, in the environment of a program `prog₃`: the two pieces differ in
`y`, they have the same own tree, it has two ends or more, and the environment is `Mixed₃`. -/
theorem pair_needs
    (h : ∀ ds ∈ nine, seen (world₂ (prog₃ M t q)) R ds empty = seen (world₂ (prog₃ M t q)) R' ds empty)
    (no : ¬ Gives (world₂ (prog₃ M t q)) R R' empty) :
    ¬ res (run (world₂ (prog₃ M t q)) R empty) = res (run (world₂ (prog₃ M t q)) R' empty) ∧
      form false false R = form false false R' ∧ 2 ≤ (form false false R).size ∧ Mixed₃ M t q := by
  have i : ∃ s, At₃ (M.map Prod.snd) t (q.map fun _ => false) s empty.1 := ⟨.start, start₃ ..⟩
  refine ⟨fun e => no (gives_of_y h e), same_form steady₃ i h, Nat.lt_of_not_le fun g => ?_, pair_mixed h no⟩
  obtain ⟨b, e⟩ := leaf_of_size g
  exact no (one_end steady₃ i e h)

/-! ## Small programs -/

/-- **Nine tests are proved to do in the environment of this program**: by step REP103, REP113, REP164 or REP177. The
list has the weights that REP177's condition may try. -/
def Settled (ps : List (Nat × Nat)) (d : Tm [] Duo) : Prop := Even₂ d ∨ Three₂ d ∨ Free₂ d ∨ Many₂ ps d
instance {ps : List (Nat × Nat)} {d : Tm [] Duo} : Decidable (Settled ps d) := inferInstanceAs (Decidable (_ ∨ _))

theorem Settled.gives {ps : List (Nat × Nat)} {d : Tm [] Duo} (k : Settled ps d)
    (h : ∀ ds ∈ nine, seen (world₂ d) R ds empty = seen (world₂ d) R' ds empty) : Gives (world₂ d) R R' empty := by
  rcases k with k | k | ⟨_, _, k⟩ | ⟨_, _, k⟩
  · exact gives_even (fun t t' ht ht' => k t ht t' ht') h
  · exact gives_three k h
  · exact (leaves_or _ _).elim (nine_give · h) fun l =>
      nine_follow k.one l h fun _ => ⟨free_suffice k l, free_suffice k l⟩
  · exact (leaves_or _ _).elim (nine_give · h) fun l =>
      nine_follow k.one l h fun hR => ⟨many_suffice k l hR, many_suffice k l hR.symm⟩

/-- The same for two pieces that are programs. -/
theorem Settled.same {ps : List (Nat × Nat)} {d : Tm [] Duo} {e e' : Part} (k : Settled ps d)
    (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => k.gives all) h

/-- A tree without its places. -/
def noPlace {β : Type} : Tr β → Tr β
  | .leaf y => .leaf y
  | .node _ l r => .node none (noPlace l) (noPlace r)

theorem text_noPlace {Γ : Ctx} : ∀ T : Tr Bool, text (Γ := Γ) (noPlace T) = text T
  | .leaf _ => rfl
  | .node _ l r => by show Tm.choice 0 _ _ = Tm.choice 0 _ _; rw [text_noPlace l, text_noPlace r]

theorem noPlace_map {β γ : Type} (f : β → γ) : ∀ T : Tr β, noPlace (T.map f) = (noPlace T).map f
  | .leaf _ => rfl
  | .node _ l r => by
    show Tr.node none (noPlace (l.map f)) (noPlace (r.map f)) = Tr.node none ((noPlace l).map f) ((noPlace r).map f)
    rw [noPlace_map f l, noPlace_map f r]

/-- The program depends only on the forms of the three trees, and on the marks. -/
theorem bare_prog (M : Tr (Bool × Bool)) (t : Tr Bool) (q : Tr Unit) :
    prog₃ ((noPlace (M.map Prod.snd)).map fun b => (false, b)) (noPlace t) (noPlace q) = prog₃ M t q := by
  have e : ((noPlace (M.map Prod.snd)).map fun b => (false, b)).map Prod.snd = noPlace (M.map Prod.snd) := by
    rw [map_map', ← noPlace_map, map_map']
  unfold prog₃ three
  rw [e, ← noPlace_map, text_noPlace, text_noPlace, text_noPlace]

/-- The trees with at most `n` ends, without places. -/
def shapes {β : Type} (ends : List β) : Nat → List (Tr β)
  | 0 => []
  | n + 1 => ends.map .leaf ++ (shapes ends n).flatMap fun l =>
    ((shapes ends n).filter fun r => decide (l.size + r.size ≤ n + 1)).map fun r => .node none l r

theorem noPlace_size {β : Type} : ∀ T : Tr β, (noPlace T).size = T.size
  | .leaf _ => rfl
  | .node _ l r => by show (noPlace l).size + (noPlace r).size = l.size + r.size; rw [noPlace_size l, noPlace_size r]

/-- No tree is missing. -/
theorem mem_shapes {β : Type} {ends : List β} (all : ∀ b, b ∈ ends) : ∀ (n : Nat) (T : Tr β), T.size ≤ n →
    noPlace T ∈ shapes ends n
  | 0, T, h => absurd (size_pos T) (Nat.not_lt.mpr h)
  | n + 1, .leaf y, _ => List.mem_append_left _ (List.mem_map_of_mem (all y))
  | n + 1, .node _ l r, h => by
    have h : l.size + r.size ≤ n + 1 := h
    have a := size_pos l
    have b := size_pos r
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨noPlace l, mem_shapes all n l (by omega), ?_⟩)
    refine List.mem_map.mpr ⟨noPlace r, List.mem_filter.mpr ⟨mem_shapes all n r (by omega), ?_⟩, rfl⟩
    rw [noPlace_size, noPlace_size]
    exact decide_eq_true h

end Programs
end Cleap.Trace.Obs.FieldsEnv.Nine
