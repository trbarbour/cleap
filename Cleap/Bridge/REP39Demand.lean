import Cleap.Bridge.REP31Source

/-!
# Cleap.Bridge.REP39Demand: a last match that makes a returned bit readable (step REP39, an experiment)

doc/TASK-LEAN-AFTER-692.md, "REP39"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP39.md. A program of step REP31's
language may return an unknown bit that nobody read. Its answer is open: one answer stands for `true` and for `false`. REP31's
count therefore has the premise that the result is read. Here a last demand makes every result readable.

* `Src.read p` is `match p with | true => true | false => false`. It has no new draw and no new label, and it writes `p` once,
  so everything that `p` shares stays shared.
* **`Src.read_settled`**, **`Src.read_outcomes`**: the result is always read, and the source has the same results, with their
  number and order. So `Src.count_read` counts every program with fresh labels, if the node budget sufficed.
* **`probe_read`**: the demand changes one reply of the runtime's probe, "the answer is the unknown `i`", which becomes "choose
  `i`". This holds at every map and every fuel above 0.
* **`Src.read_trace`**: each open answer becomes two answers, one level deeper, and nothing else changes. The search visits two
  more nodes for each open answer, and the least budget grows by just as much.
* **`Src.ways_halves`**: the same count without the longer search, by splitting the open answers afterwards.
* **`Src.misread`**: what goes wrong if an open answer is taken for `false`, as a number.
* `Src.guess` is a demand that adds a draw. The ways stay the same, and the assignments double.
-/

namespace Cleap.REP39

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31

/-! ## The probe -/

/-- What the last match does to a reply of the probe: an unknown answer becomes a question. -/
def ask : Probe Bool.L → Probe Bool.L
  | .value (.hole i) => .need i [0, 0]
  | p => p

theorem test_ends (n : Nat) : test .true .false n .false = .false ∧ test .true .false n .true = .true := by
  cases n <;> exact ⟨rfl, rfl⟩

/-- **The one change**, for every term and every map, linked or not. It needs one unit of fuel. -/
theorem probe_read (n : Nat) (D : DecisionMap) (t : Bool.L) :
    Bool.L.probe D (test .true .false (n + 1) t) = ask (Bool.L.probe D t) := by
  show Bool.L.probe D (test.G .true .false (test .true .false n) t) = _
  induction t with
  | false | true | fail | cut => rfl
  | choice i ars alts ih =>
    simp only [test.G, Bool.L.probe]
    split
    · rfl
    · split
      · exact ih _
      · rfl
  | hole i =>
    simp only [test.G, Bool.L.narrow, NonDet.choice, Bool.L.probe, Bool.L.resolve]
    split
    · rename_i h; rw [h]; rfl
    · rename_i d h
      rw [h]
      match d with
      | .alias _ => rfl
      | .ctor 0 0 => simp only [Decision.pick, nth, ite_true]; rw [(test_ends n).1]; rfl
      | .ctor 1 0 => simp only [Decision.pick, nth, ite_true]; rw [(test_ends n).2]; rfl
      | .ctor 0 (_ + 1) => rfl
      | .ctor 1 (_ + 1) => rfl
      | .ctor (_ + 2) _ => rfl
  | guard g c x ih =>
    simp only [test.G, Bool.L.probe]
    split
    · exact ih
    all_goals rfl

/-! ## After the unknown is chosen, the program gives the chosen bit -/

section Choose

variable {W : World} {D : DecisionMap} {c : ID}

theorem lookup_cons (d : Decision) (i : ID) :
    DecisionMap.lookup ((c, d) :: D) i = if i = c then some d else D.lookup i := by
  show List.lookup i ((c, d) :: D) = _
  rw [List.lookup_cons]
  by_cases h : i = c
  · subst h; rw [beq_self_eq_true, ite_eq_left rfl]
  · rw [ite_eq_right h]
    have : (i == c) = false := by
      cases e : i == c with
      | false => rfl
      | true => exact (h (eq_of_beq e)).elim
    rw [this]; rfl

/-- A decision on an open choice moves no representative. -/
theorem canon_choose (hD : D.WellScoped) (hc : D.lookup c = none) (k a : Nat) (i : ID) :
    DecisionMap.canon ((c, .ctor k a) :: D) i = D.canon i := by
  have look : ∀ (rec rec' : ID → ID), (∀ i, rec i = rec' i) → ∀ r,
      DecisionMap.canonLook ((c, .ctor k a) :: D) rec r = D.canonLook rec' r := by
    intro rec rec' h r
    simp only [DecisionMap.canonLook, lookup_cons]
    by_cases e : r = c
    · subst e; rw [ite_eq_left rfl, hc]
    · rw [ite_eq_right e]; split
      · exact h _
      · rfl
  have go : ∀ f i, DecisionMap.canonF ((c, .ctor k a) :: D) f i = D.canonF f i := by
    intro f
    induction f with
    | zero => exact fun _ => rfl
    | succ f ih =>
      intro i
      show DecisionMap.canonStep _ _ i = D.canonStep _ i
      induction i with
      | prog p => exact look _ _ ih _
      | arg t i ih' => simp only [DecisionMap.canonStep, ih']; exact look _ _ ih _
  rw [DecisionMap.canon_eq, go, DecisionMap.canon_eq]
  exact DecisionMap.canonF_stable hD _ i (Nat.le_succ _)

/-- A test or an equality of two bits that the map already contains. -/
def Known (D : DecisionMap) : ID × Decision → Prop
  | (i, .ctor k a) => D.lookup (D.canon i) = some (.ctor k a)
  | (i, .alias j) => D.canon i = D.canon j ∨
      ∃ k, D.lookup (D.canon i) = some (.ctor k 0) ∧ D.lookup (D.canon j) = some (.ctor k 0)

theorem known_of_same (hD : Linked W D) {b : ID × Decision} {D' : DecisionMap} (h : D.addBind b = some D') :
    (D' = D ∧ Known D b) ∨ D'.length = D.length + 1 := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a =>
    simp only [DecisionMap.addBind] at h
    split at h
    · cases h; exact .inr rfl
    · rename_i hl
      split at h
      · rename_i e
        cases h; obtain ⟨rfl, rfl⟩ := e; exact .inl ⟨rfl, hl⟩
      · cases h
    · cases h
  | alias j =>
    simp only [DecisionMap.addBind, DecisionMap.addAliasF] at h
    split at h
    · rename_i e; cases h; exact .inl ⟨rfl, .inl e⟩
    · split at h
      · split at h
        · cases h
        · cases h; exact .inr rfl
      · split at h
        · cases h
        · cases h; exact .inr rfl
      · rename_i k a k' a' hl hl'
        split at h
        · rename_i e
          obtain ⟨rfl, rfl⟩ := e
          rcases hD _ (DecisionMap.lookup_mem hl) with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩
          · cases e; cases h; exact .inl ⟨rfl, .inr ⟨k, hl, hl'⟩⟩
          · cases e
        · cases h
      · cases h

theorem known_same {b : ID × Decision} (h : Known D b) : D.addBind b = some D := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a =>
    have h : D.lookup (D.canon i) = some (.ctor k a) := h
    simp only [DecisionMap.addBind, h, and_self, ite_true]
  | alias j =>
    simp only [DecisionMap.addBind, DecisionMap.addAliasF]
    split
    · rfl
    · rename_i e
      obtain ⟨k, h₁, h₂⟩ := h.resolve_left e
      simp only [h₁, h₂, and_self, ite_true]
      rfl

theorem addBinds_long (hD : Linked W D) (hW : (W.map Prod.fst).Nodup) (hR : Roots W) : ∀ (bs : Binds) {D D' : DecisionMap},
    Linked W D → Linked W bs → D.addBinds bs = some D' →
    D.length ≤ D'.length ∧ (D'.length = D.length → D' = D ∧ ∀ b ∈ bs, Known D b)
  | [], _, _, _, _, h => by cases h; exact ⟨Nat.le_refl _, fun _ => ⟨rfl, fun _ h => nomatch h⟩⟩
  | b :: bs, D, D', hD', hb, h => by
    simp only [DecisionMap.addBinds] at h
    split at h
    · rename_i D₁ h₁
      have hb₁ : Linked W [b] := fun e he => hb e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      have hbs : Linked W bs := fun e he => hb e (List.mem_cons_of_mem _ he)
      have ih := addBinds_long hD hW hR bs (addBind_linked hW hR hD' hb₁ h₁) hbs h
      rcases known_of_same hD' h₁ with ⟨rfl, hk⟩ | e
      · exact ⟨ih.1, fun hl => ⟨(ih.2 hl).1, fun b' h' => (List.mem_cons.mp h').elim (fun e => e ▸ hk) ((ih.2 hl).2 b')⟩⟩
      · exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_of_eq e.symm) ih.1), fun hl =>
          absurd (Nat.le_trans (Nat.le_of_eq e.symm) (hl ▸ ih.1)) (Nat.not_succ_le_self _)⟩
    · cases h

/-- A guard that holds stays so. -/
theorem ok_choose (hW : (W.map Prod.fst).Nodup) (hR : Roots W) (hD : D.WellScoped) (hL : Linked W D) (hc : D.lookup c = none)
    (k : Nat) {bs : Binds} (hb : Linked W bs) (h : checkConstraint D (.bind bs) = .ok) :
    checkConstraint ((c, .ctor k 0) :: D) (.bind bs) = .ok := by
  have known : ∀ b ∈ bs, Known D b := by
    simp only [checkConstraint] at h
    split at h
    · cases h
    · rename_i D₁ h₁
      have := addBinds_long hL hW hR bs hL hb h₁
      split at h
      · rename_i e; exact (this.2 e).2
      · split at h
        · cases h
        · exact (‹¬ _› (Nat.le_antisymm (Nat.zero_le _) this.1)).elim
  have up : ∀ {i : ID} {d : Decision}, D.lookup i = some d → DecisionMap.lookup ((c, .ctor k 0) :: D) i = some d := by
    intro i d h
    rw [lookup_cons, ite_eq_right fun e => by rw [e, hc] at h; cases h]; exact h
  have all : ∀ l : Binds, (∀ b ∈ l, Known D b) →
      DecisionMap.addBinds ((c, .ctor k 0) :: D) l = some ((c, .ctor k 0) :: D) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons b l ih =>
      intro hl
      have : Known ((c, .ctor k 0) :: D) b := by
        have := hl b List.mem_cons_self
        obtain ⟨i, d⟩ := b
        cases d with
        | ctor k a => show DecisionMap.lookup _ _ = _; rw [canon_choose hD hc]; exact up this
        | alias j =>
          show _ = _ ∨ _
          rw [canon_choose hD hc, canon_choose hD hc]
          exact this.imp id fun ⟨k, h₁, h₂⟩ => ⟨k, up h₁, up h₂⟩
      simp only [DecisionMap.addBinds, known_same this]
      exact ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
  simp only [checkConstraint, all bs known, ite_true]

theorem pick_lt {d : Decision} {n k : Nat} (h : d.pick (List.replicate n 0) = some k) : k < n := by
  cases d with
  | alias => cases h
  | ctor k' a =>
    simp only [Decision.pick] at h
    split at h
    · cases h; exact (nth_replicate (by assumption)).1
    · cases h

/-- **An open answer names a bit of the world that has no entry.** -/
theorem open_in (hW : (W.map Prod.fst).Nodup) (hR : Roots W) (hL : Linked W D) {t : Bool.L} (ht : Within W t)
    (h : Bool.L.probe D t = .value (.hole c)) : (c, 2) ∈ W ∧ D.lookup c = none := by
  induction ht with
  | false | true | fail | cut => cases h
  | @choice i n alts hi _ ih =>
    simp only [Bool.L.probe] at h
    split at h
    · cases h
    · split at h
      · rename_i hp
        exact ih _ (pick_lt hp) h
      · cases h
  | hole hi =>
    simp only [Bool.L.probe, Bool.L.resolve] at h
    split at h
    · rename_i hl; cases h; exact ⟨canon_in hW hR hL hi, hl⟩
    all_goals cases h
  | guard _ _ ih =>
    simp only [Bool.L.probe] at h
    split at h
    · exact ih h
    all_goals cases h

/-- **Decide the unknown of an open answer, and the program gives that bit.** -/
theorem probe_choose (hW : (W.map Prod.fst).Nodup) (hR : Roots W) (hD : D.WellScoped) (hL : Linked W D) {t : Bool.L}
    (ht : Within W t) (h : Bool.L.probe D t = .value (.hole c)) :
    Bool.L.probe ((c, .ctor 0 0) :: D) t = .value .false ∧ Bool.L.probe ((c, .ctor 1 0) :: D) t = .value .true := by
  have hc := (open_in hW hR hL ht h).2
  have go : ∀ (k : Nat) (v : Bool.L), (∀ i, D.canon i = c → D.lookup (D.canon i) = none →
      Bool.L.resolve ((c, .ctor k 0) :: D) i = .value v) → Bool.L.probe ((c, .ctor k 0) :: D) t = .value v := by
    intro k v hv
    induction ht with
    | false | true | fail | cut => cases h
    | @choice i n alts hi _ ih =>
      simp only [Bool.L.probe] at h ⊢
      split at h
      · cases h
      · rename_i d hl
        have hn : D.canon i ≠ c := fun e => by rw [e, hc] at hl; cases hl
        rw [canon_choose hD hc, lookup_cons, ite_eq_right hn, hl]
        split at h
        · rename_i k hp
          simp only [hp]
          exact ih k (pick_lt hp) h
        · cases h
    | hole hi =>
      simp only [Bool.L.probe, Bool.L.resolve] at h
      split at h
      · rename_i hl; cases h; exact hv _ rfl hl
      all_goals cases h
    | @guard g cs x hg _ ih =>
      simp only [Bool.L.probe] at h ⊢
      split at h
      · rename_i hk
        cases cs with
        | bind bs => simp only [ok_choose hW hR hD hL hc k (hg bs rfl) hk]; exact ih h
        | atom => cases hk
      all_goals cases h
  constructor
  · exact go 0 _ fun i e _ => by simp only [Bool.L.resolve, canon_choose hD hc, e, lookup_cons, ite_true]
  · exact go 1 _ fun i e _ => by simp only [Bool.L.resolve, canon_choose hD hc, e, lookup_cons, ite_true]

end Choose

/-! ## A finished search, in any order -/

section Runs

variable {α : Type}

/-- Two accounts together. -/
def both (l l' : Account α) : Account α := ⟨l.answers ++ l'.answers, l.failed ++ l'.failed, l.cut ++ l'.cut⟩

/-- The same paths, perhaps in another order. -/
structure Alike (l l' : Account α) : Prop where
  answers : l.answers.Perm l'.answers
  failed : l.failed.Perm l'.failed
  cut : l.cut.Perm l'.cut

theorem Alike.refl (l : Account α) : Alike l l := ⟨.refl _, .refl _, .refl _⟩
theorem Alike.symm {l l' : Account α} (h : Alike l l') : Alike l' l := ⟨h.answers.symm, h.failed.symm, h.cut.symm⟩
theorem Alike.trans {l l' l'' : Account α} (h : Alike l l') (h' : Alike l' l'') : Alike l l'' :=
  ⟨h.answers.trans h'.answers, h.failed.trans h'.failed, h.cut.trans h'.cut⟩
theorem Alike.both {l₁ l₂ m₁ m₂ : Account α} (h : Alike l₁ l₂) (h' : Alike m₁ m₂) : Alike (both l₁ m₁) (both l₂ m₂) :=
  ⟨h.answers.append h'.answers, h.failed.append h'.failed, h.cut.append h'.cut⟩

theorem both_comm (l l' : Account α) : Alike (both l l') (both l' l) :=
  ⟨List.perm_append_comm, List.perm_append_comm, List.perm_append_comm⟩

theorem both_assoc (l l' l'' : Account α) : both (both l l') l'' = both l (both l' l'') := by
  simp only [both, List.append_assoc]

theorem file_both (l l' : Account α) (D : DecisionMap) (p : Probe α) : (both l l').file D p = both (l.file D p) l' := by
  cases p <;> rfl

theorem file_both_right (l l' : Account α) (D : DecisionMap) (p : Probe α) :
    Alike (both l (l'.file D p)) (both (l.file D p) l') := by
  cases p with
  | value => exact ⟨List.perm_middle, .refl _, .refl _⟩
  | fail => exact ⟨.refl _, List.perm_middle, .refl _⟩
  | cut => exact ⟨.refl _, .refl _, List.perm_middle⟩
  | _ => exact .refl _

variable [Normalize α]

/-- **The search of `t` from the waiting maps `q` finishes with the account `l` after `N` nodes.** The nodes are taken depth
first here. The runtime takes them breadth first, with the same nodes (`tour_runs`). -/
inductive Runs (t : α) : List DecisionMap → Account α → Nat → Prop
  | nil : Runs t [] .empty 0
  | cons {D : DecisionMap} {q : List DecisionMap} {l l' : Account α} {m n : Nat} : Runs t (kids t D) l m → Runs t q l' n →
      Runs t (D :: q) ((both l l').file D (Normalize.probe D t)) (m + n + 1)

theorem Runs.append {t : α} {q q' : List DecisionMap} {l l' : Account α} {m n : Nat} (h : Runs t q l m) (h' : Runs t q' l' n) :
    Runs t (q ++ q') (both l l') (m + n) := by
  induction h with
  | nil => rw [Nat.zero_add]; exact h'
  | @cons D q a b m₁ m₂ hk _ _ ih =>
    rw [← file_both, both_assoc, Nat.add_right_comm, Nat.add_assoc m₁]
    exact .cons hk ih

theorem Runs.split {t : α} : ∀ {q q' : List DecisionMap} {l : Account α} {N : Nat}, Runs t (q ++ q') l N →
    (∃ a m, Runs t q a m) ∧ ∃ a m, Runs t q' a m
  | [], _, _, _, h => ⟨⟨_, _, .nil⟩, _, _, h⟩
  | _ :: _, _, _, _, .cons hk h => have ⟨⟨_, _, h₁⟩, h₂⟩ := Runs.split h; ⟨⟨_, _, .cons hk h₁⟩, h₂⟩

/-- **What the runtime's loop does with such a search**: with `N` nodes or more it finishes, with the same paths, and with fewer
something waits. -/
theorem tour_runs (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Account α) {l : Account α} {N : Nat},
    Runs t (front ++ back.reverse) l N →
    (N ≤ b → (tour t b front back r).2 = [] ∧ Alike (tour t b front back r).1 (both l r)) ∧
    (b < N → (tour t b front back r).2 ≠ []) := by
  have step : ∀ {D : DecisionMap} {q : List DecisionMap} {l r : Account α} {N : Nat}, Runs t (D :: q) l N →
      ∃ l' n, N = n + 1 ∧ Runs t (q ++ kids t D) l' n ∧
        Alike (both l' (r.file D (Normalize.probe D t))) (both l r) := by
    intro D q l r N h
    cases h with
    | cons hk hq =>
      refine ⟨_, _, congrArg (· + 1) (Nat.add_comm _ _), hq.append hk, ?_⟩
      refine (file_both_right _ _ _ _).trans ?_
      rw [← file_both, ← file_both]
      have : ∀ {x y : Account α}, Alike x y → ∀ p : Probe α, Alike (x.file D p) (y.file D p) := by
        intro x y h p
        cases p with
        | value => exact ⟨h.answers.cons _, h.failed, h.cut⟩
        | fail => exact ⟨h.answers, h.failed.cons _, h.cut⟩
        | cut => exact ⟨h.answers, h.failed, h.cut.cons _⟩
        | _ => exact h
      exact this ((both_comm _ _).both (.refl _)) _
  intro b
  induction b with
  | zero =>
    intro front back r l N h
    simp only [tour]
    generalize front ++ back.reverse = q at h
    cases h with
    | nil => exact ⟨fun _ => ⟨rfl, .refl _⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | cons => exact ⟨fun h => absurd h (Nat.not_succ_le_zero _), fun _ h => nomatch h⟩
  | succ b ih =>
    intro front back r l N h
    cases front with
    | cons D front =>
      obtain ⟨l', n, rfl, h', e⟩ := step (r := r) h
      have := ih front ((kids t D).reverse ++ back) (r.file D (Normalize.probe D t)) (l := l') (N := n) (by
        rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc]; exact h')
      exact ⟨fun hb => (this.1 (Nat.le_of_succ_le_succ hb)).imp id (·.trans e), fun hb => this.2 (Nat.lt_of_succ_lt_succ hb)⟩
    | nil =>
      simp only [tour]
      cases hb : back.reverse with
      | nil =>
        rw [hb] at h
        cases h
        exact ⟨fun _ => ⟨rfl, .refl _⟩, fun h => absurd h (Nat.not_lt_zero _)⟩
      | cons D front =>
        rw [hb] at h
        obtain ⟨l', n, rfl, h', e⟩ := step (r := r) h
        have := ih front (kids t D).reverse (r.file D (Normalize.probe D t)) (l := l') (N := n) (by
          rw [List.reverse_reverse]; exact h')
        exact ⟨fun hb => (this.1 (Nat.le_of_succ_le_succ hb)).imp id (·.trans e), fun hb => this.2 (Nat.lt_of_succ_lt_succ hb)⟩

/-- Every search that finishes is one. -/
theorem runs_of_tour (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Account α), (tour t b front back r).2 = [] →
    ∃ l N, Runs t (front ++ back.reverse) l N := by
  have step : ∀ {D : DecisionMap} {q : List DecisionMap}, (∃ l N, Runs t (q ++ kids t D) l N) → ∃ l N, Runs t (D :: q) l N :=
    fun ⟨_, _, h⟩ => have ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := h.split; ⟨_, _, .cons h₂ h₁⟩
  intro b
  induction b with
  | zero => intro front back r h; rw [show front ++ back.reverse = [] from h]; exact ⟨_, _, .nil⟩
  | succ b ih =>
    intro front back r h
    cases front with
    | cons D front =>
      refine step ?_
      have := ih _ _ _ h
      rwa [List.reverse_append, List.reverse_reverse, ← List.append_assoc] at this
    | nil =>
      simp only [tour] at h
      cases hb : back.reverse with
      | nil => exact ⟨_, _, .nil⟩
      | cons D front =>
        rw [hb] at h
        refine step ?_
        have := ih _ _ _ h
        rwa [List.reverse_reverse] at this

/-- The runtime counts these nodes. -/
theorem bfs_nodes (t : α) : ∀ (b : Nat) (front back : List DecisionMap) (r : Result α) {l : Account α} {N : Nat},
    Runs t (front ++ back.reverse) l N → N ≤ b → (bfs t b front back r).nodes = r.nodes + N := by
  have step : ∀ {D : DecisionMap} {q : List DecisionMap} {l : Account α} {N : Nat}, Runs t (D :: q) l N →
      ∃ l' n, N = n + 1 ∧ Runs t (q ++ kids t D) l' n := fun h => by
    cases h with
    | cons hk hq => exact ⟨_, _, congrArg (· + 1) (Nat.add_comm _ _), hq.append hk⟩
  have one : ∀ (D : DecisionMap) (r : Result α) (p : Probe α), (record D r p).nodes = r.nodes + 1 := fun _ _ p => by
    cases p <;> rfl
  intro b
  induction b with
  | zero =>
    intro front back r l N h hb
    cases Nat.le_zero.mp hb
    cases front with
    | cons D front => obtain ⟨_, _, e, _⟩ := step h; cases e
    | nil => cases back with
      | nil => rfl
      | cons D back =>
        cases hr : (D :: back).reverse with
        | nil => rw [List.reverse_eq_nil_iff] at hr; cases hr
        | cons => rw [hr] at h; obtain ⟨_, _, e, _⟩ := step h; cases e
  | succ b ih =>
    intro front back r l N h hb
    cases front with
    | cons D front =>
      obtain ⟨l', n, rfl, h'⟩ := step h
      simp only [bfs, visit]
      rw [ih front _ _ (l := l') (N := n) (by
        rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc]; exact h') (Nat.le_of_succ_le_succ hb), one,
        Nat.add_assoc, Nat.add_comm 1]
    | nil =>
      simp only [bfs, visit]
      cases hr : back.reverse with
      | nil => rw [hr] at h; cases h; rfl
      | cons D front =>
        rw [hr] at h
        obtain ⟨l', n, rfl, h'⟩ := step h
        show (bfs t b front _ _).nodes = _
        rw [ih front _ _ (l := l') (N := n) (by rw [List.reverse_reverse]; exact h') (Nat.le_of_succ_le_succ hb), one,
          Nat.add_assoc, Nat.add_comm 1]

/-- Terms with the same replies have the same search, in every detail. -/
theorem bfs_same {t t' : α} (h : ∀ D, Normalize.probe D t = Normalize.probe D t') : ∀ (b : Nat) (front back : List DecisionMap)
    (r : Result α), bfs t b front back r = bfs t' b front back r
  | 0, [], [], _ | 0, _ :: _, _, _ | 0, [], _ :: _, _ => rfl
  | b + 1, D :: front, back, r => by simp only [bfs, visit, h]; exact bfs_same h b _ _ _
  | b + 1, [], back, r => by
    simp only [bfs, visit, h]
    split
    · rfl
    · exact bfs_same h b _ _ _

/-- One round of the runtime, by the finished search. -/
theorem searchAt_runs {P : Program α} {n b N : Nat} {l : Account α} (h : Runs (P n Supply.root) [[]] l N) :
    ((searchAt P n b).flags.budgetCut = false ↔ N ≤ b) ∧
    (N ≤ b → (searchAt P n b).answers.Perm l.answers ∧ (searchAt P n b).nodes = N) := by
  obtain ⟨r₁, _, r₃⟩ := searchAt_round P n b
  have := tour_runs _ b [[]] [] .empty h
  refine ⟨?_, fun hb => ⟨?_, (bfs_nodes _ b [[]] [] _ h hb).trans (Nat.zero_add N)⟩⟩
  · rw [r₃]
    constructor
    · intro e
      refine Nat.le_of_not_lt fun hb => this.2 hb ?_
      change (!(round _ b).2.isEmpty) = false at e
      show (round (P n Supply.root) b).2 = []
      cases hr : (round (P n Supply.root) b).2 with
      | nil => rfl
      | cons => rw [hr] at e; cases e
    · intro hb
      rw [show (round (P n Supply.root) b).2 = [] from (this.1 hb).1]; rfl
  · rw [r₁]
    refine (List.reverse_perm _).trans ((this.1 hb).2.answers.trans ?_)
    show (l.answers ++ []).Perm _
    rw [List.append_nil]

theorem runs_of_searchAt {P : Program α} {n b : Nat} (h : (searchAt P n b).flags.budgetCut = false) :
    ∃ l N, Runs (P n Supply.root) [[]] l N := by
  refine runs_of_tour _ b [[]] [] .empty ?_
  rw [(searchAt_round P n b).2.2] at h
  show (round (P n Supply.root) b).2 = []
  cases hr : (round (P n Supply.root) b).2 with
  | nil => rfl
  | cons => rw [hr] at h; cases h

end Runs

/-! ## What the last demand does to a search -/

/-- **The two answers that an open answer stands for.** An answer that is a bit stays. -/
def halves (a : Answer Bool.L) : List (Answer Bool.L) := match a.value with
  | .hole i => [⟨.false, (i, .ctor 0 0) :: a.map⟩, ⟨.true, (i, .ctor 1 0) :: a.map⟩]
  | _ => [a]

/-- Whether the answer is an unknown. -/
def unread (a : Answer Bool.L) : Bool := match a.value with
  | .hole _ => true
  | _ => false

/-- The number of open answers. -/
def opens (l : List (Answer Bool.L)) : Nat := l.countP unread

theorem halves_length : ∀ l : List (Answer Bool.L), (l.flatMap halves).length = l.length + opens l
  | [] => rfl
  | ⟨v, D⟩ :: l => by
    have ih := halves_length l
    unfold opens at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons, List.length_cons]
    cases v with
    | hole i => show 2 + _ = _ + 1 + (_ + 1); omega
    | _ => show 1 + _ = _ + 1 + (_ + 0); omega

def halved (l : Account Bool.L) : Account Bool.L := ⟨l.answers.flatMap halves, l.failed, l.cut⟩

theorem halved_both (l l' : Account Bool.L) : halved (both l l') = both (halved l) (halved l') := by
  simp only [halved, both, List.flatMap_append]

section Read

variable {W : World} (hW : (W.map Prod.fst).Nodup) (hR : Roots W) {t : Bool.L} (ht : Within W t) (hG : Bool.L.Good [] t)

/-- The nodes of a tree: maps that are linked and well scoped. -/
def Sound (W : World) (D : DecisionMap) : Prop := D.WellScoped ∧ Linked W D

include hW hR ht hG in
theorem sound_kids {D : DecisionMap} (hD : Sound W D) : ∀ E ∈ kids t D, Sound W E := fun E hE => by
  refine ⟨Simulates.children_ws hD.1 hG (ScopeIn.nil _) E hE, ?_⟩
  have hp := probe_hands hW hR hD.2 ht
  change E ∈ children D (Bool.L.probe D t) at hE
  cases h : Bool.L.probe D t with
  | need i ars =>
    rw [h] at hE hp
    obtain ⟨n, hi, rfl⟩ := hp
    exact branchMaps_linked hi hD.2 n 0 (Nat.zero_add n) E hE
  | assume i D' =>
    rw [h] at hE hp
    cases List.mem_singleton.mp hE; exact hp
  | _ => rw [h] at hE; cases hE

/-- The term with the last match. -/
abbrev asked (n : Nat) (t : Bool.L) : Bool.L := test .true .false (n + 1) t

theorem ask_same {p : Probe Bool.L} (h : ∀ i, p ≠ .value (.hole i)) : ask p = p := by
  cases p with
  | value v => cases v with
    | hole i => exact (h i rfl).elim
    | _ => rfl
  | _ => rfl

theorem kids_asked (n : Nat) {D : DecisionMap} (h : ∀ i, Bool.L.probe D t ≠ .value (.hole i)) :
    kids (asked n t) D = kids t D := by
  show children D (Bool.L.probe D (asked n t)) = children D (Bool.L.probe D t)
  rw [probe_read, ask_same h]

theorem open_dec (p : Probe Bool.L) : (∃ i, p = .value (.hole i)) ∨ ∀ i, p ≠ .value (.hole i) := by
  cases p with
  | value v => cases v with
    | hole i => exact .inl ⟨i, rfl⟩
    | _ => exact .inr fun _ h => by cases h
  | _ => exact .inr fun _ h => by cases h

include hW hR ht hG in
/-- **The search with the demand**: the same finished paths, with each open answer in two halves, and two nodes more for each. -/
theorem runs_asked (n : Nat) {q : List DecisionMap} {l : Account Bool.L} {N : Nat} (h : Runs t q l N) :
    (∀ D ∈ q, Sound W D) → Runs (asked n t) q (halved l) (N + 2 * opens l.answers) := by
  induction h with
  | nil => exact fun _ => .nil
  | @cons D q l l' m m' hk _ ihk ihq =>
    intro hq
    have hD := hq D List.mem_cons_self
    have ihk := ihk (sound_kids hW hR ht hG hD)
    have ihq := ihq fun E hE => hq E (List.mem_cons_of_mem _ hE)
    have sum : opens (both l l').answers = opens l.answers + opens l'.answers := List.countP_append
    rcases open_dec (Bool.L.probe D t) with ⟨i, hp⟩ | hp
    · have hkid : kids t D = [] := by show children D (Bool.L.probe D t) = []; rw [hp]; rfl
      rw [hkid] at hk
      cases hk
      have hn : Normalize.probe D (asked n t) = .need i [0, 0] := (probe_read n D t).trans (by rw [hp]; rfl)
      obtain ⟨h₀, h₁⟩ := probe_choose hW hR hD.1 hD.2 ht hp
      have leaf : ∀ {E : DecisionMap} {v : Bool.L}, Bool.L.probe E t = .value v → (∀ i, v ≠ .hole i) →
          ∀ {q a m}, Runs (asked n t) q a m → Runs (asked n t) (E :: q) (a.file E (.value v)) (m + 1) := by
        intro E v he hv q a m hr
        have e : Normalize.probe E (asked n t) = .value v :=
          (probe_read n E t).trans (by rw [he]; exact ask_same fun i h => hv i (by cases h; rfl))
        have := Runs.cons (t := asked n t) (D := E) (q := q) (l := .empty) (m := 0)
          (by rw [show kids (asked n t) E = [] by show children E (Normalize.probe E _) = []; rw [e]; rfl]; exact .nil) hr
        rw [e, Nat.zero_add] at this
        exact this
      have two := leaf h₀ (fun _ h => nomatch h) (leaf h₁ (fun _ h => nomatch h) .nil)
      have := Runs.cons (t := asked n t) (D := D) (by
        show Runs _ (children D (Normalize.probe D _)) _ _; rw [hn]; exact two) ihq
      rw [hn] at this
      show Runs _ _ (halved ((both .empty l').file D (Bool.L.probe D t))) _
      have num : (0 + m' + 1) + 2 * opens ((both .empty l').file D (Bool.L.probe D t)).answers =
          (0 + 1 + 1) + (m' + 2 * opens l'.answers) + 1 := by
        rw [hp]
        have : opens ((both .empty l').file D (.value (.hole i))).answers = opens l'.answers + 1 := by
          unfold opens; exact List.countP_cons
        rw [this]; omega
      show Runs _ _ _ ((0 + m' + 1) + 2 * opens ((both .empty l').file D (Bool.L.probe D t)).answers)
      rw [num, hp]
      exact this
    · have := Runs.cons (t := asked n t) (D := D) (by rw [kids_asked n hp]; exact ihk) ihq
      have e : Normalize.probe D (asked n t) = Bool.L.probe D t := (probe_read n D t).trans (ask_same hp)
      rw [e, ← halved_both] at this
      have same : ∀ a : Account Bool.L, (halved a).file D (Bool.L.probe D t) = halved (a.file D (Bool.L.probe D t)) ∧
          opens (a.file D (Bool.L.probe D t)).answers = opens a.answers := by
        intro a
        cases h : Bool.L.probe D t with
        | value v => cases v with
          | hole i => exact (hp i h).elim
          | _ => exact ⟨rfl, List.countP_cons⟩
        | _ => exact ⟨rfl, rfl⟩
      rw [(same _).1] at this
      show Runs _ _ (halved ((both l l').file D (Bool.L.probe D t))) _
      have num : (m + m' + 1) + 2 * opens ((both l l').file D (Bool.L.probe D t)).answers =
          (m + 2 * opens l.answers) + (m' + 2 * opens l'.answers) + 1 := by
        rw [(same _).2, sum]; omega
      show Runs _ _ _ ((m + m' + 1) + 2 * opens ((both l l').file D (Bool.L.probe D t)).answers)
      rw [num]
      exact this

/-- If the search with the demand finishes, so does the one without. -/
theorem runs_of_asked (n : Nat) {q : List DecisionMap} {l : Account Bool.L} {N : Nat} (h : Runs (asked n t) q l N) :
    ∃ l' N', Runs t q l' N' := by
  induction h with
  | nil => exact ⟨_, _, .nil⟩
  | @cons D q l l' m m' _ _ ihk ihq =>
    obtain ⟨_, _, hq⟩ := ihq
    rcases open_dec (Bool.L.probe D t) with ⟨i, hp⟩ | hp
    · exact ⟨_, _, .cons (by show Runs t (children D (Bool.L.probe D t)) _ _; rw [hp]; exact .nil) hq⟩
    · rw [kids_asked n hp] at ihk
      obtain ⟨_, _, hk⟩ := ihk
      exact ⟨_, _, .cons hk hq⟩

end Read

/-! ## Reading an open answer as `false` -/

/-- The share of the open answers that belongs to `true`. -/
def missed (W : World) : List (Answer Bool.L) → Nat
  | [] => 0
  | a :: l => (match a.value with
    | .hole i => share W ((i, .ctor 1 0) :: a.map)
    | _ => 0) + missed W l

/-- Which alternative an entry names doesn't matter for the share. -/
theorem share_either (i : ID) (d d' : Decision) (D : DecisionMap) : ∀ W : World,
    share W ((i, d) :: D) = share W ((i, d') :: D)
  | [] => rfl
  | (j, n) :: W => by
    simp only [share, lookup_cons, share_either i d d' D W]
    by_cases h : j = i
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]

theorem shares_cons (W : World) (a : Answer Bool.L) (l : List (Answer Bool.L)) :
    shares W (a :: l) = share W a.map + shares W l := List.sum_cons

/-- **An open answer that is read as `false`** adds to `false` just what `true` loses. -/
theorem shares_halves {W : World} (hW : (W.map Prod.fst).Nodup) : ∀ l : List (Answer Bool.L),
    (∀ a ∈ l, ∀ i, a.value = .hole i → (i, 2) ∈ W ∧ a.map.lookup i = none) →
    shares W (occurrences bit true (l.flatMap halves)) = shares W (occurrences bit true l) + missed W l ∧
    shares W (occurrences bit false l) = shares W (occurrences bit false (l.flatMap halves)) + missed W l
  | [], _ => ⟨rfl, rfl⟩
  | ⟨v, D⟩ :: l, h => by
    obtain ⟨h₁, h₂⟩ := shares_halves hW l fun a ha => h a (List.mem_cons_of_mem _ ha)
    cases v with
    | hole i =>
      obtain ⟨hi, hl⟩ := h _ List.mem_cons_self i rfl
      have two : share W D = share W ((i, .ctor 0 0) :: D) + share W ((i, .ctor 1 0) :: D) := by
        rw [share_either i (.ctor 0 0) (.ctor 1 0), ← Nat.two_mul]
        refine (share_entry (c := i) List.mem_cons_self (fun hm => ?_) (fun j hj => ?_) hW hi).symm
        · have := isSome_iff.mpr hm; rw [hl] at this; cases this
        · rw [List.map_cons, List.mem_cons]; exact ⟨fun h => h.resolve_left hj, .inr⟩
      constructor
      · show shares W (⟨.true, _⟩ :: occurrences bit true (l.flatMap halves)) = shares W (occurrences bit true l) + (_ + _)
        rw [shares_cons, h₁, Nat.add_left_comm]
      · show shares W (⟨.hole i, D⟩ :: occurrences bit false l) =
          shares W (⟨.false, _⟩ :: occurrences bit false (l.flatMap halves)) + (_ + _)
        rw [shares_cons, shares_cons, h₂, two]
        show share W _ + share W _ + (_ + _) = share W _ + _ + (share W _ + _)
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (share W _) (shares W _)]
    | true =>
      constructor
      · show shares W (⟨.true, D⟩ :: occurrences bit true (l.flatMap halves)) =
          shares W (⟨.true, D⟩ :: occurrences bit true l) + (0 + _)
        rw [shares_cons, shares_cons, h₁, Nat.zero_add, Nat.add_assoc]
      · show shares W (occurrences bit false l) = shares W (occurrences bit false (l.flatMap halves)) + (0 + _)
        rw [Nat.zero_add]; exact h₂
    | _ =>
      constructor
      · show shares W (occurrences bit true (l.flatMap halves)) = shares W (occurrences bit true l) + (0 + _)
        rw [Nat.zero_add]; exact h₁
      · show shares W (⟨_, D⟩ :: occurrences bit false l) =
          shares W (⟨_, D⟩ :: occurrences bit false (l.flatMap halves)) + (0 + _)
        rw [shares_cons, shares_cons, h₂, Nat.zero_add, Nat.add_assoc]

theorem shares_perm (W : World) (g : Answer Bool.L → Bool) (v : Bool) {l l' : List (Answer Bool.L)} (h : l.Perm l') :
    shares W (occurrences g v l) = shares W (occurrences g v l') := by
  have : ∀ {a b : List Nat}, a.Perm b → a.sum = b.sum := fun h => by
    induction h with
    | nil => rfl
    | cons x _ ih => rw [List.sum_cons, List.sum_cons, ih]
    | swap x y l => simp only [List.sum_cons]; exact Nat.add_left_comm _ _ _
    | trans _ _ h h' => exact h.trans h'
  exact this ((h.filter _).map _)

/-! ## The source -/

end Cleap.REP39

namespace Cleap.REP31.Src

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP39

/-- **The last demand**: `match p with | true => true | false => false`. -/
def read {Γ : Nat} (p : Src Γ) : Src Γ := .test p (.lit true) (.lit false)

/-- Every result is read, whatever `p` returns. -/
theorem read_settled (p : Src 0) : p.read.settled = true := rfl

/-- No draw is added, and none is written twice. -/
theorem read_draws {Γ : Nat} (p : Src Γ) : p.read.draws = p.draws := List.append_nil _

theorem read_fresh {Γ : Nat} {p : Src Γ} : p.read.Fresh ↔ p.Fresh := by unfold Fresh; rw [read_draws]

theorem read_world (ι : Names) {Γ : Nat} (p : Src Γ) : p.read.world ι = p.world ι := by unfold world; rw [read_draws]

/-- **The same results**, each as often as before and in the same order, with failures. Labels don't matter. -/
theorem read_outcomes {Γ : Nat} (p : Src Γ) (env : Fin Γ → Option Bool) : p.read.outcomes env = p.outcomes env := by
  show (p.outcomes env).flatMap _ = _
  induction p.outcomes env with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih]
    match x with
    | none | some true | some false => rfl

theorem read_ways (p : Src 0) (v : Bool) : p.read.ways v = p.ways v := by unfold ways; rw [read_outcomes]

/-- **REP31's count for every program with fresh labels**, whether or not it reads its result. The premises that are left are
freshness and a node budget that sufficed for the longer search. -/
theorem count_read {p : Src 0} (hF : p.Fresh) {n budget : Nat}
    (hq : (searchAt p.read.run (n + 1) budget).flags.budgetCut = false) (v : Bool) :
    p.ways v = shares (p.world .top) (occurrences bit v (searchAt p.read.run (n + 1) budget).answers) := by
  rw [← read_ways, ← read_world .top p]
  exact count_ways (read_fresh.mpr hF) (read_settled p) hq v

/-- **If the result was read already, nothing changes**: the same answers in the same order, flags and number of nodes, for
every budget. Freshness isn't needed. -/
theorem read_same {p : Src 0} (h : p.settled = true) (n budget : Nat) :
    searchAt p.read.run (n + 1) budget = searchAt p.run (n + 1) budget := by
  unfold searchAt
  rw [bfs_same (t := p.read.run (n + 1) Supply.root) (t' := p.run (n + 1) Supply.root)]
  intro D
  refine (probe_read n D _).trans (ask_same fun i hi => ?_)
  rcases probe_settled (lift_settled h (n + 1)) hi with e | e <;> cases e

section Trace

variable {p : Src 0} (hF : p.Fresh) (n : Nat)
include hF

theorem runs_read {l : Account Bool.L} {N : Nat} (h : Runs (p.run (n + 1) Supply.root) [[]] l N) :
    Runs (p.read.run (n + 1) Supply.root) [[]] (halved l) (N + 2 * opens l.answers) :=
  runs_asked (world_nodup hF) (world_roots p) (lift_within (ι := .top) (n + 1) p (fun _ he => he) fun x => nomatch x)
    (lift_good (n + 1) p (fun x => nomatch x) []) n h fun D hD => by
      cases List.mem_singleton.mp hD; exact ⟨DecisionMap.wellScoped_nil, linked_nil _⟩

/-- **What the demand changes in the search.** If `p` finishes within a budget, then
* the answers are the old ones with each open answer in two halves, up to the order;
* the search visits two more nodes for each open answer;
* the least budget that suffices grows by just as much. -/
theorem read_trace {budget : Nat} (hq : (searchAt p.run (n + 1) budget).flags.budgetCut = false) (budget' : Nat) :
    let before := searchAt p.run (n + 1) budget
    let after := searchAt p.read.run (n + 1) budget'
    let N := before.nodes + 2 * opens before.answers
    (after.flags.budgetCut = false ↔ N ≤ budget') ∧
    (N ≤ budget' → after.answers.Perm (before.answers.flatMap halves) ∧ after.nodes = N) := by
  obtain ⟨l, N, h⟩ := runs_of_searchAt hq
  obtain ⟨hp, hn⟩ := (searchAt_runs h).2 ((searchAt_runs h).1.mp hq)
  have h' := searchAt_runs (P := p.read.run) (b := budget') (runs_read hF n h)
  dsimp only
  rw [hn, show opens (searchAt p.run (n + 1) budget).answers = opens l.answers from hp.countP_eq _]
  exact ⟨h'.1, fun hb => ⟨(h'.2 hb).1.trans (hp.symm.flatMap_right _), (h'.2 hb).2⟩⟩

omit hF in
/-- **The nodes of `p` itself** are the least budget for `p`. So the two least budgets can be compared. -/
theorem least_budget {budget : Nat} (hq : (searchAt p.run (n + 1) budget).flags.budgetCut = false) (budget' : Nat) :
    (searchAt p.run (n + 1) budget').flags.budgetCut = false ↔ (searchAt p.run (n + 1) budget).nodes ≤ budget' := by
  obtain ⟨l, N, h⟩ := runs_of_searchAt hq
  rw [((searchAt_runs h).2 ((searchAt_runs h).1.mp hq)).2]
  exact (searchAt_runs h).1

omit hF in
/-- A budget for the longer search is one for `p`. -/
theorem read_budget {budget : Nat} (hq : (searchAt p.read.run (n + 1) budget).flags.budgetCut = false) :
    ∃ budget', (searchAt p.run (n + 1) budget').flags.budgetCut = false := by
  obtain ⟨_, _, h⟩ := runs_of_searchAt hq
  obtain ⟨_, N, h⟩ := runs_of_asked n h
  exact ⟨N, (searchAt_runs h).1.mpr (Nat.le_refl N)⟩

/-- **The same count without the longer search**: split the open answers of `p` afterwards. The budget is that of `p`. -/
theorem ways_halves {budget : Nat} (hq : (searchAt p.run (n + 1) budget).flags.budgetCut = false) (v : Bool) :
    p.ways v = shares (p.world .top) (occurrences bit v ((searchAt p.run (n + 1) budget).answers.flatMap halves)) := by
  obtain ⟨h₁, h₂⟩ := read_trace hF n hq _
  rw [count_read hF (h₁.mpr (Nat.le_refl _))]
  exact shares_perm _ _ _ (h₂ (Nat.le_refl _)).1

/-- **An open answer read as `false` gives a wrong count**: `true` loses the half of each open answer that belongs to it, and
`false` gets it. -/
theorem misread {budget : Nat} (hq : (searchAt p.run (n + 1) budget).flags.budgetCut = false) :
    let l := (searchAt p.run (n + 1) budget).answers
    let W := p.world .top
    p.ways true = shares W (occurrences bit true l) + missed W l ∧
    shares W (occurrences bit false l) = p.ways false + missed W l := by
  dsimp only
  rw [ways_halves hF n hq, ways_halves hF n hq]
  refine shares_halves (world_nodup hF) _ fun a ha i hi => ?_
  have hw := lift_within (ι := .top) (W := p.world .top) (n + 1) p (fun _ he => he) (env := nobody) fun x => nomatch x
  rw [(searchAt_round p.run (n + 1) budget).1] at ha
  have ha := List.mem_reverse.mp ha
  obtain ⟨d, hd⟩ := round_nodes _ budget a.map (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
  exact open_in (world_nodup hF) (world_roots p) (lift_linked_fresh hF (n + 1) d _ hd) hw
    ((round_honest _ budget).answers a ha |>.trans (by rw [hi]))

end Trace

/-! ## A demand that adds a draw -/

/-- `let x := p; ((x =:= true) &> true) <|> ((x =:= false) &> false)`: guess the bit, then compare. The draw is `k`. -/
def guess (k g g' : Nat) (p : Src 0) : Src 0 :=
  .bind p (.or k (.post (.eq g (.var 0) (.lit true)) (.lit true)) (.post (.eq g' (.var 0) (.lit false)) (.lit false)))

theorem guess_settled (k g g' : Nat) (p : Src 0) : (p.guess k g g').settled = true := rfl

/-- The extra draw, so every world is twice as large. -/
theorem guess_draws (k g g' : Nat) (p : Src 0) : (p.guess k g g').draws = p.draws ++ [(k, 2)] := rfl

/-- **Each way to draw becomes two**, a right guess and a wrong one that fails. So the ways of a value stay the same, and the
wrong guesses are the extra failures. -/
theorem guess_ways (k g g' : Nat) (p : Src 0) (v : Bool) :
    (p.guess k g g').ways v = p.ways v ∧ ((p.guess k g g').outcomes nobody).length = 2 * (p.outcomes nobody).length := by
  unfold ways
  show ((p.outcomes nobody).flatMap _).countP _ = _ ∧ ((p.outcomes nobody).flatMap _).length = _
  induction p.outcomes nobody with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    rw [List.flatMap_cons, List.countP_append, List.length_append, ih.1, ih.2, List.countP_cons, List.length_cons,
      Nat.mul_succ, Nat.add_comm _ 2, Nat.add_comm (List.countP _ l)]
    match x with
    | none | some true | some false => cases v <;> exact ⟨rfl, rfl⟩

end Cleap.REP31.Src
