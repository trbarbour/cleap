import Cleap.Bridge.REP165Ends

/-!
# Cleap.Bridge.REP177Crowd: the trees that go on have too many ends for one piece (step REP177)

Brief REP177 of the work packages after #1440 (#1508); doc/DESIGN.md D24, D33, Q22. Two pieces pass the nine tests, and
one of them ends at the start where the other one goes on with too few ends. Step REP165 asked for the place of the
ends that leave the tree `q`, and it needed the second run to exclude that both pieces have one in the same place.

Here nothing is asked about places. The trees that go on for a piece are parts of its own tree of runs. So their ends
are ends of the piece, and a piece has only so many that leave `q`: one for each run of `x₂` that leaves it and each own
run without `x₁` that doesn't end at the start. This holds for any weights that the environment allows.

* **`Places.least`**: the ends in the trees that go on are at most all ends of the piece.
* **`twin_crowd`**, `lone_crowd`: with too many of them the counts of whole pieces have no solution.
* `Rival`, `Alone`, `Crowd`, `Both`: the conditions, for a pair of weights. `alone_not`, `both_not`: they are enough.
* **`Many`**, `Met.many`: the condition on an environment, with a list of weights. Step REP165's is a special case.
* **`Many₂`**, **`many_env`**: for programs.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' : Pc} {v w : Bool} {ω : Wt} {q : Tr (Bool × Bool)}

/-! ## The ends in the trees that go on -/

/-- **The ends of the trees that go on are ends of the piece.** If each such tree has the weight `c` or more of ends
where `q` is left, the piece has that for each time the other one ends at the start. It may have others. -/
theorem Places.least (l : Late W s) {c : Nat}
    (h : ∀ x D, Cut W s R R' x D → Follows W s D → c ≤ wsum ω (hits W q) D) : ∀ {G G' : Tr (Bool × S)},
    Places W s R R' G G' → Rides W s G G' → c * wsum ω (opens W) G ≤ wsum ω (hits W q) G'
  | .leaf _, .leaf _, pl, _ => by
    rw [show wsum ω (opens W) (Tr.leaf _) = 0 from opens_kn pl.2.1]; exact Nat.zero_le _
  | .node p _ _, .node _ _ _, ⟨e, p₁, p₂⟩, ⟨f₁, f₂⟩ => by
    subst e
    have a := Nat.mul_le_mul_left (ω p false) (p₁.least l h f₁)
    have b := Nat.mul_le_mul_left (ω p true) (p₂.least l h f₂)
    show c * (_ * _ + _ * _) ≤ _ * _ + _ * _
    rw [Nat.mul_add, Nat.mul_left_comm c, Nat.mul_left_comm c]
    exact Nat.add_le_add a b
  | .leaf x, .node _ _ _, pl, f => by
    rcases pl with pl | pl
    · rw [show wsum ω (opens W) (Tr.leaf x) = 0 from opens_kn (pl.knows.imp fun _ h => h.1)]; exact Nat.zero_le _
    · rw [show wsum ω (opens W) (Tr.leaf x) = 1 from opens_not (pl.start ▸ l.wait), Nat.mul_one]
      exact h _ _ pl (f pl.start)
  | .node _ _ _, .leaf x, pl, _ => by
    rw [show wsum ω (opens W) (Tr.node _ _ _) = 0 from wsum_zero fun y hy =>
      opens_kn (pl.elim (fun c => c.knows.imp fun _ h => h.2 y hy) fun c => (c.past y hy).1)]
    exact Nat.zero_le _

/-! ## The counts -/

/-- Only one piece ends at the start. The trees that go on weigh `n`, and `c` of it leaves `q`. -/
theorem lone_crowd {K B n c κ u u' e : Nat} (i : 1 ≤ e) (le : n ≤ K) (bad : κ * (n - 1) < c * (K - n))
    (h₁ : u * K + u' * B + e = u' * n + u * B + K * e) (h₃ : u' * K + u * B + K * e = u * K + u' * B + n * e)
    (h : c * e ≤ κ * u') : False := by
  obtain ⟨g, rfl⟩ : ∃ g, K = n + g := ⟨K - n, by omega⟩
  rw [Nat.add_sub_cancel_left] at bad
  have a : u' * g + e = n * e := by simp only [Nat.mul_add] at h₁ h₃; omega
  have a : u' * g = (n - 1) * e := by rw [Nat.sub_mul, Nat.one_mul]; omega
  have x := Nat.mul_lt_mul_of_pos_right bad i
  have y := Nat.mul_le_mul_right g h
  rw [Nat.mul_assoc, ← a, ← Nat.mul_assoc] at x
  rw [Nat.mul_right_comm] at y
  omega

/-- Both pieces do, and all trees that go on weigh `n`. -/
theorem twin_crowd {K B n c κ u u' e e' : Nat} (i : 1 ≤ e) (le : n ≤ K) (bad : κ * (K - 1) < (c + κ) * (K - n))
    (h₁ : u * K + u' * B + e = u' * n + u * B + K * e) (h₂ : u' * K + u * B + e' = u * n + u' * B + K * e')
    (h : c * e' + κ * e ≤ κ * u) (h' : c * e + κ * e' ≤ κ * u') : False := by
  obtain ⟨g, rfl⟩ : ∃ g, K = n + g := ⟨K - n, by omega⟩
  rw [Nat.add_sub_cancel_left] at bad
  have a : (u + u') * g + (e + e') = (n + g) * (e + e') := by
    simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂ ⊢; omega
  have a : (u + u') * g = (n + g - 1) * (e + e') := by rw [Nat.sub_mul, Nat.one_mul]; omega
  have t : (c + κ) * (e + e') ≤ κ * (u + u') := by simp only [Nat.mul_add, Nat.add_mul]; omega
  have x := Nat.mul_lt_mul_of_pos_right bad (Nat.le_trans i (Nat.le_add_right e e'))
  have y := Nat.mul_le_mul_right g t
  rw [Nat.mul_assoc, ← a, ← Nat.mul_assoc] at x
  rw [Nat.mul_right_comm] at y
  omega

/-- The smallest of finitely many numbers. -/
theorem least_of {β : Type} (P : β → Prop) [DecidablePred P] (m : β → Nat) : ∀ (l : List β), (∃ x ∈ l, P x) →
    ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → m x ≤ m y
  | [], ⟨_, h, _⟩ => nomatch h
  | a :: l, h => by
    by_cases r : ∃ x ∈ l, P x
    · obtain ⟨x, hx, px, lx⟩ := least_of P m l r
      by_cases c : P a ∧ m a ≤ m x
      · exact ⟨a, List.mem_cons_self, c.1, fun y hy py => (List.mem_cons.mp hy).elim (fun e => e ▸ Nat.le_refl _)
          fun hy => Nat.le_trans c.2 (lx y hy py)⟩
      · refine ⟨x, List.mem_cons_of_mem _ hx, px, fun y hy py => (List.mem_cons.mp hy).elim (fun e => ?_)
          fun hy => lx y hy py⟩
        subst e
        exact Nat.le_of_not_le fun h => c ⟨py, h⟩
    · obtain ⟨x, hx, px⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, List.mem_cons_self, px, fun y hy py => (List.mem_cons.mp hy).elim (fun e => e ▸ Nat.le_refl _)
          fun hy => (r ⟨y, hy, py⟩).elim⟩
      · exact (r ⟨x, hx, px⟩).elim

/-! ## The condition on the environment -/

/-- The weight of the ends that show `q`. -/
def wmarks (ω : Wt) (q : Tr (Bool × Bool)) (D : Tr (Tr (Bool × Bool))) : Nat :=
  wsum ω (fun t => if t = q then 1 else 0) D

theorem hits_wmarks {D : Tr (Bool × S)} (k : ∀ y, D.Mem y → Knows W true y.2) :
    wsum ω (hits W q) D = wmarks ω q (shows W D) :=
  (wsum_congr fun y hy => by
    unfold hits
    by_cases e : look W y.2 = q
    · rw [ite_eq_left ⟨k y hy, e⟩, ite_eq_left e]
    · rw [ite_eq_right fun h => e h.2, ite_eq_right e]).trans (wsum_map _ _ _).symm

/-- A positive weight for each side of a choice. -/
def heavy (p : Nat × Nat) : Wt := sides (p.1 + 1) (p.2 + 1)

theorem heavy_counts (p : Nat × Nat) : Counts (heavy p) := fun _ b => by cases b <;> exact Nat.succ_pos _

section Condition

variable (W : World S) (s : S) (v w : Bool) (ω : Wt) (q : Tr (Bool × Bool))

/-- Another tree of one piece with too few ends that weighs as much as `D`. Where `D` goes on in one place, such a tree
may go on in another one. -/
def Rival (D D₁ : Tr (Tr (Bool × Bool))) : Prop :=
  D₁.size < (W.ask true s).size ∧ Held W s D₁ ∧ wsize ω D₁ = wsize ω D
instance {D : Tr (Tr (Bool × Bool))} : DecidablePred (Rival W s ω D) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The ends in the trees that go on are too many for one piece**, if the other one ends at the start and it never
does. -/
def Alone (D : Tr (Tr (Bool × Bool))) : Prop := Usable W s ω ∧ ∀ D₁ ∈ onward W s w, Rival W s ω D D₁ →
  wsum ω (hits W q) (W.ask true s) * (wsize ω D - 1) < wmarks ω q D₁ * (wsize ω (W.ask true s) - wsize ω D)
instance {D : Tr (Tr (Bool × Bool))} : Decidable (Alone W s w ω q D) := inferInstanceAs (Decidable (_ ∧ _))

/-- **They are too many for both pieces**, if each of them ends at the start and all trees that go on weigh the same. -/
def Crowd (D : Tr (Tr (Bool × Bool))) : Prop := ∀ D₁ ∈ onward W s w, Rival W s ω D D₁ →
  wsum ω (hits W q) (W.ask true s) * (wsize ω (W.ask true s) - 1) <
    (wmarks ω q D₁ + wsum ω (hits W q) (W.ask true s)) * (wsize ω (W.ask true s) - wsize ω D)
instance {D : Tr (Tr (Bool × Bool))} : Decidable (Crowd W s w ω q D) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- With these weights the trees `D` and `D'` can't go on for the two pieces: either by step REP132's counts of whole
pieces, or since they are too many. -/
def Both (D D' : Tr (Tr (Bool × Bool))) : Prop := Usable W s ω ∧
  (Twin (wsize ω (W.ask true s)) (wboth W s ω) (wsize ω D) (wsize ω D') ∨
    wsize ω D' = wsize ω D ∧ D'.size < (W.ask true s).size ∧ Crowd W s w ω q D)
instance {D D' : Tr (Tr (Bool × Bool))} : Decidable (Both W s w ω q D D') := inferInstanceAs (Decidable (_ ∧ _))

/-- **The tree `D` can't go on where the other piece ends at the start.** The list has weights to try. -/
structure Packed (ps : List (Nat × Nat)) (D : Tr (Tr (Bool × Bool))) : Prop where
  big : Waits q
  some : 1 ≤ leave W s q
  /-- The piece can't end elsewhere where the other one goes on. -/
  halt : ∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D) (wsize unit h.1) (wsize unit h.2)
  /-- Only one piece ends at the start. The second part is step REP165's and needs the second run. -/
  lone : Lone (runs₂ W s) (wboth W s unit) (wsize unit D) ∨
    (Level W s w q D ∧
      ¬ marks q D * wboth W s unit + leave W s q = marks q D * wsize unit D + leave W s q * wboth W s unit) ∨
    ∃ p ∈ ps, Alone W s w (heavy p) q D
  /-- Both pieces do, and the tree `D'` goes on for the other one. The third part is step REP165's and needs the second
  run. -/
  twin : ∀ D' ∈ onward W s w, (D'.size < (W.ask true s).size → Held W s D') →
    (∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D') (wsize unit h.1) (wsize unit h.2) ∨
      runs₂ W s ≤ wsize unit D') ∧ (Twin (runs₂ W s) (wboth W s unit) (wsize unit D) (wsize unit D') ∨
        SameTree D D' ∨ Level W s w q D ∧ Clash W s q D D' ∨
          ∃ p ∈ ps, Both W s w (heavy p) q D D')

instance {ps : List (Nat × Nat)} {D : Tr (Tr (Bool × Bool))} : Decidable (Packed W s w q ps D) :=
  decidable_of_iff (Waits q ∧ 1 ≤ leave W s q ∧
      (∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D) (wsize unit h.1) (wsize unit h.2)) ∧
      (Lone (runs₂ W s) (wboth W s unit) (wsize unit D) ∨ (Level W s w q D ∧
        ¬ marks q D * wboth W s unit + leave W s q = marks q D * wsize unit D + leave W s q * wboth W s unit) ∨
          ∃ p ∈ ps, Alone W s w (heavy p) q D) ∧
      ∀ D' ∈ onward W s w, (D'.size < (W.ask true s).size → Held W s D') →
        (∀ h ∈ halts W s w, BarsLe (wboth W s unit) (wsize unit D') (wsize unit h.1) (wsize unit h.2) ∨
          runs₂ W s ≤ wsize unit D') ∧ (Twin (runs₂ W s) (wboth W s unit) (wsize unit D) (wsize unit D') ∨
            SameTree D D' ∨ Level W s w q D ∧ Clash W s q D D' ∨
          ∃ p ∈ ps, Both W s w (heavy p) q D D'))
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- **The condition on the environment**: both fields show one value each, and no tree of one piece with too few ends
has room. -/
structure Many (ps : List (Nat × Nat)) : Prop where
  first : OneFirst W s v
  one : One W s w
  usable : Usable W s unit
  more : (W.ask true s).size ≤ (look W s).size
  few : ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Held W s D →
    ∃ q ∈ shown W w (W.ask true s), Packed W s w q ps D

instance {ps : List (Nat × Nat)} [Decidable (One W s w)] : Decidable (Many W s v w ps) :=
  decidable_of_iff (OneFirst W s v ∧ One W s w ∧ Usable W s unit ∧ (W.ask true s).size ≤ (look W s).size ∧
      ∀ D ∈ onward W s w, D.size < (W.ask true s).size → Held W s D →
        ∃ q ∈ shown W w (W.ask true s), Packed W s w q ps D)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

end Condition

/-- Step REP165's condition is a special case. -/
theorem Met.many {ps : List (Nat × Nat)} (h : Met W s v w) : Many W s v w ps :=
  ⟨h.first, h.one, h.usable, h.more, fun D a b c => (h.few D a b c).imp fun _ ⟨hq, b⟩ =>
    ⟨hq, b.big, b.some, b.halt, b.lone.imp_right fun g => .inl ⟨b.level, g⟩, fun D' i f =>
      ⟨(b.twin D' i f).1, .inr (.inr (.inl ⟨b.level, (b.twin D' i f).2⟩))⟩⟩⟩

/-! ## No tree with too few ends -/

/-- What the condition says of the trees that go on: a least weight of ends in them that leave `q`. -/
theorem rival_least (o : One W s w) (one : OneFirst W s v) (l : Late W s)
    (more : (W.ask true s).size ≤ (look W s).size) {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D)
    (f : Follows W s D) (few : D.size < (W.ask true s).size) (ω : Wt) (q : Tr (Bool × Bool)) :
    ∃ D₀ ∈ onward W s w, Rival W s ω (shows W D) D₀ ∧ ∀ {P P' : Pc} {x₁ : Bool × S} {D₁ : Tr (Bool × S)},
      Cut W s P P' x₁ D₁ → Follows W s D₁ → D₁.size < (W.ask true s).size → wsize ω D₁ = wsize ω D →
        wmarks ω q D₀ ≤ wsum ω (hits W q) D₁ := by
  have rival : ∀ {P P' : Pc} {x₁ : Bool × S} {D₁ : Tr (Bool × S)}, Cut W s P P' x₁ D₁ → Follows W s D₁ →
      D₁.size < (W.ask true s).size → wsize ω D₁ = wsize ω D → Rival W s ω (shows W D) (shows W D₁) :=
    fun {_ _ _ D₁} c₁ f₁ g e => ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) g, held_few o one l more c₁ f₁ g,
      by rw [wsize_shows, wsize_shows, e]⟩
  obtain ⟨D₀, h₀, r₀, least⟩ := least_of (Rival W s ω (shows W D)) (wmarks ω q) (onward W s w)
    ⟨_, c.onward o l, rival c f few rfl⟩
  exact ⟨D₀, h₀, r₀, fun {_ _ _ _} c₁ f₁ g e => by
    rw [hits_wmarks fun y hy => ⟨w, c₁.knows o l y hy⟩]
    exact least _ (c₁.onward o l) (rival c₁ f₁ g e)⟩

/-- **One piece ends at the start and the other one never does**: the trees that go on have too many ends. -/
theorem alone_not (pos : Counts ω) (o : One W s w) (one : OneFirst W s v) (l : Late W s) (hR : Loc W s R R' R R')
    (more : (W.ask true s).size ≤ (look W s).size) {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D)
    (f : Follows W s D) (few : D.size < (W.ask true s).size) (big : Waits q) (few₁ : ∀ x D₁, Cut W s R R' x D₁ →
      D₁.size < (W.ask true s).size) (no : ∀ z T, ¬ Stop W s R R' z T) (no' : ∀ z T, ¬ Stop W s R' R z T)
    (none : ∀ x D₁, ¬ Cut W s R' R x D₁) : ¬ Alone W s w ω q (shows W D) := fun ⟨u, h⟩ => by
  have pl := places l hR c.apart
  have rd := rides (R := R) (R' := R') o l hR
  have all := fun x D₁ (c₁ : Cut W s R R' x D₁) => cut_same pos o l hR u c c₁
  have never : early W s ω R' = 0 := pl.none (fun _ _ c' => (none _ _ c').elim) rd
  obtain ⟨D₀, h₀, r₀, least⟩ := rival_least o one l more c f few ω q
  have bad := h D₀ h₀ r₀
  rw [wsize_shows] at bad
  have le : wsize ω D ≤ wsize ω (W.ask true s) := Nat.le_of_not_le fun g => by
    rw [Nat.sub_eq_zero_of_le g, Nat.mul_zero] at bad; exact Nat.not_lt_zero _ bad
  have g : _ * early W s ω R ≤ _ := pl.least (ω := ω) (q := q) l
    (fun x D₁ c₁ f₁ => least c₁ f₁ (few₁ x D₁ c₁) (all x D₁ c₁)) rd
  have g' := hits_start (ω := ω) o l big R'
  rw [never, Nat.mul_zero, Nat.add_zero] at g'
  have a := ways_le o l hR u.1 (pl.ways (a' := 0) pos l no all fun _ _ c' => (none _ _ c').elim)
  have a' := ways_le o l hR.symm u.1 (pl.symm.ways (a := 0) pos l no' (fun _ _ c' => (none _ _ c').elim) all)
  rw [never, Nat.mul_zero, Nat.mul_zero] at a a'
  exact lone_crowd (opens_pos_w pos l c.mem c.start) le bad (cut_eq o l hR u.1 c)
    (by unfold early at a a'; omega) (g' ▸ g)

/-- **Each piece ends at the start where the other one goes on**: the trees that go on have too many ends. -/
theorem both_not (pos : Counts ω) (o : One W s w) (one : OneFirst W s v) (l : Late W s) (hR : Loc W s R R' R R')
    (more : (W.ask true s).size ≤ (look W s).size) {x x' : Bool × S} {D D' : Tr (Bool × S)} (c : Cut W s R R' x D)
    (c' : Cut W s R' R x' D') (f : Follows W s D) (few : D.size < (W.ask true s).size) (big : Waits q)
    (few₁ : ∀ x D₁, Cut W s R R' x D₁ → D₁.size < (W.ask true s).size)
    (few₂ : (shows W D').size < (W.ask true s).size → ∀ x D₁, Cut W s R' R x D₁ → D₁.size < (W.ask true s).size)
    (no : ∀ z T, ¬ Stop W s R R' z T) (no' : ∀ z T, ¬ Stop W s R' R z T) :
    ¬ Both W s w ω q (shows W D) (shows W D') := fun ⟨u, h⟩ => by
  have pl := places l hR c.apart
  have rd := rides (R := R) (R' := R') o l hR
  have all := fun x D₁ (c₁ : Cut W s R R' x D₁) => cut_same pos o l hR u c c₁
  have all' := fun x D₁ (c₁ : Cut W s R' R x D₁) => cut_same pos o l hR.symm u c' c₁
  have i : 1 ≤ early W s ω R := opens_pos_w pos l c.mem c.start
  have i' : 1 ≤ early W s ω R' := opens_pos_w pos l c'.mem c'.start
  have e₁ := cut_eq o l hR u.1 c
  have e₂ := cut_eq o l hR.symm u.1 c'
  rw [wsize_shows, wsize_shows] at h
  rcases h with t | ⟨n, small, t⟩
  · have a := ways_le o l hR u.1 (pl.ways pos l no all all')
    have a' := ways_le o l hR.symm u.1 (pl.symm.ways pos l no' all' all)
    exact twin_not t i i' (opens_le l _) (opens_le l _) e₁ e₂ (by unfold early at a a' ⊢; omega)
  · have all'' := fun x D₁ (c₁ : Cut W s R' R x D₁) => (all' x D₁ c₁).trans n
    obtain ⟨D₀, h₀, r₀, least⟩ := rival_least o one l more c f few ω q
    have bad := t D₀ h₀ r₀
    rw [wsize_shows] at bad
    have le : wsize ω D ≤ wsize ω (W.ask true s) := Nat.le_of_not_le fun g => by
      rw [Nat.sub_eq_zero_of_le g, Nat.mul_zero] at bad; exact Nat.not_lt_zero _ bad
    have g : _ * early W s ω R ≤ _ := pl.least (ω := ω) (q := q) l
      (fun x D₁ c₁ f₁ => least c₁ f₁ (few₁ x D₁ c₁) (all x D₁ c₁)) rd
    have g' : _ * early W s ω R' ≤ _ := pl.symm.least (ω := ω) (q := q) l
      (fun x D₁ c₁ f₁ => least c₁ f₁ (few₂ small x D₁ c₁) (all'' x D₁ c₁)) rd.symm
    rw [n] at e₂
    have y := hits_start (ω := ω) o l big R
    have y' := hits_start (ω := ω) o l big R'
    exact twin_crowd i le bad e₁ e₂ (y ▸ Nat.add_le_add_right g' _) (y' ▸ Nat.add_le_add_right g _)

/-- **The two pieces pass the nine tests, and one ends at the start: then the other one does not go on with fewer ends
than there are runs of `x₂`.** -/
theorem not_few_many {ps : List (Nat × Nat)} (h : Many W s v w ps) (l : Late W s) (hR : Loc W s R R' R R')
    {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) (f : Follows W s D) : ¬ D.size < (W.ask true s).size := by
  intro few
  have o := h.one
  have pos : Counts unit := fun _ _ => Nat.le_refl 1
  have u := h.usable
  obtain ⟨q, _, b⟩ := h.few _ (c.onward o l)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) few) (held_few o h.first l h.more c f few)
  have pl := places l hR c.apart
  have rd := rides (R := R) (R' := R') o l hR
  have two : 2 ≤ wsize unit (W.ask true s) := Nat.le_trans (two_of_not l.wait) (sum_le_wsum pos _)
  have few' : wsize unit D < wsize unit (W.ask true s) := by rw [wsize_unit, wsize_unit]; exact few
  have all := fun x D₁ (c₁ : Cut W s R R' x D₁) => cut_same pos o l hR u c c₁
  have size_few : ∀ {D₁ : Tr (Bool × S)}, wsize unit D₁ = wsize unit D → D₁.size < (W.ask true s).size := fun e => by
    rw [← wsize_unit, ← wsize_unit, e]; exact few'
  have hs := hits_start (ω := unit) o l b.big
  have e₁ := cut_eq o l hR u.1 c
  have i₁ : 1 ≤ early W s unit R := opens_pos_w pos l c.mem c.start
  -- where a piece ends and knows `x₂`
  have bar : ∀ {R R' : Pc} {x z : Bool × S} {D T : Tr (Bool × S)}, Loc W s R R' R R' → Cut W s R R' x D →
      Stop W s R R' z T → BarsLe (wboth W s unit) (wsize unit (shows W D)) (wsize unit (look W z.2))
        (wsize unit (shows W T)) → False := fun {R R' _ z _ _} hR c st h => by
    obtain ⟨e, i, _, n⟩ := stop_eq (ω := unit) o hR l pos st
    rw [wsize_shows, wsize_shows] at h
    have kz : Knows W true z.2 := st.knows.imp fun _ h => h.1
    have big : 2 ≤ (look W z.2).size := Nat.lt_of_not_le fun g => n (knows_of_size (size_look kz ▸ g))
    have a := hits_start (ω := unit) o l (q := look W z.2) big R
    have one : 1 ≤ wsum unit (hits W (look W z.2)) (run W R s) := by
      have a : hits W (look W z.2) z = 1 := ite_eq_left ⟨kz, rfl⟩
      exact Nat.le_trans (a ▸ mem_le st.mem) (sum_le_wsum pos _)
    refine barsLe_not two (Nat.lt_of_not_le fun g => ?_) i (by rw [wsize_unit]; exact big)
      (Nat.le_trans two (Nat.le_of_lt u.2)) (cut_eq o l hR u.1 c) e h
    have := Nat.mul_le_mul_left (wsum unit (hits W (look W z.2)) (W.ask true s)) g
    omega
  have no : ∀ z T, ¬ Stop W s R R' z T := fun z T st =>
    bar hR c st (b.halt _ (st.halts o l (stop_eq (ω := unit) o hR l pos st).2.2.2))
  -- the other piece ends elsewhere, and the trees that go on for it have no fewer ends than `x₂` has runs
  have less : ∀ {z : Bool × S} {T : Tr (Bool × S)} {a' : Nat}, Stop W s R' R z T →
      wsize unit (W.ask true s) ≤ a' → (∀ x D₁, Cut W s R' R x D₁ → wsize unit D₁ = a') → False :=
    fun {z T a'} st i' all' => by
    have e := ways_le o l hR u.1 (pl.ways pos l no all all')
    have lt := (stop_eq (ω := unit) o hR.symm l pos st).2.2.1
    have a := Nat.mul_le_mul_right (early W s unit R) (Nat.le_of_lt few')
    have a' := Nat.mul_le_mul_right (early W s unit R') i'
    obtain ⟨g, hg⟩ : ∃ g, wboth W s unit = wsize unit (W.ask true s) + g := ⟨_, (Nat.add_sub_cancel' (Nat.le_of_lt
      u.2)).symm⟩
    have j : 1 ≤ g := by have := u.2; omega
    have := Nat.mul_lt_mul_of_pos_right lt j
    rw [hg, Nat.mul_add, Nat.mul_add] at e
    omega
  -- with `Level` all trees that go on have equally many ends which leave `q`
  have level : Level W s w q (shows W D) → ∀ {R R' : Pc} {x : Bool × S} {D₁ : Tr (Bool × S)}, Cut W s R R' x D₁ →
      Follows W s D₁ → wsize unit D₁ = wsize unit D → wsum unit (hits W q) D₁ = marks q (shows W D) :=
    fun lv {_ _ _ D₁} c₁ f₁ e => by
      rw [hits_marks fun y hy => ⟨w, c₁.knows o l y hy⟩]
      refine lv _ (c₁.onward o l) (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _)) (size_few e))
        (held_few o h.first l h.more c₁ f₁ (size_few e)) ?_
      rw [wsize_shows, wsize_shows, e]
  have cuts' : ∀ {x' : Bool × S} {D' : Tr (Bool × S)}, Cut W s R' R x' D' → ¬ Follows W s D' := fun {x' D'} c' f' => by
    have t := b.twin _ (c'.onward o l) fun g => held_few o h.first l h.more c' f'
      (Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _).symm) g)
    have all' := fun x D₁ (c₁ : Cut W s R' R x D₁) => cut_same pos o l hR.symm u c' c₁
    have no' : ∀ z T, ¬ Stop W s R' R z T := fun z T st => by
      rcases t.1 _ (st.halts o l (stop_eq (ω := unit) o hR.symm l pos st).2.2.2) with g | i
      · exact bar hR.symm c' st g
      · rw [wsize_shows (D := D')] at i
        exact less st i all'
    have e₂ := cut_eq o l hR.symm u.1 c'
    have i₂ : 1 ≤ early W s unit R' := opens_pos_w pos l c'.mem c'.start
    have t := t.2
    rw [wsize_shows, wsize_shows] at t
    unfold runs₂ at t
    have two_cuts : Twin (wsize unit (W.ask true s)) (wboth W s unit) (wsize unit D) (wsize unit D') → False :=
        fun t => by
      have a := ways_le o l hR u.1 (pl.ways pos l no all all')
      have a' := ways_le o l hR.symm u.1 (pl.symm.ways pos l no' all' all)
      exact twin_not t i₁ i₂ (opens_le l _) (opens_le l _) e₁ e₂ (by omega)
    rcases t with t | t | ⟨lv, t⟩ | ⟨p, _, t⟩
    · exact two_cuts t
    · exact excluded_same o l u hR no no' c c' t
    · -- as in step REP165
      unfold Clash at t
      rw [wsize_shows, wsize_shows] at t
      unfold runs₂ at t
      rcases t with t | t | ⟨n, ne, t⟩
      · exact two_cuts t
      · exact excluded_same o l u hR no no' c c' t
      · have all'' := fun x D₁ (c₁ : Cut W s R' R x D₁) => (all' x D₁ c₁).trans n
        rcases pl.meet (q := q) l no no' (fun x D₁ c₁ f₁ => level lv c₁ f₁ (all x D₁ c₁))
          (fun x D₁ c₁ f₁ => level lv c₁ f₁ (all'' x D₁ c₁)) rd (fun _ => id) (fun _ => id) hR.rests hR.reruns with
          ⟨y, y', m⟩ | ⟨a, a'⟩
        · -- both pieces end in one place
          have same := same_skips o l hR b.big m
          rw [n] at e₂
          rcases t with ⟨e, t⟩ | t | t
          · exact same_met o l hR m c c' e t
          · unfold Differs at t
            rw [show beyond unit (shows W D) (shows W D') = beyond unit D D' from beyond_map _ _ _ _] at t
            refine differs_not (cut_some pos o l hR u c) (Nat.le_trans (by decide) two) (Nat.le_of_lt few') t
              (e := early W s unit R) (B := wboth W s unit) (same ▸ e₁) ?_
            have := beyond_le o l hR (wsize_pos pos _) no no' all all'' same.symm
              (fun y hy => ⟨c.past y hy, c.knows o l y hy⟩) (c'.knows o l)
              ((look_same c.rests).symm.trans ((c.start.trans c'.start.symm) ▸ look_same c'.rests)) c.below c'.below pl
            exact same ▸ this
          · unfold Differs at t
            rw [show beyond unit (shows W D') (shows W D) = beyond unit D' D from beyond_map _ _ _ _] at t
            refine differs_not (cut_some pos o l hR.symm u c') (Nat.le_trans (by decide) two) (Nat.le_of_lt few') t
              (e := early W s unit R') (B := wboth W s unit) (same.symm ▸ e₂) ?_
            have := beyond_le o l hR.symm (wsize_pos pos _) no' no all'' all same
              (fun y hy => ⟨c'.past y hy, c'.knows o l y hy⟩) (c.knows o l)
              ((look_same c'.rests).symm.trans ((c'.start.trans c.start.symm) ▸ look_same c.rests)) c'.below c.below
              pl.symm
            exact same.symm ▸ this
        · have g := hs R
          have g' := hs R'
          rw [a] at g
          rw [a'] at g'
          rw [n] at e₂
          exact twin_met i₁ ne e₁ e₂ g g'
    · refine both_not (heavy_counts p) o h.first l hR h.more c c' f few b.big (fun x D₁ c₁ => size_few (all x D₁ c₁))
        (fun g x D₁ c₁ => ?_) no no' t
      rw [← wsize_unit, ← wsize_unit, all' x D₁ c₁, wsize_unit, wsize_unit]
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (size_map _ _).symm) g
  -- so only one piece ends at the start
  have never : early W s unit R' = 0 := pl.none (fun _ _ c' => cuts' c') rd
  have none : ∀ x D₁, ¬ Cut W s R' R x D₁ := fun _ _ c' =>
    absurd never (Nat.ne_of_gt (opens_pos_w pos l c'.mem c'.start))
  have no' : ∀ z T, ¬ Stop W s R' R z T := fun z T st =>
    less st (Nat.le_refl _) fun _ _ c' => (none _ _ c').elim
  have e₃ : wskip unit w R' * wsize unit (W.ask true s) + wskip unit w R * wboth W s unit +
      wsize unit (W.ask true s) * early W s unit R = wskip unit w R * wsize unit (W.ask true s) +
        wskip unit w R' * wboth W s unit + wsize unit D * early W s unit R := by
    have a := ways_le o l hR u.1 (pl.ways (a' := 0) pos l no all fun _ _ c' => (none _ _ c').elim)
    have a' := ways_le o l hR.symm u.1 (pl.symm.ways (a := 0) pos l no' (fun _ _ c' => (none _ _ c').elim) all)
    rw [never, Nat.mul_zero, Nat.mul_zero] at a a'
    omega
  have t := b.lone
  rw [wsize_shows] at t
  rcases t with t | ⟨lv, t⟩ | ⟨p, _, t⟩
  · exact lone_not t i₁ (opens_le l _) e₁ e₃
  rotate_left
  · exact alone_not (heavy_counts p) o h.first l hR h.more c f few b.big (fun x D₁ c₁ => size_few (all x D₁ c₁)) no no'
      none t
  rcases pl.meet (q := q) l no no' (fun x D₁ c₁ f₁ => level lv c₁ f₁ (all x D₁ c₁))
    (fun x D₁ c₁ _ => (none x D₁ c₁).elim) rd (fun _ => id) (fun _ => id) hR.rests hR.reruns with ⟨y, y', m⟩ | ⟨a, a'⟩
  · rw [same_skips o l hR b.big m] at e₃
    have := Nat.mul_lt_mul_of_pos_right few' i₁
    omega
  · have g := hs R
    have g' := hs R'
    change _ = _ * early W s unit R' at a
    rw [a, never, Nat.mul_zero, Nat.zero_add] at g
    rw [a', never, Nat.mul_zero, Nat.add_zero] at g'
    exact lone_met i₁ b.some t e₁ g g'.symm

/-- **The ends of these trees are enough**, for any two pieces that pass the tests. -/
theorem many_suffice {ps : List (Nat × Nat)} (h : Many W s v w ps) (l : Late W s) (hR : Loc W s R R' R R') :
    Suffice W s R R' := by
  intro b D c f u
  have o := h.one
  by_cases e : u = w
  · subst e
    rw [cnt_start_sum, sum_congr (g := fun _ => 1) fun t ht => cnt_kn (o t ht ▸ kn_of_mem ht),
      sum_congr (t := D) (g := fun _ => 1) fun y hy => cnt_kn (c.knows o l y hy)]
    exact Nat.le_of_not_lt (not_few_many h l hR c f)
  · rw [cnt_start_sum, zero_sum fun t ht => cnt_other (kn_of_mem ht) fun h => e (h.symm.trans (o t ht))]
    exact Nat.zero_le _

/-! ## For programs -/

open KicsLean Uses

variable {d : Tm [] Duo} {e e' : Part}

/-- **The condition `Many`**, for a program. -/
def Many₂ (ps : List (Nat × Nat)) (d : Tm [] Duo) : Prop := ∃ v w, Many (world₂ d) empty v w ps
instance {ps : List (Nat × Nat)} : Decidable (Many₂ ps d) := inferInstanceAs (Decidable (∃ _ _, _))

/-- **In one environment of this kind nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem many_env {ps : List (Nat × Nat)} (k : Many₂ ps d)
    (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  have ⟨_, _, k⟩ := k
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_follow k.one l all fun hR => ⟨many_suffice k l hR, many_suffice k l hR.symm⟩) h

theorem Met₂.many {ps : List (Nat × Nat)} : Met₂ d → Many₂ ps d := fun ⟨v, w, h⟩ => ⟨v, w, h.many⟩
end Cleap.Trace.Obs.FieldsEnv.Nine
