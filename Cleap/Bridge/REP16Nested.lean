import Cleap.Bridge.REP9Basis
library_module bridge

/-!
# Cleap.Bridge.REP16Nested: which constructor demands a nested product needs (step REP16)

doc/TASK-LEAN-PARALLEL-501.md, REP16; doc/DESIGN.md D24, D29, D33, Q22. Step REP9 decides every client of a value with
one test for each sequence of positions without repetitions (`sclients_iff`), and deletes the outer constructor
(`pair_tests_iff`). For a constructor at any depth there are two deletions here. Let `p` be a constructor of the value,
and `q` something inside it.

* **`asked_early`**: `p` is demanded after `q`. The constructor is known by then.
* **`asked_late`**: `p` is demanded immediately before `q`. The demand of `q` starts with that of `p`, so no observation
  falls between the two.

In both cases what the shorter client sees determines what the longer one sees: bits, events with their places, the
alternatives left, and the place at which it waits. If something that isn't inside `p` stands between `p` and `q`, no
deletion applies. Then the state after `p` matters (`Cleap/Tests/REP16Needed.lean` has the examples).

`tight` says that neither deletion applies anywhere in a sequence. **`tight_iff`**, for every type: two closed programs
agree under every client, shared or run at each use, exactly if they agree under the tight sequences. For a bit beside a
pair of bits these are 23 of 325 (`Cleap/Tests/REP16Cases.lean`).
-/

namespace Cleap.Trace.Seen

open KicsLean Cleap.Trace.Obs

/-! ## Inside a constructor -/

/-- `p.over q`: `p` is a constructor, and `q` is something inside it, at any depth. -/
def Pos.over : {a : Ty} → Pos a → Pos a → Bool
  | _, .con, .fst _ => true
  | _, .con, .snd _ => true
  | _, .fst p, .fst q => p.over q
  | _, .snd p, .snd q => p.over q
  | _, _, _ => false

/-! ## A field of a marked pair -/

section Field

variable {a b c : Ty}

/-- To demand something of the pair `x` is to read a field, by `o`, and to demand something of the field. `w` says where
the field's bits are among those of the pair. -/
structure Reads (x : L (Ty.pair a b).mark) (o : DecisionMap → List Bool → Walk (L c.mark))
    (w : Leaf c.mark → Leaf (Ty.pair a b).mark) : Prop where
  demand_eq : ∀ l D ks, demand (w l) x D ks = (o D ks).bind (demand l)
  ends : ∀ {D D' : DecisionMap} {ks ks' : List Bool} {z : L c.mark}, o D ks = .ok z D' ks' → Ends o D ks z D' ks'
  marked : ∀ {D D' : DecisionMap} {ks ks' : List Bool} {z : L c.mark}, o D ks = .ok z D' ks' → Marked c z

/-- The pair without its mark: the constructor, then the pair of the fields, which is known with it. -/
def readFields (x : L (Ty.pair a b).mark) (D : DecisionMap) (ks : List Bool) : Walk (L a.mark × L b.mark) :=
  (walk (Ty.pair a b).mark x D ks).bind fun y D ks => walk (.pair a.mark b.mark) y.2 D ks

theorem readFields_ends (x : L (Ty.pair a b).mark) {D D' : DecisionMap} {ks ks' : List Bool} {y : L a.mark × L b.mark}
    (h : readFields x D ks = .ok y D' ks') : Ends (readFields x) D ks y D' ks' :=
  .bind (o := walk (Ty.pair a b).mark x) (f := fun y D ks => walk (.pair a.mark b.mark) y.2 D ks)
    (walk_ends (Ty.pair a b).mark x) (walk_ends (.pair a.mark b.mark) _) h

theorem readFields_marked {x : L (Ty.pair a b).mark} (hx : Marked (.pair a b) x) {D D' : DecisionMap}
    {ks ks' : List Bool} {y : L a.mark × L b.mark} (h : readFields x D ks = .ok y D' ks') :
    Marked a y.1 ∧ Marked b y.2 := by
  unfold readFields at h
  cases hr : walk (Ty.pair a b).mark x D ks with
  | need i => rw [hr] at h; cases h
  | bad => rw [hr] at h; cases h
  | ok z D₁ ks₁ =>
    rw [hr] at h
    exact Each.walk (Each.walk hx hr).2 h

theorem reads_fst {x : L (Ty.pair a b).mark} (hx : Marked (.pair a b) x) :
    Reads x (fun D ks => (readFields x D ks).bind fun y D ks => .ok y.1 D ks) fun l => .snd (.fst l) where
  demand_eq l D ks := by
    show (walk (Ty.pair a b).mark x D ks).bind _ = (((walk (Ty.pair a b).mark x D ks).bind _).bind _).bind _
    cases walk (Ty.pair a b).mark x D ks with
    | need i => rfl
    | bad => rfl
    | ok y D ks =>
      show (walk (.pair a.mark b.mark) y.2 D ks).bind _ = ((walk (.pair a.mark b.mark) y.2 D ks).bind _).bind _
      cases walk (.pair a.mark b.mark) y.2 D ks <;> rfl
  ends h := .bind (o := readFields x) (readFields_ends x) .of_ok h
  marked {D _ ks _ _} h := by
    cases hr : readFields x D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok y D₁ ks₁ => rw [hr] at h; cases h; exact (readFields_marked hx hr).1

theorem reads_snd {x : L (Ty.pair a b).mark} (hx : Marked (.pair a b) x) :
    Reads x (fun D ks => (readFields x D ks).bind fun y D ks => .ok y.2 D ks) fun l => .snd (.snd l) where
  demand_eq l D ks := by
    show (walk (Ty.pair a b).mark x D ks).bind _ = (((walk (Ty.pair a b).mark x D ks).bind _).bind _).bind _
    cases walk (Ty.pair a b).mark x D ks with
    | need i => rfl
    | bad => rfl
    | ok y D ks =>
      show (walk (.pair a.mark b.mark) y.2 D ks).bind _ = ((walk (.pair a.mark b.mark) y.2 D ks).bind _).bind _
      cases walk (.pair a.mark b.mark) y.2 D ks <;> rfl
  ends h := .bind (o := readFields x) (readFields_ends x) .of_ok h
  marked {D _ ks _ _} h := by
    cases hr : readFields x D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok y D₁ ks₁ => rw [hr] at h; cases h; exact (readFields_marked hx hr).2

variable {x : L (Ty.pair a b).mark} {o : DecisionMap → List Bool → Walk (L c.mark)}
  {w : Leaf c.mark → Leaf (Ty.pair a b).mark}

/-- A constructor that is known inside the field is known inside the pair. -/
theorem Reads.known (r : Reads x o w) {p q : Leaf c.mark}
    (ih : ∀ z, Marked c z → ∀ {D D' : DecisionMap} {ks ks' : List Bool} {v : Bool}, demand q z D ks = .ok v D' ks' →
      ∀ E, Ext D' E → ∀ ks, demand p z E ks = .ok false E ks)
    {D D' : DecisionMap} {ks ks' : List Bool} {v : Bool} (h : demand (w q) x D ks = .ok v D' ks') (E : DecisionMap)
    (hE : Ext D' E) (js : List Bool) : demand (w p) x E js = .ok false E js := by
  rw [r.demand_eq] at h ⊢
  cases hr : o D ks with
  | need i => rw [hr] at h; cases h
  | bad => rw [hr] at h; cases h
  | ok z D₁ ks₁ =>
    rw [hr] at h
    rw [(r.ends hr).settled E ((demand_ends q z h).ext.trans hE)]
    exact ih z (r.marked hr) h E hE js

/-- A demand that starts with another one inside the field does so inside the pair. -/
theorem Reads.starts (r : Reads x o w) {p q : Leaf c.mark}
    (ih : ∀ z, Marked c z → ∀ (D : DecisionMap) (ks : List Bool),
      ((demand p z D ks).bind fun v D ks => mapWalk (v, ·) (demand q z D ks)) = mapWalk (false, ·) (demand q z D ks))
    (D : DecisionMap) (ks : List Bool) :
    ((demand (w p) x D ks).bind fun v D ks => mapWalk (v, ·) (demand (w q) x D ks)) =
      mapWalk (false, ·) (demand (w q) x D ks) := by
  rw [r.demand_eq, r.demand_eq q D ks]
  cases hr : o D ks with
  | need i => rfl
  | bad => rfl
  | ok z D₁ ks₁ =>
    show (demand p z D₁ ks₁).bind _ = mapWalk _ (demand q z D₁ ks₁)
    rw [← ih z (r.marked hr) D₁ ks₁]
    cases hp : demand p z D₁ ks₁ with
    | need i => rfl
    | bad => rfl
    | ok v D₂ ks₂ =>
      show mapWalk _ (demand (w q) x D₂ ks₂) = mapWalk _ (demand q z D₂ ks₂)
      rw [r.demand_eq, (r.ends hr).settled D₂ (demand_ends p z hp).ext]
      rfl

end Field

/-! ## The two deletions, for single demands -/

/-- **A constructor is known once something inside it has been demanded**, and stays known. -/
theorem demand_known_over : ∀ {a : Ty} {p q : Pos a}, p.over q = true → ∀ x : L a.mark, Marked a x →
    ∀ {D D' : DecisionMap} {ks ks' : List Bool} {v : Bool}, demand q.leaf x D ks = .ok v D' ks' →
    ∀ E, Ext D' E → ∀ ks, demand p.leaf x E ks = .ok false E ks
  | _, .con, .fst _, _, x, hx, _, _, _, _, _, h, E, hE, js => by
    obtain ⟨y, hy⟩ := known_of_demand h
    exact (demand_outer hx E js).trans (by rw [hy E hE]; rfl)
  | _, .con, .snd _, _, x, hx, _, _, _, _, _, h, E, hE, js => by
    obtain ⟨y, hy⟩ := known_of_demand h
    exact (demand_outer hx E js).trans (by rw [hy E hE]; rfl)
  | _, .fst p, .fst q, h, _, hx, _, _, _, _, _, hd, E, hE, js =>
    (reads_fst hx).known (fun z hz => demand_known_over (p := p) (q := q) h z hz) hd E hE js
  | _, .snd p, .snd q, h, _, hx, _, _, _, _, _, hd, E, hE, js =>
    (reads_snd hx).known (fun z hz => demand_known_over (p := p) (q := q) h z hz) hd E hE js

/-- **A demand starts with the constructors around it**: to ask for `p` first changes nothing, and its result is
`false`. -/
theorem demand_starts : ∀ {a : Ty} {p q : Pos a}, p.over q = true → ∀ x : L a.mark, Marked a x →
    ∀ (D : DecisionMap) (ks : List Bool),
      ((demand p.leaf x D ks).bind fun v D ks => mapWalk (v, ·) (demand q.leaf x D ks)) =
        mapWalk (false, ·) (demand q.leaf x D ks)
  | _, .con, .fst q, _, x, hx, D, ks => outer_starts hx (Pos.fst q).leaf D ks
  | _, .con, .snd q, _, x, hx, D, ks => outer_starts hx (Pos.snd q).leaf D ks
  | _, .fst p, .fst q, h, _, hx, D, ks => (reads_fst hx).starts (fun z hz => demand_starts (p := p) (q := q) h z hz) D ks
  | _, .snd p, .snd q, h, _, hx, D, ks => (reads_snd hx).starts (fun z hz => demand_starts (p := p) (q := q) h z hz) D ks
where
  outer_starts {a b : Ty} {x : L (Ty.pair a b).mark} (hx : Marked (.pair a b) x) (l : Leaf (Ty.pair a b).mark)
      (D : DecisionMap) (ks : List Bool) :
      ((demand (outer a b) x D ks).bind fun v D ks => mapWalk (v, ·) (demand l x D ks)) =
        mapWalk (false, ·) (demand l x D ks) := by
    rw [demand_outer hx]
    unfold demand
    cases hr : walk (Ty.pair a b).mark x D ks with
    | need i => rfl
    | bad => rfl
    | ok y D₁ ks₁ =>
      show mapWalk _ ((walk (Ty.pair a b).mark x D₁ ks₁).bind _) = _
      rw [(walk_ends _ x hr).settled D₁ (Ext.refl _) ks₁]

/-! ## The two deletions, for sequences -/

/-- The bits of a sequence with one constructor more, which stands after the first `n`. -/
def put (n : Nat) (vs : List Bool) : List Bool := vs.take n ++ false :: vs.drop n

section Delete

variable {a : Ty}

/-- If the constructor adds only its `false` in the state after the prefix `g`, it can be deleted. -/
theorem demands_put (x : L a) (p : Leaf a) (g g' : List (Leaf a)) (D : DecisionMap) (ks : List Bool)
    (h : ∀ {vs D₁ ks₁}, demands g x D ks = .ok vs D₁ ks₁ →
      demands (p :: g') x D₁ ks₁ = mapWalk (false :: ·) (demands g' x D₁ ks₁)) :
    demands (g ++ p :: g') x D ks = mapWalk (put g.length) (demands (g ++ g') x D ks) := by
  rw [demands_append, demands_append]
  cases hr : demands g x D ks with
  | need i => rfl
  | bad => rfl
  | ok vs D₁ ks₁ =>
    have hn := demands_length x g hr
    show mapWalk _ (demands (p :: g') x D₁ ks₁) = mapWalk _ (mapWalk _ (demands g' x D₁ ks₁))
    rw [h hr, mapWalk_comp, mapWalk_comp]
    refine congrArg (mapWalk · _) (funext fun ws => ?_)
    unfold put
    rw [← hn, List.take_left, List.drop_left]

theorem asked_put (e : STm [] a) (p m : Pos a) (g g' : List (Pos a)) (l : Pos a) (ls : List (Pos a))
    (hg : g ++ p :: g' = l :: ls) {ms : List (Pos a)} (hm : g ++ g' = m :: ms) (ks : List Bool)
    (h : ∀ {vs D₁ ks₁}, demands (g.map Pos.leaf) (root (mark e)) [] ks = .ok vs D₁ ks₁ →
      demands ((p :: g').map Pos.leaf) (root (mark e)) D₁ ks₁ =
        mapWalk (false :: ·) (demands (g'.map Pos.leaf) (root (mark e)) D₁ ks₁)) :
    asked e l ls ks = mapOut (put g.length) (asked e m ms ks) := by
  refine asked_of_demands e _ ?_
  have := demands_put (root (mark e)) p.leaf (g.map Pos.leaf) (g'.map Pos.leaf) [] ks h
  rwa [List.length_map, ← List.map_cons (f := Pos.leaf), ← List.map_append, ← List.map_append, hg, hm] at this

/-- **A constructor that is demanded after something inside it can be deleted**, wherever the two stand. -/
theorem asked_early (e : STm [] a) {p q : Pos a} (hq : p.over q = true) {g g' : List (Pos a)} (h : q ∈ g)
    {l m : Pos a} {ls ms : List (Pos a)} (hg : g ++ p :: g' = l :: ls) (hm : g ++ g' = m :: ms) (ks : List Bool) :
    asked e l ls ks = mapOut (put g.length) (asked e m ms ks) := by
  refine asked_put e p m g g' l ls hg hm ks fun {vs D₁ ks₁} hd => ?_
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  obtain ⟨v, _, hv⟩ := demands_known (l := q.leaf) (i := i) (by rw [List.getElem?_map, hi]; rfl) hd
  show (demand p.leaf _ D₁ ks₁).bind _ = _
  rw [demand_known_over hq _ (root_marked e) (hv ks₁) D₁ (Ext.refl _) ks₁]
  rfl

/-- **A constructor that is demanded immediately before something inside it can be deleted.** -/
theorem asked_late (e : STm [] a) {p q : Pos a} (hq : p.over q = true) {g g' : List (Pos a)} {l m : Pos a}
    {ls ms : List (Pos a)} (hg : g ++ p :: q :: g' = l :: ls) (hm : g ++ q :: g' = m :: ms) (ks : List Bool) :
    asked e l ls ks = mapOut (put g.length) (asked e m ms ks) := by
  refine asked_put e p m g (q :: g') l ls hg hm ks fun {vs D₁ ks₁} _ => ?_
  let x := root (mark e)
  have hs := demand_starts hq x (root_marked e) D₁ ks₁
  let k (u : Bool × Bool) (D : DecisionMap) (ks : List Bool) : Walk (List Bool) :=
    mapWalk (fun ws => u.1 :: u.2 :: ws) (demands (g'.map Pos.leaf) x D ks)
  have key := congrArg (Walk.bind · k) hs
  have hl : demands ((p :: q :: g').map Pos.leaf) x D₁ ks₁ =
      ((demand p.leaf x D₁ ks₁).bind fun v D ks => mapWalk (v, ·) (demand q.leaf x D ks)).bind k := by
    rw [Walk.bind_assoc]
    show (demand p.leaf x D₁ ks₁).bind _ = _
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    show ((demand q.leaf x D ks).bind _).bind _ = ((demand q.leaf x D ks).bind _).bind _
    rw [Walk.bind_assoc, Walk.bind_assoc]
    refine congrArg _ (funext fun u => funext fun D => funext fun ks => ?_)
    show ((demands (g'.map Pos.leaf) x D ks).bind _).bind _ = mapWalk _ (demands (g'.map Pos.leaf) x D ks)
    cases demands (g'.map Pos.leaf) x D ks <;> rfl
  have hr : mapWalk (false :: ·) (demands ((q :: g').map Pos.leaf) x D₁ ks₁) =
      (mapWalk (false, ·) (demand q.leaf x D₁ ks₁)).bind k := by
    show ((demand q.leaf x D₁ ks₁).bind _).bind _ = ((demand q.leaf x D₁ ks₁).bind _).bind _
    rw [Walk.bind_assoc, Walk.bind_assoc]
    refine congrArg _ (funext fun u => funext fun D => funext fun ks => ?_)
    show ((demands (g'.map Pos.leaf) x D ks).bind _).bind _ = mapWalk _ (demands (g'.map Pos.leaf) x D ks)
    cases demands (g'.map Pos.leaf) x D ks <;> rfl
  exact hl.trans (key.trans hr.symm)

end Delete

/-! ## The tight sequences -/

section Tight

variable {a : Ty}

/-- After the demands `h`, no constructor in the sequence can be deleted by `asked_early` or `asked_late`. -/
def tightFrom (h : List (Pos a)) : List (Pos a) → Bool
  | [] => true
  | p :: g => !h.any p.over && !g.head?.any p.over && tightFrom (h ++ [p]) g

/-- **Neither deletion applies**: each constructor in the sequence is demanded before everything inside it, and the next
demand is for something else. -/
def tight (g : List (Pos a)) : Bool := tightFrom [] g

/-- A constructor that can be deleted, with the reason. -/
inductive Loose : List (Pos a) → List (Pos a) → Prop where
  | early {p q : Pos a} {g : List (Pos a)} (g' : List (Pos a)) (hq : p.over q = true) (h : q ∈ g) :
    Loose (g ++ p :: g') (g ++ g')
  | late {p q : Pos a} (g g' : List (Pos a)) (hq : p.over q = true) : Loose (g ++ p :: q :: g') (g ++ q :: g')

theorem loose_of_tightFrom : ∀ (h g : List (Pos a)), tightFrom h g = false → ∃ g', Loose (h ++ g) g'
  | _, [], ht => nomatch ht
  | h, p :: g, ht => by
    unfold tightFrom at ht
    cases h₁ : h.any p.over with
    | true =>
      obtain ⟨q, hm, hq⟩ := List.any_eq_true.mp h₁
      exact ⟨_, .early g hq hm⟩
    | false =>
      cases h₂ : g.head?.any p.over with
      | true =>
        cases g with
        | nil => cases h₂
        | cons q g => exact ⟨_, .late h g h₂⟩
      | false =>
        rw [h₁, h₂] at ht
        obtain ⟨g', hg⟩ := loose_of_tightFrom (h ++ [p]) g ht
        rw [List.append_assoc] at hg
        exact ⟨g', hg⟩

theorem Loose.length {g g' : List (Pos a)} : Loose g g' → g.length = g'.length + 1
  | .early _ _ _ => by rw [List.length_append, List.length_append, List.length_cons]; rfl
  | .late _ _ _ => by rw [List.length_append, List.length_append, List.length_cons]; rfl

theorem Loose.sublist {g g' : List (Pos a)} : Loose g g' → g'.Sublist g
  | .early _ _ _ => (List.Sublist.refl _).append (List.sublist_cons_self _ _)
  | .late _ _ _ => (List.Sublist.refl _).append (List.sublist_cons_self _ _)

theorem Loose.ne_nil {g g' : List (Pos a)} : Loose g g' → g' ≠ []
  | .early _ _ h => fun e => by rw [(List.append_eq_nil_iff.mp e).1] at h; cases h
  | .late _ _ _ => fun e => nomatch (List.append_eq_nil_iff.mp e).2

/-- **Reconstruction**: one function on the bits, for all programs and alternatives, gives what the longer client sees
from what the shorter one sees. -/
theorem Loose.asked {l m : Pos a} {ls ms : List (Pos a)} (h : Loose (l :: ls) (m :: ms)) :
    ∃ n, ∀ (e : STm [] a) ks, asked e l ls ks = mapOut (put n) (asked e m ms ks) := by
  generalize hg : l :: ls = g at h
  generalize hm : m :: ms = g' at h
  cases h with
  | early g' hq h => exact ⟨_, fun e ks => asked_early e hq h hg.symm hm.symm ks⟩
  | late g g' hq => exact ⟨_, fun e ks => asked_late e hq hg.symm hm.symm ks⟩

variable {e e' : STm [] a}

/-- The two programs agree under every tight test without repetitions. -/
def TightTested (e e' : STm [] a) : Prop := ∀ (l : Pos a) (ls : List (Pos a)), (l :: ls).Nodup → tight (l :: ls) = true →
  SAgree (.letS e (stup l ls)) (.letS e' (stup l ls))

/-- **The tight tests decide the other tests.** -/
theorem tight_tested : TightTested e e' ↔ STested e e' := by
  refine ⟨fun h => ?_, fun h l ls hn _ => h l ls hn⟩
  have key : ∀ (n : Nat) (l : Pos a) (ls : List (Pos a)), ls.length = n → (l :: ls).Nodup →
      SAgree (.letS e (stup l ls)) (.letS e' (stup l ls)) := by
    intro n
    induction n with
    | zero =>
      intro l ls hl hn
      cases ls with
      | cons _ _ => cases hl
      | nil => exact h l [] hn rfl
    | succ n ih =>
      intro l ls hl hn
      cases ht : tight (l :: ls) with
      | true => exact h l ls hn ht
      | false =>
        obtain ⟨g, hg⟩ := loose_of_tightFrom [] (l :: ls) ht
        cases g with
        | nil => exact (hg.ne_nil rfl).elim
        | cons m ms =>
          obtain ⟨k, hk⟩ := hg.asked
          have hlen : ms.length = n := by
            have := hg.length
            simp only [List.nil_append, List.length_cons] at this
            omega
          refine agree_asked.mpr fun ks => ?_
          rw [hk, hk]
          exact congrArg _ (agree_asked.mp (ih m ms hlen (hg.sublist.nodup hn)) ks)
  exact fun l ls hn => key _ l ls rfl hn

/-- **Which constructor demands suffice, for every type**: two closed programs agree under all tight tests if and only if
they agree under every client that can demand constructors and bits, with the value shared, and with the program run at
each use. -/
theorem tight_iff : TightTested e e' ↔
    (∀ {b : Ty} (t : STm [.shared a] b), SAgree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : STm [.code a] b), SAgree (.letN e t) (.letN e' t)) := tight_tested.trans sclients_iff

/-- The tight sequences, in the order of `seqs`. -/
def tightSeqs (a : Ty) : List (List (Pos a)) :=
  (seqs (Pos.all a) (Pos.all a).length).filter fun g => !g.isEmpty && tight g

/-- The test for a sequence. The empty one has none. -/
def testOf : List (Pos a) → Option ((b : Ty) × STm [.shared a] b)
  | [] => none
  | l :: ls => some ⟨_, stup l ls⟩

/-- The tests, as a finite list of clients. -/
def tightTests (a : Ty) : List ((b : Ty) × STm [.shared a] b) := (tightSeqs a).filterMap testOf

/-- **Finitely many clients decide every client**, now with the tight ones only. -/
theorem tightTests_iff : (∀ t ∈ tightTests a, SAgree (.letS e t.2) (.letS e' t.2)) ↔
    (∀ {b : Ty} (t : STm [.shared a] b), SAgree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : STm [.code a] b), SAgree (.letN e t) (.letN e' t)) := by
  refine Iff.trans ⟨fun h l ls hn ht => ?_, fun h t ht => ?_⟩ tight_iff
  · refine h ⟨_, stup l ls⟩ (List.mem_filterMap.mpr ⟨l :: ls, List.mem_filter.mpr ⟨mem_seqs Pos.mem_all hn ?_, ht⟩, rfl⟩)
    exact length_le_of_nodup hn fun x _ => x.mem_all
  · obtain ⟨ls, hs, ht⟩ := List.mem_filterMap.mp ht
    obtain ⟨hs, htight⟩ := List.mem_filter.mp hs
    cases ls with
    | nil => cases ht
    | cons l ls => cases ht; exact h l ls (nodup_of_mem_seqs hs) htight

end Tight

/-! ## What stands between the two demands

When neither deletion applies, the client can see the state after `p`. A wait there is a wait of the client that stops
at `p`, so that client is the observation which the longer sequence can't do without. -/

/-- **A wait inside a prefix is the wait of the longer client.** -/
theorem asked_waits {a : Ty} (e : STm [] a) (l : Pos a) (g g' : List (Pos a)) {ks : List Bool} {i : Nat}
    (h : asked e l g ks = .need i) : asked e l (g ++ g') ks = .need i := by
  have h₁ := stup_log e l g ks
  have h₂ := stup_log e l (g ++ g') ks
  rw [← asked_eq] at h ⊢
  rw [← List.cons_append, List.map_append, demands_append] at h₂
  revert h h₁ h₂
  cases mapRes (mflat g) (run (mark (.letS e (stup l g))) ks) <;>
    cases demands ((l :: g).map Pos.leaf) (root (mark e)) [] ks <;> intro h h₁ h₂ <;>
    first | exact h₁.elim | cases h | skip
  revert h₂
  cases mapRes (mflat (g ++ g')) (run (mark (.letS e (stup l (g ++ g')))) ks) <;> intro h₂ <;>
    first | exact h₂.elim | skip
  exact congrArg Out.need (Option.some.inj (h₂.symm.trans h₁))

end Cleap.Trace.Seen
