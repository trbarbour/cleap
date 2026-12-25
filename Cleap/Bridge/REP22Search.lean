import Cleap.Bridge.REP22Drop

/-!
# Cleap.Bridge.REP22Search: a round of the search with some aliases written the other way round (step REP22)

doc/TASK-LEAN-AFTER-526.md, "REP22". `TurnedTerm t u`: `u` is `t` with any number of the equations in its guards turned. Nothing else
differs. The search visits the two programs in step (`visit_turned`, `bbfs_turned`), and every branch that it reaches on one side has
its twin on the other. So for good, typed `N.L` programs (`search_turned`):

* the answers of a round correspond place by place, with values that mean the same, and the refusals, the flags of the round and the
  number of visited nodes are equal;
* **the leaf check drops the same answers**, at every radius, credit and budget. So as many candidates are left.

What may differ is in `Cleap.Tests.REP22Alias`: the credit at which a kept candidate becomes witnessed.
-/

namespace Cleap.REP22

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP10 Cleap.REP19

/-- `u` is `t` with some of its guards' aliases turned. -/
inductive TurnedTerm : N.L → N.L → Prop where
  | zero : TurnedTerm .zero .zero
  | succ {t u : N.L} : TurnedTerm t u → TurnedTerm (.succ t) (.succ u)
  | choice (i : ID) (ars : List Nat) {f g : Nat → N.L} : (∀ k, TurnedTerm (f k) (g k)) → TurnedTerm (.choice i ars f) (.choice i ars g)
  | fail : TurnedTerm .fail .fail
  | hole (i : ID) : TurnedTerm (.hole i) (.hole i)
  | bind (g : ID) {bs cs : Binds} {t u : N.L} : TurnedList bs cs → TurnedTerm t u →
      TurnedTerm (.guard g (.bind bs) t) (.guard g (.bind cs) u)
  | atom (g : ID) (a : LinAtom) {t u : N.L} : TurnedTerm t u → TurnedTerm (.guard g (.atom a) t) (.guard g (.atom a) u)
  | cut : TurnedTerm .cut .cut

theorem TurnedList.refl : ∀ bs, TurnedList bs bs
  | [] => .nil
  | b :: bs => .cons (.same b) (refl bs)

theorem scoped_turned : ∀ {bs cs : Binds} {Γ : Scope}, TurnedList bs cs → BindsScoped Γ bs → BindsScoped Γ cs
  | [], _, _, .nil, _ => trivial
  | _ :: _, _ :: _, _, .cons (.same _) ts, h => ⟨h.1, h.2.1, scoped_turned ts h.2.2⟩
  | _ :: _, _ :: _, _, .cons (.flip i j) ts, h => ⟨h.2.1 j rfl, fun k e => by cases e; exact h.1, scoped_turned ts h.2.2⟩

/-- **Turning keeps a program good.** -/
theorem TurnedTerm.good {t u : N.L} (k : TurnedTerm t u) : ∀ {Γ : Scope}, N.L.Good Γ t → N.L.Good Γ u := by
  induction k with
  | zero => exact fun _ => .zero
  | succ _ ih => intro Γ h; cases h with | succ h => exact .succ (ih h)
  | choice i ars _ ih => intro Γ h; cases h with | choice hi h => exact .choice hi fun k a n => ih k (h k a n)
  | fail => exact fun _ => .fail
  | hole i => intro Γ h; cases h with | hole hi => exact .hole hi
  | bind g l _ ih =>
    intro Γ h
    cases h with | guard hg h =>
    exact .guard ⟨scoped_turned l hg.1, fun _ e D w s => by cases e; exact (Twin.refl w).scoped l (hg.2 _ rfl D w s)⟩ (ih h)
  | atom g a _ ih => intro Γ h; cases h with | guard hg h => exact .guard hg (ih h)
  | cut => exact fun _ => .cut

theorem typed_turned {S : TypingCtx} : ∀ {bs cs : Binds}, TurnedList bs cs → (∀ b ∈ bs, BindOK S b) → ∀ c ∈ cs, BindOK S c
  | [], _, .nil, _ => fun _ m => nomatch m
  | b :: bs, c :: cs, .cons t ts, h => fun x m => by
    rcases List.mem_cons.mp m with rfl | m
    · have o := h b List.mem_cons_self
      cases t with
      | same => exact o
      | flip i j => obtain ⟨s, a, b⟩ := o; exact ⟨s, b, a⟩
    · exact typed_turned ts (fun b m => h b (List.mem_cons_of_mem _ m)) x m

/-- **And typed.** -/
theorem TurnedTerm.typed {S : TypingCtx} {t u : N.L} (k : TurnedTerm t u) : N.L.Typed S t → N.L.Typed S u := by
  induction k with
  | zero => exact fun _ => .zero
  | succ _ ih => intro h; cases h with | succ h => exact .succ (ih h)
  | choice i ars _ ih => intro h; cases h with | choice hi h => exact .choice hi fun k => ih k (h k)
  | fail => exact fun _ => .fail
  | hole i => exact fun h => by cases h with | hole hi => exact .hole hi
  | bind g l _ ih => intro h; cases h with | guard hg h => exact .guard (typed_turned l hg) (ih h)
  | atom g a _ ih => intro h; cases h with | guard hg h => exact .guard hg (ih h)
  | cut => exact fun _ => .cut

/-- Twin maps, and one log without a repeated key. -/
structure TwinBranch (b c : Branch) : Prop where
  maps : Twin b.map c.map
  log : c.log = b.log
  keys : (b.log.map Prod.fst).Nodup

theorem TwinBranch.same {b c : Branch} (h : TwinBranch b c) : SameBranch b c := same_twin h.maps h.log h.keys

/-! ## One probe -/

/-- The same probe, of twins: `SameProbe`, with maps that are twins and names that are joined. -/
inductive TwinProbe (D E : DecisionMap) : BProbe N.L → BProbe N.L → Prop where
  | value {v w : N.L} : SameValue D E v w → TwinProbe D E (.value v) (.value w)
  | fail : TwinProbe D E .fail .fail
  | cut : TwinProbe D E .cut .cut
  | need {c d : ID} (ars : List Nat) : E.canon c = E.canon d → D.ScopedIn c → E.ScopedIn d → D.lookup c = none →
      E.lookup d = none → TwinProbe D E (.need c ars) (.need d ars)
  | assume {i j : ID} {D' E' : DecisionMap} : Twin D' E' → TwinProbe D E (.assume i D') (.assume j E')
  | post (g : ID) (a : LinAtom) : TwinProbe D E (.post g a) (.post g a)
  | clash (g : ID) (a : LinAtom) : TwinProbe D E (.clash g a) (.clash g a)

section Probe

variable {D E : DecisionMap}

theorem TwinProbe.succ {p q : BProbe N.L} (h : TwinProbe D E p q) : TwinProbe D E (p.map .succ) (q.map .succ) := by
  cases h with
  | value v => exact .value v.succ
  | fail => exact .fail
  | cut => exact .cut
  | need ars x a b c d => exact .need ars x a b c d
  | assume m => exact .assume m
  | post g a => exact .post g a
  | clash g a => exact .clash g a

/-- An unknown resolves to a value or fails, and does nothing else. -/
theorem resolve_quiet (D : DecisionMap) : ∀ (f : Nat) (i : ID), (∃ v, N.L.resolve D f i = .value v) ∨ N.L.resolve D f i = .fail
  | 0, _ => .inr rfl
  | f + 1, i => by
    simp only [N.L.resolve]
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · rcases resolve_quiet D f (i.child 0) with ⟨v, e⟩ | e <;> rw [e]
      · exact .inl ⟨_, rfl⟩
      · exact .inr rfl
    · exact .inr rfl

/-- A guard's bindings, some of them turned: they hold in both maps, or fail in both, or extend both to twins. -/
theorem check_turned (h : Twin D E) {bs cs : Binds} (t : TurnedList bs cs) (hD : BindsWS' D bs) :
    (checkConstraint D (.bind bs) = .ok ∧ checkConstraint E (.bind cs) = .ok) ∨
    (checkConstraint D (.bind bs) = .bad ∧ checkConstraint E (.bind cs) = .bad) ∨
    ∃ i j D' E', checkConstraint D (.bind bs) = .missing i D' ∧ checkConstraint E (.bind cs) = .missing j E' ∧ Twin D' E' := by
  have both := h.turned t hD
  simp only [checkConstraint]
  cases e : D.addBinds bs with
  | none => cases e' : E.addBinds cs with
    | none => exact .inr (.inl ⟨rfl, rfl⟩)
    | some _ => rw [e, e'] at both; exact both.elim
  | some D' => cases e' : E.addBinds cs with
    | none => rw [e, e'] at both; exact both.elim
    | some E' =>
      rw [e, e'] at both
      have both : Twin D' E' := both
      have x := addBinds_extends e
      have x' := addBinds_extends e'
      have q : D'.length = D.length ↔ E'.length = E.length :=
        (length_iff h.left both.left x).trans <| .trans
          ⟨fun k σ c s => (both.same.models σ c).mp (k σ c ((h.same.models σ c).mpr s)),
            fun k σ c s => (both.same.models σ c).mpr (k σ c ((h.same.models σ c).mp s))⟩ (length_iff h.right both.right x').symm
      by_cases l : D'.length = D.length
      · simp only [l, q.mp l, ite_true]; exact .inl ⟨trivial, trivial⟩
      · have l' : ¬ E'.length = E.length := fun k => l (q.mpr k)
        simp only [l, l', ite_false]
        cases D' with
        | nil => exact absurd (Nat.le_antisymm (Nat.zero_le _) x.length_le) l
        | cons d D' => cases E' with
          | nil => exact absurd (Nat.le_antisymm (Nat.zero_le _) x'.length_le) l'
          | cons d' E' => exact .inr (.inr ⟨_, _, _, _, rfl, rfl, both⟩)

/-- **One probe.** -/
theorem probe_turned {b c : Branch} (h : TwinBranch b c) {t u : N.L} (k : TurnedTerm t u) : ∀ {Γ : Scope},
    N.L.Good Γ t → N.L.Good Γ u → ScopeIn b.map Γ → ScopeIn c.map Γ → TwinProbe b.map c.map (N.L.bprobe b t) (N.L.bprobe c u) := by
  induction k with
  | zero => exact fun _ _ _ _ => .value .zero
  | succ _ ih =>
    intro Γ ht hu s s'
    cases ht with | succ ht => cases hu with | succ hu => exact (ih ht hu s s').succ
  | @choice i ars f g _ ih =>
    intro Γ ht hu s s'
    cases ht with | choice hi ht => cases hu with | choice hi' hu =>
    have x := hi.reach s
    have x' := hi.reach s'
    have q := h.maps.decision i
    simp only [DecisionMap.decision] at q
    simp only [N.L.bprobe, ← q]
    split
    · rename_i n
      have idem : ∀ z, c.map.canon (c.map.canon z) = c.map.canon z := (Known.of_sub h.maps.right fun _ m => m).canon
      exact .need ars (by rw [h.maps.to.canon, idem]) (Reach.scoped_canon h.maps.left rfl x)
        (Reach.scoped_canon h.maps.right rfl x') n (q ▸ n)
    · rename_i d l
      split
      · rename_i k p
        cases d with
        | «alias» _ => cases p
        | ctor k' a =>
          simp only [Decision.pick] at p
          split at p
          · rename_i n
            cases p
            refine ih k (ht k a n) (hu k a n) ?_ ?_ <;> intro p b m <;> rcases List.mem_cons.mp m with e | m
            · cases e; exact ⟨k, l⟩
            · exact s _ _ m
            · cases e; exact ⟨k, q.symm.trans l⟩
            · exact s' _ _ m
          · cases p
      · exact .fail
  | fail => exact fun _ _ _ _ => .fail
  | hole i =>
    intro Γ ht hu s s'
    have p := probe_same h.same ht s s'
    have quiet : ∀ b : Branch, (∃ v, N.L.bprobe b (.hole i) = .value v) ∨ N.L.bprobe b (.hole i) = .fail := fun b => by
      simp only [N.L.bprobe]
      rcases resolve_quiet b.map (b.map.length + 1) i with ⟨v, e⟩ | e <;> rw [e]
      · exact .inl ⟨_, rfl⟩
      · exact .inr rfl
    have r := quiet b
    generalize N.L.bprobe b (.hole i) = u at p r
    generalize N.L.bprobe c (.hole i) = v at p
    rcases r with ⟨_, rfl⟩ | rfl <;> cases p
    · rename_i v; exact .value v
    · exact .fail
  | bind g l _ ih =>
    intro Γ ht hu s s'
    cases ht with | guard hg ht => cases hu with | guard _ hu =>
    simp only [N.L.bprobe]
    rcases check_turned h.maps l (hg.2 _ rfl _ h.maps.left s) with
      ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨i, j, D', E', e, e', m⟩
    · rw [e, e']; exact ih ht hu s s'
    · rw [e, e']; exact .fail
    · rw [e, e']; exact .assume m
  | atom g a _ ih =>
    intro Γ ht hu s s'
    cases ht with | guard _ ht => cases hu with | guard _ hu =>
    simp only [N.L.bprobe, h.log]
    split
    · exact .post g a
    · split
      · exact ih ht hu s s'
      · exact .clash g a
  | cut => exact fun _ _ _ _ => .cut

end Probe

/-! ## One step -/

section Step

variable (S : TypingCtx)

theorem cons_ctor {D : DecisionMap} {i : ID} (n : D.lookup (D.canon i) = none) (k a : Nat) :
    D.addBind (i, .ctor k a) = some ((D.canon i, .ctor k a) :: D) := by simp only [addBind, n]

/-- Opening the path of a reference. -/
theorem prepareID_twin : ∀ (x : ID) {D E : DecisionMap}, Twin D E →
    SamePrep (fun D' E' => Twin D' E' ∧ D'.Reach [] x ∧ E'.Reach [] x) (prepareID S x D) (prepareID S x E)
  | .prog _, _, _, h => .ok ⟨h, trivial, trivial⟩
  | .arg t p, D, E, h => by
    have ih := prepareID_twin p h
    simp only [prepareID]
    generalize prepareID S p D = u at ih
    generalize prepareID S p E = v at ih
    cases ih with
    | refused r => exact .refused r
    | @ok D₁ E₁ r =>
      obtain ⟨m, rD, rE⟩ := r
      have q := m.decision p
      simp only [← q]
      split
      · rename_i k a e
        split
        · rename_i ht; exact .ok ⟨m, ⟨rD, .inl ⟨k, a, e, ht⟩⟩, ⟨rE, .inl ⟨k, a, q ▸ e, ht⟩⟩⟩
        · exact .refused _
      · exact .refused _
      · rename_i e
        split
        · rename_i a _
          split
          · rename_i ht
            have x := cons_ctor (i := p) e 0 a
            have y := cons_ctor (i := p) (q.symm.trans e) 0 a
            obtain ⟨wD, sD, dD, _⟩ := ctor_of m.left rD x
            obtain ⟨wE, sE, dE, _⟩ := ctor_of m.right rE y
            exact .ok ⟨twin_ctor m rD rE rfl x y, ⟨rD.extends m.left wD sD, .inl ⟨0, a, dD, ht⟩⟩,
              ⟨rE.extends m.right wE sE, .inl ⟨0, a, dE, ht⟩⟩⟩
          · exact .refused _
        · exact .refused _

theorem prepareRefs_twin : ∀ (xs : List ID) {D E : DecisionMap}, Twin D E → SamePrep Twin (prepareRefs S xs D) (prepareRefs S xs E)
  | [], _, _, h => .ok h
  | x :: xs, D, E, h => by
    have one := prepareID_twin S x h
    simp only [prepareRefs]
    generalize prepareID S x D = u at one
    generalize prepareID S x E = v at one
    cases one with
    | refused r => exact .refused r
    | ok r => exact prepareRefs_twin xs r.1

theorem preparePost_twin {D E : DecisionMap} (h : Twin D E) (a : LinAtom) : SamePrep Twin (preparePost S D a) (preparePost S E a) := by
  have := prepareRefs_twin S a.refs h
  simp only [preparePost]
  generalize prepareRefs S a.refs D = u at this
  generalize prepareRefs S a.refs E = v at this
  cases this with
  | refused r => exact .refused r
  | ok m =>
    cases a.refs.all fun x => typeCodeOf S x == some .nat with
    | true => exact .ok m
    | false => exact .refused _

/-- The children of a choice, alternative by alternative. -/
theorem branchMaps_twin {b c : Branch} (h : TwinBranch b c) {i j : ID} (x : c.map.canon i = c.map.canon j) (hi : b.map.ScopedIn i)
    (hj : c.map.ScopedIn j) (n : b.map.lookup i = none) (m : c.map.lookup j = none) : ∀ (k : Nat) (ars : List Nat),
    Pointwise TwinBranch ((branchMaps i b.map k ars).map fun D => ⟨D, b.log⟩) ((branchMaps j c.map k ars).map fun D => ⟨D, c.log⟩)
  | _, [] => .nil
  | k, a :: ars => by
    have fi : b.map.canon i = i := canon_fix h.maps.left hi (by rw [n]; simp)
    have fj : c.map.canon j = j := canon_fix h.maps.right hj (by rw [m]; simp)
    have p := cons_ctor (D := b.map) (i := i) (fi.symm ▸ n) k a
    have q := cons_ctor (D := c.map) (i := j) (fj.symm ▸ m) k a
    rw [fi] at p
    rw [fj] at q
    exact .cons ⟨twin_ctor h.maps (ScopedIn.reach h.maps.left hi) (ScopedIn.reach h.maps.right hj) x p q, h.log, h.keys⟩
      (branchMaps_twin h x hi hj n m (k + 1) ars)

/-- **One step of the search**: the same probe, the same refusal, and children that are twins place by place. -/
theorem step_turned {b c : Branch} (h : TwinBranch b c) {t u : N.L} (k : TurnedTerm t u) (ht : N.L.Good [] t) :
    TwinProbe b.map c.map (BranchProbe.bprobe b t) (BranchProbe.bprobe c u) ∧
    Pointwise TwinBranch (bdecide S b (BranchProbe.bprobe b t)).1 (bdecide S c (BranchProbe.bprobe c u)).1 ∧
    (bdecide S b (BranchProbe.bprobe b t)).2 = (bdecide S c (BranchProbe.bprobe c u)).2 := by
  have p : TwinProbe b.map c.map (N.L.bprobe b t) (N.L.bprobe c u) :=
    probe_turned h k ht (k.good ht) (fun _ _ m => nomatch m) (fun _ _ m => nomatch m)
  refine ⟨p, ?_⟩
  have fresh : ∀ g a, N.L.bprobe b t = .post g a → b.log.lookup g = none := fun g a e => post_fresh b t e
  show Pointwise TwinBranch (bdecide S b (N.L.bprobe b t)).1 (bdecide S c (N.L.bprobe c u)).1 ∧ _ = (bdecide S c (N.L.bprobe c u)).2
  change _ ∧ (bdecide S b (N.L.bprobe b t)).2 = _
  generalize N.L.bprobe b t = u at p fresh
  generalize N.L.bprobe c _ = v at p
  cases p with
  | value _ => exact ⟨.nil, rfl⟩
  | fail => exact ⟨.nil, rfl⟩
  | cut => exact ⟨.nil, rfl⟩
  | need ars x hi hj n m => exact ⟨branchMaps_twin h x hi hj n m 0 ars, rfl⟩
  | assume m => exact ⟨.cons ⟨m, h.log, h.keys⟩ .nil, rfl⟩
  | clash g a => exact ⟨.nil, rfl⟩
  | post g a =>
    have r := preparePost_twin S h.maps a
    simp only [bdecide]
    generalize preparePost S b.map a = u at r
    generalize preparePost S c.map a = v at r
    cases r with
    | refused r => exact ⟨.nil, rfl⟩
    | ok m =>
      exact ⟨.cons ⟨m, by rw [h.log], List.nodup_cons.mpr ⟨lookup_none_not_mem (fresh g a rfl), h.keys⟩⟩ .nil, rfl⟩

/-! ## A round -/

/-- Answers at twin branches, with values that mean the same. -/
structure TwinAnswer (x y : BAnswer N.L) : Prop where
  value : SameValue x.branch.map y.branch.map x.value y.value
  branch : TwinBranch x.branch y.branch

/-- The answers place by place, and equal flags, refusals and node counts. -/
structure TwinResult (r s : BResult N.L) : Prop where
  answers : Pointwise TwinAnswer r.answers s.answers
  flags : r.flags = s.flags
  refused : r.refused = s.refused
  nodes : r.nodes = s.nodes

variable {S}

theorem visit_turned {b c : Branch} (h : TwinBranch b c) {t u : N.L} (k : TurnedTerm t u) (ht : N.L.Good [] t)
    {r s : BResult N.L} (q : TwinResult r s) : Pointwise TwinBranch (bvisit S t b r).1 (bvisit S u c s).1 ∧
      TwinResult (bvisit S t b r).2 (bvisit S u c s).2 := by
  obtain ⟨p, d, e⟩ := step_turned S h k ht
  refine ⟨d, ?_⟩
  simp only [bvisit]
  rw [← e]
  generalize (bdecide S b (BranchProbe.bprobe b t)).2 = o
  generalize BranchProbe.bprobe b t = x at p
  generalize BranchProbe.bprobe c u = y at p
  obtain ⟨a, f, e, n⟩ := q
  cases p <;> simp only [bnote, f, e, n]
  case value v => exact ⟨.cons ⟨v, h⟩ a, rfl, rfl, rfl⟩
  all_goals exact ⟨a, rfl, rfl, rfl⟩

theorem bbfs_turned {t u : N.L} (k : TurnedTerm t u) (ht : N.L.Good [] t) :
    ∀ (n : Nat) {F F' B B' : List Branch} {r s : BResult N.L}, Pointwise TwinBranch F F' → Pointwise TwinBranch B B' →
      TwinResult r s → TwinResult (bbfs S t n F B r) (bbfs S u n F' B' s)
  | 0, _, _, _, _, _, _, f, b, q => by
    cases f <;> cases b <;> simp only [bbfs]
    · exact q
    all_goals exact ⟨q.answers, by rw [q.flags], q.refused, q.nodes⟩
  | n + 1, _, _, _, _, _, _, f, b, q => by
    cases f with
    | cons h f =>
      have v := visit_turned (S := S) h k ht q
      exact bbfs_turned k ht n f (v.1.reverse.append b) v.2
    | nil =>
      have b := b.reverse
      simp only [bbfs]
      revert b
      generalize List.reverse _ = B
      generalize List.reverse _ = B'
      intro b
      cases b with
      | nil => exact q
      | cons h f =>
        have v := visit_turned (S := S) h k ht q
        exact bbfs_turned k ht n f v.1.reverse v.2

/-! ## The leaf check after a round -/

/-- Two lists of candidates: answers at twin branches, place by place. The labels aren't compared. -/
def TwinCandidate (x y : Candidate N.L) : Prop := TwinAnswer x.answer y.answer

theorem filter_twin {r f : Nat} : ∀ {l m : List (BAnswer N.L)}, Pointwise TwinAnswer l m → (∀ x ∈ l, x.branch.Valid S) →
    (∀ x ∈ m, x.branch.Valid S) →
    Pointwise TwinCandidate (l.filterMap fun x => (label S r f x.branch).map (⟨x, ·⟩))
      (m.filterMap fun x => (label S r f x.branch).map (⟨x, ·⟩))
  | _, _, .nil, _, _ => .nil
  | x :: l, y :: m, .cons h k, vl, vm => by
    have rest := filter_twin (r := r) (f := f) k (fun x m => vl x (List.mem_cons_of_mem _ m)) fun x m => vm x (List.mem_cons_of_mem _ m)
    have d := dropped_twin (vl x List.mem_cons_self) (vm y List.mem_cons_self) h.branch.maps (fun a => by rw [h.branch.log]) r f
    simp only [List.filterMap_cons]
    cases e : label S r f x.branch with
    | none => rw [d.mp e]; exact rest
    | some _ => cases e' : label S r f y.branch with
      | none => rw [d.mpr e'] at e; cases e
      | some _ => exact .cons h rest

/-- **The client theorem.** Turning aliases in a program's guards changes neither the answers that a round keeps, nor their order,
nor what it refuses, nor its work. -/
theorem search_turned {t u : N.L} (k : TurnedTerm t u) (ht : N.L.Good [] t) (yt : N.L.Typed S t) (r f n : Nat) :
    let x := searchB S (refSolverC intervalCloser r) f t n
    let y := searchB S (refSolverC intervalCloser r) f u n
    Pointwise TwinCandidate x.candidates y.candidates ∧ x.refused = y.refused ∧ x.nodes = y.nodes ∧
      x.flags.narrowingCut = y.flags.narrowingCut ∧ x.flags.budgetCut = y.flags.budgetCut := by
  have root : TwinBranch Branch.root Branch.root := ⟨.refl (Branch.valid_root S).ws, rfl, (Branch.valid_root S).keys⟩
  have q : TwinResult (bbfs S t n [Branch.root] [] ⟨[], Flags.none, [], 0⟩) (bbfs S u n [Branch.root] [] ⟨[], Flags.none, [], 0⟩) :=
    bbfs_turned k ht n (.cons root .nil) .nil ⟨.nil, rfl, rfl, rfl⟩
  have vt := bbfs_valid (S := S) (t := t) ht yt n
  have vu := bbfs_valid (S := S) (t := u) (k.good ht) (k.typed yt) n
  refine ⟨?_, q.refused, q.nodes, ?_, ?_⟩
  · exact filter_twin q.answers.reverse (fun x m => (vt x (List.mem_reverse.mp m)).1) fun x m => (vu x (List.mem_reverse.mp m)).1
  · have := congrArg Flags.narrowingCut q.flags; exact this
  · have := congrArg Flags.budgetCut q.flags; exact this

/-- So as many candidates are left. -/
theorem candidates_turned {t u : N.L} (k : TurnedTerm t u) (ht : N.L.Good [] t) (yt : N.L.Typed S t) (r f n : Nat) :
    (searchB S (refSolverC intervalCloser r) f t n).candidates.length =
      (searchB S (refSolverC intervalCloser r) f u n).candidates.length := (search_turned k ht yt r f n).1.length

end Step

end Cleap.REP22
