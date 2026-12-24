import Cleap.Bridge.REP5Client
library_module bridge

/-!
# Cleap.Bridge.REP5Suffices: which observations decide every client (step REP5.3)

doc/TASK-REP5.md; doc/DESIGN.md D24, D33, Q22. The language is that of step C6 (`Cleap/Source/Trace.lean`).

* `Agree e e'`: at every list of alternatives the two closed programs have the same outcome: the same value, events
  and alternatives left, or a wait at the same place.
* `tup l ls`: a client that shares its value and returns the bits `l :: ls` of it, in that order. The language has
  these clients itself, so to observe with them is to run a program.
* **`shared_clients`, `code_clients`**: if two programs agree under `tup l ls` for every `l :: ls` without
  repetitions, they agree under **every** client `t`: with the value shared (`let x := e; t`), and with the program run
  afresh at each use (`t` with `x` for the code `e`), however often and in whatever order `t` asks.

The proof reads the translations. For each run of the program, `Met` keeps the bits that have been asked for, in order:
the tests say what the next one gives. A bit asked for again is known already, so no test needs a repetition.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## Outcomes of a run -/

/-- **What is observed of a run**: a value, the events, oldest first, and the alternatives left; or the place at which
the run waits for an alternative. -/
inductive Out (α : Type) : Type where
  | ok (v : α) (log : List Event) (rest : List Bool)
  | need (site : Nat)
  | stuck
  deriving DecidableEq, Repr

/-- The outcome of a run. The heap is not observed. -/
def outcome {α : Type} : Res α → Out α
  | .ok v s => .ok v s.log.reverse s.input
  | .need i => .need i
  | .stuck => .stuck

/-- **Two closed programs agree**: the same outcome at every list of alternatives. -/
def Agree {a : Ty} (e e' : Tm [] a) : Prop := ∀ ks, outcome (run e ks) = outcome (run e' ks)

theorem Agree.refl {a : Ty} (e : Tm [] a) : Agree e e := fun _ => rfl
theorem Agree.symm {a : Ty} {e e' : Tm [] a} (h : Agree e e') : Agree e' e := fun ks => (h ks).symm
theorem Agree.trans {a : Ty} {e e' e'' : Tm [] a} (h : Agree e e') (h' : Agree e' e'') : Agree e e'' :=
  fun ks => (h ks).trans (h' ks)

/-- Then they have the same traces of each value. -/
theorem Agree.valid {a : Ty} {e e' : Tm [] a} (h : Agree e e') (v : Val a) (ks : List Bool) :
    Valid e v ks ↔ Valid e' v ks := by
  have key : ∀ {e e' : Tm [] a}, Agree e e' → Valid e v ks → Valid e' v ks := by
    rintro e e' h ⟨s, hs, hi⟩
    have h := h ks
    rw [hs] at h
    cases hr : run e' ks with
    | ok v' s' =>
      rw [hr] at h
      cases Out.ok.inj h with | intro hv h => exact ⟨s', by rw [hr, hv], h.2.symm.trans hi⟩
    | need i => rw [hr] at h; cases h
    | stuck => rw [hr] at h; cases h
  exact ⟨key h, key h.symm⟩

/-- And the same events in each. -/
theorem Agree.events {a : Ty} {e e' : Tm [] a} (h : Agree e e') (ks : List Bool) :
    Trace.events e ks = Trace.events e' ks := by
  have h := h ks
  unfold Trace.events
  cases hr : run e ks <;> cases hr' : run e' ks <;> rw [hr, hr'] at h <;> first
    | rfl
    | exact (Out.ok.inj h).2.1
    | cases h

/-! ## Outcomes and readings -/

section Read

variable {α : Type} {P P' : ID → Option Nat}

/-- A run and a reading have the same outcome. -/
def Log (P : ID → Option Nat) (v : α) (st : State) (v' : α) (D : DecisionMap) (ks : List Bool) : Prop :=
  v = v' ∧ st.input = ks ∧ st.log.map eventView = D.map (decisionView P)

/-- Two readings have the same outcome, when `P` and `P'` give the places. -/
abbrev LikeLog (P P' : ID → Option Nat) : Walk α → Walk α → Prop :=
  Like (fun i j => P i = P' j)
    (fun v D v' E => v = v' ∧ D.map (decisionView P) = E.map (decisionView P'))

theorem eventView_inj {e e' : Event} (h : eventView e = eventView e') : e = e' := by
  obtain ⟨_, _⟩ := e
  obtain ⟨_, _⟩ := e'
  cases h
  rfl

theorem log_inj : ∀ {l l' : List Event}, l.map eventView = l'.map eventView → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    rw [eventView_inj h₁, log_inj h₂]

/-- **Outcomes of runs are outcomes of readings.** -/
theorem outcome_iff {r r' : Res α} {w w' : Walk α} (h : Same P (Log P) r w) (h' : Same P' (Log P') r' w') :
    outcome r = outcome r' ↔ LikeLog P P' w w' := by
  cases r <;> cases w <;> first | exact h.elim | skip
  · cases r' <;> cases w' <;> first | exact h'.elim | skip
    · obtain ⟨rfl, rfl, h⟩ := h
      obtain ⟨rfl, rfl, h'⟩ := h'
      constructor
      · intro e
        obtain ⟨hv, hl, hk⟩ := Out.ok.inj e
        exact ⟨hk, hv, by rw [← h, ← h', List.reverse_inj.mp hl]⟩
      · rintro ⟨hk, hv, hl⟩
        rw [← h, ← h'] at hl
        show Out.ok _ _ _ = Out.ok _ _ _
        rw [hv, hk, log_inj hl]
    · exact ⟨fun e => (nomatch e), fun e => e.elim⟩
  · cases r' <;> cases w' <;> first | exact h'.elim | skip
    · exact ⟨fun e => (nomatch e), fun e => e.elim⟩
    · constructor
      · intro e
        cases e
        exact (show P _ = _ from h).trans (show P' _ = _ from h').symm
      · intro e
        have := (show P _ = _ from h).symm.trans ((show P _ = P' _ from e).trans h')
        cases this
        rfl

end Read

theorem run_log {a : Ty} (e : Tm [] a) (lvl : Nat) (ks : List Bool) :
    Same (placeOf e) (Log (placeOf e)) (run e ks) (whole a (target e lvl) [] ks) :=
  (run_sim e lvl ks).imp fun _ _ _ _ _ ⟨hv, _, hI⟩ => ⟨hv, hI.input, hI.log⟩

/-- **A client that shares its value**: the value may be numbered at any supply `s` and the client at any other `s₁`,
as long as their regions are apart. -/
theorem run_shared {a b : Ty} (e : Tm [] a) (t : Tm [.shared a] b) (lvl : Nat) {P : ID → Option Nat} {s s₁ : Supply}
    (hP : Placed P e .nil s 0) (hP₁ : Placed P t (.cons (b := .shared a) () .nil) s₁ 0)
    (hap : ∀ i, Reg s₁ 0 (0 + t.sites) i → ¬ Reg s 0 (0 + e.sites) i) (ks : List Bool) :
    Same P (Log P) (run (.letS e t) ks)
      (whole b (tr kics lvl t (.cons (b := .shared a) (tr kics lvl e .nil s 0) .nil) s₁ 0) [] ks) := by
  have hI : Inv P lvl ks Idle [] (State.start ks) [] ks :=
    ⟨rfl, rfl, rfl, rfl, List.nodup_nil, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  have hs : ∀ Q : ID → Prop, Safe Idle Q [] (State.start ks).heap [] :=
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ h => (nomatch h)⟩
  obtain ⟨hI₁, hs₁⟩ := hI.push (.mk .nil hP) (hs _)
  have hc : (Tm.letS e t).cost .nil =
      max (e.cost .nil) (t.cost (.cons (b := .shared a) (e.cost .nil) .nil)) + 1 := Nat.add_comm ..
  unfold run
  rw [hc]
  refine Same.bind (eval_sim _ t (Nat.le_max_right ..) (.cell (world_new [] _) .nil) hP₁ (fun _ h => h.elim) hI₁
    (hs₁ _ hap (hs _))) ?_
  rintro w st y D ks' ⟨l, hI', _, hw, _⟩
  refine (observe_sim (hw.weaken (Nat.le_succ_of_le (Nat.le_max_right ..))) hI').imp ?_
  rintro _ _ _ _ _ ⟨hv, _, hI⟩
  exact ⟨hv, hI.input, hI.log⟩

/-! ## The tests -/

section Tests

variable {a : Ty}

/-- The term for a bit of the value of `t`. -/
def Leaf.tm {Γ : Ctx} : {a : Ty} → Leaf a → Tm Γ a → Tm Γ .bit
  | _, .bit, t => t
  | _, .fst l, t => l.tm (.fst t)
  | _, .snd l, t => l.tm (.snd t)

/-- The type of a tuple of one more bit than the list has. -/
def tupTy : List (Leaf a) → Ty
  | [] => .bit
  | _ :: ls => .pair .bit (tupTy ls)

/-- **A test**: the bits `l :: ls` of a shared value, asked for in this order. -/
def tup : (l : Leaf a) → (ls : List (Leaf a)) → Tm [.shared a] (tupTy ls)
  | l, [] => l.tm (.var .here)
  | l, m :: ls => .pair (l.tm (.var .here)) (tup m ls)

/-- The bits of a tuple. -/
def flat : (ls : List (Leaf a)) → Val (tupTy ls) → List Bool
  | [], b => [b]
  | _ :: ls, (b, v) => b :: flat ls v

theorem Leaf.tm_sites {Γ : Ctx} : ∀ {a : Ty} (l : Leaf a) (t : Tm Γ a), (l.tm t).sites = t.sites
  | _, .bit, _ => rfl
  | _, .fst l, t => l.tm_sites (.fst t)
  | _, .snd l, t => l.tm_sites (.snd t)

theorem tup_sites : ∀ (l : Leaf a) (ls : List (Leaf a)), (tup l ls).sites = 0
  | l, [] => l.tm_sites _
  | l, m :: ls => by
    show (l.tm (.var .here)).sites + (tup m ls).sites = 0
    rw [l.tm_sites, tup_sites m ls]
    rfl

theorem Leaf.tm_demand {Γ : Ctx} (lvl : Nat) (τ : Row kics.Name Γ) (s : Supply) (n : Nat) (D : DecisionMap)
    (ks : List Bool) : ∀ {a : Ty} (l : Leaf a) (t : Tm Γ a), demand l (tr kics lvl t τ s n) D ks ≠ .bad →
    demand .bit (tr kics lvl (l.tm t) τ s n) D ks = demand l (tr kics lvl t τ s n) D ks
  | _, .bit, _, _ => rfl
  | _, .fst l, t, h => by
    have e := demand_fst l lvl (tr kics lvl t τ s n) D ks h
    exact (l.tm_demand lvl τ s n D ks (.fst t) (by rw [← e] at h; exact h)).trans e
  | _, .snd l, t, h => by
    have e := demand_snd l lvl (tr kics lvl t τ s n) D ks h
    exact (l.tm_demand lvl τ s n D ks (.snd t) (by rw [← e] at h; exact h)).trans e

/-- **A test, read, is a sequence of demands.** -/
theorem whole_tup {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} {x y : L a} (h : SimVal N I a x y)
    (lvl : Nat) (s : Supply) (n : Nat) : ∀ (l : Leaf a) (ls : List (Leaf a)) {D E : DecisionMap}, I D E → ∀ ks,
    (whole (tupTy ls) (tr kics lvl (tup l ls) (.cons (b := .shared a) x .nil) s n) D ks).bind
      (fun v D ks => .ok (flat ls v) D ks) = demands (l :: ls) x D ks
  | l, [], D, E, hI, ks => by
    have e := l.tm_demand lvl (.cons (b := .shared a) x .nil) s n D ks (.var .here) (h l D E hI ks).left
    refine (congrArg (Walk.bind · _) e).trans ?_
    show (demand l x D ks).bind _ = (demand l x D ks).bind _
    cases demand l x D ks <;> rfl
  | l, m :: ls, D, E, hI, ks => by
    have e := l.tm_demand lvl (.cons (b := .shared a) x .nil) s n D ks (.var .here) (h l D E hI ks).left
    show (((demand .bit (tr kics lvl (l.tm (.var .here)) (.cons (b := .shared a) x .nil) s n) D ks).bind fun v D ks =>
      (whole (tupTy ls) (tr kics lvl (tup m ls) (.cons (b := .shared a) x .nil) s
        (n + (l.tm (Γ := [.shared a]) (.var .here)).sites)) D ks).bind fun w D ks => .ok (v, w) D ks).bind _) = _
    rw [e]
    show ((demand l x D ks).bind _).bind _ = (demand l x D ks).bind _
    have hl := h l D E hI ks
    cases hr : demand l x D ks with
    | need i => rfl
    | bad => rfl
    | ok v D₁ ks₁ =>
      rw [hr] at hl
      cases hr' : demand l y E ks with
      | need i => rw [hr'] at hl; exact hl.elim
      | bad => rw [hr'] at hl; exact hl.elim
      | ok v' E₁ ks₁' =>
        rw [hr'] at hl
        have ih := whole_tup h lvl s (n + (l.tm (Γ := [.shared a]) (.var .here)).sites) m ls hl.2.2 ks₁
        show ((whole _ _ D₁ ks₁).bind _).bind _ = (demands (m :: ls) x D₁ ks₁).bind _
        rw [← ih]
        exact (Walk.bind_assoc ..).trans (Walk.bind_assoc (whole (tupTy ls) _ D₁ ks₁)
          (fun v D ks => .ok (flat ls v) D ks) (fun vs D ks => .ok (v :: vs) D ks)).symm

/-- **What a test says of any copy of the two programs**, wherever each is numbered. -/
theorem demands_of_test {e e' : Tm [] a} {l : Leaf a} {ls : List (Leaf a)}
    (h : Agree (.letS e (tup l ls)) (.letS e' (tup l ls))) (lvl : Nat) {P P' : ID → Option Nat} {s : Supply}
    (hP : Placed P e .nil s 0) (hP' : Placed P' e' .nil s 0) (ks : List Bool) :
    LikeLog P P' (demands (l :: ls) (tr kics lvl e .nil s 0) [] ks)
      (demands (l :: ls) (tr kics lvl e' .nil s 0) [] ks) := by
  have h₀ : ∀ {k}, ¬ k < 0 + (tup l ls).sites := fun {k} => by rw [tup_sites]; exact Nat.not_lt_zero k
  have key := (outcome_iff
    (run_shared e (tup l ls) lvl hP (s₁ := []) (fun _ _ hk => (h₀ hk).elim) (fun _ ⟨_, _, _, _, hk⟩ => (h₀ hk).elim) ks)
    (run_shared e' (tup l ls) lvl hP' (s₁ := []) (fun _ _ hk => (h₀ hk).elim) (fun _ ⟨_, _, _, _, hk⟩ => (h₀ hk).elim)
      ks)).mp (h ks)
  have hx : ∀ e : Tm [] a, SimVal _ _ a (tr kics lvl e .nil s 0) (tr kics lvl e .nil s 0) := fun e =>
    tr_local e lvl s (D₀ := []) (E₀ := []) (fun _ h => (List.not_mem_nil h).elim) (fun _ _ => rfl)
  have hB : ∀ R, Beside R [] [] [] [] := fun _ => ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h =>
    (List.not_mem_nil h).elim⟩
  rw [← whole_tup (hx e) lvl [] 0 l ls (hB _) ks, ← whole_tup (hx e') lvl [] 0 l ls (hB _) ks]
  exact key.bind fun _ _ _ _ _ ⟨hv, hD⟩ => ⟨rfl, congrArg _ hv, hD⟩

/-! ## Histories -/

theorem demands_ends : ∀ (h : List (Leaf a)) (x : L a) {D D' : DecisionMap} {ks ks' : List Bool} {vs : List Bool},
    demands h x D ks = .ok vs D' ks' → Ends (demands h x) D ks vs D' ks'
  | [], _, _, _, _, _, _, h => .of_ok h
  | l :: ls, x, _, _, _, _, _, h =>
    .bind (o := demand l x) (demand_ends l x) (.bind (o := demands ls x) (demands_ends ls x) .of_ok) h

theorem demands_snoc (l : Leaf a) (x : L a) : ∀ (h : List (Leaf a)) (D : DecisionMap) (ks : List Bool),
    demands (h ++ [l]) x D ks = (demands h x D ks).bind fun vs D ks =>
      (demand l x D ks).bind fun v D ks => .ok (vs ++ [v]) D ks
  | [], _, _ => rfl
  | m :: h, D, ks => by
    show (demand m x D ks).bind _ = ((demand m x D ks).bind _).bind _
    rw [Walk.bind_assoc]
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    refine (congrArg (Walk.bind · _) (demands_snoc l x h D ks)).trans ?_
    rw [Walk.bind_assoc, Walk.bind_assoc]
    refine congrArg _ (funext fun vs => funext fun D => funext fun ks => ?_)
    rw [Walk.bind_assoc]
    rfl

/-- A bit that has been asked for is known, with the value that it had. -/
theorem demands_known {l : Leaf a} {x : L a} : ∀ {h : List (Leaf a)} {i : Nat}, h[i]? = some l →
    ∀ {D D' : DecisionMap} {ks ks' : List Bool} {vs : List Bool}, demands h x D ks = .ok vs D' ks' →
    ∃ v, vs[i]? = some v ∧ ∀ ks, demand l x D' ks = .ok v D' ks
  | [], _, hi, _, _, _, _, _, _ => nomatch hi
  | m :: h, i, hi, D, _, ks, _, _, hd => by
    change (demand m x D ks).bind _ = _ at hd
    cases hr : demand m x D ks with
    | need i => rw [hr] at hd; cases hd
    | bad => rw [hr] at hd; cases hd
    | ok v D₁ ks₁ =>
      rw [hr] at hd
      change (demands h x D₁ ks₁).bind _ = _ at hd
      cases hr' : demands h x D₁ ks₁ with
      | need i => rw [hr'] at hd; cases hd
      | bad => rw [hr'] at hd; cases hd
      | ok ws D₂ ks₂ =>
        rw [hr'] at hd
        cases hd
        cases i with
        | zero =>
          cases hi
          exact ⟨v, rfl, (demand_ends _ x hr).settled _ (demands_ends h x hr').ext⟩
        | succ i => exact demands_known (h := h) (i := i) hi hr'

end Tests

/-! ## Clients with several runs of the value -/

/-- The program `e`, translated at the supply `s`: one run of it. -/
def copy {a : Ty} (e : Tm [] a) (lvl : Nat) (s : Supply) : L a := tr kics lvl e .nil s 0

theorem copy_local {a : Ty} (e : Tm [] a) (lvl : Nat) (s : Supply) {D₀ E₀ : DecisionMap} (hT : TwoMap D₀)
    (h : LookOn (Reg s 0 (0 + e.sites)) D₀ E₀) :
    SimVal (fun i j => i = j ∧ Reg s 0 (0 + e.sites) i) (Beside (Reg s 0 (0 + e.sites)) D₀ E₀) a (copy e lvl s)
      (copy e lvl s) := tr_local e lvl s hT h

section Frame

variable {a : Ty} (e e' : Tm [] a) (lvl : Nat) (P P' : ID → Option Nat) (Own : ID → Prop) (Inst : Supply → Prop)

/-- What the proof needs of the numbering: the client's own choices have the same places in both programs and are
apart from the runs of the value; the runs are apart from each other; and every test holds of every run. -/
structure Frame : Prop where
  place : ∀ i, Own i → P i = P' i
  own : ∀ {i s}, Own i → Inst s → ¬ Under s i
  inst : ∀ {i s s'}, Inst s → Inst s' → s ≠ s' → Under s i → ¬ Under s' i
  test : ∀ {s}, Inst s → ∀ h : List (Leaf a), h.Nodup → ∀ ks,
    LikeLog P P' (demands h (copy e lvl s) [] ks) (demands h (copy e' lvl s) [] ks)

/-- **The two maps after the same demands**: the same events, the same decisions about the client's own choices, and
for each run of the value a list of demands that led to what the maps say of it. -/
structure Met (D E : DecisionMap) : Prop where
  two : TwoMap D
  two' : TwoMap E
  log : D.map (decisionView P) = E.map (decisionView P')
  look : ∀ i, Own i → D.lookup i = E.lookup i
  seen : ∀ s, Inst s → ∃ (h : List (Leaf a)) (u vs : List Bool) (Ds Es : DecisionMap), h.Nodup ∧
    demands h (copy e lvl s) [] u = .ok vs Ds [] ∧
    demands h (copy e' lvl s) [] u = .ok vs Es [] ∧
    LookOn (Reg s 0 (0 + e.sites)) D Ds ∧ LookOn (Reg s 0 (0 + e'.sites)) E Es

variable {e e' lvl P P' Own Inst}

theorem under_of_reg {s : Supply} {n m : Nat} {i : ID} (h : Reg s n m i) : Under s i :=
  let ⟨q, k, h, _⟩ := h
  ⟨q, k, h⟩

theorem Met.nil : Met e e' lvl P P' Own Inst [] [] :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, rfl, fun _ _ => rfl,
    fun _ _ => ⟨[], [], [], [], [], List.nodup_nil, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

theorem Frame.free (hF : Frame e e' lvl P P' Own Inst) {i : ID} (hi : Own i) :
    Free (fun i j => P i = P' j) (Met e e' lvl P P' Own Inst) i := by
  refine ⟨hF.place i hi, fun h => h.look i hi, fun h hd => two_look h.two hd, fun {D E} h _ k =>
    ⟨h.two.cons i k, h.two'.cons i k, ?_, ?_, ?_⟩⟩
  · show (P i, _) :: D.map _ = (P' i, _) :: E.map _
    rw [hF.place i hi, h.log]
  · exact fun j hj => LookOn.cons (R := Own) h.look (i, dec k) j hj
  · intro s hs
    obtain ⟨g, u, vs, Ds, Es, hg, h₁, h₂, h₃, h₄⟩ := h.seen s hs
    have out : ∀ {m : Nat} {D : DecisionMap}, LookOn (Reg s 0 m) ([(i, dec k)] ++ D) D := fun {m D} =>
      LookOn.outside fun e he hR => by
        cases List.mem_singleton.mp he
        exact hF.own hi hs (under_of_reg hR)
    exact ⟨g, u, vs, Ds, Es, hg, h₁, h₂, fun j hj => (out j hj).trans (h₃ j hj), fun j hj => (out j hj).trans (h₄ j hj)⟩

/-- **The next demand of a run**, after a history: the tests decide it. -/
theorem Frame.next (hF : Frame e e' lvl P P' Own Inst) {s : Supply} (hs : Inst s) {h : List (Leaf a)} (hh : h.Nodup)
    {u vs : List Bool} {Ds Es : DecisionMap} (h₁ : demands h (copy e lvl s) [] u = .ok vs Ds [])
    (h₂ : demands h (copy e' lvl s) [] u = .ok vs Es []) (l : Leaf a) (ks : List Bool) :
    Like (fun i j => P i = P' j)
      (fun v D v' E => v = v' ∧ D.map (decisionView P) = E.map (decisionView P') ∧
        ∃ (h : List (Leaf a)) (u vs : List Bool), h.Nodup ∧ demands h (copy e lvl s) [] u = .ok vs D [] ∧
          demands h (copy e' lvl s) [] u = .ok vs E [])
      (demand l (copy e lvl s) Ds ks) (demand l (copy e' lvl s) Es ks) := by
  have hlog : Ds.map (decisionView P) = Es.map (decisionView P') := by
    have := hF.test hs h hh u
    rw [h₁, h₂] at this
    exact this.2.2
  by_cases hl : l ∈ h
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hl
    obtain ⟨v, hv, hd⟩ := demands_known hi h₁
    obtain ⟨v', hv', hd'⟩ := demands_known hi h₂
    cases hv.symm.trans hv'
    rw [hd, hd']
    exact ⟨rfl, rfl, hlog, h, u, vs, hh, h₁, h₂⟩
  · have hn : (h ++ [l]).Nodup := List.nodup_append.mpr ⟨hh, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun x hx y hy hxy => hl (by cases List.mem_singleton.mp hy; exact hxy ▸ hx)⟩
    have T := hF.test hs _ hn (u ++ ks)
    obtain ⟨⟨w₁, hw₁, e₁⟩, _, _⟩ := demands_ends h _ h₁
    obtain ⟨⟨w₂, hw₂, e₂⟩, _, _⟩ := demands_ends h _ h₂
    rw [List.append_nil] at hw₁ hw₂
    subst hw₁
    subst hw₂
    rw [demands_snoc, demands_snoc, e₁, e₂] at T
    change Like _ _ ((demand l _ Ds ks).bind _) ((demand l _ Es ks).bind _) at T
    cases hr : demand l (copy e lvl s) Ds ks <;> cases hr' : demand l (copy e' lvl s) Es ks <;>
      rw [hr, hr'] at T <;> first | exact T.elim | exact T | skip
    rename_i v D r v' E r'
    obtain ⟨hrr, hv, hD⟩ := T
    cases hrr
    cases List.singleton_inj.mp (List.append_cancel_left hv)
    obtain ⟨⟨w, hw, m₁⟩, _, _⟩ := demand_ends l _ hr
    obtain ⟨⟨w', hw', m₂⟩, _, _⟩ := demand_ends l _ hr'
    cases List.append_cancel_right (hw.symm.trans hw')
    refine ⟨rfl, rfl, hD, h ++ [l], u ++ w, vs ++ [v], hn, ?_, ?_⟩
    · have := m₁ []
      rw [List.append_nil] at this
      rw [demands_snoc, e₁]
      show (demand l _ Ds w).bind _ = _
      rw [this]
      rfl
    · have := m₂ []
      rw [List.append_nil] at this
      rw [demands_snoc, e₂]
      show (demand l _ Es w).bind _ = _
      rw [this]
      rfl

theorem two_append {D E : DecisionMap} (h : TwoMap D) (h' : TwoMap E) : TwoMap (D ++ E) := fun e he =>
  (List.mem_append.mp he).elim (h e) (h' e)

/-- **The runs of the value are related**, whatever has been asked of them and of each other. -/
theorem Frame.sim (hF : Frame e e' lvl P P' Own Inst) {s : Supply} (hs : Inst s) :
    SimVal (fun i j => P i = P' j) (Met e e' lvl P P' Own Inst) a (copy e lvl s)
      (copy e' lvl s) := fun l D E hI ks => by
  obtain ⟨h, u, vs, Ds, Es, hh, h₁, h₂, h₃, h₄⟩ := hI.seen s hs
  have hB : ∀ R (D E : DecisionMap), Beside R D E D E := fun _ _ _ =>
    ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  have A := copy_local e lvl s hI.two h₃ l D Ds (hB _ _ _) ks
  have A' := copy_local e' lvl s hI.two' h₄ l E Es (hB _ _ _) ks
  have C := hF.next hs hh h₁ h₂ l ks
  have hlog : Ds.map (decisionView P) = Es.map (decisionView P') := by
    have := hF.test hs h hh u
    rw [h₁, h₂] at this
    exact this.2.2
  revert A A' C
  cases demand l (copy e lvl s) Ds ks <;> cases demand l (copy e' lvl s) Es ks <;>
    cases demand l (copy e lvl s) D ks <;> cases demand l (copy e' lvl s) E ks <;>
    intro A A' C <;> first | exact A.elim | exact A'.elim | exact C.elim | skip
  · obtain ⟨rfl, rfl, ⟨n, rfl, rfl, hn, hR⟩⟩ := A
    obtain ⟨rfl, rfl, ⟨n', rfl, rfl, hn', hR'⟩⟩ := A'
    obtain ⟨rfl, rfl, hD, h', u', vs', hh', h₁', h₂'⟩ := C
    refine ⟨rfl, rfl, two_append hn hI.two, two_append hn' hI.two', ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_append, hlog] at hD
      rw [List.map_append, List.map_append, hI.log, List.append_cancel_right hD]
    · intro i hi
      rw [LookOn.outside (R := Own) (fun d hd ho => hF.own ho hs (under_of_reg (hR d hd))) i hi,
        LookOn.outside (R := Own) (fun d hd ho => hF.own ho hs (under_of_reg (hR' d hd))) i hi]
      exact hI.look i hi
    · intro s' hs'
      by_cases hss : s = s'
      · subst hss
        exact ⟨h', u', vs', _, _, hh', h₁', h₂', h₃.append n, h₄.append n'⟩
      · obtain ⟨g, w, ws, Dg, Eg, hg, g₁, g₂, g₃, g₄⟩ := hI.seen s' hs'
        refine ⟨g, w, ws, Dg, Eg, hg, g₁, g₂, fun i hi => ?_, fun i hi => ?_⟩
        · rw [LookOn.outside (fun d hd ho => hF.inst hs hs' hss (under_of_reg (hR d hd)) (under_of_reg ho)) i hi]
          exact g₃ i hi
        · rw [LookOn.outside (fun d hd ho => hF.inst hs hs' hss (under_of_reg (hR' d hd)) (under_of_reg ho)) i hi]
          exact g₄ i hi
  · cases A.1
    cases A'.1
    exact C

/-- **Then the client's whole results agree.** -/
theorem Frame.whole (hF : Frame e e' lvl P P' Own Inst) {Γ : Ctx} {b : Ty} (t : Tm Γ b) {τ τ' : Row kics.Name Γ}
    {φ : Row FitName Γ} {s : Supply} {κ : Type} {R : κ → ID → Option Nat} {π : κ → Row PlaceName Γ}
    (hR : ∀ c, Placed (R c) t (π c) s 0) (hφ : PlacedRow R π φ)
    (hOwn : ∀ i site, (∀ c, R c i = some site) → Own i)
    (hτ : Names (fun i j => P i = P' j) (Met e e' lvl P P' Own Inst) τ τ' φ) (ks : List Bool) :
    LikeLog P P' (Trace.whole b (tr kics lvl t τ s 0) [] ks) (Trace.whole b (tr kics lvl t τ' s 0) [] ks) :=
  ((tr_sim lvl t (fits_of_placed (fun i site h => hF.free (hOwn i site h)) t hR hφ) hτ).whole Met.nil ks).imp
    fun _ _ _ _ h => ⟨h.1, h.2.log⟩

end Frame

/-! ## The theorem -/

section Suffices

variable {a : Ty} {e e' : Tm [] a}

/-- The two programs agree under every test without repetitions. -/
def Tested (e e' : Tm [] a) : Prop :=
  ∀ (l : Leaf a) (ls : List (Leaf a)), (l :: ls).Nodup → Agree (.letS e (tup l ls)) (.letS e' (tup l ls))

theorem Tested.demands (h : Tested e e') (lvl : Nat) {P P' : ID → Option Nat} {s : Supply} (hP : Placed P e .nil s 0)
    (hP' : Placed P' e' .nil s 0) : ∀ g : List (Leaf a), g.Nodup → ∀ ks,
    LikeLog P P' (Obs.demands g (copy e lvl s) [] ks) (Obs.demands g (copy e' lvl s) [] ks)
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | l :: ls, hg, ks => demands_of_test (h l ls hg) lvl hP hP' ks

/-- The places of `e`, numbered at the supply `[0]`, and of `t`, numbered at `[1]`. -/
def split {b : Ty} (p : Nat → List Nat → Option Nat) (t : Tm [.shared a] b) : ID → Option Nat
  | .prog q => match q.reverse with
    | 0 :: k :: rest => p k rest
    | 1 :: k :: rest => t.place (.cons (b := .shared a) () .nil) 0 k rest
    | _ => none
  | .arg _ _ => none

theorem split_zero {b : Ty} (p : Nat → List Nat → Option Nat) (t : Tm [.shared a] b) (k : Nat) (q : List Nat) :
    split p t (.prog (q ++ k :: [0])) = p k q.reverse := by
  unfold split
  dsimp only
  rw [List.reverse_append]
  rfl

theorem split_one {b : Ty} (p : Nat → List Nat → Option Nat) (t : Tm [.shared a] b) :
    Placed (split p t) t (.cons (b := .shared a) () .nil) [1] 0 := fun k _ _ q => by
  unfold split
  dsimp only
  rw [List.reverse_append]
  rfl

/-- **Every client that shares the value.** -/
theorem shared_clients (h : Tested e e') {b : Ty} (t : Tm [.shared a] b) : Agree (.letS e t) (.letS e' t) := by
  intro ks
  have hap : ∀ {m m' : Nat} (i), Reg [1] 0 m i → ¬ Reg [0] 0 m' i := by
    rintro m m' i ⟨q, k, rfl, _⟩ ⟨q', k', h, _⟩
    have h := congrArg List.reverse (ID.prog.inj h)
    rw [List.reverse_append, List.reverse_append] at h
    cases h
  have pe : ∀ e : Tm [] a, Placed (split (e.place .nil 0) t) e .nil [0] 0 := fun e k _ _ q => split_zero _ t k q
  refine (outcome_iff (run_shared e t 0 (pe e) (split_one _ t) hap ks)
    (run_shared e' t 0 (pe e') (split_one _ t) hap ks)).mpr ?_
  -- The client's own choices have a place even if those of the value have none.
  let Own : ID → Prop := fun i => ∃ site, split (e.place .nil 0) t i = some site ∧
    split (e'.place .nil 0) t i = some site ∧ split (fun _ _ => none) t i = some site
  have hF : Frame e e' 0 (split (e.place .nil 0) t) (split (e'.place .nil 0) t) Own (fun s => s = [0]) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i ⟨site, h₁, h₂, _⟩
      exact h₁.trans h₂.symm
    · rintro i s ⟨site, _, _, h₃⟩ rfl ⟨q, k, rfl⟩
      rw [split_zero] at h₃
      cases h₃
    · rintro i s s' rfl rfl hs
      exact (hs rfl).elim
    · rintro s rfl
      exact h.demands 0 (pe e) (pe e')
  refine hF.whole t (κ := Option Bool) (R := fun
      | none => split (fun _ _ => none) t
      | some false => split (e.place .nil 0) t
      | some true => split (e'.place .nil 0) t)
    (π := fun _ => .cons (b := .shared a) () .nil) (φ := .cons (b := .shared a) () .nil)
    (fun | none => split_one _ t | some false => split_one _ t | some true => split_one _ t) (.shared .nil)
    (fun i site hi => ⟨site, hi (some false), hi (some true), hi none⟩) (.shared (hF.sim rfl) .nil) ks

/-- **Every client that runs the program afresh at each use.** -/
theorem code_clients (h : Tested e e') {b : Ty} (t : Tm [.code a] b) : Agree (.letN e t) (.letN e' t) := by
  intro ks
  refine (outcome_iff (run_log (.letN e t) 0 ks) (run_log (.letN e' t) 0 ks)).mpr ?_
  let row : (Nat → List Nat → Option Nat) → Row PlaceName [.code a] := fun g => .cons (b := .code a) g .nil
  -- A run of the value has no place in the first of these, and tells how deep it is in the second.
  let P₀ : ID → Option Nat := placeAt t (row fun _ _ => none) []
  let P₁ : ID → Option Nat := placeAt t (row fun _ rest => some rest.length) []
  let Inst : Supply → Prop := fun s => ∀ (k : Nat) (q : List Nat), P₀ (.prog (q ++ k :: s)) = none ∧
    P₁ (.prog (q ++ k :: s)) = some q.reverse.length ∧
    placeOf (.letN e t) (.prog (q ++ k :: s)) = e.place .nil 0 k q.reverse ∧
    placeOf (.letN e' t) (.prog (q ++ k :: s)) = e'.place .nil 0 k q.reverse
  let Own : ID → Prop := fun i => ∃ site, placeOf (.letN e t) i = some site ∧ placeOf (.letN e' t) i = some site ∧
    P₀ i = some site
  have hF : Frame e e' 0 (placeOf (.letN e t)) (placeOf (.letN e' t)) Own Inst := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro i ⟨site, h₁, h₂, _⟩
      exact h₁.trans h₂.symm
    · rintro i s ⟨site, _, _, h₃⟩ hs ⟨q, k, rfl⟩
      rw [(hs k q).1] at h₃
      cases h₃
    · rintro i s s' hs hs' hne ⟨q, k, rfl⟩ ⟨q', k', hi⟩
      have hl := (hs k q).2.1.symm.trans ((congrArg P₁ hi).trans (hs' k' q').2.1)
      have hl := Option.some.inj hl
      rw [List.length_reverse, List.length_reverse] at hl
      exact hne (List.cons.inj (List.append_inj_right (ID.prog.inj hi) hl)).2
    · intro s hs
      exact h.demands 0 (fun k _ _ q => (hs k q).2.2.1) (fun k _ _ q => (hs k q).2.2.2)
  let g : Bool × Bool → Nat → List Nat → Option Nat := fun
    | (false, false) => fun _ _ => none
    | (false, true) => fun _ rest => some rest.length
    | (true, false) => fun k rest => e.place .nil 0 k rest
    | (true, true) => fun k rest => e'.place .nil 0 k rest
  refine hF.whole t (κ := Bool × Bool) (R := fun
      | (false, false) => P₀
      | (false, true) => P₁
      | (true, false) => placeOf (.letN e t)
      | (true, true) => placeOf (.letN e' t))
    (π := fun c => row (g c))
    (φ := .cons (b := .code a) Inst .nil) (s := []) ?_ ?_ ?_ ?_ ks
  · rintro ⟨_ | _, _ | _⟩
    · exact placeAt_placed t _ []
    · exact placeAt_placed t _ []
    · exact placeOf_placed (.letN e t)
    · exact placeOf_placed (.letN e' t)
  · exact .code (fun s hs k q => ⟨hs (false, false) k q, hs (false, true) k q, hs (true, false) k q,
      hs (true, true) k q⟩) .nil
  · exact fun i site hi => ⟨site, hi (true, false), hi (true, true), hi (false, false)⟩
  · exact .code (fun s hs => hF.sim hs) .nil

/-- **Which observations suffice.** Two closed programs agree under all the tests without repetitions if and only if
they agree under every client of the language: with the value shared, and with the program run at each use. -/
theorem tested_iff : Tested e e' ↔
    (∀ {b : Ty} (t : Tm [.shared a] b), Agree (.letS e t) (.letS e' t)) ∧
    (∀ {b : Ty} (t : Tm [.code a] b), Agree (.letN e t) (.letN e' t)) :=
  ⟨fun h => ⟨shared_clients h, code_clients h⟩, fun h _ _ _ => h.1 _⟩

end Suffices

end Cleap.Trace.Obs
