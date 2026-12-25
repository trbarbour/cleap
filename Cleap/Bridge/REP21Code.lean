import Cleap.Bridge.REP21Move
library_module bridge

/-!
# Cleap.Bridge.REP21Code: a piece run at each use, in a fixed environment (step REP21)

doc/TASK-LEAN-AFTER-526.md; doc/DESIGN.md D24, D33, Q22. The language is that of step C6. A piece `e` has one free
shared bit `x`, and one closed program `d` gives `x` its value: `let x := d; let code y := e; t`. All runs of the piece
have the one `x`.

Step REP18 proved that the bits of `x` and of the result, asked for in every order, decide the clients that share the
result, and left the clients that run the piece at each use open. **They are decided by the same tests.**

* Between two demands `x` is either **untouched or known**, since it is a single bit (`Runs.env`). Which of the two it
  is after a run may differ between the pieces, but then `d` makes no choice, and an untouched `x` is as good as known.
* So each run is compared with a run of the closed program `pack d e`, the pair of `x` and the result, **with an `x`
  of its own**. If `x` becomes known by one run, the own `x` of another is asked for first when that run goes on, with
  alternatives that lead to the same bit (`Reach`). How `x` came to its value doesn't matter.
* Step REP5's `Met` says that the runs of the two pairs are related after any demands of each, however interleaved.
* **`code_fixed`**, **`fixed_all_iff`**; for a piece that gives a bit, three tests: **`fixed_bits_all`**.
-/

namespace Cleap.Trace.Obs

open KicsLean

section Code

/-- No choice in `R` is decided. -/
def Untouched (R : ID → Prop) (D : DecisionMap) : Prop := ∀ i, R i → D.lookup i = none

/-- The bit is known, with the value `v`: it is read for nothing. -/
def Known (x : L .bit) (v : Bool) (D : DecisionMap) : Prop := ∀ ks, demand .bit x D ks = .ok v D ks

theorem Known.ext {x : L .bit} {v : Bool} {D E : DecisionMap} (h : Known x v D) (hE : Ext D E) : Known x v E :=
  fun ks => (demand_ends .bit x (h [])).settled E hE ks

theorem Known.of_ok {x : L .bit} {v : Bool} {D D' : DecisionMap} {ks ks' : List Bool}
    (h : demand .bit x D ks = .ok v D' ks') : Known x v D' := fun ks => (demand_ends .bit x h).settled D' (Ext.refl _) ks

theorem Known.unique {x : L .bit} {v w : Bool} {D : DecisionMap} (h : Known x v D) (h' : Known x w D) : v = w := by
  have := (h []).symm.trans (h' [])
  cases this
  rfl

variable {a : Ty} (d : Tm [] .bit) (e e' : Tm [.shared .bit] a)

/-- The region of the environment in the runs of the supply `s`: at the root, or in a pair. -/
abbrev EnvReg (s : Supply) : ID → Prop := Reg s 0 (0 + d.sites)

/-- Some run of the environment gives `v`. -/
def Reach (v : Bool) : Prop := ∃ (D : DecisionMap) (ks : List Bool) (D' : DecisionMap), TwoMap D ∧
  Untouched (EnvReg d []) D ∧ demand .bit (copy d 0 []) D ks = .ok v D' []

/-- The piece at the supply `s`, for the `x` of the whole program, and with an `x` of its own. -/
def piece (s : Supply) : L a := tr kics 0 e (.cons (b := .shared .bit) (copy d 0 []) .nil) s 0
def inPair (s : Supply) : L a := tr kics 0 e (.cons (b := .shared .bit) (copy d 0 s) .nil) s (0 + d.sites)

/-- The bits of the pair are those of `x` and those of the piece. -/
theorem pair_fst (s : Supply) (l : Leaf .bit) : demand (.fst l) (copy (pack d e) 0 s) = demand l (copy d 0 s) := rfl
theorem pair_snd (s : Supply) (l : Leaf a) : demand (.snd l) (copy (pack d e) 0 s) = demand l (inPair d e s) := rfl

variable (Inst : Supply → Prop) (Own : ID → Prop)

/-- The runs, the environment and the client have their choices apart. -/
structure Ground : Prop where
  inst : ∀ {i s s'}, Inst s → Inst s' → Under s i → Under s' i → s = s'
  env : ∀ {i s}, Inst s → Under s i → ¬ EnvReg d [] i
  ownEnv : ∀ {i}, Own i → ¬ EnvReg d [] i
  own : ∀ {i s}, Own i → Inst s → ¬ Under s i

/-- The choice `i` of a run of the piece is the choice `j` in the pair. -/
def Pairs (i j : ID) : Prop := ∃ s, Inst s ∧ ∃ (q : List Nat) (k : Nat),
  i = .prog (q ++ (0 + k) :: s) ∧ j = .prog (q ++ (0 + d.sites + k) :: s)

/-- The places of the program, and of the pairs. -/
structure Places (P Q : ID → Option Nat) : Prop where
  piece : ∀ {i j}, Pairs d Inst i j → P i = Q j
  env : ∀ {s}, Inst s → ∀ (q : List Nat) (k : Nat), k < d.sites →
    P (.prog (q ++ (0 + k) :: [])) = Q (.prog (q ++ (0 + k) :: s))

variable {d e e' Inst Own}

theorem prog_inj {q q' : List Nat} {k k' : Nat} {s : Supply} (h : (.prog (q ++ k :: s) : ID) = .prog (q' ++ k' :: s)) :
    q = q' ∧ k = k' := by
  have e : ∀ (q : List Nat) k, q ++ k :: s = (q ++ [k]) ++ s := fun q k => by rw [List.append_assoc]; rfl
  have h := ID.prog.inj h
  rw [e q, e q'] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj' (List.append_cancel_right h) rfl
  exact ⟨h₁, (List.cons.inj h₂).1⟩

theorem Pairs.inj (hG : Ground d Inst Own) {i j i' j' : ID} (h : Pairs d Inst i j) (h' : Pairs d Inst i' j') :
    i = i' ↔ j = j' := by
  obtain ⟨s, hs, q, k, rfl, rfl⟩ := h
  obtain ⟨s', hs', q', k', rfl, rfl⟩ := h'
  constructor
  · intro h
    cases hG.inst hs hs' ⟨q, _, rfl⟩ ⟨q', _, h⟩
    obtain ⟨rfl, h₂⟩ := prog_inj h
    cases Nat.add_left_cancel h₂
    rfl
  · intro h
    cases hG.inst hs hs' ⟨q, _, rfl⟩ ⟨q', _, h⟩
    obtain ⟨rfl, h₂⟩ := prog_inj h
    cases Nat.add_left_cancel h₂
    rfl

theorem Pairs.under {i j : ID} (h : Pairs d Inst i j) : ∃ s, Inst s ∧ Under s i ∧ Under s j ∧ ¬ EnvReg d s j := by
  obtain ⟨s, hs, q, k, rfl, rfl⟩ := h
  refine ⟨s, hs, ⟨q, _, rfl⟩, ⟨q, _, rfl⟩, ?_⟩
  rintro ⟨q', k', h, _, hk'⟩
  have h₂ := (prog_inj h).2
  omega

/-- A choice of a pair is in the environment of no run. -/
theorem Pairs.apart (hG : Ground d Inst Own) {i j : ID} (h : Pairs d Inst i j) {s : Supply} (hs : Inst s) :
    ¬ EnvReg d s j := by
  obtain ⟨s', hs', _, h₂, h₃⟩ := h.under
  intro hR
  cases hG.inst hs hs' (under_of_reg hR) h₂
  exact h₃ hR

section Link

variable {P Q : ID → Option Nat}

/-- **The program and the pairs, while the run at `s` is read**: the maps say the same of all choices of the piece; `x`
is untouched in both, or known in both with one value. -/
structure Link (d : Tm [] .bit) (Inst : Supply → Prop) (P Q : ID → Option Nat) (s : Supply) (D₀ E₀ D E : DecisionMap) :
    Prop where
  two : TwoMap D
  two' : TwoMap E
  look : ∀ i j, Pairs d Inst i j → D.lookup i = E.lookup j
  env : (Untouched (EnvReg d []) D ∧ Untouched (EnvReg d s) E) ∨
    ∃ v, Reach d v ∧ Known (copy d 0 []) v D ∧ Known (copy d 0 s) v E
  grown : Grown P Q (fun i => EnvReg d [] i ∨ Under s i) (Under s) D₀ E₀ D E

/-- `x` is read alike. -/
theorem Link.sim_env (hG : Ground d Inst Own) (hP : Places d Inst P Q) {s : Supply} (hs : Inst s) (D₀ E₀ : DecisionMap) :
    SimVal (fun i j => P i = Q j) (Link d Inst P Q s D₀ E₀) .bit (copy d 0 []) (copy d 0 s) := fun
  | .bit, D, E, h, ks => by
    rcases h.env with ⟨hD, hE⟩ | ⟨v, hv, hD, hE⟩
    · have hM := copy_move d 0 (P := P) (Q := Q) (s := []) (s' := s) (D₀ := D) (E₀ := E) (hP.env hs) h.two .bit D E
        ⟨.refl .., fun q k hk => (hD _ ⟨q, _, rfl, Nat.le_add_right .., Nat.add_lt_add_left hk 0⟩).trans
          (hE _ ⟨q, _, rfl, Nat.le_add_right .., Nat.add_lt_add_left hk 0⟩).symm⟩ ks
      have xD := fun {v D₁ r} => demand_ends .bit (copy d 0 []) (D := D) (D' := D₁) (ks := ks) (ks' := r) (v := v)
      have kE := fun {v D₁ r} => Known.of_ok (x := copy d 0 s) (D := E) (D' := D₁) (ks := ks) (ks' := r) (v := v)
      revert hM xD kE
      cases demand .bit (copy d 0 []) D ks <;> cases demand .bit (copy d 0 s) E ks <;> intro hM xD kE <;>
        first | exact hM.elim | exact hM | skip
      obtain ⟨rfl, rfl, hg, _⟩ := hM
      refine ⟨rfl, rfl, hg.two h.two, hg.two' h.two', fun i j hJ => ?_, .inr ⟨_, ?_, (xD rfl).settled _ (Ext.refl _),
        kE rfl⟩, h.grown.trans (hg.mono (fun _ => .inl) fun _ => under_of_reg)⟩
      · obtain ⟨s', hs', h₁, _⟩ := hJ.under
        exact (hg.left (hG.env hs' h₁)).trans ((h.look i j hJ).trans (hg.right (hJ.apart hG hs)).symm)
      · obtain ⟨u, _, hu⟩ := (xD rfl).used
        have := hu []
        rw [List.append_nil] at this
        exact ⟨D, u, _, h.two, hD, this⟩
    · rw [hD ks, hE ks]
      exact ⟨rfl, rfl, h⟩

/-- **The piece is read alike**, with the `x` of the program and with one of its own. -/
theorem Link.sim (hG : Ground d Inst Own) (hP : Places d Inst P Q) {s : Supply} (hs : Inst s) (D₀ E₀ : DecisionMap)
    (e : Tm [.shared .bit] a) :
    SimVal (fun i j => P i = Q j) (Link d Inst P Q s D₀ E₀) a (piece d e s) (inPair d e s) := by
  refine tr_two (J := fun i j => Pairs d Inst i j ∧ Under s i ∧ Under s j) ?_ 0 e
    (fun q k _ => ⟨⟨s, hs, q, k, rfl, rfl⟩, ⟨q, _, rfl⟩, ⟨q, _, rfl⟩⟩) (.shared (Link.sim_env hG hP hs D₀ E₀) .nil)
  rintro i j ⟨hJ, hi, hj⟩
  refine ⟨hP.piece hJ, fun h => h.look i j hJ, fun h hd => two_look h.two hd, fun {D E} h hn k => ?_⟩
  refine ⟨h.two.cons i k, h.two'.cons j k, fun i' j' h' => ?_, ?_, h.grown.cons (.inr hi) hj (hP.piece hJ) k⟩
  · by_cases hii : i' = i
    · cases (h'.inj hG hJ).mp hii
      cases hii
      exact (Grows.lookup_cons_self ..).trans (Grows.lookup_cons_self ..).symm
    · exact (Grows.lookup_cons_ne hii _ _).trans ((h.look i' j' h').trans
        (Grows.lookup_cons_ne (fun hj => hii ((h'.inj hG hJ).mpr hj)) _ _).symm)
  · rcases h.env with ⟨hD, hE⟩ | ⟨v, hv, hD, hE⟩
    · refine .inl ⟨fun x hx => ?_, fun x hx => ?_⟩
      · exact (Grows.lookup_cons_ne (fun e : x = i => hG.env hs hi (e ▸ hx)) _ _).trans (hD x hx)
      · exact (Grows.lookup_cons_ne (fun e : x = j => hJ.apart hG hs (e ▸ hx)) _ _).trans (hE x hx)
    · exact .inr ⟨v, hv, hD.ext (Ext.cons hn _), hE.ext (Ext.cons ((h.look i j hJ).symm.trans hn) _)⟩

end Link

/-! ## The two programs -/

variable {P P' Q Q' : ID → Option Nat}

/-- `x` is untouched in the run at `s` of both pairs, or known in both. -/
def Ready (d : Tm [] .bit) (v : Bool) (s : Supply) (D' E' : DecisionMap) : Prop :=
  (Untouched (EnvReg d s) D' ∧ Untouched (EnvReg d s) E') ∨ (Known (copy d 0 s) v D' ∧ Known (copy d 0 s) v E')

/-- **The maps of the two programs, and of the pairs behind them.** -/
structure Runs (d : Tm [] .bit) (e e' : Tm [.shared .bit] a) (Inst : Supply → Prop) (Own : ID → Prop)
    (P P' Q Q' : ID → Option Nat) (D E D' E' : DecisionMap) : Prop where
  two : TwoMap D
  two' : TwoMap E
  log : D.map (decisionView P) = E.map (decisionView P')
  own : LookOn Own D E
  look : ∀ i j, Pairs d Inst i j → D.lookup i = D'.lookup j
  look' : ∀ i j, Pairs d Inst i j → E.lookup i = E'.lookup j
  met : Met (pack d e) (pack d e') 0 Q Q' (fun _ => False) Inst D' E'
  env : (Untouched (EnvReg d []) D ∧ Untouched (EnvReg d []) E ∧ ∀ s, Inst s → Untouched (EnvReg d s) D' ∧
      Untouched (EnvReg d s) E') ∨
    ∃ v, Reach d v ∧ Known (copy d 0 []) v D ∧ Known (copy d 0 []) v E ∧ ∀ s, Inst s → Ready d v s D' E'

theorem Untouched.copy {s : Supply} {D : DecisionMap} (h : Untouched (EnvReg d s) D) (q : List Nat) (k : Nat)
    (hk : k < d.sites) : D.lookup (.prog (q ++ (0 + k) :: s)) = none :=
  h _ ⟨q, _, rfl, Nat.le_add_right .., Nat.add_lt_add_left hk 0⟩

/-- **A value that `x` can have can be had by the own `x` of any run.** -/
theorem Reach.at_run {v : Bool} (h : Reach d v) {s : Supply} {D : DecisionMap} (hD : Untouched (EnvReg d s) D) :
    ∃ ks D', demand .bit (copy d 0 s) D ks = .ok v D' [] := by
  obtain ⟨D₀, ks, D₁, hT, hU, hr⟩ := h
  have hM := copy_move d 0 (P := fun _ => none) (Q := fun _ => none) (s := []) (s' := s) (D₀ := D₀) (E₀ := D)
    (fun _ _ _ => rfl) hT .bit D₀ D ⟨.refl .., fun q k hk => (hU.copy q k hk).trans (hD.copy q k hk).symm⟩ ks
  rw [hr] at hM
  refine ⟨ks, ?_⟩
  cases hr' : demand .bit (copy d 0 s) D ks with
  | ok w E r => rw [hr'] at hM; cases hM.1; cases hM.2.1; exact ⟨E, rfl⟩
  | need i => rw [hr'] at hM; exact hM.elim
  | bad => rw [hr'] at hM; exact hM.elim

/-- What the own `x` of a run at `s` changes. -/
theorem env_grown {s : Supply} {D D' : DecisionMap} {ks r : List Bool} {v : Bool} (hT : TwoMap D)
    (h : demand .bit (copy d 0 s) D ks = .ok v D' r) :
    Grown (fun _ => none) (fun _ => none) (EnvReg d s) (EnvReg d s) D D D' D' := by
  have := copy_move d 0 (P := fun _ => none) (Q := fun _ => none) (s := s) (s' := s) (D₀ := D) (E₀ := D)
    (fun _ _ _ => rfl) hT .bit D D ⟨.refl .., fun _ _ _ => rfl⟩ ks
  rw [h] at this
  exact this.2.2.1

/-- **Before a run goes on, its own `x` catches up.** -/
theorem Runs.ready (hG : Ground d Inst Own) (hF : Frame (pack d e) (pack d e') 0 Q Q' (fun _ => False) Inst)
    {D E D' E' : DecisionMap} (h : Runs d e e' Inst Own P P' Q Q' D E D' E') {s : Supply} (hs : Inst s) :
    ∃ D' E', Runs d e e' Inst Own P P' Q Q' D E D' E' ∧
      ((Untouched (EnvReg d []) D ∧ Untouched (EnvReg d []) E ∧ ∀ s, Inst s → Untouched (EnvReg d s) D' ∧
          Untouched (EnvReg d s) E') ∨
        ∃ v, Reach d v ∧ Known (copy d 0 []) v D ∧ Known (copy d 0 []) v E ∧ Known (copy d 0 s) v D' ∧
          Known (copy d 0 s) v E') := by
  rcases h.env with hU | ⟨v, hv, hD, hE, hr⟩
  · exact ⟨D', E', h, .inl hU⟩
  rcases hr s hs with ⟨hD', hE'⟩ | ⟨hD', hE'⟩
  · obtain ⟨ks, D₁, h₁⟩ := hv.at_run hD'
    have hM := hF.sim hs (.fst .bit) D' E' h.met ks
    rw [pair_fst, pair_fst, h₁] at hM
    cases h₂ : demand .bit (copy d 0 s) E' ks with
    | need i => rw [h₂] at hM; exact hM.elim
    | bad => rw [h₂] at hM; exact hM.elim
    | ok w E₁ r =>
      rw [h₂] at hM
      obtain ⟨rfl, rfl, hM⟩ := hM
      have g₁ := env_grown h.met.two h₁
      have g₂ := env_grown h.met.two' h₂
      have out : ∀ {s' i}, Inst s' → s' ≠ s → EnvReg d s' i → ¬ EnvReg d s i := fun hs' hne hi hi' =>
        hne (hG.inst hs' hs (under_of_reg hi) (under_of_reg hi'))
      refine ⟨D₁, E₁, ⟨h.two, h.two', h.log, h.own, fun i j hJ => ?_, fun i j hJ => ?_, hM, .inr ⟨v, hv, hD, hE,
        fun s' hs' => ?_⟩⟩, .inr ⟨v, hv, hD, hE, .of_ok h₁, .of_ok h₂⟩⟩
      · exact (h.look i j hJ).trans (g₁.left (hJ.apart hG hs)).symm
      · exact (h.look' i j hJ).trans (g₂.left (hJ.apart hG hs)).symm
      · by_cases hss : s' = s
        · subst hss
          exact .inr ⟨.of_ok h₁, .of_ok h₂⟩
        · rcases hr s' hs' with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
          · exact .inl ⟨fun i hi => (g₁.left (out hs' hss hi)).trans (k₁ i hi),
              fun i hi => (g₂.left (out hs' hss hi)).trans (k₂ i hi)⟩
          · exact .inr ⟨k₁.ext (demand_ends .bit _ h₁).ext, k₂.ext (demand_ends .bit _ h₂).ext⟩
  · exact ⟨D', E', h, .inr ⟨v, hv, hD, hE, hD', hE'⟩⟩

/-- **If `x` is known in one pair and untouched in the other, then the environment makes no choice**, and `x` is known
in all of them. -/
theorem known_anyway {s : Supply} (hs : Inst s) (hP : Places d Inst P Q) {D D' : DecisionMap} (hT : TwoMap D)
    (hD : Untouched (EnvReg d []) D) (hD' : Untouched (EnvReg d s) D') {v : Bool} {D'' : DecisionMap}
    (h : demand .bit (copy d 0 s) D' [] = .ok v D'' []) (hl : D''.length = D'.length) :
    Known (copy d 0 []) v D ∧ Known (copy d 0 s) v D' := by
  have hM := copy_move d 0 (P := P) (Q := Q) (s := []) (s' := s) (D₀ := D) (E₀ := D') (hP.env hs) hT .bit D D'
    ⟨.refl .., fun q k hk => (hD.copy q k hk).trans (hD'.copy q k hk).symm⟩ []
  rw [h] at hM
  cases hr : demand .bit (copy d 0 []) D [] with
  | need i => rw [hr] at hM; exact hM.elim
  | bad => rw [hr] at hM; exact hM.elim
  | ok w D₁ r =>
    rw [hr] at hM
    obtain ⟨rfl, rfl, hg, _⟩ := hM
    obtain ⟨rfl, rfl⟩ := hg.stay hl
    exact ⟨.of_ok hr, .of_ok h⟩

/-- **The runs of the two pieces are related**, whatever has been asked of them, of each other and of `x`. -/
theorem Runs.sim (hG : Ground d Inst Own) (hF : Frame (pack d e) (pack d e') 0 Q Q' (fun _ => False) Inst)
    (hP : Places d Inst P Q) (hP' : Places d Inst P' Q') {s : Supply} (hs : Inst s) :
    SimVal (fun i j => P i = P' j) (fun D E => ∃ D' E', Runs d e e' Inst Own P P' Q Q' D E D' E') a (piece d e s)
      (piece d e' s) := by
  rintro l D E ⟨_, _, h⟩ ks
  obtain ⟨D', E', h, hx⟩ := h.ready hG hF hs
  have A := Link.sim hG hP hs D D' e l D D' ⟨h.two, h.met.two, h.look, by
    rcases hx with ⟨h₁, _, h₂⟩ | ⟨v, hv, h₁, _, h₂, _⟩
    · exact .inl ⟨h₁, (h₂ s hs).1⟩
    · exact .inr ⟨v, hv, h₁, h₂⟩, .refl ..⟩ ks
  have A' := Link.sim hG hP' hs E E' e' l E E' ⟨h.two', h.met.two', h.look', by
    rcases hx with ⟨_, h₁, h₂⟩ | ⟨v, hv, _, h₁, _, h₂⟩
    · exact .inl ⟨h₁, (h₂ s hs).2⟩
    · exact .inr ⟨v, hv, h₁, h₂⟩, .refl ..⟩ ks
  have C := hF.sim hs (.snd l) D' E' h.met ks
  rw [pair_snd, pair_snd] at C
  have eD := fun {v D₁ r} => demand_ends l (piece d e s) (D := D) (D' := D₁) (ks := ks) (ks' := r) (v := v)
  have eE := fun {v D₁ r} => demand_ends l (piece d e' s) (D := E) (D' := D₁) (ks := ks) (ks' := r) (v := v)
  have eD' := fun {v D₁ r} => demand_ends l (inPair d e s) (D := D') (D' := D₁) (ks := ks) (ks' := r) (v := v)
  have eE' := fun {v D₁ r} => demand_ends l (inPair d e' s) (D := E') (D' := D₁) (ks := ks) (ks' := r) (v := v)
  revert A A' C eD eE eD' eE'
  cases demand l (inPair d e s) D' ks <;> cases demand l (inPair d e' s) E' ks <;>
    cases demand l (piece d e s) D ks <;> cases demand l (piece d e' s) E ks <;>
    intro A A' C eD eE eD' eE' <;> first | exact A.elim | exact A'.elim | exact C.elim | skip
  · rename_i v D₁' r w E₁' r' v' D₁ r'' w' E₁ r'''
    obtain ⟨rfl, rfl, A⟩ := A
    obtain ⟨rfl, rfl, A'⟩ := A'
    obtain ⟨rfl, rfl, C⟩ := C
    refine ⟨rfl, rfl, ?_⟩
    have xD := (eD rfl).ext
    have xE := (eE rfl).ext
    have xD' := (eD' rfl).ext
    have xE' := (eE' rfl).ext
    have others : ∀ {s'}, Inst s' → s' ≠ s → Untouched (EnvReg d s') D' ∧ Untouched (EnvReg d s') E' →
        Untouched (EnvReg d s') D₁' ∧ Untouched (EnvReg d s') E₁' := fun hs' hne hU =>
      have out : ∀ {i}, EnvReg d _ i → ¬ Under s i := fun hi hi' => hne (hG.inst hs' hs (under_of_reg hi) hi')
      ⟨fun i hi => (A.grown.right (out hi)).trans (hU.1 i hi), fun i hi => (A'.grown.right (out hi)).trans (hU.2 i hi)⟩
    have hlog : D₁.map (decisionView P) = E₁.map (decisionView P') := by
      obtain ⟨m, m', rfl, rfl, _, _, _, _, g⟩ := A.grown
      obtain ⟨n, n', rfl, rfl, _, _, _, _, g'⟩ := A'.grown
      have c := C.log
      rw [List.map_append, List.map_append, h.met.log] at c
      rw [List.map_append, List.map_append, h.log, g, g', List.append_cancel_right c]
    have hown : LookOn Own D₁ E₁ := fun i hi =>
      have out : ¬ (EnvReg d [] i ∨ Under s i) := fun h => h.elim (hG.ownEnv hi) (hG.own hi hs)
      (A.grown.left out).trans ((h.own i hi).trans (A'.grown.left out).symm)
    -- What is left is to say what is known of `x`.
    have done : ∀ {D₂ E₂}, D₂ = D₁' → E₂ = E₁' → Met (pack d e) (pack d e') 0 Q Q' (fun _ => False) Inst D₂ E₂ → _ →
        ∃ D' E', Runs d e e' Inst Own P P' Q Q' D₁ E₁ D' E' := fun {D₂ E₂} e₁ e₂ hM henv =>
      ⟨D₂, E₂, A.two, A'.two, hlog, hown, e₁ ▸ A.look, e₂ ▸ A'.look, hM, henv⟩
    rcases hx with ⟨_, _, hU⟩ | ⟨v, hv, k₁, k₂, k₃, k₄⟩
    · -- `x` was untouched, and this run may have asked for it.
      have fin : ∀ {v}, Reach d v → Known (copy d 0 []) v D₁ → Known (copy d 0 []) v E₁ → Known (copy d 0 s) v D₁' →
          Known (copy d 0 s) v E₁' → ∃ D' E', Runs d e e' Inst Own P P' Q Q' D₁ E₁ D' E' := fun hv k₁ k₂ k₃ k₄ =>
        done rfl rfl C (.inr ⟨_, hv, k₁, k₂, fun s' hs' => by
          by_cases hss : s' = s
          · subst hss
            exact .inr ⟨k₃, k₄⟩
          · exact .inl (others hs' hss (hU s' hs'))⟩)
      have ask := hF.sim hs (.fst .bit) D₁' E₁' C []
      rw [pair_fst, pair_fst] at ask
      rcases A.env with ⟨u₁, u₂⟩ | ⟨v, hv, k₁, k₂⟩ <;> rcases A'.env with ⟨u₃, u₄⟩ | ⟨w, hw, k₃, k₄⟩
      · exact done rfl rfl C (.inl ⟨u₁, u₃, fun s' hs' => by
          by_cases hss : s' = s
          · subst hss
            exact ⟨u₂, u₄⟩
          · exact others hs' hss (hU s' hs')⟩)
      · rw [k₄ []] at ask
        cases hr : demand .bit (copy d 0 s) D₁' [] with
        | need i => rw [hr] at ask; exact ask.elim
        | bad => rw [hr] at ask; exact ask.elim
        | ok v D₂ r =>
          rw [hr] at ask
          obtain ⟨rfl, rfl, hM⟩ := ask
          have hl : D₂.length = D₁'.length := by
            have h₁ := congrArg List.length hM.log
            have h₂ := congrArg List.length C.log
            rw [List.length_map, List.length_map] at h₁ h₂
            exact h₁.trans h₂.symm
          obtain ⟨g₁, g₂⟩ := known_anyway hs hP A.two u₁ u₂ hr hl
          exact fin hw g₁ k₃ g₂ k₄
      · rw [k₂ []] at ask
        cases hr : demand .bit (copy d 0 s) E₁' [] with
        | need i => rw [hr] at ask; exact ask.elim
        | bad => rw [hr] at ask; exact ask.elim
        | ok w E₂ r =>
          rw [hr] at ask
          obtain ⟨rfl, rfl, hM⟩ := ask
          have hl : E₂.length = E₁'.length := by
            have h₁ := congrArg List.length hM.log
            have h₂ := congrArg List.length C.log
            rw [List.length_map, List.length_map] at h₁ h₂
            exact h₁.symm.trans h₂
          obtain ⟨g₁, g₂⟩ := known_anyway hs hP' A'.two u₃ u₄ hr hl
          exact fin hv k₁ g₁ k₂ g₂
      · rw [k₂ [], k₄ []] at ask
        obtain ⟨_, rfl, _⟩ := ask
        exact fin hv k₁ k₃ k₂ k₄
    · -- `x` was known.
      have hr : ∀ s', Inst s' → Ready d v s' D₁' E₁' := fun s' hs' => by
        by_cases hss : s' = s
        · subst hss
          exact .inr ⟨k₃.ext xD', k₄.ext xE'⟩
        · rcases h.env with ⟨_, _, hU⟩ | ⟨w, _, k₁', _, hr⟩
          · exact .inl (others hs' hss (hU s' hs'))
          · cases k₁.unique k₁'
            rcases hr s' hs' with hU | ⟨g₁, g₂⟩
            · exact .inl (others hs' hss hU)
            · exact .inr ⟨g₁.ext xD', g₂.ext xE'⟩
      exact done rfl rfl C (.inr ⟨v, hv, k₁.ext xD, k₂.ext xE, hr⟩)
  · exact (show P _ = Q _ from A).trans ((show Q _ = Q' _ from C).trans (show P' _ = Q' _ from A').symm)

/-- **`x` itself is related.** -/
theorem Runs.sim_env (hG : Ground d Inst Own) (hPP : ∀ i, EnvReg d [] i → P i = P' i) :
    SimVal (fun i j => P i = P' j) (fun D E => ∃ D' E', Runs d e e' Inst Own P P' Q Q' D E D' E') .bit (copy d 0 [])
      (copy d 0 []) := fun
  | .bit, D, E, ⟨D', E', h⟩, ks => by
    rcases h.env with ⟨hD, hE, hU⟩ | ⟨v, hv, hD, hE, hr⟩
    · have hM := copy_move d 0 (P := P) (Q := P') (s := []) (s' := []) (D₀ := D) (E₀ := E)
        (fun q k hk => hPP _ ⟨q, _, rfl, Nat.le_add_right .., Nat.add_lt_add_left hk 0⟩) h.two .bit D E
        ⟨.refl .., fun q k hk => (hD.copy q k hk).trans (hE.copy q k hk).symm⟩ ks
      have xD := fun {v D₁ r} => demand_ends .bit (copy d 0 []) (D := D) (D' := D₁) (ks := ks) (ks' := r) (v := v)
      have kE := fun {v D₁ r} => Known.of_ok (x := copy d 0 []) (D := E) (D' := D₁) (ks := ks) (ks' := r) (v := v)
      revert hM xD kE
      cases demand .bit (copy d 0 []) D ks <;> cases demand .bit (copy d 0 []) E ks <;> intro hM xD kE <;>
        first | exact hM.elim | exact hM | skip
      obtain ⟨rfl, rfl, hg, _⟩ := hM
      refine ⟨rfl, rfl, D', E', hg.two h.two, hg.two' h.two', ?_, fun i hi => ?_, fun i j hJ => ?_, fun i j hJ => ?_,
        h.met, .inr ⟨_, ?_, (xD rfl).settled _ (Ext.refl _), kE rfl, fun s hs => .inl (hU s hs)⟩⟩
      · obtain ⟨m, m', rfl, rfl, _, _, _, _, g⟩ := hg
        rw [List.map_append, List.map_append, h.log, g]
      · exact (hg.left (hG.ownEnv hi)).trans ((h.own i hi).trans (hg.right (hG.ownEnv hi)).symm)
      · obtain ⟨s, hs, h₁, _⟩ := hJ.under
        exact (hg.left (hG.env hs h₁)).trans (h.look i j hJ)
      · obtain ⟨s, hs, h₁, _⟩ := hJ.under
        exact (hg.right (hG.env hs h₁)).trans (h.look' i j hJ)
      · obtain ⟨u, _, hu⟩ := (xD rfl).used
        have := hu []
        rw [List.append_nil] at this
        exact ⟨D, u, _, h.two, hD, this⟩
    · rw [hD ks, hE ks]
      exact ⟨rfl, rfl, D', E', h⟩

/-- The client's choices are free. -/
theorem Runs.free (hG : Ground d Inst Own) (hPP : ∀ i, Own i → P i = P' i) {i : ID} (hi : Own i) :
    Free (fun i j => P i = P' j) (fun D E => ∃ D' E', Runs d e e' Inst Own P P' Q Q' D E D' E') i := by
  refine ⟨hPP i hi, fun ⟨_, _, h⟩ => h.own i hi, fun ⟨_, _, h⟩ hd => two_look h.two hd, ?_⟩
  rintro D E ⟨D', E', h⟩ hn k
  have out : ∀ {j j'}, Pairs d Inst j j' → j ≠ i := fun hJ e => by
    obtain ⟨s, hs, h₁, _⟩ := hJ.under
    exact hG.own hi hs (e ▸ h₁)
  refine ⟨D', E', h.two.cons i k, h.two'.cons i k, ?_, h.own.cons _, fun j j' hJ => ?_, fun j j' hJ => ?_, h.met, ?_⟩
  · show (P i, _) :: D.map _ = (P' i, _) :: E.map _
    rw [hPP i hi, h.log]
  · exact (Grows.lookup_cons_ne (out hJ) _ _).trans (h.look j j' hJ)
  · exact (Grows.lookup_cons_ne (out hJ) _ _).trans (h.look' j j' hJ)
  · rcases h.env with ⟨hD, hE, hU⟩ | ⟨v, hv, hD, hE, hr⟩
    · have ne : ∀ {j}, EnvReg d [] j → j ≠ i := fun hj e => hG.ownEnv hi (e ▸ hj)
      exact .inl ⟨fun j hj => (Grows.lookup_cons_ne (ne hj) _ _).trans (hD j hj),
        fun j hj => (Grows.lookup_cons_ne (ne hj) _ _).trans (hE j hj), hU⟩
    · exact .inr ⟨v, hv, hD.ext (Ext.cons hn _), hE.ext (Ext.cons ((h.own i hi).symm.trans hn) _), hr⟩

end Code

/-! ## The theorem -/

section Fixed

variable {a : Ty} {d : Tm [] .bit} {e e' : Tm [.shared .bit] a}

/-- The places of a program whose numbers start `p` later. -/
theorem place_add {Γ : Ctx} (t : Tm Γ a) (π : Row PlaceName Γ) (n m : Nat) (rest : List Nat) :
    ∀ p, t.place π (n + p) (m + p) rest = t.place π n m rest
  | 0 => rfl
  | p + 1 => (place_succ t π (n + p) (m + p) rest).trans (place_add t π n m rest p)

/-- The places of the piece in the pair, after those of the environment. -/
theorem pack_place (d : Tm [] .bit) (e : Tm [.shared .bit] a) (k : Nat) (rest : List Nat) :
    (pack d e).place .nil 0 (0 + d.sites + k) rest = e.place (.cons (b := .shared .bit) () .nil) 0 (0 + k) rest := by
  refine (place_body _ _ _ rest (Nat.not_lt.mpr (Nat.le_add_right ..))).trans ?_
  have shift : e.place (.cons (b := .shared .bit) () .nil) (0 + d.sites) (0 + d.sites + k) rest =
      e.place (.cons (b := .shared .bit) () .nil) 0 (0 + k) rest := by
    have h := place_add e (.cons (b := .shared .bit) () .nil) 0 (0 + k) rest d.sites
    rw [Nat.add_right_comm] at h
    exact h
  by_cases hk : 0 + d.sites + k < 0 + d.sites + e.sites
  · exact (place_bound _ _ _ rest hk).trans shift
  · refine (place_body _ _ _ rest hk).trans (Eq.trans ?_ shift)
    refine Eq.trans ?_ (e.place_outside _ _ (.inr (Nat.not_lt.mp hk))).symm
    exact ite_self none

/-- **Every client that runs the piece at each use, in a fixed environment**: the tests of the pair of `x` and the
result, which share it, decide the client, however often it runs the piece and wherever it asks for `x`. -/
theorem code_fixed (h : Tested (pack d e) (pack d e')) {b : Ty} (t : Tm [.code a, .shared .bit] b) :
    Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) := by
  intro ks
  let p : Tm [.shared .bit] a → Tm [] b := fun e => .letS d (.letN e t)
  let row : (Nat → List Nat → Option Nat) → Row PlaceName [.code a, .shared .bit] := fun g =>
    .cons (b := .code a) g (.cons (b := .shared .bit) () .nil)
  let F : (Nat → List Nat → Option Nat) → ID → Option Nat := fun g => placeFrom t (row g) (0 + d.sites)
  -- The places of the piece, by its text, and those of the pair.
  let g₁ : Tm [.shared .bit] a → Nat → List Nat → Option Nat := fun e m rest =>
    e.place (.cons (b := .shared .bit) () .nil) 0 m rest
  let g₂ : Tm [.shared .bit] a → Nat → List Nat → Option Nat := fun e m rest => (pack d e).place .nil 0 m rest
  let Inst : Supply → Prop := fun s => ∀ (m : Nat) (q : List Nat),
    F (fun _ _ => none) (.prog (q ++ m :: s)) = none ∧
    F (fun _ rest => some rest.length) (.prog (q ++ m :: s)) = some q.reverse.length ∧
    placeOf (p e) (.prog (q ++ m :: s)) = g₁ e m q.reverse ∧
    placeOf (p e') (.prog (q ++ m :: s)) = g₁ e' m q.reverse ∧
    F (g₂ e) (.prog (q ++ m :: s)) = g₂ e m q.reverse ∧
    F (g₂ e') (.prog (q ++ m :: s)) = g₂ e' m q.reverse
  let Own : ID → Prop := fun i => ∃ site, F (fun _ _ => none) i = some site ∧
    placeOf (p e) i = some site ∧ placeOf (p e') i = some site
  have hG : Ground d Inst Own := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ s s' hs hs' ⟨q, m, rfl⟩ ⟨q', m', hi⟩
      have hl := (hs m q).2.1.symm.trans ((congrArg _ hi).trans (hs' m' q').2.1)
      have hl := Option.some.inj hl
      rw [List.length_reverse, List.length_reverse] at hl
      exact (List.cons.inj (List.append_inj (ID.prog.inj hi) hl).2).2
    · rintro _ s hs ⟨q, m, rfl⟩ ⟨q', m', hi, _, hm⟩
      have h₁ := (hs m q).2.1
      rw [hi] at h₁
      have h₂ := placeFrom_eq t (row fun _ rest => some rest.length) (0 + d.sites) q' m'
      rw [t.place_outside _ _ (.inl hm)] at h₂
      exact nomatch h₁.symm.trans h₂
    · rintro _ ⟨site, h₀, _⟩ ⟨q', m', rfl, _, hm⟩
      have h₂ := placeFrom_eq t (row fun _ _ => none) (0 + d.sites) q' m'
      rw [t.place_outside _ _ (.inl hm)] at h₂
      exact nomatch h₀.symm.trans h₂
    · rintro _ s ⟨site, h₀, _⟩ hs ⟨q, m, rfl⟩
      exact nomatch (hs m q).1.symm.trans h₀
  have envPlace : ∀ (e : Tm [.shared .bit] a) (q : List Nat) (k : Nat), k < d.sites →
      placeOf (p e) (.prog (q ++ (0 + k) :: [])) = d.place .nil 0 (0 + k) q.reverse := fun e q k hk =>
    (placeOf_placed (p e)).bound _ (Nat.le_add_right ..) (Nat.add_lt_add_left hk 0) q
  have pairPlace : ∀ (e : Tm [.shared .bit] a) (q : List Nat) (k : Nat), k < d.sites →
      g₂ e (0 + k) q.reverse = d.place .nil 0 (0 + k) q.reverse := fun e q k hk =>
    place_bound _ _ _ _ (Nat.add_lt_add_left hk 0)
  have hP : Places d Inst (placeOf (p e)) (F (g₂ e)) := by
    refine ⟨?_, fun hs q k hk => ?_⟩
    · rintro _ _ ⟨s, hs, q, k, rfl, rfl⟩
      exact (hs _ q).2.2.1.trans ((pack_place d e k _).symm.trans (hs _ q).2.2.2.2.1.symm)
    · exact (envPlace e q k hk).trans ((pairPlace e q k hk).symm.trans (hs _ q).2.2.2.2.1.symm)
  have hP' : Places d Inst (placeOf (p e')) (F (g₂ e')) := by
    refine ⟨?_, fun hs q k hk => ?_⟩
    · rintro _ _ ⟨s, hs, q, k, rfl, rfl⟩
      exact (hs _ q).2.2.2.1.trans ((pack_place d e' k _).symm.trans (hs _ q).2.2.2.2.2.symm)
    · exact (envPlace e' q k hk).trans ((pairPlace e' q k hk).symm.trans (hs _ q).2.2.2.2.2.symm)
  have hF : Frame (pack d e) (pack d e') 0 (F (g₂ e)) (F (g₂ e')) (fun _ => False) Inst := by
    refine ⟨fun _ h => h.elim, fun h => h.elim, fun hs hs' hne h₁ h₂ => hne (hG.inst hs hs' h₁ h₂), ?_⟩
    intro s hs
    exact h.demands 0 (fun m _ _ q => (hs m q).2.2.2.2.1) (fun m _ _ q => (hs m q).2.2.2.2.2)
  refine (outcome_iff (run_log (p e) 0 ks) (run_log (p e') 0 ks)).mpr ?_
  let P : View → ID → Option Nat := fun
    | .bare => F fun _ _ => none | .deep => F fun _ rest => some rest.length
    | .left => placeOf (p e) | .right => placeOf (p e')
    | .coinLeft => F (g₂ e) | .coinRight => F (g₂ e')
  let g : View → Nat → List Nat → Option Nat := fun
    | .bare => fun _ _ => none | .deep => fun _ rest => some rest.length
    | .left => g₁ e | .right => g₁ e' | .coinLeft => g₂ e | .coinRight => g₂ e'
  have hφ : PlacedRow P (fun c => row (g c)) (.cons (b := .code a) Inst (.cons (b := .shared .bit) () .nil)) :=
    .code (fun s hs m q => ⟨hs .bare m q, hs .deep m q, hs .left m q, hs .right m q, hs .coinLeft m q,
      hs .coinRight m q⟩) (.shared .nil)
  have hPl : ∀ c, Placed (P c) t (row (g c)) [] (0 + d.sites) := by
    intro c
    cases c with
    | left => exact (placeOf_placed (p e)).body
    | right => exact (placeOf_placed (p e')).body
    | bare => exact fun m _ _ q => placeFrom_eq ..
    | deep => exact fun m _ _ q => placeFrom_eq ..
    | coinLeft => exact fun m _ _ q => placeFrom_eq ..
    | coinRight => exact fun m _ _ q => placeFrom_eq ..
  have hN : TwoMap [] := fun _ h => (List.not_mem_nil h).elim
  have hI : ∃ D' E', Runs d e e' Inst Own (placeOf (p e)) (placeOf (p e')) (F (g₂ e)) (F (g₂ e')) [] [] D' E' :=
    ⟨[], [], hN, hN, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, .nil,
      .inl ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩
  have hOwn : ∀ i, Own i → placeOf (p e) i = placeOf (p e') i := fun i ⟨_, _, h₁, h₂⟩ => h₁.trans h₂.symm
  have hEnv : ∀ i, EnvReg d [] i → placeOf (p e) i = placeOf (p e') i := by
    rintro _ ⟨q, m, rfl, hm, hm'⟩
    exact ((placeOf_placed (p e)).bound m hm hm' q).trans ((placeOf_placed (p e')).bound m hm hm' q).symm
  exact ((tr_sim 0 t (fits_of_placed (fun i site hi => Runs.free hG hOwn ⟨site, hi .bare, hi .left, hi .right⟩) t hPl hφ)
    (.code (fun _ hs => Runs.sim hG hF hP hP' hs) (.shared (Runs.sim_env hG hEnv) .nil))).whole hI ks).imp
      fun _ _ _ _ ⟨hv, _, _, h⟩ => ⟨hv, h.log⟩

/-- **A fixed environment**: the tests of step REP5 on the shared pair of `x` and the result decide all clients, **those
that share the result and those that run the piece at each use**. -/
theorem fixed_all_iff :
    (∀ t ∈ tests (.pair .bit a), Agree (.letS (pack d e) t.2) (.letS (pack d e') t.2)) ↔
    (∀ {b : Ty} (t : Tm [.shared a, .shared .bit] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ∧
    (∀ {b : Ty} (t : Tm [.code a, .shared .bit] b), Agree (.letS d (.letN e t)) (.letS d (.letN e' t))) :=
  ⟨fun h => ⟨fixed_iff.mp h, fun t => code_fixed (tested_tests.mpr h) t⟩, fun h => fixed_iff.mpr h.1⟩

/-- So the clients that run the piece at each use tell no more pieces apart than those that share the result. -/
theorem shared_iff_code :
    (∀ {b : Ty} (t : Tm [.shared a, .shared .bit] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ↔
    ∀ {b : Ty} (t : Tm [.code a, .shared .bit] b), Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) := by
  refine ⟨fun h => (fixed_all_iff.mp (fixed_iff.mpr h)).2, fun h _ t => ?_⟩
  have key : ∀ e, Agree (.letS d (.letS e t)) _ := fun e =>
    (opened_agree d e t).symm.trans ((packed_agree d e (opened t)).trans (shared_once d e (opened t)))
  exact (key e).trans ((h _).trans (key e').symm)

/-- **Three tests for a piece that gives a bit**: the result, `x` and the result, the result and `x`. -/
theorem fixed_bits_all {e e' : Tm [.shared .bit] .bit} :
    (Agree (.letS d (.letS e askY)) (.letS d (.letS e' askY)) ∧
      Agree (.letS d (.letS e askXY)) (.letS d (.letS e' askXY)) ∧
      Agree (.letS d (.letS e askYX)) (.letS d (.letS e' askYX))) ↔
    ∀ {b : Ty} (t : Tm [.code .bit, .shared .bit] b), Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) :=
  fixed_bits_iff.trans shared_iff_code

end Fixed

end Cleap.Trace.Obs
