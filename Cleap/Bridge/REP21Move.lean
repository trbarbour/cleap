import Cleap.Bridge.REP18Envs
library_module bridge

/-!
# Cleap.Bridge.REP21Move: one program, numbered in two places (step REP21)

doc/TASK-LEAN-AFTER-526.md; doc/DESIGN.md D24, D33, Q22. The language is that of step C6. `tr_sim` of step REP5 compares
two translations of one program at the same supply. Here the two may be numbered at different supplies and from
different numbers, so a run in one program can be compared with its counterpart in another.

* `Twin N I i j`: the choice `i` of the first translation is `j` of the second: related maps say the same of the two,
  and stay related when both are decided.
* **`tr_two`**: if the choices of a program correspond in this way, and its names stand for related things, its two
  translations are related (`SimVal`).
* `Grown`: what two maps have in common after such a reading: new decisions in two regions, with the same places and
  alternatives. **`copy_move`**: two copies of a closed program, wherever they are numbered, are read alike.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-- The choices `i` and `j` correspond. -/
structure Twin (N : ID → ID → Prop) (I : DecisionMap → DecisionMap → Prop) (i j : ID) : Prop where
  same : N i j
  look : ∀ {D E : DecisionMap}, I D E → D.lookup i = E.lookup j
  two : ∀ {D E : DecisionMap} {d : Decision}, I D E → D.lookup i = some d → ∃ k, d = dec k
  take : ∀ {D E : DecisionMap}, I D E → D.lookup i = none → ∀ k, I ((i, dec k) :: D) ((j, dec k) :: E)

/-- The first `m` numbers from `n` on at the supply `s`, with all that is below them, correspond to those from `n'` on
at `s'`. -/
def Upto (J : ID → ID → Prop) (s : Supply) (n : Nat) (s' : Supply) (n' m : Nat) : Prop :=
  ∀ (q : List Nat) (k : Nat), k < m → J (.prog (q ++ (n + k) :: s)) (.prog (q ++ (n' + k) :: s'))

theorem Upto.sub {J : ID → ID → Prop} {s s' : Supply} {n n' m : Nat} (h : Upto J s n s' n' m) (p : Nat) {m' : Nat}
    (hm : p + m' ≤ m) : Upto J s (n + p) s' (n' + p) m' := fun q k hk => by
  rw [Nat.add_assoc, Nat.add_assoc]
  exact h q (p + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk p) hm)

theorem Upto.le {J : ID → ID → Prop} {s s' : Supply} {n n' m m' : Nat} (h : Upto J s n s' n' m) (hm : m' ≤ m) :
    Upto J s n s' n' m' := fun q k hk => h q k (Nat.lt_of_lt_of_le hk hm)

theorem Upto.call {J : ID → ID → Prop} {s s' : Supply} {n n' : Nat} (h : Upto J s n s' n' 1) :
    At J (n :: s) 0 (n' :: s') 0 := fun q k => by
  have := h (q ++ [0 + k]) 0 Nat.one_pos
  rw [List.append_assoc, List.append_assoc] at this
  exact this

section Two

variable {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} {a : Ty}

theorem SimVal.choice_two {i j : ID} (hi : Twin N I i j) {x₀ x₁ y₀ y₁ : Unit → L a}
    (h₀ : SimVal N I a (x₀ ()) (y₀ ())) (h₁ : SimVal N I a (x₁ ()) (y₁ ())) :
    SimVal N I a (choice2 i x₀ x₁) (choice2 j y₀ y₁) := fun l D E hI ks => by
  unfold choice2
  rw [demand_choice, demand_choice]
  unfold atChoice
  rw [← hi.look hI]
  cases hl : D.lookup i with
  | some d =>
    obtain ⟨k, rfl⟩ := hi.two hI hl
    dsimp only
    rw [pick_dec]
    cases k
    · exact h₀ l D E hI ks
    · exact h₁ l D E hI ks
  | none =>
    cases ks with
    | nil => exact hi.same
    | cons k ks => cases k
                   · exact h₀ l _ _ (hi.take hI hl _) ks
                   · exact h₁ l _ _ (hi.take hI hl _) ks

variable (N I) in
/-- Two rows of names whose entries are related: code wherever its choices correspond. -/
inductive TwoNames (J : ID → ID → Prop) : {Γ : Ctx} → Row kics.Name Γ → Row kics.Name Γ → Prop
  | nil : TwoNames J .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {x x' : L a} (hx : SimVal N I a x x') (h : TwoNames J τ τ') :
      TwoNames J (.cons (b := .shared a) x τ) (.cons (b := .shared a) x' τ')
  | code {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {f f' : Supply → L a}
      (hf : ∀ s s', At J s 0 s' 0 → SimVal N I a (f s) (f' s')) (h : TwoNames J τ τ') :
      TwoNames J (.cons (b := .code a) f τ) (.cons (b := .code a) f' τ')

variable {J : ID → ID → Prop}

theorem TwoNames.get_shared {Γ : Ctx} {τ τ' : Row kics.Name Γ} (h : TwoNames N I J τ τ') (x : Var Γ (.shared a)) :
    SimVal N I a (τ.get x) (τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem TwoNames.get_code {Γ : Ctx} {τ τ' : Row kics.Name Γ} (h : TwoNames N I J τ τ') (x : Var Γ (.code a))
    {s s' : Supply} (hs : At J s 0 s' 0) : SimVal N I a (τ.get x s) (τ'.get x s') := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s s' hs
    | there x => exact ih x
  | shared _ _ ih => cases x with
    | there x => exact ih x

/-- **One program, numbered in two places.** -/
theorem tr_two (hJ : ∀ {i j}, J i j → Twin N I i j) (lvl : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a)
    {τ τ' : Row kics.Name Γ} {s s' : Supply} {n n' : Nat}, Upto J s n s' n' t.sites → TwoNames N I J τ τ' →
    SimVal N I a (tr kics lvl t τ s n) (tr kics lvl t τ' s' n')
  | _, _, .lit false, _, _, _, _, _, _, _, _ => fun | .bit, _, _, hI, _ => ⟨rfl, rfl, hI⟩
  | _, _, .lit true, _, _, _, _, _, _, _, _ => fun | .bit, _, _, hI, _ => ⟨rfl, rfl, hI⟩
  | _, _, .choice _ e₀ e₁, τ, τ', s, s', n, n', hA, h => by
    have h₂ := hA [] (e₀.sites + e₁.sites) (Nat.lt_succ_self _)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at h₂
    exact SimVal.choice_two (x₀ := fun _ => tr kics lvl e₀ τ s n) (x₁ := fun _ => tr kics lvl e₁ τ s (n + e₀.sites))
      (y₀ := fun _ => tr kics lvl e₀ τ' s' n') (y₁ := fun _ => tr kics lvl e₁ τ' s' (n' + e₀.sites)) (hJ h₂)
      (tr_two hJ lvl e₀ (hA.le (Nat.le_trans (Nat.le_add_right ..) (Nat.le_succ _))) h)
      (tr_two hJ lvl e₁ (hA.sub _ (Nat.le_succ _)) h)
  | _, _, .ite c e₀ e₁, _, _, _, _, _, _, hA, h =>
    .ite lvl (tr_two hJ lvl c (hA.le (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))) h)
      (tr_two hJ lvl e₀ (hA.sub _ (Nat.le_add_right ..)) h)
      (tr_two hJ lvl e₁ ((hA.sub (m' := e₀.sites + e₁.sites) c.sites (Nat.le_of_eq (Nat.add_assoc ..).symm)).sub _
        (Nat.le_refl _)) h)
  | _, _, .pair e₁ e₂, _, _, _, _, _, _, hA, h =>
    .pair (tr_two hJ lvl e₁ (hA.le (Nat.le_add_right ..)) h) (tr_two hJ lvl e₂ (hA.sub _ (Nat.le_refl _)) h)
  | _, _, .fst e, _, _, _, _, _, _, hA, h => (tr_two hJ lvl e hA h).fst lvl
  | _, _, .snd e, _, _, _, _, _, _, hA, h => (tr_two hJ lvl e hA h).snd lvl
  | _, _, .var x, _, _, _, _, _, _, _, h => h.get_shared x
  | _, _, .call x, _, _, _, _, _, _, hA, h => h.get_code x (Upto.call hA)
  | _, _, .letS e e', _, _, _, _, _, _, hA, h =>
    tr_two hJ lvl e' (hA.sub _ (Nat.le_refl _)) (.shared (tr_two hJ lvl e (hA.le (Nat.le_add_right ..)) h) h)
  | _, _, .letN e e', _, _, _, _, _, _, hA, h =>
    tr_two hJ lvl e' hA (.code (fun _ _ hs => tr_two hJ lvl e (fun q k _ => hs q k) h) h)

end Two

/-! ## Maps that grow together -/

/-- `D` and `E` have new decisions, in the regions `R` and `R'`, with the same places and alternatives. -/
def Grown (P Q : ID → Option Nat) (R R' : ID → Prop) (D₀ E₀ D E : DecisionMap) : Prop :=
  ∃ l l' : DecisionMap, D = l ++ D₀ ∧ E = l' ++ E₀ ∧ TwoMap l ∧ TwoMap l' ∧ (∀ e ∈ l, R e.1) ∧ (∀ e ∈ l', R' e.1) ∧
    l.map (decisionView P) = l'.map (decisionView Q)

section Grown

variable {P Q : ID → Option Nat} {R R' : ID → Prop} {D₀ E₀ D E : DecisionMap}

theorem Grown.refl (P Q : ID → Option Nat) (R R' : ID → Prop) (D₀ E₀ : DecisionMap) : Grown P Q R R' D₀ E₀ D₀ E₀ :=
  ⟨[], [], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, rfl⟩

theorem Grown.cons (h : Grown P Q R R' D₀ E₀ D E) {i j : ID} (hi : R i) (hj : R' j) (hP : P i = Q j) (k : Bool) :
    Grown P Q R R' D₀ E₀ ((i, dec k) :: D) ((j, dec k) :: E) := by
  obtain ⟨l, l', rfl, rfl, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨_ :: l, _ :: l', rfl, rfl, h₁.cons i k, h₂.cons j k, ?_, ?_, ?_⟩
  · exact fun e he => (List.mem_cons.mp he).elim (fun e' => e' ▸ hi) (h₃ e)
  · exact fun e he => (List.mem_cons.mp he).elim (fun e' => e' ▸ hj) (h₄ e)
  · show (P i, _) :: _ = (Q j, _) :: _
    rw [hP, h₅]

theorem Grown.two (h : Grown P Q R R' D₀ E₀ D E) (h₀ : TwoMap D₀) : TwoMap D := by
  obtain ⟨l, l', rfl, rfl, h₁, _⟩ := h
  exact two_append h₁ h₀

theorem Grown.two' (h : Grown P Q R R' D₀ E₀ D E) (h₀ : TwoMap E₀) : TwoMap E := by
  obtain ⟨l, l', rfl, rfl, _, h₂, _⟩ := h
  exact two_append h₂ h₀

/-- Nothing changes outside of the two regions. -/
theorem Grown.left (h : Grown P Q R R' D₀ E₀ D E) {i : ID} (hi : ¬ R i) : D.lookup i = D₀.lookup i := by
  obtain ⟨l, l', rfl, rfl, _, _, h₃, _⟩ := h
  exact LookOn.outside (R := fun j => j = i) (fun e he e' => hi (e' ▸ h₃ e he)) i rfl

theorem Grown.right (h : Grown P Q R R' D₀ E₀ D E) {i : ID} (hi : ¬ R' i) : E.lookup i = E₀.lookup i := by
  obtain ⟨l, l', rfl, rfl, _, _, _, h₄, _⟩ := h
  exact LookOn.outside (R := fun j => j = i) (fun e he e' => hi (e' ▸ h₄ e he)) i rfl

theorem Grown.mono (h : Grown P Q R R' D₀ E₀ D E) {S S' : ID → Prop} (hS : ∀ i, R i → S i) (hS' : ∀ i, R' i → S' i) :
    Grown P Q S S' D₀ E₀ D E := by
  obtain ⟨l, l', e, e', h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨l, l', e, e', h₁, h₂, fun e he => hS _ (h₃ e he), fun e he => hS' _ (h₄ e he), h₅⟩

/-- One after the other. -/
theorem Grown.trans {D₁ E₁ : DecisionMap} (h : Grown P Q R R' D₀ E₀ D₁ E₁) (h' : Grown P Q R R' D₁ E₁ D E) :
    Grown P Q R R' D₀ E₀ D E := by
  obtain ⟨l, l', rfl, rfl, h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨m, m', rfl, rfl, g₁, g₂, g₃, g₄, g₅⟩ := h'
  refine ⟨m ++ l, m' ++ l', (List.append_assoc ..).symm, (List.append_assoc ..).symm, two_append g₁ h₁,
    two_append g₂ h₂, fun e he => (List.mem_append.mp he).elim (g₃ e) (h₃ e),
    fun e he => (List.mem_append.mp he).elim (g₄ e) (h₄ e), ?_⟩
  rw [List.map_append, List.map_append, g₅, h₅]

/-- If nothing is new in the second, nothing is new in the first. -/
theorem Grown.stay (h : Grown P Q R R' D₀ E₀ D E) (he : E.length = E₀.length) : D = D₀ ∧ E = E₀ := by
  obtain ⟨l, l', rfl, rfl, _, _, _, _, h₅⟩ := h
  rw [List.length_append] at he
  have h₀ : l' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst h₀
  have h₁ : l = [] := List.map_eq_nil_iff.mp h₅
  subst h₁
  exact ⟨rfl, rfl⟩

end Grown

/-- **Two copies of a closed program are read alike**, wherever they are numbered. -/
theorem copy_move {a : Ty} (e : Tm [] a) (lvl : Nat) {P Q : ID → Option Nat} {s s' : Supply} {D₀ E₀ : DecisionMap}
    (hP : ∀ (q : List Nat) (k : Nat), k < e.sites → P (.prog (q ++ (0 + k) :: s)) = Q (.prog (q ++ (0 + k) :: s')))
    (hT : TwoMap D₀) :
    SimVal (fun i j => P i = Q j) (fun D E =>
      Grown P Q (Reg s 0 (0 + e.sites)) (Reg s' 0 (0 + e.sites)) D₀ E₀ D E ∧
      ∀ (q : List Nat) (k : Nat), k < e.sites →
        D.lookup (.prog (q ++ (0 + k) :: s)) = E.lookup (.prog (q ++ (0 + k) :: s'))) a (copy e lvl s)
      (copy e lvl s') := by
  have same : ∀ (s : Supply) {q q' : List Nat} {k k' : Nat},
      (ID.prog (q ++ (0 + k) :: s) = .prog (q' ++ (0 + k') :: s)) ↔ q ++ [0 + k] = q' ++ [0 + k'] := fun s q q' k k' => by
    have e : ∀ (q : List Nat) k, q ++ k :: s = (q ++ [k]) ++ s := fun q k => by rw [List.append_assoc]; rfl
    rw [e, e]
    exact ⟨fun h => List.append_cancel_right (ID.prog.inj h), fun h => by rw [h]⟩
  refine tr_two (J := fun i j => ∃ (q : List Nat) (k : Nat), k < e.sites ∧ i = .prog (q ++ (0 + k) :: s) ∧
    j = .prog (q ++ (0 + k) :: s')) ?_ lvl e (fun q k hk => ⟨q, k, hk, rfl, rfl⟩) .nil
  rintro _ _ ⟨q, m, hm, rfl, rfl⟩
  refine ⟨hP q m hm, fun hI => hI.2 q m hm, fun hI hd => two_look (hI.1.two hT) hd, fun {D E} hI _ k => ⟨?_, ?_⟩⟩
  · exact hI.1.cons ⟨q, 0 + m, rfl, Nat.le_add_right .., Nat.add_lt_add_left hm 0⟩
      ⟨q, 0 + m, rfl, Nat.le_add_right .., Nat.add_lt_add_left hm 0⟩ (hP q m hm) k
  · intro q' m' hm'
    by_cases hi : q' ++ [0 + m'] = q ++ [0 + m]
    · rw [(same s).mpr hi, (same s').mpr hi]
      exact (Grows.lookup_cons_self ..).trans (Grows.lookup_cons_self ..).symm
    · exact (Grows.lookup_cons_ne (fun h => hi ((same s).mp h)) _ _).trans ((hI.2 q' m' hm').trans
        (Grows.lookup_cons_ne (fun h => hi ((same s').mp h)) _ _).symm)

end Cleap.Trace.Obs
