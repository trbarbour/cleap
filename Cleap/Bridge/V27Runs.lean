import Cleap.Bridge.V23Rec

/-!
# Cleap.Bridge.V27Runs: what a step runs, and how often (steps V27.1, V27.2)

doc/TASK-V27.md H1 to H4. One evaluator for the term language of step V23, with the calls that it runs as a
second result.

* **An event** is one execution of a call: its site, whether it is the recursion's, and the tick at which it
  runs. A site can run several times, at several ticks. A bound result runs once, however often it is read. A
  delayed computation runs at each of its runs (H1).
* **`exec`** evaluates a term. Forgetting the events gives `den` (`exec_value`, H2), and no two events of an
  evaluation have one tick (`exec_ticks`). It is told which arms the matcher runs for a scrutinee, in order: a
  matcher that runs an arm twice is another list of arms, and the same value.
* **A path** is one alternative for each choice (`Path`). `follow` is the arm that a scrutinee selects on it:
  one at most, and one that `SelectsB` has (`follow_selects`).
* **The lemma** (`exec_runs`): on a path the events are, one for one, the runs that `Live` lists there. So what
  the obligation says of runs is what the evaluator does (`obl_runs`, H3): each event is at a run that the
  obligation calls live, no site has two, and every run that is live on the path has its event.

This goes from the term to its events. That the term is the unit's step is a comparison of expressions (H4;
`Cleap.Bridge.V27Write`). A compiled program's cost isn't meant.
-/

namespace Cleap.Bridge.V27Runs

open KicsLean (ID Supply NonDet)
open Cleap.Bridge.V20Filter
open Cleap.Bridge.V21Occ (Ops)
open Cleap.Bridge.V23Term
open Cleap.Bridge.V23Rec

/-! ## The evaluator -/

/-- **One execution of a call**: which, and when. -/
structure Event where
  site : Nat
  isRec : Bool
  tick : Nat
  deriving DecidableEq, Repr

/-- A computation: from the tick at which it starts, its value and its events. It ends as many ticks later as
it has events. -/
abbrev Act (β : Type) : Type := Nat → β × List Event

/-- Computations one after another, for their events alone. -/
def inTurn {β : Type} : List (Act β) → Nat → List Event
  | [], _ => []
  | c :: cs, n => (c n).2 ++ inTurn cs (n + (c n).2.length)

/-- **The evaluator** (H2). `arms v`: the arms that the matcher runs where the scrutinee's value is `v`, in
order. The matcher's value is `A.sel`, as for `den`: it is a function of the arms' values, whatever is run. -/
def exec {B L : Type} (A : Alg B L) (arms : B → List Bool) : {Γ Δ : Cx} → {a : Ty} → Env (Sem B L) Γ →
    Env (fun a => Act (Sem B L a)) Δ → Tm Γ Δ a → Act (Sem B L a)
  | _, _, _, _, _, .call d, n => (A.call d, [⟨d, true, n⟩])
  | _, _, _, _, _, .ask d, n => (A.ask d, [⟨d, false, n⟩])
  | _, _, _, ρ, δ, .bind c e, n =>
    let r := exec A arms ρ δ c n
    let r' := exec A arms (.cons r.1 ρ) δ e (n + r.2.length)
    (r'.1, r.2 ++ r'.2)
  | _, _, _, ρ, δ, .delay c e, n => exec A arms ρ (.cons (exec A arms ρ δ c) δ) e n
  | _, _, _, ρ, _, .read i, _ => (ρ _ i, [])
  | _, _, _, _, δ, .run i, n => δ _ i n
  | _, _, _, ρ, δ, .select c e₁ e₂, n =>
    let r := exec A arms ρ δ c n
    (A.sel r.1 (exec A arms ρ δ e₁ n).1 (exec A arms ρ δ e₂ n).1,
      r.2 ++ inTurn ((arms r.1).map fun b => bif b then exec A arms ρ δ e₂ else exec A arms ρ δ e₁)
        (n + r.2.length))
  | _, _, _, _, _, .op0 f, _ => (A.f0 f, [])
  | _, _, _, ρ, δ, .op1 f x, n =>
    let r := exec A arms ρ δ x n
    (A.f1 f r.1, r.2)
  | _, _, _, ρ, δ, .op2 f x y, n =>
    let r := exec A arms ρ δ x n
    let r' := exec A arms ρ δ y (n + r.2.length)
    (A.f2 f r.1 r'.1, r.2 ++ r'.2)

/-- A closed term, from tick 0. -/
abbrev _root_.Cleap.Bridge.V23Term.Tm.exec {B L : Type} {a : Ty} (e : Tm [] [] a) (A : Alg B L)
    (arms : B → List Bool) : Sem B L a × List Event :=
  V27Runs.exec A arms .nil .nil e 0

variable {B L : Type} {A : Alg B L}

/-! ### Its value -/

/-- **Forgetting the events gives the value** (H2), on open terms: at any tick, whatever arms are run. -/
theorem exec_value' (arms : B → List Bool) {Γ Δ : Cx} {a : Ty} (e : Tm Γ Δ a) :
    ∀ (ρ : Env (Sem B L) Γ) (δ : Env (Sem B L) Δ) (δ' : Env (fun a => Act (Sem B L a)) Δ),
      (∀ b i n, (δ' b i n).1 = δ b i) → ∀ n, (exec A arms ρ δ' e n).1 = den A ρ δ e := by
  induction e with
  | call | ask | read | op0 => intro _ _ _ _ _; rfl
  | run i => intro _ _ _ h n; exact h _ i n
  | bind c e ih₁ ih₂ =>
    intro ρ δ δ' h n
    simp only [exec, den, ih₁ ρ δ δ' h]
    exact ih₂ _ δ δ' h _
  | delay c e ih₁ ih₂ =>
    intro ρ δ δ' h n
    refine ih₂ ρ _ _ (fun b i m => ?_) n
    cases i with
    | here => exact ih₁ ρ δ δ' h m
    | there i => exact h _ i m
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    intro ρ δ δ' h n
    simp only [exec, den, ih₀ ρ δ δ' h, ih₁ ρ δ δ' h, ih₂ ρ δ δ' h]
  | op1 f x ih => intro ρ δ δ' h n; simp only [exec, den, ih ρ δ δ' h]
  | op2 f x y ih₁ ih₂ => intro ρ δ δ' h n; simp only [exec, den, ih₁ ρ δ δ' h, ih₂ ρ δ δ' h]

theorem exec_value (arms : B → List Bool) {a : Ty} (e : Tm [] [] a) :
    (e.exec A arms).1 = den A .nil .nil e :=
  exec_value' arms e _ _ _ (fun _ i => nomatch i) 0

/-! ### Its ticks -/

/-- The events of a computation are at the ticks from its start on, one each. -/
def Ticks {β : Type} (c : Act β) : Prop := ∀ n, (c n).2.map (·.tick) = List.range' n (c n).2.length

theorem ticks_append {l l' : List Event} {n : Nat} (h : l.map (·.tick) = List.range' n l.length)
    (h' : l'.map (·.tick) = List.range' (n + l.length) l'.length) :
    (l ++ l').map (·.tick) = List.range' n (l ++ l').length := by
  rw [List.map_append, h, h', List.length_append, ← List.range'_append, Nat.one_mul]

theorem inTurn_ticks {β : Type} {cs : List (Act β)} (h : ∀ c ∈ cs, Ticks c) (n : Nat) :
    (inTurn cs n).map (·.tick) = List.range' n (inTurn cs n).length := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    exact ticks_append (h c List.mem_cons_self n) (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) _)

/-- **An event is one execution** (H1), on open terms. -/
theorem exec_ticks' (arms : B → List Bool) {Γ Δ : Cx} {a : Ty} (e : Tm Γ Δ a) :
    ∀ (ρ : Env (Sem B L) Γ) (δ : Env (fun a => Act (Sem B L a)) Δ), (∀ b i, Ticks (δ b i)) →
      Ticks (exec A arms ρ δ e) := by
  induction e with
  | call | ask | read | op0 => intro _ _ _ _; rfl
  | run i => intro _ _ h; exact h _ i
  | bind c e ih₁ ih₂ => intro ρ δ h n; exact ticks_append (ih₁ ρ δ h n) (ih₂ _ δ h _)
  | op2 f x y ih₁ ih₂ => intro ρ δ h n; exact ticks_append (ih₁ ρ δ h n) (ih₂ ρ δ h _)
  | op1 f x ih => intro ρ δ h n; exact ih ρ δ h n
  | delay c e ih₁ ih₂ =>
    intro ρ δ h
    refine ih₂ ρ _ fun b i => ?_
    cases i with
    | here => exact ih₁ ρ δ h
    | there i => exact h _ i
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    intro ρ δ h n
    refine ticks_append (ih₀ ρ δ h n) (inTurn_ticks (fun c hc => ?_) _)
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    cases b
    · exact ih₁ ρ δ h
    · exact ih₂ ρ δ h

/-- Core's proof of this uses `Classical.choice`. -/
theorem range_nodup : ∀ n l, (List.range' n l).Nodup
  | _, 0 => .nil
  | n, l + 1 => .cons (fun _ hm e => Nat.lt_irrefl n (by
      have := (List.mem_range'_1.mp hm).1
      rw [← e] at this; exact this)) (range_nodup (n + 1) l)

/-- No two events of a closed term have one tick. -/
theorem exec_ticks (arms : B → List Bool) {a : Ty} (e : Tm [] [] a) :
    ((e.exec A arms).2.map (·.tick)).Nodup := by
  rw [exec_ticks' arms e _ _ (fun _ i => nomatch i) 0]
  exact range_nodup _ _

/-! ## The events are the live runs -/

/-- What an event and a run both say. -/
def Event.key (e : Event) : Nat × Bool := (e.site, e.isRec)
def key (r : Run) : Nat × Bool := (r.site, r.isRec)

/-- **The events are, one for one and in some order of the runs, the runs that `S` holds of.** The runs have
addresses of their own, so none is counted twice. -/
def Are (l : List Event) (S : Run → Prop) : Prop :=
  ∃ rs : List Run, l.map Event.key = rs.map key ∧ OwnAddr rs ∧ ∀ r, r ∈ rs ↔ S r

theorem Are.congr {l : List Event} {S S' : Run → Prop} (h : Are l S) (hS : ∀ r, S r ↔ S' r) : Are l S' :=
  let ⟨rs, h₁, h₂, h₃⟩ := h
  ⟨rs, h₁, h₂, fun r => (h₃ r).trans (hS r)⟩

/-- None. -/
theorem are_nil {S : Run → Prop} (h : ∀ r, ¬ S r) : Are [] S :=
  ⟨[], rfl, .nil, fun r => ⟨fun hr => (List.not_mem_nil hr).elim, fun hr => (h r hr).elim⟩⟩

/-- Inside step `i`, by a map that puts the address there and leaves the call. -/
theorem Are.map {l : List Event} {S : Run → Prop} (h : Are l S) (i : Nat) (f : Run → Run)
    (hf : ∀ r, (f r).addr = i :: r.addr) (hk : ∀ r, key (f r) = key r) :
    Are l fun r => ∃ r', S r' ∧ r = f r' := by
  obtain ⟨rs, h₁, h₂, h₃⟩ := h
  have own : OwnAddr (rs.map f) := List.pairwise_map.mpr (h₂.imp fun {r s} n e => by
    rw [hf, hf] at e; exact n (List.cons.inj e).2)
  refine ⟨rs.map f, ?_, own, fun r => ?_⟩
  · rw [h₁, List.map_map]; exact List.map_congr_left fun r _ => (hk r).symm
  · simp only [List.mem_map, h₃, eq_comm]

/-- One after the other, where no address is in both. -/
theorem Are.append {l l' : List Event} {S S' : Run → Prop} (h : Are l S) (h' : Are l' S')
    (hne : ∀ r s, S r → S' s → r.addr ≠ s.addr) : Are (l ++ l') fun r => S r ∨ S' r := by
  obtain ⟨rs, h₁, h₂, h₃⟩ := h
  obtain ⟨rs', h₁', h₂', h₃'⟩ := h'
  refine ⟨rs ++ rs', by rw [List.map_append, List.map_append, h₁, h₁'], ?_, fun r => ?_⟩
  · exact List.pairwise_append.mpr ⟨h₂, h₂', fun r hr s hs => hne r s ((h₃ r).mp hr) ((h₃' s).mp hs)⟩
  · rw [List.mem_append, h₃, h₃']

/-- **The lemma on open terms**: where the matcher runs one arm at most, the events are the runs that are live
when a scrutinee selects the arm that is run. -/
theorem exec_runs' {arms : B → List Bool} (one : ∀ v, (arms v).length ≤ 1) {Γ Δ : Cx} {a : Ty}
    (e : Tm Γ Δ a) : ∀ (ρ : Env (Sem B L) Γ) (δ : Env (Sem B L) Δ)
      (δ' : Env (fun a => Act (Sem B L a)) Δ) (R : (b : Ty) → Ix Δ b → Run → Prop),
      (∀ b i n, (δ' b i n).1 = δ b i) → (∀ b i n, Are (δ' b i n).2 (R b i)) →
      ∀ n, Are (exec A arms ρ δ' e n).2 (Live A (fun v b => b ∈ arms v) ρ δ R e) := by
  induction e with
  | call d =>
    intro _ _ _ _ _ _ _
    exact ⟨[⟨[], [], true, d⟩], rfl, List.pairwise_singleton _ _, fun r => List.mem_singleton⟩
  | ask d =>
    intro _ _ _ _ _ _ _
    exact ⟨[⟨[], [], false, d⟩], rfl, List.pairwise_singleton _ _, fun r => List.mem_singleton⟩
  | read | op0 => intro _ _ _ _ _ _ _; exact are_nil fun _ h => h
  | run i => intro _ _ _ _ _ h n; exact h _ i n
  | op1 f x ih =>
    intro ρ δ δ' R hv h n
    exact (ih ρ δ δ' R hv h n).map 0 (.under 0) (fun _ => rfl) fun _ => rfl
  | op2 f x y ih₁ ih₂ =>
    intro ρ δ δ' R hv h n
    refine ((ih₁ ρ δ δ' R hv h n).map 0 (.under 0) (fun _ => rfl) fun _ => rfl).append
      ((ih₂ ρ δ δ' R hv h _).map 1 (.under 1) (fun _ => rfl) fun _ => rfl) ?_
    rintro _ _ ⟨r, -, rfl⟩ ⟨s, -, rfl⟩ e
    exact absurd (List.cons.inj e).1 (by decide)
  | bind c e ih₁ ih₂ =>
    intro ρ δ δ' R hv h n
    have h₂ := ih₂ (.cons (exec A arms ρ δ' c n).1 ρ) δ δ' R hv h (n + (exec A arms ρ δ' c n).2.length)
    rw [exec_value' arms c ρ δ δ' hv n] at h₂
    refine Are.append ((ih₁ ρ δ δ' R hv h n).map 0 (.under 0) (fun _ => rfl) fun _ => rfl)
      (l' := (exec A arms (.cons (exec A arms ρ δ' c n).1 ρ) δ' e _).2)
      (by rw [exec_value' arms c ρ δ δ' hv n]; exact h₂.map 1 (.under 1) (fun _ => rfl) fun _ => rfl) ?_
    rintro _ _ ⟨r, -, rfl⟩ ⟨s, -, rfl⟩ e
    exact absurd (List.cons.inj e).1 (by decide)
  | delay c e ih₁ ih₂ =>
    intro ρ δ δ' R hv h n
    refine ih₂ ρ _ _ _ (fun b i m => ?_) (fun b i m => ?_) n
    · cases i with
      | here => exact exec_value' arms c ρ δ δ' hv m
      | there i => exact hv _ i m
    · cases i with
      | here => exact ih₁ ρ δ δ' R hv h m
      | there i => exact h _ i m
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    intro ρ δ δ' R hv h n
    have hc := exec_value' (A := A) arms c ρ δ δ' hv n
    refine Are.append ((ih₀ ρ δ δ' R hv h n).map 0 (.under 0) (fun _ => rfl) fun _ => rfl) (S' := fun r =>
      (false ∈ arms (den A ρ δ c) ∧ ∃ r', Live A (fun v b => b ∈ arms v) ρ δ R e₁ r' ∧
        r = (r'.under 1).arm false) ∨
      (true ∈ arms (den A ρ δ c) ∧ ∃ r', Live A (fun v b => b ∈ arms v) ρ δ R e₂ r' ∧
        r = (r'.under 2).arm true)) ?_ ?_
    · rw [hc]
      have := one (den A ρ δ c)
      match hv' : arms (den A ρ δ c) with
      | [] => exact are_nil fun r h => by simp at h
      | [false] =>
        simp only [List.map_cons, List.map_nil, inTurn, List.append_nil, Bool.cond_false]
        refine ((ih₁ ρ δ δ' R hv h _).map 1 (fun r => (r.under 1).arm false) (fun _ => rfl)
          fun _ => rfl).congr fun r => ?_
        simp
      | [true] =>
        simp only [List.map_cons, List.map_nil, inTurn, List.append_nil, Bool.cond_true]
        refine ((ih₂ ρ δ δ' R hv h _).map 2 (fun r => (r.under 2).arm true) (fun _ => rfl)
          fun _ => rfl).congr fun r => ?_
        simp
      | _ :: _ :: _ => rw [hv'] at this; simp at this
    · rintro _ _ ⟨r, -, rfl⟩ (⟨-, s, -, rfl⟩ | ⟨-, s, -, rfl⟩) e <;>
        exact absurd (List.cons.inj e).1 (by decide)

/-- **The events of a closed term are its live runs, one for one.** -/
theorem exec_runs {arms : B → List Bool} (one : ∀ v, (arms v).length ≤ 1) {a : Ty} (e : Tm [] [] a) :
    Are (e.exec A arms).2 (e.Live A fun v b => b ∈ arms v) :=
  exec_runs' one e _ _ _ _ (fun _ i => nomatch i) (fun _ i => nomatch i) 0

/-! ### No selection separates two events -/

/-- Below different steps no selection separates. -/
theorem apart_steps {r s : Run} {i j : Nat} {f g : Run → Run}
    (hf : ∀ p ∈ (f r).path, ∃ q, p.1 = i :: q) (hg : ∀ p ∈ (g s).path, ∃ q, p.1 = j :: q) (hij : i ≠ j) :
    (f r).apart (g s) = false := by
  rw [Bool.eq_false_iff]
  simp only [Run.apart, ne_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
  intro p hp q hq e _
  obtain ⟨p', hp'⟩ := hf p hp
  obtain ⟨q', hq'⟩ := hg q hq
  rw [hp', hq'] at e
  exact hij (List.cons.inj e).1

theorem under_path (i : Nat) (r : Run) : ∀ p ∈ (r.under i).path, ∃ q, p.1 = i :: q := by
  intro p hp
  obtain ⟨p', -, rfl⟩ := List.mem_map.mp hp
  exact ⟨p'.1, rfl⟩

/-- One step further in, a selection separates what it did. -/
theorem under_apart (i : Nat) (r s : Run) : (r.under i).apart (s.under i) = r.apart s := by
  simp only [Run.apart, Run.under, List.any_map]
  congr 1; funext p; simp only [Function.comp]
  congr 1; funext q; simp

/-- Inside one arm of one selection too. -/
theorem arm_apart (i : Nat) (b : Bool) (r s : Run) :
    ((r.under i).arm b).apart ((s.under i).arm b) = r.apart s := by
  rw [← under_apart i r s, Bool.eq_iff_iff]
  simp only [Run.apart, Run.arm, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.mem_cons]
  constructor
  · rintro ⟨p, rfl | hp, q, rfl | hq, e, n⟩
    · exact absurd rfl n
    · obtain ⟨_, h⟩ := under_path i s q hq; rw [h] at e; cases e
    · obtain ⟨_, h⟩ := under_path i r p hp; rw [h] at e; cases e
    · exact ⟨p, hp, q, hq, e, n⟩
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, .inr hp, q, .inr hq, h⟩

/-- The scrutinee's runs, and those inside an arm. -/
theorem scrut_apart (i : Nat) (hi : i ≠ 0) (b : Bool) (r s : Run) :
    (r.under 0).apart ((s.under i).arm b) = false := by
  rw [Bool.eq_false_iff]
  simp only [Run.apart, Run.arm, ne_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, not_exists, not_and,
    List.mem_cons]
  rintro p hp q (rfl | hq) e _
  · obtain ⟨_, h⟩ := under_path 0 r p hp; rw [h] at e; cases e
  · obtain ⟨_, h⟩ := under_path 0 r p hp
    obtain ⟨_, h'⟩ := under_path i s q hq
    rw [h, h'] at e; exact hi (List.cons.inj e).1.symm

/-- **Runs that are live together aren't separated**, where a scrutinee selects one arm at most. -/
theorem live_together {sl : B → Bool → Prop} (one : ∀ v b b', sl v b → sl v b' → b = b') {Γ Δ : Cx} {a : Ty}
    (e : Tm Γ Δ a) : ∀ (ρ : Env (Sem B L) Γ) (δ : Env (Sem B L) Δ) (R : (b : Ty) → Ix Δ b → Run → Prop),
      (∀ b i r s, R b i r → R b i s → r.apart s = false) →
      ∀ r s, Live A sl ρ δ R e r → Live A sl ρ δ R e s → r.apart s = false := by
  have two : ∀ {S S' : Run → Prop}, (∀ r s, S r → S s → r.apart s = false) →
      (∀ r s, S' r → S' s → r.apart s = false) → ∀ r s,
      ((∃ r', S r' ∧ r = r'.under 0) ∨ ∃ r', S' r' ∧ r = r'.under 1) →
      ((∃ r', S r' ∧ s = r'.under 0) ∨ ∃ r', S' r' ∧ s = r'.under 1) → r.apart s = false := by
    rintro S S' h h' _ _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · rw [under_apart]; exact h r s hr hs
    · exact apart_steps (under_path 0 r) (under_path 1 s) (by decide)
    · exact apart_steps (under_path 1 r) (under_path 0 s) (by decide)
    · rw [under_apart]; exact h' r s hr hs
  induction e with
  | call | ask => rintro _ _ _ _ _ _ rfl rfl; rfl
  | read | op0 => intro _ _ _ _ _ _ h; exact h.elim
  | run i => intro _ _ _ hR r s; exact hR _ i r s
  | bind c e ih₁ ih₂ => intro ρ δ R hR; exact two (ih₁ ρ δ R hR) (ih₂ _ δ R hR)
  | op2 f c e ih₁ ih₂ => intro ρ δ R hR; exact two (ih₁ ρ δ R hR) (ih₂ ρ δ R hR)
  | op1 f x ih =>
    rintro ρ δ R hR _ _ ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    rw [under_apart]; exact ih ρ δ R hR r s hr hs
  | delay c e ih₁ ih₂ =>
    intro ρ δ R hR
    refine ih₂ ρ _ _ fun b i => ?_
    cases i with
    | here => exact ih₁ ρ δ R hR
    | there i => exact hR _ i
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    rintro ρ δ R hR _ _ (⟨r, hr, rfl⟩ | ⟨v, r, hr, rfl⟩ | ⟨v, r, hr, rfl⟩)
      (⟨s, hs, rfl⟩ | ⟨w, s, hs, rfl⟩ | ⟨w, s, hs, rfl⟩)
    · rw [under_apart]; exact ih₀ ρ δ R hR r s hr hs
    · exact scrut_apart 1 (by decide) false r s
    · exact scrut_apart 2 (by decide) true r s
    · rw [Run.apart_symm]; exact scrut_apart 1 (by decide) false s r
    · rw [arm_apart]; exact ih₁ ρ δ R hR r s hr hs
    · cases one _ _ _ v w
    · rw [Run.apart_symm]; exact scrut_apart 2 (by decide) true s r
    · cases one _ _ _ v w
    · rw [arm_apart]; exact ih₂ ρ δ R hR r s hr hs

/-- **No site runs twice**, where S1 holds and the matcher runs one arm at most. -/
theorem exec_once {arms : B → List Bool} (one : ∀ v, (arms v).length ≤ 1) {a : Ty} {e : Tm [] [] a}
    (he : OnePath e) : ((e.exec A arms).2.map (·.site)).Nodup := by
  obtain ⟨rs, h₁, h₂, h₃⟩ := exec_runs (A := A) one e
  have hs : (e.exec A arms).2.map (·.site) = rs.map (·.site) := by
    have := congrArg (List.map Prod.fst) h₁
    rw [List.map_map, List.map_map] at this
    exact this
  rw [hs]
  refine List.pairwise_map.mpr (h₂.imp_of_mem fun {r s} hr hs n e' => n ?_)
  have hr := (h₃ r).mp hr
  have hs := (h₃ s).mp hs
  refine congrArg Run.addr (once_sound (decide_eq_true he) (live_mem hr) (live_mem hs) ?_ e')
  refine live_together (fun v b b' h h' => ?_) e _ _ _ (fun _ i => nomatch i) r s hr hs
  have := one v
  match hv : arms v with
  | [] => rw [hv] at h; cases h
  | [c] => rw [hv] at h h'; exact (List.mem_singleton.mp h).trans (List.mem_singleton.mp h').symm
  | _ :: _ :: _ => rw [hv] at this; simp at this

/-! ## The paths of a unit -/

variable {α : Type}

/-- **A decision path**: the alternative that is taken at each choice, by its identity. -/
abbrev Path : Type := ID → Nat

/-- The arm that a scrutinee selects on a path at fuel `n`, if any. A narrowed hole is a choice of its own
identity, as in `SelectsB`. -/
def follow (ω : Path) (n : Nat) : _root_.Bool.L → Option Bool
  | .false => some false
  | .true => some true
  | .choice i _ alts => follow ω n (alts (ω i))
  | .fail => none
  | .hole i => match n, ω i with
    | _ + 1, 0 => some false
    | _ + 1, 1 => some true
    | _, _ => none
  | .guard _ _ x => follow ω n x
  | .cut => none

/-- It is an arm that `SelectsB`, and so the obligation, lists. -/
theorem follow_selects {ω : Path} {n : Nat} {v : _root_.Bool.L} {b : Bool} (h : follow ω n v = some b) :
    Sels n v b := by
  induction v with
  | false => cases h; exact ⟨_, .false⟩
  | true => cases h; exact ⟨_, .true⟩
  | choice i ars alts ih => obtain ⟨π, h⟩ := ih (ω i) h; exact ⟨_, .alt h⟩
  | fail => cases h
  | hole i =>
    unfold follow at h
    split at h
    · cases h; exact ⟨_, .holeF⟩
    · cases h; exact ⟨_, .holeT⟩
    · cases h
  | guard g c x ih => obtain ⟨π, h⟩ := ih h; exact ⟨π, .guard h⟩
  | cut => cases h

/-- The arms that the class's matcher runs on a path: the one selected. -/
def armsAt (ω : Path) (n : Nat) (v : _root_.Bool.L) : List Bool := (follow ω n v).toList

theorem armsAt_one (ω : Path) (n : Nat) (v : _root_.Bool.L) : (armsAt ω n v).length ≤ 1 := by
  unfold armsAt; cases follow ω n v <;> simp

/-- More arms, more live runs. -/
theorem live_mono {sl sl' : B → Bool → Prop} (hs : ∀ v b, sl v b → sl' v b) {Γ Δ : Cx} {a : Ty}
    (e : Tm Γ Δ a) : ∀ (ρ : Env (Sem B L) Γ) (δ : Env (Sem B L) Δ) (R R' : (b : Ty) → Ix Δ b → Run → Prop),
      (∀ b i r, R b i r → R' b i r) → ∀ r, Live A sl ρ δ R e r → Live A sl' ρ δ R' e r := by
  induction e with
  | call | ask | read | op0 => intro _ _ _ _ _ _ h; exact h
  | run i => intro _ _ _ _ h r; exact h _ i r
  | op1 f x ih => rintro ρ δ R R' h _ ⟨r, hr, rfl⟩; exact ⟨r, ih _ _ _ _ h r hr, rfl⟩
  | bind c e ih₁ ih₂ | op2 f c e ih₁ ih₂ =>
    rintro ρ δ R R' h _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact .inl ⟨r, ih₁ _ _ _ _ h r hr, rfl⟩
    · exact .inr ⟨r, ih₂ _ _ _ _ h r hr, rfl⟩
  | delay c e ih₁ ih₂ =>
    intro ρ δ R R' h r hr
    refine ih₂ _ _ _ _ (fun b i => ?_) r hr
    cases i with
    | here => exact ih₁ _ _ _ _ h
    | there i => exact h _ i
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    rintro ρ δ R R' h _ (⟨r, hr, rfl⟩ | ⟨v, r, hr, rfl⟩ | ⟨v, r, hr, rfl⟩)
    · exact .inl ⟨r, ih₀ _ _ _ _ h r hr, rfl⟩
    · exact .inr (.inl ⟨hs _ _ v, r, ih₁ _ _ _ _ h r hr, rfl⟩)
    · exact .inr (.inr ⟨hs _ _ v, r, ih₂ _ _ _ _ h r hr, rfl⟩)

/-! ## The lemma for a class -/

variable [NonDet α]

/-- What a unit's step runs on `cons h t` at fuel `n` and supply `s`, on a path, with its value. -/
def stepAt (L : Nat → Supply → Pred α → _root_.List.L α → _root_.List.L α)
    (M : Nat → (Unit → _root_.List.L α) → (Unit → _root_.List.L α) → _root_.Bool.L → _root_.List.L α)
    (o : α → Ops (_root_.List.L α)) (e : Tm [] [] .list) (ω : Path) (p : Pred α) (n : Nat) (s : Supply)
    (h : α) (t : _root_.List.L α) : _root_.List.L α × List Event :=
  e.exec (algF (fun s' => L n s' p t) (M n) (o h) p h s) (armsAt ω n)

/-- **What is said of runs is what is run** (H3), for a unit with this data. `Exec` is what the obligation
lists as executions: its other parts are about these. -/
structure RunsAsSaid (L : Nat → Supply → Pred α → _root_.List.L α → _root_.List.L α)
    (M : Nat → (Unit → _root_.List.L α) → (Unit → _root_.List.L α) → _root_.Bool.L → _root_.List.L α)
    (o : α → Ops (_root_.List.L α)) (e : Tm [] [] .list) : Prop where
  /-- What is evaluated is the unit's value. -/
  value : ∀ ω p n s h t, (stepAt L M o e ω p n s h t).1 = L n s p (.cons h t)
  /-- Each event is at a run that is listed: a site without one, a dead one, has no event. -/
  live : ∀ ω p n s h t, ∀ ev ∈ (stepAt L M o e ω p n s h t).2,
    ∃ r, Exec L M o e p n s h t r ∧ key r = ev.key
  /-- No site runs twice on a path. -/
  once : ∀ ω p n s h t, ((stepAt L M o e ω p n s h t).2.map (·.site)).Nodup
  /-- A listed run whose arms are the path's is run. -/
  all : ∀ ω p n s h t r,
    e.Live (algF (fun s' => L n s' p t) (M n) (o h) p h s) (fun v b => follow ω n v = some b) r →
    ∃ ev ∈ (stepAt L M o e ω p n s h t).2, ev.key = key r

/-- **The lemma for `List.filter`'s class**: its obligation says of runs what the evaluator does. -/
theorem obl_runs {L : Nat → Supply → Pred α → _root_.List.L α → _root_.List.L α}
    {G : (Supply → Pred α → _root_.List.L α → _root_.List.L α) → Nat → Supply → Pred α →
      _root_.List.L α → _root_.List.L α}
    {M : Nat → (Unit → _root_.List.L α) → (Unit → _root_.List.L α) → _root_.Bool.L → _root_.List.L α}
    {o : α → Ops (_root_.List.L α)} {e : Tm [] [] .list} (h : Obl L G M o e) : RunsAsSaid L M o e where
  value ω p n s a t := by
    unfold stepAt
    rw [exec_value, filterL_eq h.fuel, h.unit.cons]
    congr 2; funext s'
    exact filterL_eq h.fuel n s' p t
  live ω p n s a t ev hev := by
    obtain ⟨rs, h₁, -, h₃⟩ := exec_runs (armsAt_one ω n) e
      (A := algF (fun s' => L n s' p t) (M n) (o a) p a s)
    have hm := List.mem_map_of_mem (f := Event.key) hev
    unfold stepAt at hm
    rw [h₁] at hm
    obtain ⟨r, hr, hk⟩ := List.mem_map.mp hm
    refine ⟨r, live_mono (fun v b hb => follow_selects (Option.mem_toList.mp hb)) e _ _ _ _
      (fun _ _ _ h => h) r ((h₃ r).mp hr), hk⟩
  once ω p n s a t := exec_once (armsAt_one ω n) h.once
  all ω p n s a t r hr := by
    obtain ⟨rs, h₁, -, h₃⟩ := exec_runs (armsAt_one ω n) e
      (A := algF (fun s' => L n s' p t) (M n) (o a) p a s)
    have hm := List.mem_map_of_mem (f := key) ((h₃ r).mpr
      (live_mono (fun v b hb => Option.mem_toList.mpr hb) e _ _ _ _ (fun _ _ _ h => h) r hr))
    rw [← h₁] at hm
    exact List.mem_map.mp hm

/-- **An obligation with its lemma** (H7): a unit that has it runs what is said of it. A class of units has one
of these (`V24Checker.UnitClass`). It stands apart from the class's functions, whose types would bring
`Classical.choice` into the lemma. -/
structure Says where
  /-- Of a unit's levels `L` and `G`, its matcher, its operations and its term. -/
  obl : ∀ {α : Type} [NonDet α], (Nat → Supply → Pred α → _root_.List.L α → _root_.List.L α) →
    ((Supply → Pred α → _root_.List.L α → _root_.List.L α) → Nat → Supply → Pred α → _root_.List.L α →
      _root_.List.L α) →
    (Nat → (Unit → _root_.List.L α) → (Unit → _root_.List.L α) → _root_.Bool.L → _root_.List.L α) →
    (α → Ops (_root_.List.L α)) → Tm [] [] .list → Prop
  runs : ∀ {α : Type} [NonDet α] {L G M o e}, obl (α := α) L G M o e → RunsAsSaid L M o e

/-- `List.filter`'s class. -/
def oblSays : Says where
  obl := Obl
  runs := obl_runs

end Cleap.Bridge.V27Runs
