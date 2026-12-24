import Cleap.Bridge.REP5Walk
library_module bridge

/-!
# Cleap.Bridge.REP5Client: every client of a value only demands its bits (step REP5.3)

doc/TASK-REP5.md; doc/DESIGN.md D24, D33, Q22. A client is a program with one name for the value that it uses. The
same client is translated twice here, with two things in the place of that name.

* `Free N I i`: the choice `i` belongs to the client: related maps say the same of it, and stay related when it is
  decided. `Fits`: all of a program's own choices are free.
* **`tr_sim`**, by induction on the client: if its own choices are free and its names stand for related things, the two
  translations are related (`SimVal`). The induction needs no more of a name than a demand of one bit at a time.
* `fits_of_placed`: a program's own choices are those to which every placing gives the place of the program.
* `tr_local`: a program reads and writes only decisions of its own region.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## The choices of a client -/

/-- The choice `i` is the client's own: `N` relates it to itself, related maps decide it in the same way, and if it is
open, they stay related when both decide it. -/
structure Free (N : ID → ID → Prop) (I : DecisionMap → DecisionMap → Prop) (i : ID) : Prop where
  same : N i i
  look : ∀ {D E : DecisionMap}, I D E → D.lookup i = E.lookup i
  two : ∀ {D E : DecisionMap} {d : Decision}, I D E → D.lookup i = some d → ∃ k, d = dec k
  take : ∀ {D E : DecisionMap}, I D E → D.lookup i = none → ∀ k, I ((i, dec k) :: D) ((i, dec k) :: E)

/-- What a name says about fitting: nothing, or for code the supplies at which it fits. -/
def FitName : Bind → Type
  | .shared _ => Unit
  | .code _ => Supply → Prop

/-- **The program's own choices have the property `F`**, at the supply `s` with the numbers from `n` on. -/
def Fits (F : ID → Prop) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row FitName Γ → Supply → Nat → Prop
  | _, _, .lit _, _, _, _ => True
  | _, _, .choice _ e₀ e₁, φ, s, n =>
    F (.prog ((n + e₀.sites + e₁.sites) :: s)) ∧ Fits F e₀ φ s n ∧ Fits F e₁ φ s (n + e₀.sites)
  | _, _, .ite c e₀ e₁, φ, s, n =>
    Fits F c φ s n ∧ Fits F e₀ φ s (n + c.sites) ∧ Fits F e₁ φ s (n + c.sites + e₀.sites)
  | _, _, .pair e₁ e₂, φ, s, n => Fits F e₁ φ s n ∧ Fits F e₂ φ s (n + e₁.sites)
  | _, _, .fst e, φ, s, n => Fits F e φ s n
  | _, _, .snd e, φ, s, n => Fits F e φ s n
  | _, _, .var _, _, _, _ => True
  | _, _, .call x, φ, s, n => φ.get x (n :: s)
  | _, _, .letS e e', φ, s, n => Fits F e φ s n ∧ Fits F e' (.cons (b := .shared _) () φ) s (n + e.sites)
  | _, _, .letN e e', φ, s, n => Fits F e' (.cons (b := .code _) (fun s' => Fits F e φ s' 0) φ) s n

/-- Two rows of names whose entries are related: code at the supplies where it fits. -/
inductive Names (N : ID → ID → Prop) (I : DecisionMap → DecisionMap → Prop) :
    {Γ : Ctx} → Row kics.Name Γ → Row kics.Name Γ → Row FitName Γ → Prop
  | nil : Names N I .nil .nil .nil
  | shared {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {φ : Row FitName Γ} {x x' : L a} (hx : SimVal N I a x x')
      (h : Names N I τ τ' φ) :
      Names N I (.cons (b := .shared a) x τ) (.cons (b := .shared a) x' τ') (.cons (b := .shared a) () φ)
  | code {Γ : Ctx} {a : Ty} {τ τ' : Row kics.Name Γ} {φ : Row FitName Γ} {f f' : Supply → L a} {ψ : Supply → Prop}
      (hf : ∀ s, ψ s → SimVal N I a (f s) (f' s)) (h : Names N I τ τ' φ) :
      Names N I (.cons (b := .code a) f τ) (.cons (b := .code a) f' τ') (.cons (b := .code a) ψ φ)

section Main

variable {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} {a : Ty}

theorem Names.get_shared {Γ : Ctx} {τ τ' : Row kics.Name Γ} {φ : Row FitName Γ} (h : Names N I τ τ' φ)
    (x : Var Γ (.shared a)) : SimVal N I a (τ.get x) (τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem Names.get_code {Γ : Ctx} {τ τ' : Row kics.Name Γ} {φ : Row FitName Γ} (h : Names N I τ τ' φ)
    (x : Var Γ (.code a)) {s : Supply} (hs : φ.get x s) : SimVal N I a (τ.get x s) (τ'.get x s) := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s hs
    | there x => exact ih x hs
  | shared _ _ ih => cases x with
    | there x => exact ih x hs

theorem SimVal.choice {i : ID} (hi : Free N I i) {x₀ x₁ y₀ y₁ : Unit → L a} (h₀ : SimVal N I a (x₀ ()) (y₀ ()))
    (h₁ : SimVal N I a (x₁ ()) (y₁ ())) : SimVal N I a (choice2 i x₀ x₁) (choice2 i y₀ y₁) := fun l D E hI ks => by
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

theorem SimVal.ite (n : Nat) {c c' : L .bit} {x₀ x₁ y₀ y₁ : Unit → L a} (hc : SimVal N I .bit c c')
    (h₀ : SimVal N I a (x₀ ()) (y₀ ())) (h₁ : SimVal N I a (x₁ ()) (y₁ ())) :
    SimVal N I a (iteL n x₀ x₁ c) (iteL n y₀ y₁ c') := fun l D E hI ks => by
  have h := hc .bit D E hI ks
  rw [demand_ite l n x₀ x₁ c D ks h.left, demand_ite l n y₀ y₁ c' E ks h.right]
  refine h.bind fun v D v' E ks ⟨hv, hI⟩ => ?_
  cases hv
  cases v
  · exact h₀ l D E hI ks
  · exact h₁ l D E hI ks

theorem SimVal.pair {b : Ty} {x x' : L a} {y y' : L b} (hx : SimVal N I a x x') (hy : SimVal N I b y y') :
    SimVal N I (.pair a b) (Pair.L.mk x y) (Pair.L.mk x' y')
  | .fst l, D, E, hI, ks => hx l D E hI ks
  | .snd l, D, E, hI, ks => hy l D E hI ks

/-- **A client keeps what its names have in common.** -/
theorem tr_sim (n₀ : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {τ τ' : Row kics.Name Γ} {φ : Row FitName Γ}
    {s : Supply} {n : Nat}, Fits (Free N I) t φ s n → Names N I τ τ' φ →
    SimVal N I a (tr kics n₀ t τ s n) (tr kics n₀ t τ' s n)
  | _, _, .lit false, _, _, _, _, _, _, _ => fun | .bit, _, _, hI, _ => ⟨rfl, rfl, hI⟩
  | _, _, .lit true, _, _, _, _, _, _, _ => fun | .bit, _, _, hI, _ => ⟨rfl, rfl, hI⟩
  | _, _, .choice _ e₀ e₁, τ, τ', _, s, n, hF, h =>
    SimVal.choice (x₀ := fun _ => tr kics n₀ e₀ τ s n) (x₁ := fun _ => tr kics n₀ e₁ τ s (n + e₀.sites))
      (y₀ := fun _ => tr kics n₀ e₀ τ' s n) (y₁ := fun _ => tr kics n₀ e₁ τ' s (n + e₀.sites)) hF.1
      (tr_sim n₀ e₀ hF.2.1 h) (tr_sim n₀ e₁ hF.2.2 h)
  | _, _, .ite c e₀ e₁, _, _, _, _, _, hF, h =>
    .ite n₀ (tr_sim n₀ c hF.1 h) (tr_sim n₀ e₀ hF.2.1 h) (tr_sim n₀ e₁ hF.2.2 h)
  | _, _, .pair e₁ e₂, _, _, _, _, _, hF, h => .pair (tr_sim n₀ e₁ hF.1 h) (tr_sim n₀ e₂ hF.2 h)
  | _, _, .fst e, _, _, _, _, _, hF, h => (tr_sim n₀ e hF h).fst n₀
  | _, _, .snd e, _, _, _, _, _, hF, h => (tr_sim n₀ e hF h).snd n₀
  | _, _, .var x, _, _, _, _, _, _, h => h.get_shared x
  | _, _, .call x, _, _, _, _, _, hF, h => h.get_code x hF
  | _, _, .letS e e', _, _, _, _, _, hF, h => tr_sim n₀ e' hF.2 (.shared (tr_sim n₀ e hF.1 h) h)
  | _, _, .letN e e', _, _, _, _, _, hF, h => tr_sim n₀ e' hF (.code (fun _ hs => tr_sim n₀ e hs h) h)

end Main

/-! ## Which choices are the client's own -/

/-- The identity belongs to what runs at the supply `s`. -/
def Under (s : Supply) (i : ID) : Prop := ∃ (q : List Nat) (k : Nat), i = .prog (q ++ k :: s)

/-- The rows of a family of placings, and where the names fit. A piece of code fits at each supply at which every
placing says of it what its row says. -/
inductive PlacedRow {κ : Type} (P : κ → ID → Option Nat) : {Γ : Ctx} → (κ → Row PlaceName Γ) → Row FitName Γ → Prop
  | nil : PlacedRow P (fun _ => .nil) .nil
  | shared {Γ : Ctx} {a : Ty} {π : κ → Row PlaceName Γ} {φ : Row FitName Γ} (h : PlacedRow P π φ) :
      PlacedRow P (fun c => .cons (b := .shared a) () (π c)) (.cons (b := .shared a) () φ)
  | code {Γ : Ctx} {a : Ty} {π : κ → Row PlaceName Γ} {φ : Row FitName Γ} {g : κ → Nat → List Nat → Option Nat}
      {ψ : Supply → Prop} (hg : ∀ s, (∀ c k q, P c (.prog (q ++ k :: s)) = g c k q.reverse) → ψ s)
      (h : PlacedRow P π φ) :
      PlacedRow P (fun c => .cons (b := .code a) (g c) (π c)) (.cons (b := .code a) ψ φ)

theorem PlacedRow.get {κ : Type} {P : κ → ID → Option Nat} {Γ : Ctx} {π : κ → Row PlaceName Γ} {φ : Row FitName Γ}
    (h : PlacedRow P π φ) {a : Ty} (x : Var Γ (.code a)) {s : Supply}
    (hs : ∀ c k q, P c (.prog (q ++ k :: s)) = (π c).get x k q.reverse) : φ.get x s := by
  induction h with
  | nil => cases x
  | shared _ ih => cases x with
    | there x => exact ih x hs
  | code hg _ ih => cases x with
    | here => exact hg s hs
    | there x => exact ih x hs

/-- **A program's own choices** are identities to which every placing gives one and the same place. -/
theorem fits_of_placed {κ : Type} {P : κ → ID → Option Nat} {F : ID → Prop}
    (hF : ∀ i site, (∀ c, P c i = some site) → F i) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {π : κ → Row PlaceName Γ}
    {φ : Row FitName Γ} {s : Supply} {n : Nat}, (∀ c, Placed (P c) t (π c) s n) → PlacedRow P π φ → Fits F t φ s n
  | _, _, .lit _, _, _, _, _, _, _ => trivial
  | _, _, .choice i e₀ e₁, _, _, _, _, h, hφ =>
    ⟨hF _ i fun c => (h c).choice, fits_of_placed hF e₀ (fun c => (h c).choice₀) hφ,
      fits_of_placed hF e₁ (fun c => (h c).choice₁) hφ⟩
  | _, _, .ite c e₀ e₁, _, _, _, _, h, hφ =>
    ⟨fits_of_placed hF c (fun c => (h c).cond) hφ, fits_of_placed hF e₀ (fun c => (h c).ite₀) hφ,
      fits_of_placed hF e₁ (fun c => (h c).ite₁) hφ⟩
  | _, _, .pair e₁ e₂, _, _, _, _, h, hφ =>
    ⟨fits_of_placed hF e₁ (fun c => (h c).pair₁) hφ, fits_of_placed hF e₂ (fun c => (h c).pair₂) hφ⟩
  | _, _, .fst e, _, _, _, _, h, hφ => fits_of_placed hF e h hφ
  | _, _, .snd e, _, _, _, _, h, hφ => fits_of_placed hF e h hφ
  | _, _, .var _, _, _, _, _, _, _ => trivial
  | _, _, .call x, _, _, s, n, h, hφ => hφ.get x fun c k q => by
    have := h c n (Nat.le_refl _) (Nat.lt_succ_self _) (q ++ [k])
    rw [List.append_assoc, List.reverse_append] at this
    exact this.trans (ite_eq_left rfl)
  | _, _, .letS e e', _, _, _, _, h, hφ =>
    ⟨fits_of_placed hF e (fun c => (h c).bound) hφ, fits_of_placed hF e' (fun c => (h c).body) (.shared hφ)⟩
  | _, _, .letN e e', _, _, _, _, h, hφ =>
    fits_of_placed hF e' h (.code (fun _ hs => fits_of_placed hF e (fun c k _ _ q => hs c k q) hφ) hφ)

/-- The places of the program `t`, numbered from zero at the supply `s`; no place for anything else. -/
def placeAt {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) (s : Supply) : ID → Option Nat
  | .prog p => if p.reverse.take s.length = s.reverse then match p.reverse.drop s.length with
      | [] => none
      | k :: rest => t.place π 0 k rest
    else none
  | .arg _ _ => none

theorem placeAt_under {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) (s : Supply) (q : List Nat) (k : Nat) :
    placeAt t π s (.prog (q ++ k :: s)) = t.place π 0 k q.reverse := by
  have e : (q ++ k :: s).reverse = s.reverse ++ k :: q.reverse := by
    rw [List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  have hl : s.length = s.reverse.length := List.length_reverse.symm
  unfold placeAt
  dsimp only
  rw [e, hl, List.take_left, ite_eq_left rfl, List.drop_left]

theorem placeAt_placed {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) (s : Supply) :
    Placed (placeAt t π s) t π s 0 := fun k _ _ q => placeAt_under t π s q k

/-- What has a place there is in the program's region. -/
theorem reg_of_placeAt {Γ : Ctx} {a : Ty} {t : Tm Γ a} {π : Row PlaceName Γ} {s : Supply} {i : ID} {site : Nat}
    (h : placeAt t π s i = some site) : Reg s 0 (0 + t.sites) i := by
  cases i with
  | arg _ _ => cases h
  | prog p =>
    unfold placeAt at h
    dsimp only at h
    split at h
    · rename_i hs
      split at h
      · cases h
      · rename_i k rest hd
        have e : p.reverse = s.reverse ++ k :: rest := by
          rw [← List.take_append_drop s.length p.reverse, hs, hd]
        have e : p = rest.reverse ++ k :: s := by
          rw [← List.reverse_reverse (as := p), e, List.reverse_append, List.reverse_cons, List.append_assoc,
            List.reverse_reverse]
          rfl
        refine ⟨rest.reverse, k, by rw [e], Nat.zero_le _, ?_⟩
        rcases Nat.lt_or_ge k (0 + t.sites) with hk | hk
        · exact hk
        · rw [t.place_outside π rest (.inr hk)] at h; cases h
    · cases h

/-! ## A program uses its own region only -/

/-- Two maps say the same of the identities in `R`. -/
def LookOn (R : ID → Prop) (D E : DecisionMap) : Prop := ∀ i, R i → D.lookup i = E.lookup i

theorem LookOn.cons {R : ID → Prop} {D E : DecisionMap} (h : LookOn R D E) (e : ID × Decision) :
    LookOn R (e :: D) (e :: E) := fun i hi => by
  obtain ⟨j, d⟩ := e
  by_cases hij : i = j
  · subst hij
    exact (Grows.lookup_cons_self ..).trans (Grows.lookup_cons_self ..).symm
  · exact (Grows.lookup_cons_ne hij _ _).trans ((h i hi).trans (Grows.lookup_cons_ne hij _ _).symm)

theorem LookOn.append {R : ID → Prop} {D E : DecisionMap} (h : LookOn R D E) :
    ∀ l : DecisionMap, LookOn R (l ++ D) (l ++ E)
  | [] => h
  | e :: l => (LookOn.append h l).cons e

/-- Decisions about identities outside `R` change nothing on `R`. -/
theorem LookOn.outside {R : ID → Prop} {D : DecisionMap} : ∀ {l : DecisionMap}, (∀ e ∈ l, ¬ R e.1) →
    LookOn R (l ++ D) D
  | [], _ => fun _ _ => rfl
  | (_, _) :: _, h => fun i hi =>
    (Grows.lookup_cons_ne (fun hij => h _ List.mem_cons_self (by cases hij; exact hi)) _ _).trans
      (LookOn.outside (fun e he => h e (List.mem_cons_of_mem _ he)) i hi)

theorem two_look {D : DecisionMap} (h : TwoMap D) {i : ID} {d : Decision} (hi : D.lookup i = some d) :
    ∃ k, d = dec k := by
  induction D with
  | nil => cases hi
  | cons e D ih =>
    obtain ⟨j, d'⟩ := e
    by_cases hij : i = j
    · subst hij
      cases (Grows.lookup_cons_self ..).symm.trans hi
      exact h _ List.mem_cons_self
    · exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) ((Grows.lookup_cons_ne hij _ _).symm.trans hi)

/-- Both maps have the same new decisions, all in the region `R`. -/
def Beside (R : ID → Prop) (D₀ E₀ D E : DecisionMap) : Prop :=
  ∃ l : DecisionMap, D = l ++ D₀ ∧ E = l ++ E₀ ∧ TwoMap l ∧ ∀ e ∈ l, R e.1

/-- **A closed program reads and writes only decisions of its own region**: at two maps that say the same there, its
bits are the same, with the same new decisions. -/
theorem tr_local {a : Ty} (e : Tm [] a) (n₀ : Nat) (s : Supply) {D₀ E₀ : DecisionMap} (hT : TwoMap D₀)
    (h : LookOn (Reg s 0 (0 + e.sites)) D₀ E₀) :
    SimVal (fun i j => i = j ∧ Reg s 0 (0 + e.sites) i) (Beside (Reg s 0 (0 + e.sites)) D₀ E₀) a
      (tr kics n₀ e .nil s 0) (tr kics n₀ e .nil s 0) := by
  refine tr_sim n₀ e (φ := .nil) (fits_of_placed (κ := Unit) (P := fun _ => placeAt e .nil s) (π := fun _ => .nil)
    (fun i site hi => ?_) e (fun _ => placeAt_placed e .nil s) .nil) .nil
  have hi := reg_of_placeAt (hi ())
  refine ⟨⟨rfl, hi⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨l, rfl, rfl, _, _⟩
    exact h.append l i hi
  · rintro _ _ d ⟨l, rfl, rfl, hl, _⟩ hd
    refine two_look (D := l ++ D₀) (fun e he => ?_) hd
    exact (List.mem_append.mp he).elim (hl e) (hT e)
  · rintro _ _ ⟨l, rfl, rfl, hl, hR⟩ _ k
    refine ⟨(i, dec k) :: l, rfl, rfl, hl.cons i k, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hi
    · exact hR e he

end Cleap.Trace.Obs
