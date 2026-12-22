import Cleap.Bridge.V20Filter

/-!
# Cleap.Bridge.V23Term: occurrences as a typed term, its value and its runs (step V23.1)

doc/TASK-V23.md W2 to W5, H1, H3, from its appendix and `doc/NOTE-G3-LIFTER.md` sections 2 and 3.
`Tm Γ Δ a` is the `cons` step of a recursion on a list, of result type `a`, over bound **results** `Γ`
and bound **delayed computations** `Δ`. The two contexts are apart, so a result can't be run and a
delayed computation can't be read (W2).

* **Its value** (`den`), from the results of the calls by site, the selection and the pure operations.
* **Its runs** (`runs`): one entry for each execution of a call. It holds the arms taken to reach it,
  each with the address of its selection, and its own address, through the runs of the delayed
  computations it is inside (W3). A delayed computation has no run until it is run, and runs of its
  own each time it is.
* **S1** (`OnePath`): two runs that no selection separates don't have one supply (W4). `once` decides
  it. `runs_addr`: two runs have two addresses, so an address names an execution.
* **The runs an execution makes** (`Live`): those whose arms the scrutinees' values select. They are
  among `runs` (`live_mem`).
* **S3** (`den_congr`): the value depends on the calls only at the live runs. By induction on the
  term, for every term.

This describes allocation and sharing in the body before inlining. It says nothing of how often
compiled code evaluates anything (W5).
-/

namespace Cleap.Bridge.V23Term

/-! ## The term -/

/-- The types of results: the predicate's, and the recursion's. -/
inductive Ty | bool | list deriving DecidableEq, Repr

/-- A context: the types bound, innermost first. -/
abbrev Cx := List Ty

/-- A place in a context, with its type. -/
inductive Ix : Cx → Ty → Type
  | here {Γ : Cx} {a : Ty} : Ix (a :: Γ) a
  | there {Γ : Cx} {a b : Ty} : Ix Γ a → Ix (b :: Γ) a
  deriving DecidableEq, Repr

/-- The step, over results `Γ` and delayed computations `Δ`. -/
inductive Tm : Cx → Cx → Ty → Type
  /-- The recursion on the tail, given the supply at site `d`. -/
  | call {Γ Δ : Cx} (d : Nat) : Tm Γ Δ .list
  /-- The predicate on the head, given the supply at site `d`. -/
  | ask {Γ Δ : Cx} (d : Nat) : Tm Γ Δ .bool
  /-- `let r := c; e`: `c` is computed once, whatever `e` does with `r`. -/
  | bind {Γ Δ : Cx} {a b : Ty} : Tm Γ Δ a → Tm (a :: Γ) Δ b → Tm Γ Δ b
  /-- `let r := fun _ => c; e`: `c` is computed at each run of `r`. -/
  | delay {Γ Δ : Cx} {a b : Ty} : Tm Γ Δ a → Tm Γ (a :: Δ) b → Tm Γ Δ b
  /-- A bound result. -/
  | read {Γ Δ : Cx} {a : Ty} : Ix Γ a → Tm Γ Δ a
  /-- A bound delayed computation, computed here. -/
  | run {Γ Δ : Cx} {a : Ty} : Ix Δ a → Tm Γ Δ a
  /-- The matcher on a Boolean: the first arm where it is false, the second where it is true. -/
  | select {Γ Δ : Cx} : Tm Γ Δ .bool → Tm Γ Δ .list → Tm Γ Δ .list → Tm Γ Δ .list
  /-- A pure operation over the head, by number: of no result, of one, of two. -/
  | op0 {Γ Δ : Cx} (f : Nat) : Tm Γ Δ .list
  | op1 {Γ Δ : Cx} (f : Nat) : Tm Γ Δ .list → Tm Γ Δ .list
  | op2 {Γ Δ : Cx} (f : Nat) : Tm Γ Δ .list → Tm Γ Δ .list → Tm Γ Δ .list
  deriving DecidableEq, Repr

/-! ## Its value -/

/-- What a type of result stands for. -/
abbrev Sem (B L : Type) : Ty → Type | .bool => B | .list => L

/-- What the calls, the selection and the operations stand for. -/
structure Alg (B L : Type) where
  call : Nat → L
  ask : Nat → B
  sel : B → L → L → L
  f0 : Nat → L
  f1 : Nat → L → L
  f2 : Nat → L → L → L

/-- Something for each place of a context. -/
abbrev Env (F : Ty → Type) (Γ : Cx) : Type := (a : Ty) → Ix Γ a → F a

/-- The empty environment. -/
def Env.nil {F : Ty → Type} : Env F [] := fun _ i => nomatch i

/-- One more entry, innermost. -/
def Env.cons {F : Ty → Type} {Γ : Cx} {b : Ty} (x : F b) (ρ : Env F Γ) : Env F (b :: Γ)
  | _, .here => x
  | _, .there i => ρ _ i

/-- **The value of a term.** A bound result and a bound delayed computation have one value: the runs
are what tells them apart. -/
def den {B L : Type} (A : Alg B L) : {Γ Δ : Cx} → {a : Ty} → Env (Sem B L) Γ → Env (Sem B L) Δ →
    Tm Γ Δ a → Sem B L a
  | _, _, _, _, _, .call d => A.call d
  | _, _, _, _, _, .ask d => A.ask d
  | _, _, _, ρ, δ, .bind c e => den A (.cons (den A ρ δ c) ρ) δ e
  | _, _, _, ρ, δ, .delay c e => den A ρ (.cons (den A ρ δ c) δ) e
  | _, _, _, ρ, _, .read i => ρ _ i
  | _, _, _, _, δ, .run i => δ _ i
  | _, _, _, ρ, δ, .select c e₁ e₂ => A.sel (den A ρ δ c) (den A ρ δ e₁) (den A ρ δ e₂)
  | _, _, _, _, _, .op0 f => A.f0 f
  | _, _, _, ρ, δ, .op1 f x => A.f1 f (den A ρ δ x)
  | _, _, _, ρ, δ, .op2 f x y => A.f2 f (den A ρ δ x) (den A ρ δ y)

/-! ## Its runs -/

/-- **One execution of a call.** `path`: the arms taken to reach it, each with the address of its
selection. `addr`: where it runs, through the runs of the delayed computations it is inside.
`isRec`: the recursion's, else the predicate's. `site`: the site of its supply. -/
structure Run where
  path : List (List Nat × Bool)
  addr : List Nat
  isRec : Bool
  site : Nat
  deriving DecidableEq, Repr

/-- The run one level further in, below step `i`. -/
def Run.under (i : Nat) (r : Run) : Run :=
  { r with path := r.path.map (fun p => (i :: p.1, p.2)), addr := i :: r.addr }

/-- The run inside arm `b` of the selection at this level. -/
def Run.arm (b : Bool) (r : Run) : Run := { r with path := ([], b) :: r.path }

/-- Some selection sends the two runs to different arms: no execution makes both. -/
def Run.apart (r s : Run) : Bool := r.path.any fun p => s.path.any fun q => p.1 == q.1 && p.2 != q.2

/-- **All the runs of a term**, given those of each run of the delayed computations in scope. -/
def runs : {Γ Δ : Cx} → {a : Ty} → Env (fun _ => List Run) Δ → Tm Γ Δ a → List Run
  | _, _, _, _, .call d => [⟨[], [], true, d⟩]
  | _, _, _, _, .ask d => [⟨[], [], false, d⟩]
  | _, _, _, δ, .bind c e => (runs δ c).map (.under 0) ++ (runs δ e).map (.under 1)
  | _, _, _, δ, .delay c e => runs (.cons (b := _) (runs δ c) δ) e
  | _, _, _, _, .read _ => []
  | _, _, _, δ, .run i => δ _ i
  | _, _, _, δ, .select c e₁ e₂ => (runs δ c).map (.under 0) ++
      ((runs δ e₁).map (fun r => (r.under 1).arm false) ++
        (runs δ e₂).map (fun r => (r.under 2).arm true))
  | _, _, _, _, .op0 _ => []
  | _, _, _, δ, .op1 _ x => (runs δ x).map (.under 0)
  | _, _, _, δ, .op2 _ x y => (runs δ x).map (.under 0) ++ (runs δ y).map (.under 1)

/-- The runs of a closed term. -/
abbrev Tm.runs {a : Ty} (e : Tm [] [] a) : List Run := V23Term.runs .nil e

theorem Run.apart_symm (r s : Run) : r.apart s = s.apart r := by
  rw [Bool.eq_iff_iff]
  simp only [Run.apart, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor <;> rintro ⟨p, hp, q, hq, e, h⟩ <;> exact ⟨q, hq, p, hp, e.symm, h.symm⟩

/-- Two members of a list related pairwise are one entry's, or related. -/
theorem eq_or_pairwise {P : Run → Run → Prop} (hP : ∀ {r s}, P r s → P s r) {l : List Run}
    (h : l.Pairwise P) {r s : Run} (hr : r ∈ l) (hs : s ∈ l) : r = s ∨ P r s := by
  induction h with
  | nil => cases hr
  | cons hx _ ih =>
    rcases List.mem_cons.mp hr with e | hr <;> rcases List.mem_cons.mp hs with e' | hs
    · exact .inl (e.trans e'.symm)
    · exact .inr (e ▸ hx _ hs)
    · exact .inr (e' ▸ hP (hx _ hr))
    · exact ih hr hs

/-! ### An address names one execution -/

/-- The runs of a list have addresses of their own. -/
def OwnAddr (l : List Run) : Prop := l.Pairwise fun r s => r.addr ≠ s.addr

/-- Side by side, below different steps. -/
theorem apart_append {l l' : List Run} {f g : Run → Run} {i j : Nat} (hij : i ≠ j)
    (hf : ∀ r, (f r).addr = i :: r.addr) (hg : ∀ r, (g r).addr = j :: r.addr)
    (h : OwnAddr l) (h' : OwnAddr l') : OwnAddr (l.map f ++ l'.map g) := by
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr (h.imp fun {r s} n e => n ?_)
    rw [hf, hf] at e; exact (List.cons.inj e).2
  · refine List.pairwise_map.mpr (h'.imp fun {r s} n e => n ?_)
    rw [hg, hg] at e; exact (List.cons.inj e).2
  · intro r hr s hs e
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hs
    rw [hf, hg] at e; exact hij (List.cons.inj e).1

/-- **Two runs have two addresses.** Two runs of one delayed computation are two (W3). -/
theorem runs_addr {Γ Δ : Cx} {a : Ty} (e : Tm Γ Δ a) : ∀ δ : Env (fun _ => List Run) Δ,
    (∀ b i, OwnAddr (δ b i)) → OwnAddr (runs δ e) := by
  have one : ∀ {l : List Run} (i : Nat), OwnAddr l → OwnAddr (l.map (.under i)) := fun i h =>
    List.pairwise_map.mpr (h.imp fun n e => n (List.cons.inj e).2)
  induction e with
  | call | ask => intro _ _; exact List.pairwise_singleton _ _
  | read | op0 => intro _ _; exact List.Pairwise.nil
  | run i => intro δ h; exact h _ i
  | bind c e ih₁ ih₂ | op2 f c e ih₁ ih₂ =>
    intro δ h; exact apart_append (by decide) (fun _ => rfl) (fun _ => rfl) (ih₁ δ h) (ih₂ δ h)
  | op1 f x ih => intro δ h; exact one 0 (ih δ h)
  | delay c e ih₁ ih₂ =>
    intro δ h
    refine ih₂ _ fun b i => ?_
    cases i with
    | here => exact ih₁ δ h
    | there i => exact h _ i
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    intro δ h
    have h₁₂ := apart_append (f := fun r => (r.under 1).arm false)
      (g := fun r => (r.under 2).arm true) (by decide : (1 : Nat) ≠ 2) (fun _ => rfl) (fun _ => rfl) (ih₁ δ h) (ih₂ δ h)
    refine List.pairwise_append.mpr ⟨one 0 (ih₀ δ h), h₁₂, ?_⟩
    intro r hr s hs e
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hs with hs | hs <;> obtain ⟨s, -, rfl⟩ := List.mem_map.mp hs <;>
      exact absurd (List.cons.inj e).1 (by decide)

/-- An address names one execution of a closed term. -/
theorem runs_eq_of_addr {a : Ty} {e : Tm [] [] a} {r s : Run} (hr : r ∈ e.runs) (hs : s ∈ e.runs)
    (h : r.addr = s.addr) : r = s := by
  have := runs_addr e .nil fun _ i => nomatch i
  rcases eq_or_pairwise (fun h e => h e.symm) this hr hs with e | n
  · exact e
  · exact absurd h n

/-! ### S1 -/

/-- **S1, on runs** (W4): two different executions that no selection separates have two sites, the
recursion's and the predicate's alike. -/
def OnePath {a : Ty} (e : Tm [] [] a) : Prop :=
  e.runs.Pairwise fun r s => r.apart s = true ∨ r.site ≠ s.site

instance {a : Ty} (e : Tm [] [] a) : Decidable (OnePath e) :=
  inferInstanceAs (Decidable (List.Pairwise _ _))

/-- The check: along each path, each site is used at most once. -/
def Tm.once {a : Ty} (e : Tm [] [] a) : Bool := decide (OnePath e)

/-- **H1.** Where the check passes, each supply is given to one execution on a path. -/
theorem once_sound {a : Ty} {e : Tm [] [] a} (h : e.once = true) {r s : Run} (hr : r ∈ e.runs)
    (hs : s ∈ e.runs) (hrs : r.apart s = false) (hd : r.site = s.site) : r = s := by
  have h : OnePath e := of_decide_eq_true h
  rcases eq_or_pairwise (fun h => h.imp (Run.apart_symm _ _ ▸ ·) Ne.symm) h hr hs with e | n | n
  · exact e
  · rw [hrs] at n; cases n
  · exact absurd hd n

/-! ## The runs an execution makes -/

/-- **The runs a term makes**, given the values: `sl v b` says that the scrutinee's value `v` selects
arm `b` on some decision path. `R`: those of each run of the delayed computations in scope. -/
def Live {B L : Type} (A : Alg B L) (sl : B → Bool → Prop) : {Γ Δ : Cx} → {a : Ty} →
    Env (Sem B L) Γ → Env (Sem B L) Δ → ((b : Ty) → Ix Δ b → Run → Prop) → Tm Γ Δ a → Run → Prop
  | _, _, _, _, _, _, .call d, r => r = ⟨[], [], true, d⟩
  | _, _, _, _, _, _, .ask d, r => r = ⟨[], [], false, d⟩
  | _, _, _, ρ, δ, R, .bind c e, r => (∃ r', Live A sl ρ δ R c r' ∧ r = r'.under 0) ∨
      ∃ r', Live A sl (.cons (den A ρ δ c) ρ) δ R e r' ∧ r = r'.under 1
  | _, _, _, ρ, δ, R, .delay c e, r =>
      Live A sl ρ (.cons (den A ρ δ c) δ) (fun
        | _, .here => Live A sl ρ δ R c
        | _, .there i => R _ i) e r
  | _, _, _, _, _, _, .read _, _ => False
  | _, _, _, _, _, R, .run i, r => R _ i r
  | _, _, _, ρ, δ, R, .select c e₁ e₂, r => (∃ r', Live A sl ρ δ R c r' ∧ r = r'.under 0) ∨
      (sl (den A ρ δ c) false ∧ ∃ r', Live A sl ρ δ R e₁ r' ∧ r = (r'.under 1).arm false) ∨
      (sl (den A ρ δ c) true ∧ ∃ r', Live A sl ρ δ R e₂ r' ∧ r = (r'.under 2).arm true)
  | _, _, _, _, _, _, .op0 _, _ => False
  | _, _, _, ρ, δ, R, .op1 _ x, r => ∃ r', Live A sl ρ δ R x r' ∧ r = r'.under 0
  | _, _, _, ρ, δ, R, .op2 _ x y, r => (∃ r', Live A sl ρ δ R x r' ∧ r = r'.under 0) ∨
      ∃ r', Live A sl ρ δ R y r' ∧ r = r'.under 1

/-- The runs a closed term makes. -/
abbrev Tm.Live {B L : Type} {a : Ty} (e : Tm [] [] a) (A : Alg B L) (sl : B → Bool → Prop) (r : Run) :
    Prop := V23Term.Live A sl .nil .nil (fun _ i => nomatch i) e r

/-- The runs made are among the runs. -/
theorem live_mem' {B L : Type} {A : Alg B L} {sl : B → Bool → Prop} {Γ Δ : Cx} {a : Ty}
    (e : Tm Γ Δ a) : ∀ (ρ : Env (Sem B L) Γ) (δ : Env (Sem B L) Δ) (R : (b : Ty) → Ix Δ b → Run → Prop)
      (D : Env (fun _ => List Run) Δ), (∀ b i r, R b i r → r ∈ D b i) →
      ∀ r, Live A sl ρ δ R e r → r ∈ runs D e := by
  induction e with
  | call | ask => intro _ _ _ _ _ r h; exact List.mem_singleton.mpr h
  | read | op0 => intro _ _ _ _ _ r h; exact h.elim
  | run i => intro _ _ _ _ hR r h; exact hR _ _ _ h
  | bind c e ih₁ ih₂ | op2 f c e ih₁ ih₂ =>
    intro ρ δ R D hR r h
    rcases h with ⟨r', h, rfl⟩ | ⟨r', h, rfl⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (ih₁ _ _ _ _ hR _ h))
    · exact List.mem_append_right _ (List.mem_map_of_mem (ih₂ _ _ _ _ hR _ h))
  | delay c e ih₁ ih₂ =>
    intro ρ δ R D hR r h
    refine ih₂ _ _ _ _ (fun b i r hr => ?_) r h
    cases i with
    | here => exact ih₁ _ _ _ _ hR _ hr
    | there i => exact hR _ _ _ hr
  | op1 f x ih =>
    intro ρ δ R D hR r h
    obtain ⟨r', h, rfl⟩ := h
    exact List.mem_map_of_mem (ih _ _ _ _ hR _ h)
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    intro ρ δ R D hR r h
    rcases h with ⟨r', h, rfl⟩ | ⟨-, r', h, rfl⟩ | ⟨-, r', h, rfl⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (ih₀ _ _ _ _ hR _ h))
    · exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨r', ih₁ _ _ _ _ hR _ h, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r', ih₂ _ _ _ _ hR _ h, rfl⟩))

theorem live_mem {B L : Type} {A : Alg B L} {sl : B → Bool → Prop} {a : Ty} {e : Tm [] [] a}
    {r : Run} (h : e.Live A sl r) : r ∈ e.runs := live_mem' e _ _ _ _ (fun _ i => nomatch i) r h

/-! ## S3: the value depends on the calls only at the runs made -/

/-- Two readings of the calls agree at a run. -/
def Agree {B L : Type} (A A' : Alg B L) (r : Run) : Prop :=
  if r.isRec then A.call r.site = A'.call r.site else A.ask r.site = A'.ask r.site

/-- **S3** (`den_congr`), on open terms. Two readings that agree at the runs made give a term one
value, where the selection depends on its arms only as `sl` says. No condition on the term. -/
theorem den_congr' {B L : Type} {A A' : Alg B L} {sl : B → Bool → Prop}
    (hs : ∀ v x y x' y', (sl v false → x = x') → (sl v true → y = y') → A.sel v x y = A'.sel v x' y')
    (h0 : A.f0 = A'.f0) (h1 : A.f1 = A'.f1) (h2 : A.f2 = A'.f2) {Γ Δ : Cx} {a : Ty} (e : Tm Γ Δ a) :
    ∀ (ρ : Env (Sem B L) Γ) (δ δ' : Env (Sem B L) Δ) (R : (b : Ty) → Ix Δ b → Run → Prop),
      (∀ b i, (∀ r, R b i r → Agree A A' r) → δ b i = δ' b i) →
      (∀ r, Live A sl ρ δ R e r → Agree A A' r) → den A ρ δ e = den A' ρ δ' e := by
  induction e with
  | call d => intro _ _ _ _ _ h; exact h _ rfl
  | ask d => intro _ _ _ _ _ h; exact h _ rfl
  | read i => intro _ _ _ _ _ _; rfl
  | run i => intro _ _ _ _ hR h; exact hR _ i h
  | op0 f => intro _ _ _ _ _ _; exact congrFun h0 f
  | op1 f x ih =>
    intro ρ δ δ' R hR h
    simp only [den, h1, ih ρ δ δ' R hR fun r hr => h (r.under 0) ⟨r, hr, rfl⟩]
  | op2 f x y ih₁ ih₂ =>
    intro ρ δ δ' R hR h
    simp only [den, h2, ih₁ ρ δ δ' R hR fun r hr => h (r.under 0) (.inl ⟨r, hr, rfl⟩),
      ih₂ ρ δ δ' R hR fun r hr => h (r.under 1) (.inr ⟨r, hr, rfl⟩)]
  | bind c e ih₁ ih₂ =>
    intro ρ δ δ' R hR h
    simp only [den, ← ih₁ ρ δ δ' R hR fun r hr => h (r.under 0) (.inl ⟨r, hr, rfl⟩)]
    exact ih₂ _ δ δ' R hR fun r hr => h (r.under 1) (.inr ⟨r, hr, rfl⟩)
  | delay c e ih₁ ih₂ =>
    intro ρ δ δ' R hR h
    refine ih₂ ρ _ _ _ (fun b i hi => ?_) h
    cases i with
    | here => exact ih₁ ρ δ δ' R hR hi
    | there i => exact hR _ i hi
  | select c e₁ e₂ ih₀ ih₁ ih₂ =>
    intro ρ δ δ' R hR h
    simp only [den, ← ih₀ ρ δ δ' R hR fun r hr => h (r.under 0) (.inl ⟨r, hr, rfl⟩)]
    exact hs _ _ _ _ _
      (fun s => ih₁ ρ δ δ' R hR fun r hr => h ((r.under 1).arm false) (.inr (.inl ⟨s, r, hr, rfl⟩)))
      (fun s => ih₂ ρ δ δ' R hR fun r hr => h ((r.under 2).arm true) (.inr (.inr ⟨s, r, hr, rfl⟩)))

/-- **S3**, for a closed term. -/
theorem den_congr {B L : Type} {A A' : Alg B L} {sl : B → Bool → Prop}
    (hs : ∀ v x y x' y', (sl v false → x = x') → (sl v true → y = y') → A.sel v x y = A'.sel v x' y')
    (h0 : A.f0 = A'.f0) (h1 : A.f1 = A'.f1) (h2 : A.f2 = A'.f2) {a : Ty} (e : Tm [] [] a)
    (h : ∀ r, e.Live A sl r → Agree A A' r) : den A .nil .nil e = den A' .nil .nil e :=
  den_congr' hs h0 h1 h2 e _ _ _ _ (fun _ i => nomatch i) h

end Cleap.Bridge.V23Term
