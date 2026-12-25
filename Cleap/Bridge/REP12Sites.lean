import Cleap.Bridge.REP12Moved
library_module bridge

/-!
# Cleap.Bridge.REP12Sites: two numberings of one program, and which sites correspond (step REP12)

doc/TASK-LEAN-PARALLEL-478.md, REP12; doc/DESIGN.md D11, D24, Q22. A **numbering** (`Plan`) gives every choice
of a term a number, and every use of code a number or none. It is data beside the term, so two numberings of
one term can be compared occurrence by occurrence, before anything runs.

* `numbered`: the numbers of step C6, where each use of code takes one.
* `skipping`: a use of code that makes no choice takes none. That is how the generator numbers.
* `sites p q`: **the correspondence**, a finite list of pairs of paths, computed from the term and the two
  numberings alone. It has one entry for each choice that can run: a choice, below the uses of code that lead to
  it. A number with no choice below it is in no entry.

`trP_moved`: the translations by any two numberings are `Moved` along the list. No premise is needed about the
numberings; what can go wrong shows in the list, and is decided there:

| `sites p q` | Accepted by |
| --- | --- |
| both paths of each entry are equal | literal equality (`follows_of_same`) |
| both sides increase from entry to entry (`Increasing`) | a renaming that keeps the order (`Increasing.keeps`) |
| no path twice, on either side (`Distinct`) | a one-to-one renaming (`followsBy_sites`) |
| a path twice | nothing here |

`skipping_increasing`: for **every** term the two numberings above are in the second row. `follows_skipping` is
the consequence: the generator's numbering follows the term, at every level, along a list fixed by the term.
-/

namespace Cleap.Trace

open KicsLean

/-! ## Numberings -/

/-- **A numbering of a term**: a number for each choice, and a number or none for each use of code. -/
def Plan : {Γ : Ctx} → {a : Ty} → Tm Γ a → Type
  | _, _, .lit _ => Unit
  | _, _, .choice _ e₀ e₁ => Nat × Plan e₀ × Plan e₁
  | _, _, .ite c e₀ e₁ => Plan c × Plan e₀ × Plan e₁
  | _, _, .pair e₁ e₂ => Plan e₁ × Plan e₂
  | _, _, .fst e => Plan e
  | _, _, .snd e => Plan e
  | _, _, .var _ => Unit
  | _, _, .call _ => Option Nat
  | _, _, .letS e e' => Plan e × Plan e'
  | _, _, .letN e e' => Plan e × Plan e'

namespace Plan

/-! The parts of a numbering, by the shape of its term. -/

section

variable {Γ : Ctx} {a b : Ty}

/-- The number of a choice. -/
def num {i : Nat} {e₀ e₁ : Tm Γ a} (p : Plan (.choice i e₀ e₁)) : Nat := (show Nat × Plan e₀ × Plan e₁ from p).1
def alt₀ {i : Nat} {e₀ e₁ : Tm Γ a} (p : Plan (.choice i e₀ e₁)) : Plan e₀ :=
  (show Nat × Plan e₀ × Plan e₁ from p).2.1
def alt₁ {i : Nat} {e₀ e₁ : Tm Γ a} (p : Plan (.choice i e₀ e₁)) : Plan e₁ :=
  (show Nat × Plan e₀ × Plan e₁ from p).2.2
def cond {c : Tm Γ .bit} {e₀ e₁ : Tm Γ a} (p : Plan (.ite c e₀ e₁)) : Plan c :=
  (show Plan c × Plan e₀ × Plan e₁ from p).1
def branch₀ {c : Tm Γ .bit} {e₀ e₁ : Tm Γ a} (p : Plan (.ite c e₀ e₁)) : Plan e₀ :=
  (show Plan c × Plan e₀ × Plan e₁ from p).2.1
def branch₁ {c : Tm Γ .bit} {e₀ e₁ : Tm Γ a} (p : Plan (.ite c e₀ e₁)) : Plan e₁ :=
  (show Plan c × Plan e₀ × Plan e₁ from p).2.2
def left {e₁ : Tm Γ a} {e₂ : Tm Γ b} (p : Plan (.pair e₁ e₂)) : Plan e₁ := (show Plan e₁ × Plan e₂ from p).1
def right {e₁ : Tm Γ a} {e₂ : Tm Γ b} (p : Plan (.pair e₁ e₂)) : Plan e₂ := (show Plan e₁ × Plan e₂ from p).2
def ofFst {e : Tm Γ (.pair a b)} (p : Plan (.fst e)) : Plan e := p
def ofSnd {e : Tm Γ (.pair a b)} (p : Plan (.snd e)) : Plan e := p
/-- The number of a use of code, if it has one. -/
def use {x : Var Γ (.code a)} (p : Plan (.call x)) : Option Nat := p
def bound {e : Tm Γ a} {e' : Tm (.shared a :: Γ) b} (p : Plan (.letS e e')) : Plan e :=
  (show Plan e × Plan e' from p).1
def rest {e : Tm Γ a} {e' : Tm (.shared a :: Γ) b} (p : Plan (.letS e e')) : Plan e' :=
  (show Plan e × Plan e' from p).2
def code {e : Tm Γ a} {e' : Tm (.code a :: Γ) b} (p : Plan (.letN e e')) : Plan e :=
  (show Plan e × Plan e' from p).1
def body {e : Tm Γ a} {e' : Tm (.code a :: Γ) b} (p : Plan (.letN e e')) : Plan e' :=
  (show Plan e × Plan e' from p).2

end

end Plan

/-- The numbers of step C6, from `n` on. -/
def numbered : {Γ : Ctx} → {a : Ty} → (e : Tm Γ a) → Nat → Plan e
  | _, _, .lit _, _ => ()
  | _, _, .choice _ e₀ e₁, n =>
    show Nat × Plan e₀ × Plan e₁ from (n + e₀.sites + e₁.sites, numbered e₀ n, numbered e₁ (n + e₀.sites))
  | _, _, .ite c e₀ e₁, n => show Plan c × Plan e₀ × Plan e₁ from
    (numbered c n, numbered e₀ (n + c.sites), numbered e₁ (n + c.sites + e₀.sites))
  | _, _, .pair e₁ e₂, n => show Plan e₁ × Plan e₂ from (numbered e₁ n, numbered e₂ (n + e₁.sites))
  | _, _, .fst e, n => show Plan e from numbered e n
  | _, _, .snd e, n => show Plan e from numbered e n
  | _, _, .var _, _ => ()
  | _, _, .call _, n => show Option Nat from some n
  | _, _, .letS e e', n => show Plan e × Plan e' from (numbered e n, numbered e' (n + e.sites))
  | _, _, .letN e e', n => show Plan e × Plan e' from (numbered e 0, numbered e' n)

/-- Whether a name stands for code that takes a supply. -/
def Takes : Bind → Type
  | .shared _ => Unit
  | .code _ => Bool

/-- How many numbers a term takes when a use of code without a choice takes none. -/
def Tm.live : {Γ : Ctx} → {a : Ty} → Tm Γ a → Row Takes Γ → Nat
  | _, _, .lit _, _ => 0
  | _, _, .choice _ e₀ e₁, π => e₀.live π + e₁.live π + 1
  | _, _, .ite c e₀ e₁, π => c.live π + e₀.live π + e₁.live π
  | _, _, .pair e₁ e₂, π => e₁.live π + e₂.live π
  | _, _, .fst e, π => e.live π
  | _, _, .snd e, π => e.live π
  | _, _, .var _, _ => 0
  | _, _, .call x, π => cond (π.get x) 1 0
  | _, _, .letS e e', π => e.live π + e'.live (.cons (b := .shared _) () π)
  | _, _, .letN e e', π => e'.live (.cons (b := .code _) (Nat.blt 0 (e.live π)) π)

/-- The numbers of the generator, from `n` on. -/
def skipping : {Γ : Ctx} → {a : Ty} → (e : Tm Γ a) → Row Takes Γ → Nat → Plan e
  | _, _, .lit _, _, _ => ()
  | _, _, .choice _ e₀ e₁, π, n => show Nat × Plan e₀ × Plan e₁ from
    (n + e₀.live π + e₁.live π, skipping e₀ π n, skipping e₁ π (n + e₀.live π))
  | _, _, .ite c e₀ e₁, π, n => show Plan c × Plan e₀ × Plan e₁ from
    (skipping c π n, skipping e₀ π (n + c.live π), skipping e₁ π (n + c.live π + e₀.live π))
  | _, _, .pair e₁ e₂, π, n => show Plan e₁ × Plan e₂ from (skipping e₁ π n, skipping e₂ π (n + e₁.live π))
  | _, _, .fst e, π, n => show Plan e from skipping e π n
  | _, _, .snd e, π, n => show Plan e from skipping e π n
  | _, _, .var _, _, _ => ()
  | _, _, .call x, π, n => show Option Nat from cond (π.get x) (some n) none
  | _, _, .letS e e', π, n => show Plan e × Plan e' from
    (skipping e π n, skipping e' (.cons (b := .shared _) () π) (n + e.live π))
  | _, _, .letN e e', π, n => show Plan e × Plan e' from
    (skipping e π 0, skipping e' (.cons (b := .code _) (Nat.blt 0 (e.live π)) π) n)

/-! ## The translation by a numbering -/

/-- The supply of a use of code: below its number, or the user's own supply when it has none. -/
def below? : Option Nat → Supply → Supply
  | some k, s => k :: s
  | none, s => s

/-- **The translation with the numbers of a plan.** Otherwise it is `tr`. -/
def trP (C : Runtime) (lvl : Nat) : {Γ : Ctx} → {a : Ty} → (e : Tm Γ a) → Plan e → Row C.Name Γ → Supply → C.L a
  | _, _, .lit b, _, _, _ => C.lit b
  | _, _, .choice _ e₀ e₁, p, τ, s =>
    C.choice2 (.prog (p.num :: s)) (fun _ => trP C lvl e₀ p.alt₀ τ s) (fun _ => trP C lvl e₁ p.alt₁ τ s)
  | _, _, .ite c e₀ e₁, p, τ, s =>
    C.ite lvl (fun _ => trP C lvl e₀ p.branch₀ τ s) (fun _ => trP C lvl e₁ p.branch₁ τ s) (trP C lvl c p.cond τ s)
  | _, _, .pair e₁ e₂, p, τ, s => C.pair (trP C lvl e₁ p.left τ s) (trP C lvl e₂ p.right τ s)
  | _, _, .fst e, p, τ, s => C.fst lvl (trP C lvl e p.ofFst τ s)
  | _, _, .snd e, p, τ, s => C.snd lvl (trP C lvl e p.ofSnd τ s)
  | _, _, .var x, _, τ, _ => τ.get x
  | _, _, .call x, p, τ, s => τ.get x (below? p.use s)
  | _, _, .letS e e', p, τ, s => trP C lvl e' p.rest (.cons (b := .shared _) (trP C lvl e p.bound τ s) τ) s
  | _, _, .letN e e', p, τ, s =>
    trP C lvl e' p.body (.cons (b := .code _) (fun s' => trP C lvl e p.code τ s') τ) s

/-- **The numbers of step C6 give step C6's translation.** -/
theorem trP_numbered (C : Runtime) (lvl : Nat) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) (τ : Row C.Name Γ) (s : Supply)
    (n : Nat), trP C lvl e (numbered e n) τ s = tr C lvl e τ s n
  | _, _, .lit _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, τ, s, n => by
    simp only [trP, tr, ← trP_numbered C lvl e₀, ← trP_numbered C lvl e₁]; rfl
  | _, _, .ite c e₀ e₁, τ, s, n => by
    simp only [trP, tr, ← trP_numbered C lvl c, ← trP_numbered C lvl e₀, ← trP_numbered C lvl e₁]; rfl
  | _, _, .pair e₁ e₂, τ, s, n => by
    simp only [trP, tr, ← trP_numbered C lvl e₁, ← trP_numbered C lvl e₂]; rfl
  | _, _, .fst e, τ, s, n => by simp only [trP, tr, ← trP_numbered C lvl e]; rfl
  | _, _, .snd e, τ, s, n => by simp only [trP, tr, ← trP_numbered C lvl e]; rfl
  | _, _, .var _, _, _, _ => rfl
  | _, _, .call _, _, _, _ => rfl
  | _, _, .letS e e', τ, s, n => by simp only [trP, tr, ← trP_numbered C lvl e, ← trP_numbered C lvl e']; rfl
  | _, _, .letN e e', τ, s, n => by simp only [trP, tr, ← trP_numbered C lvl e, ← trP_numbered C lvl e']; rfl

/-- A closed term with a numbering, in the owners' types, at the root. -/
abbrev planned {a : Ty} (e : Tm [] a) (p : Plan e) (n : Nat) : Own.L a := trP owners n e p .nil Supply.root

/-! ## The correspondence -/

/-- Corresponding paths, those of the first numbering first. -/
abbrev Sites : Type := List (Supply × Supply)

/-- What a name says about sites: nothing, or for code the sites of its body at two supplies. -/
def SiteName : Bind → Type
  | .shared _ => Unit
  | .code _ => Supply → Supply → Sites

/-- **The choices that can run, by both numberings**, at the supplies `s` and `s'`. Code that is only named adds
nothing; each of its uses adds the sites of the body, below the use. -/
def sites : {Γ : Ctx} → {a : Ty} → (e : Tm Γ a) → Plan e → Plan e → Row SiteName Γ → Supply → Supply → Sites
  | _, _, .lit _, _, _, _, _, _ => []
  | _, _, .choice _ e₀ e₁, p, q, π, s, s' =>
    sites e₀ p.alt₀ q.alt₀ π s s' ++ (sites e₁ p.alt₁ q.alt₁ π s s' ++ [(p.num :: s, q.num :: s')])
  | _, _, .ite c e₀ e₁, p, q, π, s, s' =>
    sites c p.cond q.cond π s s' ++ (sites e₀ p.branch₀ q.branch₀ π s s' ++ sites e₁ p.branch₁ q.branch₁ π s s')
  | _, _, .pair e₁ e₂, p, q, π, s, s' => sites e₁ p.left q.left π s s' ++ sites e₂ p.right q.right π s s'
  | _, _, .fst e, p, q, π, s, s' => sites e p.ofFst q.ofFst π s s'
  | _, _, .snd e, p, q, π, s, s' => sites e p.ofSnd q.ofSnd π s s'
  | _, _, .var _, _, _, _, _, _ => []
  | _, _, .call x, p, q, π, s, s' => π.get x (below? p.use s) (below? q.use s')
  | _, _, .letS e e', p, q, π, s, s' =>
    sites e p.bound q.bound π s s' ++ sites e' p.rest q.rest (.cons (b := .shared _) () π) s s'
  | _, _, .letN e e', p, q, π, s, s' =>
    sites e' p.body q.body (.cons (b := .code _) (fun t t' => sites e p.code q.code π t t') π) s s'

/-- The correspondence of a closed term, against the numbers of step C6. -/
def sitesOf {a : Ty} (e : Tm [] a) (p : Plan e) : Sites := sites e p (numbered e 0) .nil Supply.root Supply.root

/-- A list of corresponding paths as a relation between identities. Holes are in none. -/
def By (l : Sites) : Corr := fun i j => ∃ x ∈ l, i = .prog x.1 ∧ j = .prog x.2

/-- Names alike along `ρ`: shared values, and code wherever its sites correspond. -/
inductive RowMoved (ρ : Corr) : {Γ : Ctx} → Row SiteName Γ → Row owners.Name Γ → Row kics.Name Γ → Prop
  | nil : RowMoved ρ .nil .nil .nil
  | shared {Γ : Ctx} {a : Ty} {π : Row SiteName Γ} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ} {x : Own.L a}
      {x' : L a} (hx : Moved ρ a x x') (h : RowMoved ρ π τ τ') :
      RowMoved ρ (.cons (b := .shared a) () π) (.cons (b := .shared a) x τ) (.cons (b := .shared a) x' τ')
  | code {Γ : Ctx} {a : Ty} {π : Row SiteName Γ} {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ}
      {l : Supply → Supply → Sites} {f : Supply → Own.L a} {f' : Supply → L a}
      (hf : ∀ s s', (∀ x ∈ l s s', ρ (.prog x.1) (.prog x.2)) → Moved ρ a (f s) (f' s')) (h : RowMoved ρ π τ τ') :
      RowMoved ρ (.cons (b := .code a) l π) (.cons (b := .code a) f τ) (.cons (b := .code a) f' τ')

theorem RowMoved.get_shared {ρ : Corr} {Γ : Ctx} {π : Row SiteName Γ} {τ : Row owners.Name Γ}
    {τ' : Row kics.Name Γ} (h : RowMoved ρ π τ τ') {a : Ty} (x : Var Γ (.shared a)) :
    Moved ρ a (τ.get x) (τ'.get x) := by
  induction h with
  | nil => cases x
  | shared hx _ ih => cases x with
    | here => exact hx
    | there x => exact ih x
  | code _ _ ih => cases x with
    | there x => exact ih x

theorem RowMoved.get_code {ρ : Corr} {Γ : Ctx} {π : Row SiteName Γ} {τ : Row owners.Name Γ}
    {τ' : Row kics.Name Γ} (h : RowMoved ρ π τ τ') {a : Ty} (x : Var Γ (.code a)) (s s' : Supply)
    (hl : ∀ y ∈ π.get x s s', ρ (.prog y.1) (.prog y.2)) : Moved ρ a (τ.get x s) (τ'.get x s') := by
  induction h with
  | nil => cases x
  | code hf _ ih => cases x with
    | here => exact hf s s' hl
    | there x => exact ih x hl
  | shared _ _ ih => cases x with
    | there x => exact ih x hl

/-- **Two numberings of one term give values that differ in their identities only**, along any relation that
contains the term's sites, in any environment and at any supplies. -/
theorem trP_moved (ρ : Corr) (n : Nat) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) (p q : Plan e) {π : Row SiteName Γ}
    {τ : Row owners.Name Γ} {τ' : Row kics.Name Γ}, RowMoved ρ π τ τ' → ∀ (s s' : Supply),
    (∀ x ∈ sites e p q π s s', ρ (.prog x.1) (.prog x.2)) →
    Moved ρ a (trP owners n e p τ s) (trP kics n e q τ' s')
  | _, _, .lit b, _, _, _, _, _, _, _, _, _ => .lit b
  | _, a, .choice _ e₀ e₁, p, q, _, τ, τ', h, s, s', hl =>
    Moved.choice2 (a := a) (hl (p.num :: s, q.num :: s') (List.mem_append_right _ (List.mem_append_right _
        (List.mem_singleton.mpr rfl))))
      (x := fun _ => trP owners n e₀ p.alt₀ τ s) (y := fun _ => trP owners n e₁ p.alt₁ τ s)
      (x' := fun _ => trP kics n e₀ q.alt₀ τ' s') (y' := fun _ => trP kics n e₁ q.alt₁ τ' s')
      (trP_moved ρ n e₀ _ _ h s s' fun x hx => hl x (List.mem_append_left _ hx))
      (trP_moved ρ n e₁ _ _ h s s' fun x hx => hl x (List.mem_append_right _ (List.mem_append_left _ hx)))
  | _, _, .ite c e₀ e₁, _, _, _, _, _, h, s, s', hl =>
    .ite n
      (trP_moved ρ n e₀ _ _ h s s' fun x hx => hl x (List.mem_append_right _ (List.mem_append_left _ hx)))
      (trP_moved ρ n e₁ _ _ h s s' fun x hx => hl x (List.mem_append_right _ (List.mem_append_right _ hx)))
      (trP_moved ρ n c _ _ h s s' fun x hx => hl x (List.mem_append_left _ hx))
  | _, _, .pair e₁ e₂, _, _, _, _, _, h, s, s', hl =>
    MovedPair.mk (trP_moved ρ n e₁ _ _ h s s' fun x hx => hl x (List.mem_append_left _ hx))
      (trP_moved ρ n e₂ _ _ h s s' fun x hx => hl x (List.mem_append_right _ hx))
  | _, _, .fst e, _, _, _, _, _, h, s, s', hl => .fstO n (trP_moved ρ n e _ _ h s s' hl)
  | _, _, .snd e, _, _, _, _, _, h, s, s', hl => .sndO n (trP_moved ρ n e _ _ h s s' hl)
  | _, _, .var x, _, _, _, _, _, h, _, _, _ => h.get_shared x
  | _, _, .call x, _, _, _, _, _, h, _, _, hl => h.get_code x _ _ hl
  | _, _, .letS e e', _, _, _, _, _, h, s, s', hl =>
    trP_moved ρ n e' _ _ (.shared (trP_moved ρ n e _ _ h s s' fun x hx => hl x (List.mem_append_left _ hx)) h)
      s s' fun x hx => hl x (List.mem_append_right _ hx)
  | _, _, .letN e e', _, _, _, _, _, h, s, s', hl =>
    trP_moved ρ n e' _ _ (.code (fun t t' ht => trP_moved ρ n e _ _ h t t' ht) h) s s' hl

/-! ## When the correspondence is one to one -/

/-- No path twice, on either side. -/
def Distinct (l : Sites) : Prop := (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup

instance (l : Sites) : Decidable (Distinct l) := inferInstanceAs (Decidable (_ ∧ _))

theorem eq_of_key {β γ : Type} (f : β → γ) : ∀ {l : List β}, (l.map f).Nodup → ∀ {x y}, x ∈ l → y ∈ l →
    f x = f y → x = y
  | [], _, _, _, h, _, _ => (List.not_mem_nil h).elim
  | z :: l, hn, x, y, hx, hy, he => by
    obtain ⟨hz, hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with h | h <;> rcases List.mem_cons.mp hy with h' | h'
    · exact h.trans h'.symm
    · exact (hz (h ▸ he ▸ List.mem_map_of_mem h')).elim
    · exact (hz (h' ▸ he ▸ List.mem_map_of_mem h)).elim
    · exact eq_of_key f hn h h' he

theorem Distinct.oneToOne {l : Sites} (h : Distinct l) : OneToOne (By l) where
  right := by
    rintro i j j' ⟨x, hx, rfl, rfl⟩ ⟨y, hy, he, rfl⟩
    rw [eq_of_key Prod.fst h.1 hx hy (ID.prog.inj he)]
  left := by
    rintro i i' j ⟨x, hx, rfl, rfl⟩ ⟨y, hy, rfl, he⟩
    rw [eq_of_key Prod.snd h.2 hx hy (ID.prog.inj he)]

/-- **A numbering whose sites are distinct follows the term**, at every level, along one list that was computed
from the term and the numbering. -/
theorem followsBy_sites {a : Ty} (e : Tm [] a) (p : Plan e) (h : Distinct (sitesOf e p)) (n : Nat) :
    FollowsBy (By (sitesOf e p)) (Own.outputs a) (planned e p n) e n := by
  refine followsBy_of_moved h.oneToOne ?_
  show Moved _ a _ (tr kics n e .nil Supply.root 0)
  rw [← trP_numbered]
  exact trP_moved _ n e p _ .nil _ _ fun x hx => ⟨x, hx, rfl, rfl⟩

/-- The same for a generated query that is this translation by computation. -/
theorem followsBy_of_eq {a : Ty} (e : Tm [] a) (p : Plan e) (h : Distinct (sitesOf e p)) (n : Nat) {t : Own.L a}
    (ht : t = planned e p n) : FollowsBy (By (sitesOf e p)) (Own.outputs a) t e n := ht ▸ followsBy_sites e p h n

/-- **Equal paths: the literal theorem.** -/
theorem follows_of_same {a : Ty} (e : Tm [] a) (p : Plan e) (h : ∀ x ∈ sitesOf e p, x.1 = x.2) (n : Nat) :
    Follows (Own.outputs a) (planned e p n) e n := by
  refine FollowsBy.follows (followsBy_of_moved Literal.oneToOne ?_)
  show Moved _ a _ (tr kics n e .nil Supply.root 0)
  rw [← trP_numbered]
  exact trP_moved _ n e p _ .nil _ _ fun x hx => congrArg ID.prog (h x hx)

/-- **A demanded site whose path has changed refutes equality**, at every level: the reference waits at the
path `q`, and the correspondence doesn't have `q` for itself. A changed path that no run demands isn't seen. -/
theorem not_literal_of_site {a : Ty} (e : Tm [] a) (p : Plan e) (h : Distinct (sitesOf e p)) (n : Nat) (ks : List Bool)
    {q : Supply} (hj : whole a (target e n) [] ks = .need (.prog q)) (hq : (q, q) ∉ sitesOf e p) :
    ¬ Follows (Own.outputs a) (planned e p n) e n := fun hf => by
  have hd := (followsBy_sites e p h n).drive ks
  have hl := (follows_iff.mp hf).drive ks
  rw [target_waits hj] at hd hl
  generalize drive (planned e p n) [] ks = w at hd hl
  cases hd with
  | need hij => cases hl with
    | need hij' =>
      obtain ⟨x, hx, hi, hj⟩ := hij
      obtain ⟨u, v⟩ := x
      cases hj
      cases (show ID.prog u = .prog v from hi.symm.trans hij')
      exact hq hx

/-! ## Order and suffixes

A path has its innermost number first, so two paths below one use of code end alike. -/

/-- **The order of paths**: at the outermost number where the two part, the first has the smaller one. -/
def Before (p q : Supply) : Prop := ∃ u v s a b, p = u ++ a :: s ∧ q = v ++ b :: s ∧ a < b

theorem tail_eq {u v s : Supply} {a b : Nat} (h : u ++ a :: s = v ++ b :: s) : a = b := by
  rw [← List.singleton_append (l := s) (x := a), ← List.singleton_append (l := s) (x := b),
    ← List.append_assoc, ← List.append_assoc] at h
  exact List.head_eq_of_cons_eq (List.append_inj_right' (List.append_cancel_right h) rfl)

theorem Before.irrefl {p : Supply} : ¬ Before p p := by
  rintro ⟨u, v, s, a, b, h, h', hab⟩
  exact Nat.ne_of_lt hab (tail_eq (h.symm.trans h'))

/-- Of two ends of a path the longer one ends with the shorter one. -/
theorem end_of_end {u v s t : Supply} {a : Nat} (h : u ++ a :: s = v ++ t) (hl : s.length < t.length) :
    ∃ w, t = w ++ a :: s := by
  rcases List.append_eq_append_iff.mp h with ⟨w, _, h⟩ | ⟨w, _, h⟩
  · cases w with
    | nil => exact ⟨[], h.symm⟩
    | cons b w =>
      rw [(List.cons.inj h).2, show (w.append t).length = w.length + t.length from List.length_append] at hl
      exact (Nat.not_lt_of_le (Nat.le_add_left _ _) hl).elim
  · exact ⟨w, h⟩

/-- No two paths are before each other. -/
theorem Before.asymm {p q : Supply} (h : Before p q) : ¬ Before q p := by
  rintro ⟨u', v', s', a', b', hq', hp', hab'⟩
  obtain ⟨u, v, s, a, b, hp, hq, hab⟩ := h
  have e₁ : u ++ a :: s = v' ++ b' :: s' := hp.symm.trans hp'
  have e₂ : v ++ b :: s = u' ++ a' :: s' := hq.symm.trans hq'
  rcases Nat.lt_trichotomy s.length s'.length with hl | hl | hl
  · have hc : s.length < (b' :: s').length := Nat.lt_succ_of_lt hl
    obtain ⟨w, hw⟩ := end_of_end (v := v' ++ [b']) (e₁.trans (by simp only [List.append_assoc]; rfl)) hl
    obtain ⟨w', hw'⟩ := end_of_end (v := u' ++ [a']) (e₂.trans (by simp only [List.append_assoc]; rfl)) hl
    exact Nat.ne_of_lt hab (tail_eq (hw.symm.trans hw'))
  · have hs : a :: s = b' :: s' := List.append_inj_right' e₁ (by simp only [List.length_cons, hl])
    have hs' : b :: s = a' :: s' := List.append_inj_right' e₂ (by simp only [List.length_cons, hl])
    cases hs
    cases hs'
    exact Nat.lt_asymm hab hab'
  · obtain ⟨w, hw⟩ := end_of_end (v := u ++ [a]) (e₁.symm.trans (by simp only [List.append_assoc]; rfl)) hl
    obtain ⟨w', hw'⟩ := end_of_end (v := v ++ [b]) (e₂.symm.trans (by simp only [List.append_assoc]; rfl)) hl
    exact Nat.ne_of_lt hab' (tail_eq (hw'.symm.trans hw))

/-- **Both sides increase together** from entry to entry. -/
def Increasing (l : Sites) : Prop := l.Pairwise fun x y => Before x.1 y.1 ∧ Before x.2 y.2

theorem Increasing.distinct {l : Sites} (h : Increasing l) : Distinct l :=
  ⟨List.pairwise_map.mpr (h.imp fun {x y} h (e : x.1 = y.1) => Before.irrefl (e ▸ h.1)),
    List.pairwise_map.mpr (h.imp fun {x y} h (e : x.2 = y.2) => Before.irrefl (e ▸ h.2))⟩

theorem pairwise_cases {β : Type} {R : β → β → Prop} : ∀ {l : List β}, l.Pairwise R → ∀ {x y}, x ∈ l → y ∈ l →
    x = y ∨ R x y ∨ R y x
  | [], _, _, _, h, _ => (List.not_mem_nil h).elim
  | z :: l, h, x, y, hx, hy => by
    obtain ⟨hz, h⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with e | hx' <;> rcases List.mem_cons.mp hy with e' | hy'
    · exact .inl (e.trans e'.symm)
    · exact .inr (.inl (e ▸ hz _ hy'))
    · exact .inr (.inr (e' ▸ hz _ hx'))
    · exact pairwise_cases h hx' hy'

/-- **The order that is kept**: of two sites the first is before the second by one numbering if and only if it is
by the other. -/
theorem Increasing.keeps {l : Sites} (h : Increasing l) {x y : Supply × Supply} (hx : x ∈ l) (hy : y ∈ l) :
    Before x.1 y.1 ↔ Before x.2 y.2 := by
  rcases pairwise_cases h hx hy with rfl | h | h
  · exact ⟨fun h => (Before.irrefl h).elim, fun h => (Before.irrefl h).elim⟩
  · exact ⟨fun _ => h.2, fun _ => h.1⟩
  · exact ⟨fun h' => (h'.asymm h.1).elim, fun h' => (h'.asymm h.2).elim⟩

/-- The sites `l`, below two supplies. -/
def Sites.under (l : Sites) (s s' : Supply) : Sites := l.map fun x => (x.1 ++ s, x.2 ++ s')

theorem below?_append (k : Option Nat) (s : Supply) : below? k s = below? k [] ++ s := by cases k <;> rfl

/-- The sites of each name of code are the same below all supplies. -/
def Uniform : {Γ : Ctx} → Row SiteName Γ → Prop
  | _, .nil => True
  | _, .cons (b := .shared _) _ π => Uniform π
  | _, .cons (b := .code _) l π => (∀ s s', l s s' = Sites.under (l [] []) s s') ∧ Uniform π

theorem Uniform.get : ∀ {Γ : Ctx} {π : Row SiteName Γ}, Uniform π → ∀ {a : Ty} (x : Var Γ (.code a)) (s s' : Supply),
    π.get x s s' = Sites.under (π.get x [] []) s s'
  | _, .cons (b := .code _) _ _, h, _, .here, s, s' => h.1 s s'
  | _, .cons (b := .code _) _ _, h, _, .there x, s, s' => Uniform.get h.2 x s s'
  | _, .cons (b := .shared _) _ π, h, _, .there x, s, s' => Uniform.get (π := π) h x s s'

theorem Sites.under_append (l l' : Sites) (s s' : Supply) :
    Sites.under (l ++ l') s s' = Sites.under l s s' ++ Sites.under l' s s' := List.map_append

theorem Sites.under_under (l : Sites) (s s' t t' : Supply) :
    Sites.under (Sites.under l s s') t t' = Sites.under l (s ++ t) (s' ++ t') := by
  unfold Sites.under
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, List.append_assoc]

/-- **What the correspondence does to suffixes**: the part of a path that comes from outside is exchanged as a
whole, supply for supply, and the part inside doesn't depend on it. So all uses of one name are renamed alike
inside, and paths with a common outer part keep one. -/
theorem sites_under : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) (p q : Plan e) {π : Row SiteName Γ}, Uniform π →
    ∀ s s', sites e p q π s s' = Sites.under (sites e p q π [] []) s s'
  | _, _, .lit _, _, _, _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, _, _, _, h, s, s' => by
    simp only [sites, Sites.under_append, ← sites_under e₀ _ _ h, ← sites_under e₁ _ _ h]
    rfl
  | _, _, .ite c e₀ e₁, _, _, _, h, s, s' => by
    simp only [sites, Sites.under_append, ← sites_under c _ _ h, ← sites_under e₀ _ _ h, ← sites_under e₁ _ _ h]
  | _, _, .pair e₁ e₂, _, _, _, h, s, s' => by
    simp only [sites, Sites.under_append, ← sites_under e₁ _ _ h, ← sites_under e₂ _ _ h]
  | _, _, .fst e, _, _, _, h, s, s' => sites_under e _ _ h s s'
  | _, _, .snd e, _, _, _, h, s, s' => sites_under e _ _ h s s'
  | _, _, .var _, _, _, _, _, _, _ => rfl
  | _, _, .call x, p, q, π, h, s, s' => by
    show π.get x _ _ = Sites.under (π.get x _ _) s s'
    rw [h.get x (below? p.use s), h.get x (below? p.use []), Sites.under_under, ← below?_append, ← below?_append]
  | _, _, .letS e e', _, _, π, h, s, s' => by
    simp only [sites, Sites.under_append, ← sites_under e _ _ h]
    rw [← sites_under e' _ _ (π := .cons (b := .shared _) () π) h]
  | _, _, .letN e e', p, q, π, h, s, s' =>
    sites_under e' _ _ (π := .cons (b := .code _) (fun t t' => sites e p.code q.code π t t') π)
      ⟨fun t t' => sites_under e _ _ h t t', h⟩ s s'

/-! ## The generator's numbering keeps the order, for every term -/

/-- The sites of `l` have their numbers from `n` up to `m` on one side and from `n'` up to `m'` on the other,
at the supplies `s` and `s'`. -/
def Within (l : Sites) (s s' : Supply) (n m n' m' : Nat) : Prop :=
  ∀ x ∈ l, (∃ u k, x.1 = u ++ k :: s ∧ n ≤ k ∧ k < m) ∧ ∃ v k, x.2 = v ++ k :: s' ∧ n' ≤ k ∧ k < m'

theorem Within.mono {l : Sites} {s s' : Supply} {n m n' m' p q p' q' : Nat} (h : Within l s s' n m n' m')
    (h₁ : p ≤ n) (h₂ : m ≤ q) (h₃ : p' ≤ n') (h₄ : m' ≤ q') : Within l s s' p q p' q' := fun x hx => by
  obtain ⟨⟨u, k, e, a, b⟩, v, k', e', a', b'⟩ := h x hx
  exact ⟨⟨u, k, e, Nat.le_trans h₁ a, Nat.lt_of_lt_of_le b h₂⟩, v, k', e', Nat.le_trans h₃ a', Nat.lt_of_lt_of_le b' h₄⟩

/-- Sorted sites whose numbers lie in the given ranges. -/
structure Fits (l : Sites) (s s' : Supply) (n m n' m' : Nat) : Prop where
  up : Increasing l
  within : Within l s s' n m n' m'

theorem Fits.nil (s s' : Supply) (n m n' m' : Nat) : Fits [] s s' n m n' m' :=
  ⟨.nil, fun _ h => (List.not_mem_nil h).elim⟩

/-- One part after the other. -/
theorem Fits.append {l l' : Sites} {s s' : Supply} {n k m n' k' m' : Nat} (h : Fits l s s' n k n' k')
    (h' : Fits l' s s' k m k' m') (h₁ : n ≤ k) (h₂ : k ≤ m) (h₃ : n' ≤ k') (h₄ : k' ≤ m') :
    Fits (l ++ l') s s' n m n' m' where
  up := List.pairwise_append.mpr ⟨h.up, h'.up, fun x hx y hy => by
    obtain ⟨⟨u, i, e, _, b⟩, v, j, e', _, b'⟩ := h.within x hx
    obtain ⟨⟨u₁, i₁, e₁, a₁, _⟩, v₁, j₁, e₁', a₁', _⟩ := h'.within y hy
    exact ⟨⟨u, u₁, s, i, i₁, e, e₁, Nat.lt_of_lt_of_le b a₁⟩, v, v₁, s', j, j₁, e', e₁', Nat.lt_of_lt_of_le b' a₁'⟩⟩
  within x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.within.mono (Nat.le_refl _) h₂ (Nat.le_refl _) h₄ x hx
    · exact h'.within.mono h₁ (Nat.le_refl _) h₃ (Nat.le_refl _) x hx

theorem Fits.one (s s' : Supply) (n n' : Nat) : Fits [(n :: s, n' :: s')] s s' n (n + 1) n' (n' + 1) where
  up := List.pairwise_singleton _ _
  within x hx := by
    cases List.mem_singleton.mp hx
    exact ⟨⟨[], n, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩, [], n', rfl, Nat.le_refl _, Nat.lt_succ_self _⟩

/-- The sites of code: sorted, below its supplies, and none if it is said to take no supply. -/
def CodeFits (l : Supply → Supply → Sites) (b : Bool) : Prop :=
  ∀ s s', Increasing (l s s') ∧ (∀ x ∈ l s s', (∃ u, x.1 = u ++ s) ∧ ∃ v, x.2 = v ++ s') ∧
    (b = false → l s s' = [])

def RowFits : {Γ : Ctx} → Row SiteName Γ → Row Takes Γ → Prop
  | _, .nil, .nil => True
  | _, .cons (b := .shared _) _ π, .cons _ κ => RowFits π κ
  | _, .cons (b := .code _) l π, .cons b κ => CodeFits l b ∧ RowFits π κ

theorem RowFits.get : ∀ {Γ : Ctx} {π : Row SiteName Γ} {κ : Row Takes Γ}, RowFits π κ → ∀ {a : Ty}
    (x : Var Γ (.code a)), CodeFits (π.get x) (κ.get x)
  | _, .cons (b := .code _) _ _, .cons _ _, h, _, .here => h.1
  | _, .cons (b := .code _) _ π, .cons _ κ, h, _, .there x => RowFits.get (π := π) (κ := κ) h.2 x
  | _, .cons (b := .shared _) _ π, .cons _ κ, h, _, .there x => RowFits.get (π := π) (κ := κ) h x

theorem nil_of_no_mem {β : Type} : ∀ {l : List β}, (∀ x, x ∉ l) → l = []
  | [], _ => rfl
  | x :: _, h => (h x List.mem_cons_self).elim

theorem skipping_fits : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) {π : Row SiteName Γ} {κ : Row Takes Γ}, RowFits π κ →
    ∀ (n n' : Nat) (s s' : Supply), Fits (sites e (skipping e κ n) (numbered e n') π s s') s s'
      n (n + e.live κ) n' (n' + e.sites)
  | _, _, .lit _, _, _, _, _, _, _, _ => .nil ..
  | _, _, .choice _ e₀ e₁, π, κ, h, n, n', s, s' => by
    have h₀ := skipping_fits e₀ h n n' s s'
    have h₁ := skipping_fits e₁ h (n + e₀.live κ) (n' + e₀.sites) s s'
    refine h₀.append (h₁.append (Fits.one s s' _ _) ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ |> fun h => ?_
    all_goals first | omega | skip
    exact ⟨h.up, h.within.mono (Nat.le_refl _) (by simp only [Tm.live]; omega) (Nat.le_refl _)
      (by simp only [Tm.sites]; omega)⟩
  | _, _, .ite c e₀ e₁, π, κ, h, n, n', s, s' => by
    have h := (skipping_fits c h n n' s s').append
      ((skipping_fits e₀ h (n + c.live κ) (n' + c.sites) s s').append
        (skipping_fits e₁ h (n + c.live κ + e₀.live κ) (n' + c.sites + e₀.sites) s s')
        (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
    exact ⟨h.up, h.within.mono (Nat.le_refl _) (by simp only [Tm.live]; omega) (Nat.le_refl _)
      (by simp only [Tm.sites]; omega)⟩
  | _, _, .pair e₁ e₂, π, κ, h, n, n', s, s' => by
    have h := (skipping_fits e₁ h n n' s s').append (skipping_fits e₂ h (n + e₁.live κ) (n' + e₁.sites) s s')
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨h.up, h.within.mono (Nat.le_refl _) (by simp only [Tm.live]; omega) (Nat.le_refl _)
      (by simp only [Tm.sites]; omega)⟩
  | _, _, .fst e, _, _, h, n, n', s, s' => skipping_fits e h n n' s s'
  | _, _, .snd e, _, _, h, n, n', s, s' => skipping_fits e h n n' s s'
  | _, _, .var _, _, _, _, _, _, _, _ => .nil ..
  | _, _, .call x, π, κ, h, n, n', s, s' => by
    show Fits (π.get x (below? (cond (κ.get x) (some n) none) s) (n' :: s')) s s' n (n + cond (κ.get x) 1 0) n' (n' + 1)
    have hx := h.get x
    generalize π.get x = l at hx
    generalize κ.get x = b at hx
    cases b with
    | false => rw [(hx _ _).2.2 rfl]; exact .nil ..
    | true =>
      obtain ⟨hu, hb, _⟩ := hx (n :: s) (n' :: s')
      refine ⟨hu, fun y hy => ?_⟩
      obtain ⟨⟨u, e⟩, v, e'⟩ := hb y hy
      exact ⟨⟨u, n, e, Nat.le_refl _, Nat.lt_succ_self _⟩, v, n', e', Nat.le_refl _, Nat.lt_succ_self _⟩
  | _, _, .letS e e', π, κ, h, n, n', s, s' => by
    have h := (skipping_fits e h n n' s s').append
      (skipping_fits e' (π := .cons (b := .shared _) () π) (κ := .cons (b := .shared _) () κ) h
        (n + e.live κ) (n' + e.sites) s s')
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨h.up, h.within.mono (Nat.le_refl _) (by simp only [Tm.live]; omega) (Nat.le_refl _)
      (by simp only [Tm.sites]; omega)⟩
  | _, _, .letN e e', π, κ, h, n, n', s, s' => by
    refine skipping_fits e' (π := .cons (b := .code _) (sites e (skipping e κ 0) (numbered e 0) π) π)
      (κ := .cons (b := .code _) (Nat.blt 0 (e.live κ)) κ) (show CodeFits _ _ ∧ _ from ⟨fun t t' => ?_, h⟩) n n' s s'
    have hc := skipping_fits e h 0 0 t t'
    refine ⟨hc.up, fun x hx => ?_, fun hb => nil_of_no_mem fun x hx => ?_⟩
    · obtain ⟨⟨u, k, e, _⟩, v, k', e', _⟩ := hc.within x hx
      exact ⟨⟨u ++ [k], by rw [e, List.append_assoc]; rfl⟩, v ++ [k'], by rw [e', List.append_assoc]; rfl⟩
    · obtain ⟨⟨u, k, _, _, hk⟩, _⟩ := hc.within x hx
      rw [Nat.zero_add] at hk
      have : Nat.blt 0 (e.live κ) = true := Nat.ble_eq.mpr (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
      exact Bool.false_ne_true (hb.symm.trans this)

/-- **Leaving out the uses of code that make no choice keeps the order of all others.** -/
theorem skipping_increasing {a : Ty} (e : Tm [] a) : Increasing (sitesOf e (skipping e .nil 0)) :=
  (skipping_fits e (π := .nil) (κ := .nil) trivial 0 0 _ _).up

/-- **The generator's numbering follows the term**, at every level: no premise is left, and the correspondence is
one for the term. -/
theorem follows_skipping {a : Ty} (e : Tm [] a) (n : Nat) :
    FollowsBy (By (sitesOf e (skipping e .nil 0))) (Own.outputs a) (planned e (skipping e .nil 0) n) e n :=
  followsBy_sites e _ (skipping_increasing e).distinct n

/-! ## A demand that has no partner -/

/-- The partner of a path in a list, the first one. -/
def partner (l : Sites) (p : Supply) : Option Supply := match l.find? fun x => decide (x.1 = p) with
  | some x => some x.2
  | none => none

/-- **A map translated along a list of sites**; `none` when one of its decisions is at an identity without a
partner. -/
def moveMap (l : Sites) : DecisionMap → Option DecisionMap
  | [] => some []
  | (.prog p, d) :: D => match partner l p, moveMap l D with
    | some q, some E => some ((.prog q, d) :: E)
    | _, _ => none
  | (.arg _ _, _) :: _ => none

theorem partner_mem {l : Sites} {p q : Supply} (h : partner l p = some q) : (p, q) ∈ l := by
  unfold partner at h
  split at h
  · rename_i x hx
    cases h
    have := of_decide_eq_true (p := x.1 = p) (List.find?_some (p := fun x : Supply × Supply => decide (x.1 = p)) hx)
    exact this ▸ List.mem_of_find?_eq_some hx
  · cases h

theorem partner_of_mem {l : Sites} (hl : Distinct l) {x : Supply × Supply} (h : x ∈ l) :
    partner l x.1 = some x.2 := by
  unfold partner
  split
  · rename_i y hy
    have := of_decide_eq_true (p := y.1 = x.1) (List.find?_some (p := fun y : Supply × Supply => decide (y.1 = x.1)) hy)
    rw [eq_of_key Prod.fst hl.1 (List.mem_of_find?_eq_some hy) h this]
  · rename_i hn
    exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hn x h)

/-- What is translated corresponds. -/
theorem moveMap_maps {l : Sites} : ∀ {D E : DecisionMap}, TwoMap D → moveMap l D = some E → Maps (By l) D E
  | [], E, _, h => by cases h; exact .nil
  | (.prog p, d) :: D, E, hT, h => by
    obtain ⟨k, hk⟩ := hT _ List.mem_cons_self
    cases (show d = dec k from hk)
    unfold moveMap at h
    split at h
    · rename_i q E' hq hE
      cases h
      exact .cons ⟨_, partner_mem hq, rfl, rfl⟩ k (moveMap_maps (fun e he => hT e (List.mem_cons_of_mem _ he)) hE)
    · cases h
  | (.arg _ _, _) :: _, _, _, h => by cases h

/-- And what corresponds is what the translation returns: **the translation of a map, where there is one, is unique**. -/
theorem moveMap_of_maps {l : Sites} (hl : Distinct l) {D E : DecisionMap} (h : Maps (By l) D E) :
    moveMap l D = some E := by
  induction h with
  | nil => rfl
  | cons h k _ ih =>
    obtain ⟨x, hx, rfl, rfl⟩ := h
    unfold moveMap
    rw [partner_of_mem hl hx, ih]

/-- **No reached demand is without a partner**: every node of the generated search has a translated map. -/
theorem moveMap_reached {a : Ty} (e : Tm [] a) (p : Plan e) (h : Distinct (sitesOf e p)) {n d : Nat}
    {D : DecisionMap} (hD : D ∈ levels (planned e p n) d) :
    ∃ E ∈ levels (target e n) d, moveMap (sitesOf e p) D = some E := by
  obtain ⟨E, hE, hm⟩ := (followsBy_sites e p h n).node d hD
  exact ⟨E, hE, moveMap_of_maps h hm⟩

/-! ## Places -/

/-- The places of the first numbering's identities, for the sites of a list; a table that is written by hand can
be compared with it entry by entry. -/
def keepsPlaces {a : Ty} (e : Tm [] a) (l : Sites) (π : ID → Option Nat) : Bool :=
  l.all fun x => decide (π (.prog x.1) = placeOf e (.prog x.2))

theorem keepsPlaces_by {a : Ty} {e : Tm [] a} {l : Sites} {π : ID → Option Nat} (h : keepsPlaces e l π = true) :
    ∀ i j, By l i j → π i = placeOf e j := by
  rintro _ _ ⟨x, hx, rfl, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.followsBy_sites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms followsBy_sites
/-- info: 'Cleap.Trace.follows_skipping' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms follows_skipping
/-- info: 'Cleap.Trace.trP_moved' depends on axioms: [propext] -/
#guard_msgs in #print axioms trP_moved
/-- info: 'Cleap.Trace.sites_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sites_under
/-- info: 'Cleap.Trace.Increasing.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Increasing.keeps
/-- info: 'Cleap.Trace.moveMap_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms moveMap_reached
/-- info: 'Cleap.Trace.sitesOf' does not depend on any axioms -/
#guard_msgs in #print axioms sitesOf
/-- info: 'Cleap.Trace.moveMap' does not depend on any axioms -/
#guard_msgs in #print axioms moveMap

end Cleap.Trace
