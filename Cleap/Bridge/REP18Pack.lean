import Cleap.Bridge.REP5Basis
library_module bridge

/-!
# Cleap.Bridge.REP18Pack: a shared name and the result of an open piece as one pair (step REP18)

doc/TASK-LEAN-PARALLEL-501.md; doc/DESIGN.md D24, D33, Q22. The language is that of step C6. A piece `e` has one free
shared name `x`, and its environment is a closed program `d` for `x`, outside of the piece: `let x := d; let y := e; t`.
The client `t` may ask for `x` as well as for the result `y`, in any order.

* `pack d e`: the closed program `let x := d; let y := e; (x, y)`.
* `Tm.wk`: a program in a longer context. The new names are outermost, so nothing in the program is renumbered.
* **`opened_agree`, `packed_agree`**: the clients of `x` and `y` are the clients of the shared pair. Both programs have
  the same translation, name for name and number for number, and the same places. So the encoding keeps the sharing,
  the scope of the names, and the labels.
* **`fixed_iff`**: so for a fixed environment the tests of step REP5 decide all clients, when they are run on the
  pair: the bits of the result, **with those of `x` anywhere among them**.

The pair is shared. A client that runs the piece at each use has only one `x`, and a pair that is run at each use
makes a new one every time (`Cleap/Tests/REP18Open.lean`).
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## A program in a longer context -/

/-- The name in a context with more names outside. -/
def Var.wk (Δ : Ctx) : {Γ : Ctx} → {b : Bind} → Var Γ b → Var (Γ ++ Δ) b
  | _, _, .here => .here
  | _, _, .there x => .there (Var.wk Δ x)

/-- **The program in a context with more names outside.** -/
def Tm.wk (Δ : Ctx) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm (Γ ++ Δ) a
  | _, _, .lit b => .lit b
  | _, _, .choice i e₀ e₁ => .choice i (Tm.wk Δ e₀) (Tm.wk Δ e₁)
  | _, _, .ite c e₀ e₁ => .ite (Tm.wk Δ c) (Tm.wk Δ e₀) (Tm.wk Δ e₁)
  | _, _, .pair e₁ e₂ => .pair (Tm.wk Δ e₁) (Tm.wk Δ e₂)
  | _, _, .fst e => .fst (Tm.wk Δ e)
  | _, _, .snd e => .snd (Tm.wk Δ e)
  | _, _, .var x => .var (Var.wk Δ x)
  | _, _, .call x => .call (Var.wk Δ x)
  | _, _, .letS e e' => .letS (Tm.wk Δ e) (Tm.wk Δ e')
  | _, _, .letN e e' => .letN (Tm.wk Δ e) (Tm.wk Δ e')

/-- One row after another. -/
def _root_.Cleap.Trace.Row.app {F : Bind → Type} {Δ : Ctx} (σ : Row F Δ) : {Γ : Ctx} → Row F Γ → Row F (Γ ++ Δ)
  | _, .nil => σ
  | _, .cons v τ => .cons v (σ.app τ)

theorem get_wk {F : Bind → Type} {Δ : Ctx} (σ : Row F Δ) : ∀ {Γ : Ctx} {b : Bind} (τ : Row F Γ) (x : Var Γ b),
    (σ.app τ).get (Var.wk Δ x) = τ.get x
  | _, _, .cons _ _, .here => rfl
  | _, _, .cons _ τ, .there x => get_wk σ τ x

theorem wk_sites (Δ : Ctx) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a), (Tm.wk Δ t).sites = t.sites
  | _, _, .lit _ => rfl
  | _, _, .choice _ e₀ e₁ => by
    show (Tm.wk Δ e₀).sites + (Tm.wk Δ e₁).sites + 1 = _
    rw [wk_sites Δ e₀, wk_sites Δ e₁]; rfl
  | _, _, .ite c e₀ e₁ => by
    show (Tm.wk Δ c).sites + (Tm.wk Δ e₀).sites + (Tm.wk Δ e₁).sites = _
    rw [wk_sites Δ c, wk_sites Δ e₀, wk_sites Δ e₁]; rfl
  | _, _, .pair e₁ e₂ => by
    show (Tm.wk Δ e₁).sites + (Tm.wk Δ e₂).sites = _
    rw [wk_sites Δ e₁, wk_sites Δ e₂]; rfl
  | _, _, .fst e => wk_sites Δ e
  | _, _, .snd e => wk_sites Δ e
  | _, _, .var _ => rfl
  | _, _, .call _ => rfl
  | _, _, .letS e e' => by
    show (Tm.wk Δ e).sites + (Tm.wk Δ e').sites = _
    rw [wk_sites Δ e, wk_sites Δ e']; rfl
  | _, _, .letN _ e' => wk_sites Δ e'

/-- **The same target program**: every name stands for what it stood for, and every choice has its number. -/
theorem tr_wk (C : Runtime) (lvl : Nat) {Δ : Ctx} (σ : Row C.Name Δ) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a)
    (τ : Row C.Name Γ) (s : Supply) (n : Nat), tr C lvl (Tm.wk Δ t) (σ.app τ) s n = tr C lvl t τ s n
  | _, _, .lit _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, τ, s, n => by
    simp only [Tm.wk, tr, wk_sites, tr_wk C lvl σ e₀, tr_wk C lvl σ e₁]
  | _, _, .ite c e₀ e₁, τ, s, n => by
    simp only [Tm.wk, tr, wk_sites, tr_wk C lvl σ c, tr_wk C lvl σ e₀, tr_wk C lvl σ e₁]
  | _, _, .pair e₁ e₂, τ, s, n => by simp only [Tm.wk, tr, wk_sites, tr_wk C lvl σ e₁, tr_wk C lvl σ e₂]
  | _, _, .fst e, τ, s, n => by simp only [Tm.wk, tr, tr_wk C lvl σ e]
  | _, _, .snd e, τ, s, n => by simp only [Tm.wk, tr, tr_wk C lvl σ e]
  | _, _, .var x, τ, _, _ => get_wk σ τ x
  | _, _, .call x, τ, s, n => congrFun (get_wk σ τ x) (n :: s)
  | _, _, .letS e e', τ, s, n => by
    simp only [Tm.wk, tr, wk_sites, tr_wk C lvl σ e]
    exact tr_wk C lvl σ e' (.cons (b := .shared _) (tr C lvl e τ s n) τ) s _
  | _, _, .letN e e', τ, s, n => by
    simp only [Tm.wk, tr, tr_wk C lvl σ e]
    exact tr_wk C lvl σ e' (.cons (b := .code _) (fun s' => tr C lvl e τ s' 0) τ) s n

/-- **The same places.** -/
theorem place_wk {Δ : Ctx} (σ : Row PlaceName Δ) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ)
    (n k : Nat) (rest : List Nat), (Tm.wk Δ t).place (σ.app π) n k rest = t.place π n k rest
  | _, _, .lit _, _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, π, n, k, rest => by
    simp only [Tm.wk, Tm.place, wk_sites, place_wk σ e₀, place_wk σ e₁]
  | _, _, .ite c e₀ e₁, π, n, k, rest => by
    simp only [Tm.wk, Tm.place, wk_sites, place_wk σ c, place_wk σ e₀, place_wk σ e₁]
  | _, _, .pair e₁ e₂, π, n, k, rest => by
    simp only [Tm.wk, Tm.place, wk_sites, place_wk σ e₁, place_wk σ e₂]
  | _, _, .fst e, π, n, k, rest => by simp only [Tm.wk, Tm.place, place_wk σ e]
  | _, _, .snd e, π, n, k, rest => by simp only [Tm.wk, Tm.place, place_wk σ e]
  | _, _, .var _, _, _, _, _ => rfl
  | _, _, .call x, π, n, k, rest => by simp only [Tm.wk, Tm.place, get_wk σ π x]
  | _, _, .letS e e', π, n, k, rest => by
    have h := place_wk σ e' (.cons (b := .shared _) () π) (n + e.sites) k rest
    simp only [Tm.wk, Tm.place, wk_sites, place_wk σ e]
    exact congrArg _ h
  | _, _, .letN e e', π, n, k, rest => by
    simp only [Tm.wk, Tm.place, place_wk σ e]
    exact place_wk σ e' (.cons (b := .code _) (fun k rest => e.place π 0 k rest) π) n k rest

/-! ## Programs with one target program -/

/-- The reading of a run has the same outcome as itself: a run is never an error. -/
theorem like_refl {α : Type} {P : ID → Option Nat} {r : Res α} {w : Walk α} (h : Same P (Log P) r w) :
    LikeLog P P w w := by
  cases w with
  | ok v D ks => exact ⟨rfl, rfl, rfl⟩
  | need i => rfl
  | bad => cases r <;> exact h.elim

/-- Two closed programs with the same translation and the same places have the same runs. -/
theorem agree_of_target {b : Ty} {t t' : Tm [] b} (h : target t 0 = target t' 0)
    (hP : ∀ k rest, t.place .nil 0 k rest = t'.place .nil 0 k rest) : Agree t t' := fun ks => by
  have hP : ∀ i, placeOf t i = placeOf t' i := fun
    | .prog p => by
      unfold placeOf
      dsimp only
      cases p.reverse with
      | nil => rfl
      | cons k rest => exact hP k rest
    | .arg _ _ => rfl
  have h₁ := run_log t 0 ks
  have h₂ := run_log t' 0 ks
  refine (outcome_iff h₁ h₂).mpr ?_
  rw [← h]
  cases hw : whole b (target t 0) [] ks with
  | ok v D r =>
    refine ⟨rfl, rfl, List.map_congr_left fun e _ => ?_⟩
    show (placeOf t e.1, _) = (placeOf t' e.1, _)
    rw [hP]
  | need i => exact hP i
  | bad => rw [hw] at h₁; cases hr : run t ks <;> rw [hr] at h₁ <;> exact h₁.elim

/-! ## The pair -/

section Pack

variable {a b c : Ty}

/-- **The environment and the result as one closed program**: `let x := d; let y := e; (x, y)`. -/
def pack (d : Tm [] c) (e : Tm [.shared c] a) : Tm [] (.pair c a) :=
  .letS d (.letS e (.pair (.var (.there .here)) (.var .here)))

/-- A client of the two names, as a client of the pair: `let x := p.1; let y := p.2; t`. -/
def opened (t : Tm [.shared a, .shared c] b) : Tm [.shared (.pair c a)] b :=
  .letS (.fst (.var .here)) (.letS (.snd (.var (.there .here))) (Tm.wk [.shared (.pair c a)] t))

/-- A client of the pair, as a client of the two names: `let p := (x, y); t`. -/
def packed (t : Tm [.shared (.pair c a)] b) : Tm [.shared a, .shared c] b :=
  .letS (.pair (.var (.there .here)) (.var .here)) (Tm.wk [.shared a, .shared c] t)

/-- The first number of the client. -/
theorem pack_sites (d : Tm [] c) (e : Tm [.shared c] a) : 0 + (pack d e).sites = 0 + d.sites + e.sites :=
  (Nat.add_assoc 0 d.sites e.sites).symm

/-- A projection of an evaluated pair is the field, at every level. -/
theorem fst_mk (lvl : Nat) (x : L a) (y : L b) : fst.L lvl (Pair.L.mk x y) = x := by cases lvl <;> rfl
theorem snd_mk (lvl : Nat) (x : L a) (y : L b) : sndL lvl (Pair.L.mk x y) = y := by cases lvl <;> rfl

/-- Which names the client `t` sees in `opened t`: the fields, themselves. -/
theorem opened_tr (t : Tm [.shared a, .shared c] b) (lvl : Nat) (x : L c) (y : L a) (s : Supply) (n : Nat) :
    tr kics lvl (opened t) (.cons (b := .shared (.pair c a)) (show L (.pair c a) from Pair.L.mk x y) .nil) s n =
      tr kics lvl t (.cons (b := .shared a) y (.cons (b := .shared c) x .nil)) s n := by
  have h : ∀ (p : L (.pair c a)) (x' : L c) (y' : L a), x' = x → y' = y →
      tr kics lvl (Tm.wk [.shared (.pair c a)] t) (.cons (b := .shared a) y' (.cons (b := .shared c) x'
        (.cons (b := .shared (.pair c a)) p .nil))) s n =
      tr kics lvl t (.cons (b := .shared a) y (.cons (b := .shared c) x .nil)) s n := by
    intro p x' y' hx hy
    exact (tr_wk kics lvl (.cons (b := .shared (.pair c a)) p .nil) t (.cons (b := .shared a) y'
      (.cons (b := .shared c) x' .nil)) s n).trans (by rw [hx, hy])
  exact h _ _ _ (fst_mk lvl x y) (snd_mk lvl x y)

/-- The places of a shared binding: those of the value, and from its last number on those of the body. -/
theorem place_bound {Γ : Ctx} (e : Tm Γ a) (t : Tm (.shared a :: Γ) b) (π : Row PlaceName Γ) {n k : Nat}
    (rest : List Nat) (h : k < n + e.sites) : (Tm.letS e t).place π n k rest = e.place π n k rest := ite_eq_left h
theorem place_body {Γ : Ctx} (e : Tm Γ a) (t : Tm (.shared a :: Γ) b) (π : Row PlaceName Γ) {n k : Nat}
    (rest : List Nat) (h : ¬ k < n + e.sites) : (Tm.letS e t).place π n k rest =
      t.place (.cons (b := .shared a) () π) (n + e.sites) k rest := ite_eq_right h

/-- The places in the scope of the two names: those of the environment and the piece are the same for every
client, and for every client that is `t` under some names they are the places of `t`. -/
theorem place_two (d : Tm [] c) (e : Tm [.shared c] a) (t : Tm [.shared (.pair c a)] b)
    (t' : Tm [.shared a, .shared c] b)
    (h : ∀ n k rest, ¬ k < n → t.place (.cons (b := .shared (.pair c a)) () .nil) n k rest =
      t'.place (.cons (b := .shared a) () (.cons (b := .shared c) () .nil)) n k rest) (k : Nat) (rest : List Nat) :
    (Tm.letS (pack d e) t).place .nil 0 k rest = (Tm.letS d (.letS e t')).place .nil 0 k rest := by
  by_cases h₀ : k < 0 + d.sites
  · have h₁ : k < 0 + (pack d e).sites := by
      rw [pack_sites]; exact Nat.lt_of_lt_of_le h₀ (Nat.le_add_right ..)
    exact (place_bound _ _ _ rest h₁).trans ((place_bound _ _ _ rest h₀).trans (place_bound _ _ _ rest h₀).symm)
  · by_cases h₁ : k < 0 + d.sites + e.sites
    · have h₂ : k < 0 + (pack d e).sites := by rw [pack_sites]; exact h₁
      exact (place_bound _ _ _ rest h₂).trans (((place_body _ _ _ rest h₀).trans (place_bound _ _ _ rest h₁)).trans
        ((place_body _ _ _ rest h₀).trans (place_bound _ _ _ rest h₁)).symm)
    · have h₂ : ¬ k < 0 + (pack d e).sites := by rw [pack_sites]; exact h₁
      refine (place_body _ _ _ rest h₂).trans (Eq.trans ?_
        ((place_body _ _ _ rest h₀).trans (place_body _ _ _ rest h₁)).symm)
      rw [pack_sites]
      exact h _ _ _ h₁

/-- **Every client of the two names is a client of the shared pair.** -/
theorem opened_agree (d : Tm [] c) (e : Tm [.shared c] a) (t : Tm [.shared a, .shared c] b) :
    Agree (.letS (pack d e) (opened t)) (.letS d (.letS e t)) := by
  refine agree_of_target ?_ (place_two d e _ _ fun n k rest h => ?_)
  · refine (opened_tr t 0 _ _ _ (0 + (pack d e).sites)).trans ?_
    rw [pack_sites]
    rfl
  · exact ((place_body _ _ _ rest h).trans (place_body _ _ _ rest h)).trans
      (place_wk (.cons (b := .shared (.pair c a)) () .nil) t
        (.cons (b := .shared a) () (.cons (b := .shared c) () .nil)) n k rest)

/-- **Every client of the shared pair is a client of the two names.** -/
theorem packed_agree (d : Tm [] c) (e : Tm [.shared c] a) (t : Tm [.shared (.pair c a)] b) :
    Agree (.letS (pack d e) t) (.letS d (.letS e (packed t))) := by
  refine agree_of_target ?_ (place_two d e _ _ fun n k rest h => ?_)
  · show tr kics 0 t (.cons _ .nil) _ (0 + (pack d e).sites) = _
    rw [pack_sites]
    exact (tr_wk kics 0 (.cons (b := .shared a) _ (.cons (b := .shared c) _ .nil)) t
      (.cons (b := .shared (.pair c a)) _ .nil) _ _).symm
  · exact ((place_body _ _ _ rest h).trans
      (place_wk (.cons (b := .shared a) () (.cons (b := .shared c) () .nil)) t
        (.cons (b := .shared (.pair c a)) () .nil) n k rest)).symm

/-! ## The basis for a fixed environment -/

/-- **A fixed environment**: two pieces, each under its own `d`, agree for every client that shares the result and may
ask for `x` too, if and only if the pairs pass the tests of step REP5. These are finitely many (`tests`): one for each
order, without repetitions, of the bits of `x` and of the result. -/
theorem fixed_iff {d d' : Tm [] c} {e e' : Tm [.shared c] a} :
    (∀ t ∈ tests (.pair c a), Agree (.letS (pack d e) t.2) (.letS (pack d' e') t.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared a, .shared c] b), Agree (.letS d (.letS e t)) (.letS d' (.letS e' t)) := by
  constructor
  · exact fun h _ t => (opened_agree d e t).symm.trans (((tests_iff.mp h).1 (opened t)).trans (opened_agree d' e' t))
  · exact fun h t _ => (packed_agree d e t.2).trans ((h (packed t.2)).trans (packed_agree d' e' t.2).symm)

end Pack

/-! ## A bit in the scope of a bit -/

section Bits

variable {d : Tm [] .bit} {e e' : Tm [.shared .bit] .bit}

/-- The result alone. -/
def askY : Tm [.shared .bit, .shared .bit] .bit := .var .here
/-- **The shared name, then the result.** -/
def askXY : Tm [.shared .bit, .shared .bit] (.pair .bit .bit) := .pair (.var (.there .here)) (.var .here)
/-- **The result, then the shared name.** -/
def askYX : Tm [.shared .bit, .shared .bit] (.pair .bit .bit) := .pair (.var .here) (.var (.there .here))

/-- A client that ignores the result doesn't run the piece: it has the runs of the environment. -/
theorem ignored {a c : Ty} (d : Tm [] c) (e : Tm [.shared c] a) :
    Agree (.letS d (.letS e (.var (.there .here)))) d := fun ks => by
  have hB : Beside (Reg [] 0 (0 + d.sites)) [] [] [] [] := ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim⟩
  have hP : ∀ i, Reg [] 0 (0 + d.sites) i → placeOf (.letS d (.letS e (.var (.there .here)))) i = placeOf d i := by
    rintro _ ⟨q, k, rfl, hk, hk'⟩
    exact ((placeOf_placed (.letS d (.letS e (.var (.there .here))))).bound k hk hk' q).trans
      (placeOf_placed d k hk hk' q).symm
  refine (outcome_iff (run_log _ 0 ks) (run_log d 0 ks)).mpr ?_
  have h := (copy_local d 0 [] (D₀ := []) (E₀ := []) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ _ => rfl)).whole hB ks
  show LikeLog _ _ (Trace.whole c (copy d 0 []) [] ks) (Trace.whole c (copy d 0 []) [] ks)
  revert h
  cases Trace.whole c (copy d 0 []) [] ks with
  | ok v D r =>
    rintro ⟨_, _, l, rfl, _, _, hR⟩
    refine ⟨rfl, rfl, List.map_congr_left fun x hx => ?_⟩
    rw [List.append_nil] at hx
    show (placeOf _ x.1, _) = (placeOf _ x.1, _)
    rw [hP _ (hR x hx)]
  | need i => exact fun h => hP i h.2
  | bad => exact id

/-- The result, in the translation of the whole program. -/
def result {a c : Ty} (d : Tm [] c) (e : Tm [.shared c] a) : L a :=
  tr kics 0 e (.cons (b := .shared c) (copy d 0 []) .nil) [] (0 + d.sites)

theorem mk_congr {a b : Ty} {x x' : L a} {y y' : L b} (hx : x = x') (hy : y = y') :
    (show L (.pair a b) from Pair.L.mk x y) = Pair.L.mk x' y' := by rw [hx, hy]

/-- The projections and the two orders of the pair are clients of the two names. -/
theorem pack_fst (d : Tm [] .bit) (e : Tm [.shared .bit] .bit) : Agree (.letS (pack d e) (.fst thePair)) d := by
  have h : Agree (.letS (pack d e) (.fst thePair)) (.letS d (.letS e (.var (.there .here)))) :=
    agree_of_target (fst_mk (a := .bit) (b := .bit) 0 (copy d 0 []) (result d e)) (place_two d e _ _ fun _ _ _ _ => rfl)
  exact h.trans (ignored d e)
theorem pack_snd (d : Tm [] .bit) (e : Tm [.shared .bit] .bit) :
    Agree (.letS (pack d e) (.snd thePair)) (.letS d (.letS e askY)) :=
  agree_of_target (snd_mk (a := .bit) (b := .bit) 0 (copy d 0 []) (result d e)) (place_two d e _ _ fun _ _ _ _ => rfl)
theorem pack_forward (d : Tm [] .bit) (e : Tm [.shared .bit] .bit) :
    Agree (.letS (pack d e) forward) (.letS d (.letS e askXY)) :=
  agree_of_target (mk_congr (fst_mk (a := .bit) (b := .bit) 0 (copy d 0 []) (result d e))
    (snd_mk (a := .bit) (b := .bit) 0 (copy d 0 []) (result d e)))
    (place_two d e _ _ fun _ _ _ _ => rfl)
theorem pack_backward (d : Tm [] .bit) (e : Tm [.shared .bit] .bit) :
    Agree (.letS (pack d e) backward) (.letS d (.letS e askYX)) :=
  agree_of_target (mk_congr (snd_mk (a := .bit) (b := .bit) 0 (copy d 0 []) (result d e))
    (fst_mk (a := .bit) (b := .bit) 0 (copy d 0 []) (result d e)))
    (place_two d e _ _ fun _ _ _ _ => rfl)

/-- **Three tests for a bit in the scope of a bit, in a fixed environment**: the result alone, the shared name before
it, and after it. None of the three can be left out (`Cleap/Tests/REP18Open.lean`). -/
theorem fixed_bits_iff :
    (Agree (.letS d (.letS e askY)) (.letS d (.letS e' askY)) ∧
      Agree (.letS d (.letS e askXY)) (.letS d (.letS e' askXY)) ∧
      Agree (.letS d (.letS e askYX)) (.letS d (.letS e' askYX))) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared .bit] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  refine ⟨fun ⟨h, h', h''⟩ => fixed_iff.mp (tested_tests.mp (tested_bits.mpr ⟨?_, ?_, ?_, ?_⟩)),
    fun h => ⟨h _, h _, h _⟩⟩
  · exact (pack_fst d e).trans (pack_fst d e').symm
  · exact (pack_snd d e).trans (h.trans (pack_snd d e').symm)
  · exact (pack_forward d e).trans (h'.trans (pack_forward d e').symm)
  · exact (pack_backward d e).trans (h''.trans (pack_backward d e').symm)

end Bits

end Cleap.Trace.Obs
