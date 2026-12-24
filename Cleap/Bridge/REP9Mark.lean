import Cleap.Bridge.REP9Source
import Cleap.Bridge.REP5Basis
library_module bridge

/-!
# Cleap.Bridge.REP9Mark: a constructor test is a bit beside the fields (step REP9.1)

doc/TASK-LEAN-AFTER-476.md, REP9; doc/DESIGN.md D24, D33, Q22. The language with the constructor test
(`Cleap/Bridge/REP9Source.lean`) goes into the old one, C6's, if each pair gets a **mark**: `(e₁, e₂)` becomes
`(false, (e₁, e₂))`, at every pair of every type (`mark`). Then `seen e` is the first projection. It evaluates the outer
pair, finds a literal, and leaves the inner pair, with both fields, alone.

* **`mark_sim`**: the evaluator of the extended language and C6's evaluator on the marked program go step by step. They
  wait at the same place, take the same alternatives, write the same events. Their heaps differ: the marked program has a
  cell for each mark and for each inner pair, and makes cells for the fields only when the inner pair is evaluated.
* **`run_mark`**: so the two runs have the same outcome, up to the marks in the value.

The relation between the heaps gives each cell of the marked program a role (`Role`), and each cell of the extended one
the way to it (`Loc`). The two are one to one where a cell has been made on both sides.
-/

namespace Cleap.Trace.Seen

/-! ## Marked programs -/

/-- A type with a bit beside the fields of each pair. -/
def _root_.Cleap.Trace.Ty.mark : Ty → Ty
  | .bit => .bit
  | .pair a b => .pair .bit (.pair a.mark b.mark)

def _root_.Cleap.Trace.Bind.mark : Bind → Bind
  | .shared a => .shared a.mark
  | .code a => .code a.mark

abbrev markCtx : Ctx → Ctx
  | [] => []
  | b :: Γ => b.mark :: markCtx Γ

def markVar : {Γ : Ctx} → {b : Bind} → Var Γ b → Var (markCtx Γ) b.mark
  | _, _, .here => .here
  | _, _, .there x => .there (markVar x)

/-- **The marked program**: a pair gets the bit `false` in front, and `seen` returns that bit. -/
def mark : {Γ : Ctx} → {a : Ty} → STm Γ a → Tm (markCtx Γ) a.mark
  | _, _, .lit b => .lit b
  | _, _, .choice i e₀ e₁ => .choice i (mark e₀) (mark e₁)
  | _, _, .ite c e₀ e₁ => .ite (mark c) (mark e₀) (mark e₁)
  | _, _, .pair e₁ e₂ => .pair (.lit false) (.pair (mark e₁) (mark e₂))
  | _, _, .fst e => .fst (.snd (mark e))
  | _, _, .snd e => .snd (.snd (mark e))
  | _, _, .seen e => .fst (mark e)
  | _, _, .var x => .var (markVar x)
  | _, _, .call x => .call (markVar x)
  | _, _, .letS e e' => .letS (mark e) (mark e')
  | _, _, .letN e e' => .letN (mark e) (mark e')

/-- A value with its marks. -/
def markVal : (a : Ty) → Val a → Val a.mark
  | .bit, b => b
  | .pair a b, (v, w) => (false, (markVal a v, markVal b w))

theorem markVal_inj : ∀ {a : Ty} {v w : Val a}, markVal a v = markVal a w → v = w
  | .bit, _, _, h => h
  | .pair _ _, (_, _), (_, _), h => by
    have h := (Prod.mk.inj h).2
    rw [markVal_inj (Prod.mk.inj h).1, markVal_inj (Prod.mk.inj h).2]

/-! ## The relation of the heaps -/

/-- What a cell of the marked program is: the cell `p` of the extended one; a mark; or the inner pair whose fields are
the cells `p` and `p + 1` of the extended one. -/
inductive Role : Type where
  | cell (p : Nat)
  | flag
  | inner (p : Nat)

/-- Where a cell of the extended program is in the marked one: at `k`, or the first or second field of the inner pair at
`q`, once that has been evaluated. -/
inductive Loc : Type where
  | here (k : Nat)
  | left (q : Nat)
  | right (q : Nat)

/-- `R'` has the entries of `R`, and perhaps more. -/
def Le {α : Type} (R R' : List α) : Prop := ∀ (i : Nat) (r : α), R[i]? = some r → R'[i]? = some r

theorem Le.refl {α : Type} (R : List α) : Le R R := fun _ _ h => h
theorem Le.trans {α : Type} {R R' R'' : List α} (h : Le R R') (h' : Le R' R'') : Le R R'' :=
  fun i r hi => h' i r (h i r hi)

theorem lt_of_some {α : Type} {R : List α} {i : Nat} {r : α} (h : R[i]? = some r) : i < R.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem Le.app {α : Type} (R l : List α) : Le R (R ++ l) := fun _ _ h => by
  rw [List.getElem?_append_left (lt_of_some h)]; exact h

theorem scellAt_eq : ∀ (h : List SCell) (p : Nat), scellAt h p = h[p]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: h, p + 1 => scellAt_eq h p

theorem cellAt_eq : ∀ (h : List Cell) (p : Nat), cellAt h p = h[p]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: h, p + 1 => cellAt_eq h p

/-- The environments, name by name. -/
inductive EnvRel (R : List Role) : {Γ : Ctx} → SEnv Γ → Env (markCtx Γ) → Prop
  | nil : EnvRel R .nil .nil
  | cell {Γ : Ctx} {a : Ty} {p k : Nat} {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (hk : R[k]? = some (.cell p))
      (h : EnvRel R ρ ρ') : EnvRel R (.cell (a := a) p ρ) (.cell (a := a.mark) k ρ')
  | code {Γ : Ctx} {a : Ty} {e : STm Γ a} {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (h : EnvRel R ρ ρ') :
      EnvRel R (.code e ρ) (.code (mark e) ρ')

/-- Suspended programs. -/
inductive SuspRel (R : List Role) : SSusp → Susp → Prop
  | mk {Γ : Ctx} {a : Ty} (e : STm Γ a) {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (h : EnvRel R ρ ρ') :
      SuspRel R ⟨e, ρ⟩ ⟨mark e, ρ'⟩

/-- Constructors: a pair of cells `p` and `p + 1` is a mark beside the inner pair for them. -/
inductive WhnfRel (R : List Role) : Whnf → Whnf → Prop
  | lit (b : Bool) : WhnfRel R (.lit b) (.lit b)
  | pair {p c q : Nat} (hc : R[c]? = some .flag) (hq : R[q]? = some (.inner p)) :
      WhnfRel R (.pair p (p + 1)) (.pair c q)

inductive CellRel (R : List Role) : SCell → Cell → Prop
  | todo {c : SSusp} {c' : Susp} (h : SuspRel R c c') : CellRel R (.todo c) (.todo c')
  | done {w w' : Whnf} (h : WhnfRel R w w') : CellRel R (.done w) (.done w')

/-- The way to the cell `p` leads to `k`. -/
inductive Claim (R : List Role) (W : List Loc) (K : List Cell) (k p : Nat) : Prop
  | here (h : W[p]? = some (.here k))
  | left {q j m : Nat} (h : W[p]? = some (.left q)) (hq : R[q]? = some (.inner m))
      (hK : K[q]? = some (.done (.pair k j)))
  | right {q j m : Nat} (h : W[p]? = some (.right q)) (hq : R[q]? = some (.inner m))
      (hK : K[q]? = some (.done (.pair j k)))

/-- What the cell `k` of the marked program holds, by its role. -/
inductive Good (R : List Role) (W : List Loc) (H : List SCell) (K : List Cell) (k : Nat) : Role → Prop
  | cell {p : Nat} {c : SCell} {c' : Cell} (hp : Claim R W K k p) (h : H[p]? = some c) (h' : K[k]? = some c')
      (hc : CellRel R c c') : Good R W H K k (.cell p)
  | flagTodo {Γ : Ctx} {ρ : Env Γ} (h : K[k]? = some (.todo ⟨.lit false, ρ⟩)) : Good R W H K k .flag
  | flagDone (h : K[k]? = some (.done (.lit false))) : Good R W H K k .flag
  | innerTodo {p : Nat} (hl : W[p]? = some (.left k)) (hr : W[p + 1]? = some (.right k)) {Γ : Ctx} {a b : Ty}
      {e₁ : STm Γ a} {e₂ : STm Γ b} {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (hρ : EnvRel R ρ ρ')
      (h₁ : H[p]? = some (.todo ⟨e₁, ρ⟩)) (h₂ : H[p + 1]? = some (.todo ⟨e₂, ρ⟩))
      (h : K[k]? = some (.todo ⟨.pair (mark e₁) (mark e₂), ρ'⟩)) : Good R W H K k (.inner p)
  | innerDone {p j j' : Nat} (hl : W[p]? = some (.left k)) (hr : W[p + 1]? = some (.right k))
      (h₁ : R[j]? = some (.cell p)) (h₂ : R[j']? = some (.cell (p + 1)))
      (h : K[k]? = some (.done (.pair j j'))) : Good R W H K k (.inner p)

/-- **The two states go together**: the same alternatives left, the same events, and heaps related role by role. -/
structure Meets (R : List Role) (W : List Loc) (st : SState) (st' : State) : Prop where
  input : st.input = st'.input
  log : st.log = st'.log
  ways : W.length = st.heap.length
  roles : R.length = st'.heap.length
  good : ∀ k r, R[k]? = some r → Good R W st.heap st'.heap k r

section Mono

variable {R R' : List Role} {W W' : List Loc}

theorem EnvRel.mono (hR : Le R R') {Γ : Ctx} {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (h : EnvRel R ρ ρ') :
    EnvRel R' ρ ρ' := by
  induction h with
  | nil => exact .nil
  | cell hk _ ih => exact .cell (hR _ _ hk) ih
  | code _ ih => exact .code ih

theorem SuspRel.mono (hR : Le R R') {c : SSusp} {c' : Susp} : SuspRel R c c' → SuspRel R' c c'
  | .mk e h => .mk e (h.mono hR)

theorem WhnfRel.mono (hR : Le R R') {w w' : Whnf} : WhnfRel R w w' → WhnfRel R' w w'
  | .lit b => .lit b
  | .pair hc hq => .pair (hR _ _ hc) (hR _ _ hq)

theorem CellRel.mono (hR : Le R R') {c : SCell} {c' : Cell} : CellRel R c c' → CellRel R' c c'
  | .todo h => .todo (h.mono hR)
  | .done h => .done (h.mono hR)

theorem Claim.mono (hR : Le R R') (hW : Le W W') {K K' : List Cell} {k p : Nat}
    (hK : ∀ (q m : Nat), R[q]? = some (Role.inner m) → ∀ w : Whnf, K[q]? = some (Cell.done w) → K'[q]? = some (Cell.done w)) :
    Claim R W K k p → Claim R' W' K' k p
  | .here h => .here (hW _ _ h)
  | .left h hq h' => .left (hW _ _ h) (hR _ _ hq) (hK _ _ hq _ h')
  | .right h hq h' => .right (hW _ _ h) (hR _ _ hq) (hK _ _ hq _ h')

/-- More roles and more cells change nothing for the old ones. -/
theorem Good.mono (hR : Le R R') (hW : Le W W') {H H' : List SCell} {K K' : List Cell} (hH : Le H H')
    (hK : Le K K') {k : Nat} {r : Role} : Good R W H K k r → Good R' W' H' K' k r
  | .cell hp h h' hc => .cell (hp.mono hR hW fun q _ _ w h => hK q (Cell.done w) h) (hH _ _ h) (hK _ _ h') (hc.mono hR)
  | .flagTodo h => .flagTodo (hK _ _ h)
  | .flagDone h => .flagDone (hK _ _ h)
  | .innerTodo hl hr hρ h₁ h₂ h =>
    .innerTodo (hW _ _ hl) (hW _ _ hr) (hρ.mono hR) (hH _ _ h₁) (hH _ _ h₂) (hK _ _ h)
  | .innerDone hl hr h₁ h₂ h => .innerDone (hW _ _ hl) (hW _ _ hr) (hR _ _ h₁) (hR _ _ h₂) (hK _ _ h)

/-- **A cell has one place in the marked program.** -/
theorem Claim.one {K : List Cell} {k k' p : Nat} (h : Claim R W K k p) (h' : Claim R W K k' p) : k = k' := by
  cases h with
  | here h => cases h' with
    | here h' => rw [h] at h'; cases h'; rfl
    | left h' => rw [h] at h'; cases h'
    | right h' => rw [h] at h'; cases h'
  | left h _ hK => cases h' with
    | here h' => rw [h] at h'; cases h'
    | left h' _ hK' => rw [h] at h'; cases h'; rw [hK] at hK'; cases hK'; rfl
    | right h' => rw [h] at h'; cases h'
  | right h _ hK => cases h' with
    | here h' => rw [h] at h'; cases h'
    | left h' => rw [h] at h'; cases h'
    | right h' _ hK' => rw [h] at h'; cases h'; rw [hK] at hK'; cases hK'; rfl

end Mono

theorem getElem?_new {α : Type} (l : List α) (x : α) (m : List α) : (l ++ x :: m)[l.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem getElem?_new₁ {α : Type} (l : List α) (x y : α) (m : List α) :
    (l ++ x :: y :: m)[l.length + 1]? = some y := by
  rw [List.getElem?_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left]; rfl

theorem getElem?_push {α : Type} {l m : List α} {i : Nat} {r : α} (h : (l ++ m)[i]? = some r) :
    l[i]? = some r ∨ ∃ j, i = l.length + j ∧ m[j]? = some r := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_append_left hi] at h; exact .inl h
  · rw [List.getElem?_append_right hi] at h; exact .inr ⟨_, (Nat.add_sub_of_le hi).symm, h⟩

section Steps

variable {R : List Role} {W : List Loc} {st : SState} {st' : State}

/-- A shared binding: one cell on each side. -/
theorem Meets.push (h : Meets R W st st') {c : SSusp} {c' : Susp} (hc : SuspRel R c c') :
    Meets (R ++ [.cell st.heap.length]) (W ++ [.here st'.heap.length]) (st.push c) (st'.push c') := by
  refine ⟨h.input, h.log, ?_, ?_, fun k r hk => ?_⟩
  · show _ = (st.heap ++ _).length
    rw [List.length_append, List.length_append, h.ways]; rfl
  · show _ = (st'.heap ++ _).length
    rw [List.length_append, List.length_append, h.roles]; rfl
  · rcases getElem?_push hk with hk | ⟨j, rfl, hj⟩
    · exact (h.good k r hk).mono (.app _ _) (.app _ _) (.app _ _) (.app _ _)
    · cases j with
      | succ j => cases hj
      | zero =>
        cases hj
        rw [Nat.add_zero, h.roles]
        refine .cell (.here ?_) (getElem?_new ..) (getElem?_new ..) (.todo (hc.mono (.app _ _)))
        rw [← h.ways]
        exact getElem?_new ..

/-- A pair: two fields on one side, the mark and the inner pair on the other. -/
theorem Meets.pair (h : Meets R W st st') {Γ : Ctx} {a b : Ty} (e₁ : STm Γ a) (e₂ : STm Γ b) {ρ : SEnv Γ}
    {ρ' : Env (markCtx Γ)} (hρ : EnvRel R ρ ρ') :
    Meets (R ++ [.flag, .inner st.heap.length]) (W ++ [.left (st'.heap.length + 1), .right (st'.heap.length + 1)])
      ((st.push ⟨e₁, ρ⟩).push ⟨e₂, ρ⟩)
      ((st'.push ⟨.lit false, ρ'⟩).push ⟨.pair (mark e₁) (mark e₂), ρ'⟩) := by
  have eH : ((st.push ⟨e₁, ρ⟩).push ⟨e₂, ρ⟩).heap = st.heap ++ [.todo ⟨e₁, ρ⟩, .todo ⟨e₂, ρ⟩] :=
    List.append_assoc ..
  have eK : ((st'.push ⟨.lit false, ρ'⟩).push ⟨.pair (mark e₁) (mark e₂), ρ'⟩).heap =
      st'.heap ++ [.todo ⟨.lit false, ρ'⟩, .todo ⟨.pair (mark e₁) (mark e₂), ρ'⟩] := List.append_assoc ..
  refine ⟨h.input, h.log, ?_, ?_, fun k r hk => ?_⟩
  · rw [eH, List.length_append, List.length_append, h.ways]; rfl
  · rw [eK, List.length_append, List.length_append, h.roles]; rfl
  · rw [eH, eK]
    rcases getElem?_push hk with hk | ⟨j, rfl, hj⟩
    · exact (h.good k r hk).mono (.app _ _) (.app _ _) (.app _ _) (.app _ _)
    · match j, hj with
      | 0, hj =>
        cases hj
        rw [Nat.add_zero, h.roles]
        exact .flagTodo (getElem?_new ..)
      | 1, hj =>
        cases hj
        rw [h.roles]
        refine .innerTodo ?_ ?_ (hρ.mono (.app _ _)) (getElem?_new ..) (getElem?_new₁ ..) (getElem?_new₁ ..)
        · rw [← h.ways]; exact getElem?_new ..
        · rw [← h.ways]; exact getElem?_new₁ ..

theorem set_self {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) (y : α) :
    (l.set i y)[i]? = some y := List.getElem?_set_self (lt_of_some h)

theorem set_ne {α : Type} {l : List α} {i j : Nat} (h : j ≠ i) (y : α) : (l.set i y)[j]? = l[j]? :=
  List.getElem?_set_ne fun e => h e.symm

/-- A result kept, on both sides. -/
theorem Meets.put (h : Meets R W st st') {k p : Nat} (hk : R[k]? = some (.cell p)) {w w' : Whnf}
    (hw : WhnfRel R w w') : Meets R W (st.put p w) (st'.put k w') := by
  refine ⟨h.input, h.log, ?_, ?_, fun j r hj => ?_⟩
  · exact h.ways.trans (List.length_set ..).symm
  · exact h.roles.trans (List.length_set ..).symm
  have G := h.good k _ hk
  cases G with
  | cell hp hH hK _ =>
    have inn : ∀ (q m : Nat), R[q]? = some (Role.inner m) → q ≠ k := fun q m hq e => by rw [e, hk] at hq; cases hq
    have claim : ∀ {j m}, Claim R W st'.heap j m → Claim R W (st'.heap.set k (.done w')) j m := fun c =>
      c.mono (.refl _) (.refl _) fun q m hq w h => by rw [set_ne (inn q m hq)]; exact h
    by_cases hjk : j = k
    · subst hjk
      cases hk.symm.trans hj
      exact .cell (claim hp) (set_self hH _) (set_self hK _) (.done hw)
    · cases h.good j r hj with
      | @cell p' _ _ hp' h₁ h₂ hc =>
        have : p' ≠ p := fun e => hjk (by subst e; exact hp'.one hp)
        refine .cell (claim hp') ?_ ?_ hc
        · exact (set_ne this _).trans h₁
        · exact (set_ne hjk _).trans h₂
      | flagTodo h => exact .flagTodo ((set_ne hjk _).trans h)
      | flagDone h => exact .flagDone ((set_ne hjk _).trans h)
      | @innerTodo p' hl hr _ _ _ _ _ _ _ hρ h₁ h₂ h =>
        have no : ∀ l : Loc, W[p]? = some l → l ≠ .left j ∧ l ≠ .right j := by
          intro l hl
          cases hp with
          | here h' => rw [h'] at hl; cases hl; exact ⟨nofun, nofun⟩
          | left h' _ hK' =>
            rw [h'] at hl; cases hl
            exact ⟨fun e => (by cases e; rw [h] at hK'; cases hK'), nofun⟩
          | right h' _ hK' =>
            rw [h'] at hl; cases hl
            exact ⟨nofun, fun e => by cases e; rw [h] at hK'; cases hK'⟩
        have n₁ : p' ≠ p := fun e => (no _ (e ▸ hl)).1 rfl
        have n₂ : p' + 1 ≠ p := fun e => (no _ (e ▸ hr)).2 rfl
        exact .innerTodo hl hr hρ ((set_ne n₁ _).trans h₁) ((set_ne n₂ _).trans h₂) ((set_ne hjk _).trans h)
      | innerDone hl hr h₁ h₂ h => exact .innerDone hl hr h₁ h₂ ((set_ne hjk _).trans h)

/-- The mark is evaluated: only the marked program sees that. -/
theorem Meets.flag (h : Meets R W st st') {k : Nat} (hk : R[k]? = some .flag) :
    Meets R W st (st'.put k (.lit false)) := by
  refine ⟨h.input, h.log, h.ways, h.roles.trans (List.length_set ..).symm, fun j r hj => ?_⟩
  have inn : ∀ (q m : Nat), R[q]? = some (Role.inner m) → q ≠ k := fun q m hq e => by rw [e, hk] at hq; cases hq
  by_cases hjk : j = k
  · subst hjk
    cases hk.symm.trans hj
    have : ∃ c, st'.heap[j]? = some c := by cases h.good j _ hk <;> exact ⟨_, by assumption⟩
    obtain ⟨c, hc⟩ := this
    exact .flagDone (set_self hc _)
  · cases h.good j r hj with
    | cell hp' h₁ h₂ hc =>
      exact .cell (hp'.mono (.refl _) (.refl _) fun q m hq w h => (set_ne (inn q m hq) _).trans h) h₁
        ((set_ne hjk _).trans h₂) hc
    | flagTodo h => exact .flagTodo ((set_ne hjk _).trans h)
    | flagDone h => exact .flagDone ((set_ne hjk _).trans h)
    | innerTodo hl hr hρ h₁ h₂ h => exact .innerTodo hl hr hρ h₁ h₂ ((set_ne hjk _).trans h)
    | innerDone hl hr h₁ h₂ h => exact .innerDone hl hr h₁ h₂ ((set_ne hjk _).trans h)

/-- The inner pair is evaluated: the marked program gets its cells for the fields. -/
theorem Meets.inner (h : Meets R W st st') {q p : Nat} (hq : R[q]? = some (.inner p)) {Γ : Ctx} {a b : Ty}
    {e₁ : STm Γ a} {e₂ : STm Γ b} {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (hρ : EnvRel R ρ ρ')
    (hl : W[p]? = some (.left q)) (hr : W[p + 1]? = some (.right q))
    (h₁ : st.heap[p]? = some (.todo ⟨e₁, ρ⟩)) (h₂ : st.heap[p + 1]? = some (.todo ⟨e₂, ρ⟩))
    (hK : st'.heap[q]? = some (.todo ⟨.pair (mark e₁) (mark e₂), ρ'⟩)) :
    Meets (R ++ [.cell p, .cell (p + 1)]) W st
      (((st'.push ⟨mark e₁, ρ'⟩).push ⟨mark e₂, ρ'⟩).put q (.pair st'.heap.length (st'.heap.length + 1))) := by
  have eK : ((st'.push ⟨mark e₁, ρ'⟩).push ⟨mark e₂, ρ'⟩).heap =
      st'.heap ++ [.todo ⟨mark e₁, ρ'⟩, .todo ⟨mark e₂, ρ'⟩] := List.append_assoc ..
  have hR : Le R (R ++ [.cell p, .cell (p + 1)]) := .app _ _
  have hql : q < st'.heap.length := lt_of_some hK
  show Meets _ _ _ ⟨List.set _ q _, _, _⟩
  rw [eK]
  have old : ∀ j : Nat, j ≠ q → ∀ c, st'.heap[j]? = some c → ((st'.heap ++ [Cell.todo ⟨mark e₁, ρ'⟩, Cell.todo ⟨mark e₂, ρ'⟩]).set q
      (Cell.done (.pair st'.heap.length (st'.heap.length + 1))))[j]? = some c := fun j hj c hc =>
    (set_ne hj _).trans (Le.app _ _ _ _ hc)
  have new : ((st'.heap ++ [Cell.todo ⟨mark e₁, ρ'⟩, Cell.todo ⟨mark e₂, ρ'⟩]).set q
      (Cell.done (.pair st'.heap.length (st'.heap.length + 1))))[q]? =
        some (Cell.done (.pair st'.heap.length (st'.heap.length + 1))) := set_self (Le.app _ _ _ _ hK) _
  refine ⟨h.input, h.log, h.ways, ?_, fun j r hj => ?_⟩
  · rw [List.length_set, List.length_append, List.length_append, h.roles]; rfl
  · rcases getElem?_push hj with hj | ⟨i, rfl, hi⟩
    · by_cases hjq : j = q
      · subst hjq
        cases hq.symm.trans hj
        refine .innerDone hl hr ?_ ?_ new
        · rw [← h.roles]; exact getElem?_new ..
        · rw [← h.roles]; exact getElem?_new₁ ..
      · cases h.good j r hj with
        | cell hp' h₁ h₂ hc =>
          refine .cell (hp'.mono hR (.refl _) fun i m _ w h => ?_) h₁ (old j hjq _ h₂) (hc.mono hR)
          exact old i (fun e => by rw [e, hK] at h; cases h) _ h
        | flagTodo h => exact .flagTodo (old j hjq _ h)
        | flagDone h => exact .flagDone (old j hjq _ h)
        | innerTodo hl hr hρ h₁ h₂ h => exact .innerTodo hl hr (hρ.mono hR) h₁ h₂ (old j hjq _ h)
        | innerDone hl hr h₁ h₂ h => exact .innerDone hl hr (hR _ _ h₁) (hR _ _ h₂) (old j hjq _ h)
    · match i, hi with
      | 0, hi =>
        cases hi
        rw [Nat.add_zero, h.roles]
        exact .cell (.left hl (hR _ _ hq) new) h₁
          ((set_ne (Nat.ne_of_gt hql) _).trans (getElem?_new ..)) (.todo (.mk e₁ (hρ.mono hR)))
      | 1, hi =>
        cases hi
        rw [h.roles]
        exact .cell (.right hr (hR _ _ hq) new) h₂
          ((set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hql)) _).trans (getElem?_new₁ ..)) (.todo (.mk e₂ (hρ.mono hR)))

end Steps

/-! ## Step by step -/

/-- The two results go together, unless the marked program is out of fuel. -/
def Along {α β : Type} (Q : α → SState → β → State → Prop) : SRes α → Res β → Prop
  | _, .stuck => True
  | .ok x s, .ok y s' => Q x s y s'
  | .need i, .need j => i = j
  | _, _ => False

theorem Along.bind {α β γ δ : Type} {Q : α → SState → β → State → Prop} {Q' : γ → SState → δ → State → Prop}
    {r : SRes α} {r' : Res β} {f : α → SState → SRes γ} {f' : β → State → Res δ} (h : Along Q r r')
    (hf : ∀ x s y s', Q x s y s' → Along Q' (f x s) (f' y s')) : Along Q' (r.bind f) (r'.bind f') := by
  cases r <;> cases r' <;> first | exact trivial | exact h.elim | exact h | exact hf _ _ _ _ h

theorem Along.after {α β γ : Type} {Q : α → SState → β → State → Prop} {Q' : α → SState → γ → State → Prop}
    {r : SRes α} {r' : Res β} {g : β → γ} (h : Along Q r r') (hQ : ∀ x s y s', Q x s y s' → Q' x s (g y) s') :
    Along Q' r (r'.bind fun y s => .ok (g y) s) := by
  cases r <;> cases r' <;> first | exact trivial | exact h.elim | exact h | exact hQ _ _ _ _ h

/-- After a step: more roles, more ways, and the states go together again. -/
def Post (R : List Role) {α β : Type} (V : List Role → α → β → Prop) (x : α) (s : SState) (y : β) (s' : State) :
    Prop := ∃ R₁ W₁, Le R R₁ ∧ Meets R₁ W₁ s s' ∧ V R₁ x y

theorem Along.imp {α β : Type} {Q Q' : α → SState → β → State → Prop} {r : SRes α} {r' : Res β} (h : Along Q r r')
    (hQ : ∀ x s y s', Q x s y s' → Q' x s y s') : Along Q' r r' := by
  cases r <;> cases r' <;> first | exact trivial | exact h.elim | exact h | exact hQ _ _ _ _ h

theorem Along.le {R R' : List Role} (hR : Le R R') {α β : Type} {V : List Role → α → β → Prop} {r : SRes α}
    {r' : Res β} (h : Along (Post R' V) r r') : Along (Post R V) r r' :=
  h.imp fun _ _ _ _ ⟨R₁, W₁, h₁, h₂⟩ => ⟨R₁, W₁, hR.trans h₁, h₂⟩

/-- The statement for the fuel `f` of the marked program, and any fuel from `f` on of the other. -/
def StepAt (f : Nat) : Prop := ∀ g : Nat, f ≤ g → ∀ {Γ : Ctx} {a : Ty} (e : STm Γ a) {ρ : SEnv Γ}
  {ρ' : Env (markCtx Γ)} {R : List Role} {W : List Loc} {st : SState} {st' : State}, EnvRel R ρ ρ' →
  Meets R W st st' → Along (Post R WhnfRel) (seval g e ρ st) (eval f (mark e) ρ' st')

section Force

variable {f g : Nat} {R : List Role} {W : List Loc} {st : SState} {st' : State}

theorem Meets.forceCell (IH : StepAt f) (hfg : f ≤ g) (h : Meets R W st st') {k p : Nat}
    (hk : R[k]? = some (.cell p)) : Along (Post R WhnfRel) (sforce g p st) (force f k st') := by
  unfold sforce force sforceWith forceWith
  rw [scellAt_eq, cellAt_eq]
  cases h.good k _ hk with
  | cell hp hH hK hc =>
    rw [hH, hK]
    cases hc with
    | done hw => exact ⟨R, W, .refl _, h, hw⟩
    | todo hc =>
      cases hc with
      | mk e hρ =>
        exact (IH _ hfg e hρ h).bind fun w s w' s' ⟨R₁, W₁, hR, h₁, hw⟩ =>
          ⟨R₁, W₁, hR, h₁.put (hR _ _ hk) hw, hw⟩

theorem Meets.forceFlag (h : Meets R W st st') {k : Nat} (hk : R[k]? = some .flag) :
    Along (Post R WhnfRel) (.ok (.lit false) st) (force f k st') := by
  unfold Trace.force forceWith
  rw [cellAt_eq]
  cases h.good k _ hk with
  | flagDone hK => rw [hK]; exact ⟨R, W, .refl _, h, .lit _⟩
  | flagTodo hK =>
    rw [hK]
    cases f with
    | zero => exact trivial
    | succ f => exact ⟨R, W, .refl _, h.flag hk, .lit _⟩

theorem Meets.forceInner (h : Meets R W st st') {q p : Nat} (hq : R[q]? = some (.inner p)) (x : Whnf) :
    Along (Post R fun R _ w => ∃ j j', w = .pair j j' ∧ R[j]? = some (.cell p) ∧ R[j']? = some (.cell (p + 1)))
      (.ok x st) (force f q st') := by
  unfold Trace.force forceWith
  rw [cellAt_eq]
  cases h.good q _ hq with
  | innerDone _ _ h₁ h₂ hK => rw [hK]; exact ⟨R, W, .refl _, h, _, _, rfl, h₁, h₂⟩
  | innerTodo hl hr hρ h₁ h₂ hK =>
    rw [hK]
    cases f with
    | zero => exact trivial
    | succ f =>
      refine ⟨_, W, .app _ _, h.inner hq hρ hl hr h₁ h₂ hK, _, _, rfl, ?_, ?_⟩
      · rw [← h.roles]; exact getElem?_new ..
      · rw [← h.roles]; exact getElem?_new₁ ..

end Force

theorem EnvRel.cellOf {R : List Role} {Γ : Ctx} {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (h : EnvRel R ρ ρ') {a : Ty}
    (x : Var Γ (.shared a)) : R[ρ'.cellOf (markVar x)]? = some (.cell (ρ.cellOf x)) := by
  induction h with
  | nil => cases x
  | cell hk _ ih => cases x with
    | here => exact hk
    | there x => exact ih x
  | code _ ih => cases x with
    | there x => exact ih x

theorem EnvRel.codeOf {R : List Role} {Γ : Ctx} {ρ : SEnv Γ} {ρ' : Env (markCtx Γ)} (h : EnvRel R ρ ρ') {a : Ty}
    (x : Var Γ (.code a)) : SuspRel R (ρ.codeOf x) (ρ'.codeOf (markVar x)) := by
  induction h with
  | nil => cases x
  | cell _ _ ih => cases x with
    | there x => exact ih x
  | code h ih => cases x with
    | here => exact .mk _ h
    | there x => exact ih x

theorem Along.stuckRight {α β : Type} {Q : α → SState → β → State → Prop} {r : SRes α} :
    Along Q r (.stuck : Res β) := by cases r <;> trivial

theorem Along.stuckBind {α β γ : Type} {Q : α → SState → β → State → Prop} {r : SRes α} (f : γ → State → Res β)
    {r' : Res γ} (h : r' = .stuck) : Along Q r (r'.bind f) := by rw [h]; exact .stuckRight

/-- **The evaluators go step by step.** -/
theorem mark_sim (f : Nat) : StepAt f := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
  intro g hfg Γ a e ρ ρ' R W st st' hρ h
  match f, g, hfg, ih with
  | 0, _, _, _ => cases seval _ e ρ st <;> exact trivial
  | f + 1, 0, hfg, _ => exact (Nat.not_succ_le_zero _ hfg).elim
  | f + 1, g + 1, hfg, ih =>
    have hfg := Nat.le_of_succ_le_succ hfg
    have IH : StepAt f := ih f (Nat.lt_succ_self f)
    -- A projection: the inner pair, then the field.
    have proj : ∀ {b c : Ty} (e : STm Γ (.pair b c)) (sel : Nat → Nat → Nat)
        (_ : ∀ {R : List Role} {p j j' : Nat}, R[j]? = some (.cell p) → R[j']? = some (.cell (p + 1)) →
          R[sel j j']? = some (.cell (sel p (p + 1)))),
        Along (Post R WhnfRel)
          ((seval g e ρ st).bind fun w s => match w with
            | .pair p q => sforce g (sel p q) s
            | .lit _ => .stuck)
          ((eval f (.snd (mark e)) ρ' st').bind fun w s => match w with
            | .pair p q => force f (sel p q) s
            | .lit _ => .stuck) := by
      intro b c e sel hsel
      match f, hfg, ih, IH with
      | 0, _, _, _ => exact Along.stuckBind _ rfl
      | f + 1, hfg, ih, IH =>
        have h₁ := ih f (Nat.lt_succ_of_lt (Nat.lt_succ_self f)) _ (Nat.le_of_succ_le hfg) e hρ h
        show Along _ _ (((eval f (mark e) ρ' st').bind _).bind _)
        revert h₁
        cases seval g e ρ st <;> cases eval f (mark e) ρ' st' <;> intro h₁ <;>
          first | exact h₁.elim | exact h₁ | skip
        · obtain ⟨R₁, W₁, hR, h₁, hw⟩ := h₁
          cases hw with
          | lit b => exact trivial
          | pair hc hq =>
            rename_i s y s' p c q
            have h₂ := h₁.forceInner (f := f) hq (.lit false)
            show Along _ _ ((force f q s').bind _)
            revert h₂
            cases force f q s' <;> intro h₂ <;> first | exact h₂.elim | skip
            · obtain ⟨R₂, W₂, hR₂, h₂, j, j', rfl, hj, hj'⟩ := h₂
              exact (h₂.forceCell IH hfg (hsel hj hj')).le (hR.trans hR₂)
            · exact Along.stuckRight
    cases e with
    | lit b => exact ⟨R, W, .refl _, h, .lit b⟩
    | choice i e₀ e₁ =>
      show Along _ ((st.take i).bind _) ((st'.take i).bind _)
      have ht : Along (fun k s k' s' => k = k' ∧ Meets R W s s') (st.take i) (st'.take i) := by
        unfold SState.take State.take
        rw [h.input]
        cases hi : st'.input with
        | nil => exact rfl
        | cons k ks =>
          refine ⟨rfl, rfl, ?_, h.ways, h.roles, h.good⟩
          show _ :: _ = _ :: _
          rw [h.log]
      refine ht.bind fun k s k' s' ⟨hk, h⟩ => ?_
      cases hk
      cases k
      · exact IH _ hfg e₀ hρ h
      · exact IH _ hfg e₁ hρ h
    | ite c e₀ e₁ =>
      refine (IH _ hfg c hρ h).bind fun w s w' s' ⟨R₁, W₁, hR, h₁, hw⟩ => ?_
      cases hw with
      | lit b =>
        cases b
        · exact (IH _ hfg e₀ (hρ.mono hR) h₁).le hR
        · exact (IH _ hfg e₁ (hρ.mono hR) h₁).le hR
      | pair => exact trivial
    | pair e₁ e₂ =>
      refine ⟨_, _, .app _ _, h.pair e₁ e₂ hρ, .pair ?_ ?_⟩
      · rw [← h.roles]; exact getElem?_new ..
      · rw [← h.roles]; exact getElem?_new₁ ..
    | fst e => exact proj e (fun p _ => p) fun h _ => h
    | snd e => exact proj e (fun _ q => q) fun _ h => h
    | seen e =>
      refine (IH _ hfg e hρ h).bind fun w s w' s' ⟨R₁, W₁, hR, h₁, hw⟩ => ?_
      cases hw with
      | lit b => exact trivial
      | pair hc hq =>
        rename_i p c q
        exact (h₁.forceFlag (f := f) hc).le hR
    | var x => exact h.forceCell IH hfg (hρ.cellOf x)
    | call x =>
      show Along _ (seval g (ρ.codeOf x).tm (ρ.codeOf x).env st) (eval f (ρ'.codeOf (markVar x)).tm
        (ρ'.codeOf (markVar x)).env st')
      have hc := hρ.codeOf x
      revert hc
      generalize ρ.codeOf x = c
      generalize ρ'.codeOf (markVar x) = c'
      intro hc
      cases hc with
      | mk e hρ => exact IH _ hfg e hρ h
    | letS e e' =>
      refine (IH _ hfg e' (.cell (a := _) ?_ (hρ.mono (.app _ _))) (h.push (.mk e hρ))).le (.app _ _)
      rw [← h.roles]; exact getElem?_new ..
    | letN e e' => exact IH _ hfg e' (.code hρ) h

/-! ## Whole runs -/

/-- The whole value, with its marks. -/
theorem observe_mark {f g : Nat} (hfg : f ≤ g) : ∀ {a : Ty} {w w' : Whnf} {R : List Role} {W : List Loc}
    {st : SState} {st' : State}, WhnfRel R w w' → Meets R W st st' →
    Along (Post R fun _ v v' => v' = markVal a v) (sobserve g a w st) (observe f a.mark w' st')
  | .bit, _, _, R, W, _, _, .lit _, h => ⟨R, W, .refl _, h, rfl⟩
  | .bit, _, _, _, _, _, _, .pair _ _, _ => trivial
  | .pair _ _, _, _, _, _, _, _, .lit _, _ => trivial
  | .pair a b, _, _, R, W, st, st', .pair (p := p) (c := c) (q := q) hc hq, h => by
    show Along _ _ ((force f c st').bind _)
    have h₁ := h.forceFlag (f := f) hc
    revert h₁
    cases force f c st' <;> intro h₁ <;> first | exact h₁.elim | exact .stuckRight | skip
    obtain ⟨R₁, W₁, hR₁, h₁, hw⟩ := h₁
    cases hw
    rename_i s'
    have h₂ := h₁.forceInner (f := f) (hR₁ _ _ hq) (.lit false)
    have e : (Res.ok (Whnf.lit false) s').bind (fun w s => (observe f .bit w s).bind fun x s =>
        (force f q s).bind fun w s => (observe f (a.mark.pair b.mark) w s).bind fun y s =>
          Res.ok ((x, y) : Val (.pair .bit (.pair a.mark b.mark))) s) =
      (force f q s').bind fun w s => (observe f (a.mark.pair b.mark) w s).bind fun y s =>
        Res.ok ((false, y) : Val (.pair .bit (.pair a.mark b.mark))) s := by
      cases f <;> rfl
    refine Eq.mpr (congrArg (Along _ _) e) ?_
    clear e
    revert h₂
    cases force f q s' <;> intro h₂ <;> first | exact h₂.elim | exact .stuckRight | skip
    obtain ⟨R₂, W₂, hR₂, h₂, j, j', rfl, hj, hj'⟩ := h₂
    refine Along.after (Q := Post R fun _ v v' => v' = (markVal a v.1, markVal b v.2)) ?_
      fun _ _ _ _ ⟨R₃, W₃, hR₃, h₃, hv⟩ => ⟨R₃, W₃, hR₃, h₃, congrArg _ hv⟩
    refine (h₂.forceCell (mark_sim f) hfg hj).bind fun w s w' s' ⟨R₃, W₃, hR₃, h₃, hw⟩ => ?_
    refine (observe_mark hfg hw h₃).bind fun v s v' s' ⟨R₄, W₄, hR₄, h₄, hv⟩ => ?_
    refine (h₄.forceCell (mark_sim f) hfg (hR₄ _ _ (hR₃ _ _ hj'))).bind fun w s w' s' ⟨R₅, W₅, hR₅, h₅, hw⟩ => ?_
    refine (observe_mark hfg hw h₅).bind fun u s u' s' ⟨R₆, W₆, hR₆, h₆, hu⟩ => ?_
    refine ⟨R₆, W₆, hR₁.trans (hR₂.trans (hR₃.trans (hR₄.trans (hR₅.trans hR₆)))), h₆, ?_⟩
    rw [hv, hu]

theorem cost_pos {Γ : Ctx} {a : Ty} (e : STm Γ a) (γ : Row (fun _ => Nat) Γ) : 0 < e.cost γ := by
  cases e <;> simp only [STm.cost] <;> omega

/-- The fuel of a program is enough for the marked one. -/
theorem cost_mark : ∀ {Γ : Ctx} {a : Ty} (e : STm Γ a) {γ : Row (fun _ => Nat) Γ}
    {γ' : Row (fun _ => Nat) (markCtx Γ)}, (∀ {b : Bind} (x : Var Γ b), γ'.get (markVar x) ≤ γ.get x) →
    (mark e).cost γ' ≤ e.cost γ
  | _, _, .lit _, _, _, _ => Nat.le_refl _
  | _, _, .choice _ e₀ e₁, _, _, h => two (cost_mark e₀ h) (cost_mark e₁ h)
  | _, _, .ite c e₀ e₁, _, _, h => three (cost_mark c h) (cost_mark e₀ h) (cost_mark e₁ h)
  | _, _, .pair e₀ e₁, γ, _, h => inner (cost_mark e₀ h) (cost_mark e₁ h) (cost_pos e₀ γ)
  | _, _, .fst e, _, _, h => twice (cost_mark e h)
  | _, _, .snd e, _, _, h => twice (cost_mark e h)
  | _, _, .seen e, _, _, h => once (cost_mark e h)
  | _, _, .var x, _, _, h => Nat.add_le_add_left (h x) 1
  | _, _, .call x, _, _, h => Nat.add_le_add_left (h x) 1
  | _, _, .letS e e', γ, γ', h =>
    have h₁ := cost_mark e h
    two h₁ (cost_mark e' (γ := .cons (e.cost γ) γ) (γ' := .cons ((mark e).cost γ') γ') fun
      | .here => h₁
      | .there x => h x)
  | _, _, .letN e e', γ, γ', h =>
    have h₁ := cost_mark e h
    two h₁ (cost_mark e' (γ := .cons (e.cost γ) γ) (γ' := .cons ((mark e).cost γ') γ') fun
      | .here => h₁
      | .there x => h x)
where
  once {m n : Nat} (h : m ≤ n) : 1 + m ≤ 2 + n := by omega
  twice {m n : Nat} (h : m ≤ n) : 1 + (1 + m) ≤ 2 + n := by omega
  two {m n m' n' : Nat} (h : m ≤ n) (h' : m' ≤ n') : 1 + max m m' ≤ 1 + max n n' := by omega
  three {m n m' n' k k' : Nat} (h : m ≤ n) (h' : m' ≤ n') (h'' : k ≤ k') :
      1 + max m (max m' k) ≤ 1 + max n (max n' k') := by omega
  inner {m n m' n' : Nat} (h : m ≤ n) (h' : m' ≤ n') (hn : 0 < n) :
      1 + max 1 (1 + max m m') ≤ 2 + max n n' := by omega

/-- What is observed of a run, as in step REP5: the value, the events, oldest first, and the alternatives left; or the
place at which the run waits. -/
def soutcome {α : Type} : SRes α → Obs.Out α
  | .ok v s => .ok v s.log.reverse s.input
  | .need i => .need i
  | .stuck => .stuck

/-- The outcome with another value. -/
def mapOut {α β : Type} (f : α → β) : Obs.Out α → Obs.Out β
  | .ok v l r => .ok (f v) l r
  | .need i => .need i
  | .stuck => .stuck

theorem mapOut_inj {α β : Type} {f : α → β} (hf : ∀ {x y}, f x = f y → x = y) {o o' : Obs.Out α}
    (h : mapOut f o = mapOut f o') : o = o' := by
  cases o with
  | ok v l r => cases o' with
    | ok v' l' r' =>
      obtain ⟨hv, rfl, rfl⟩ := Obs.Out.ok.inj h
      rw [hf hv]
    | need i => cases h
    | stuck => cases h
  | need i => cases o' <;> cases h; rfl
  | stuck => cases o' <;> cases h; rfl

theorem Meets.start (ks : List Bool) : Meets [] [] (.start ks) (.start ks) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩

/-- **The run of the marked program is the run of the program**, with any fuel from the program's own on. -/
theorem runAt_mark {a : Ty} (e : STm [] a) {g : Nat} (hg : e.cost .nil ≤ g) (ks : List Bool) :
    Obs.outcome (run (mark e) ks) = mapOut (markVal a) (soutcome (srunAt g e ks)) := by
  have hf : (mark e).cost .nil ≤ g := Nat.le_trans (cost_mark e fun x => nomatch x) hg
  have h : Along (Post [] fun _ v v' => v' = markVal a v) (srunAt g e ks) (run (mark e) ks) :=
    (mark_sim _ g hf e .nil (.start ks)).bind fun _ _ _ _ ⟨_, _, hR, h, hw⟩ => (observe_mark hf hw h).le hR
  have hn := run_not_stuck (mark e) ks
  revert h hn
  cases srunAt g e ks <;> cases run (mark e) ks <;> intro h hn <;>
    first | exact h.elim | exact (hn rfl).elim | skip
  · obtain ⟨_, _, _, h, rfl⟩ := h
    show Obs.Out.ok _ _ _ = .ok _ _ _
    rw [h.input, h.log]
  · exact congrArg Obs.Out.need (Eq.symm h)

theorem run_mark {a : Ty} (e : STm [] a) (ks : List Bool) :
    Obs.outcome (run (mark e) ks) = mapOut (markVal a) (soutcome (srun e ks)) := runAt_mark e (Nat.le_refl _) ks

/-- **No run of the extended language is stuck.** -/
theorem srun_not_stuck {a : Ty} (e : STm [] a) (ks : List Bool) : srun e ks ≠ .stuck := fun h => by
  have := run_mark e ks
  rw [h] at this
  have hn := run_not_stuck (mark e) ks
  revert this hn
  cases run (mark e) ks <;> intro this hn <;> first | exact hn rfl | cases this

/-- **More fuel changes nothing.** -/
theorem srun_eq {a : Ty} (e : STm [] a) {g : Nat} (hg : e.cost .nil ≤ g) (ks : List Bool) :
    soutcome (srunAt g e ks) = soutcome (srun e ks) :=
  mapOut_inj markVal_inj ((runAt_mark e hg ks).symm.trans (run_mark e ks))

/-! ## Agreement -/

/-- **Two closed programs agree**: the same outcome at every list of alternatives. -/
def SAgree {a : Ty} (e e' : STm [] a) : Prop := ∀ ks, soutcome (srun e ks) = soutcome (srun e' ks)

theorem agree_mark {a : Ty} {e e' : STm [] a} : SAgree e e' ↔ Obs.Agree (mark e) (mark e') := by
  constructor
  · exact fun h ks => by rw [run_mark, run_mark, h ks]
  · exact fun h ks => mapOut_inj markVal_inj ((run_mark e ks).symm.trans ((h ks).trans (run_mark e' ks)))

/-- **The outcomes of old programs are the old ones.** -/
theorem outcome_up {a : Ty} (e : Tm [] a) (ks : List Bool) : soutcome (srun (up e) ks) = Obs.outcome (run e ks) := by
  rw [run_up e ks (run_not_stuck e ks)]
  cases run e ks <;> rfl

/-- So agreement of old programs is the old one. -/
theorem agree_up {a : Ty} {e e' : Tm [] a} : SAgree (up e) (up e') ↔ Obs.Agree e e' :=
  forall_congr' fun ks => by rw [outcome_up, outcome_up]

end Cleap.Trace.Seen
