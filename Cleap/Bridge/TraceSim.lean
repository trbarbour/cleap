import Cleap.Bridge.TraceWalk
library_module bridge

/-!
# Cleap.Bridge.TraceSim: the evaluator and the search choose in step (step C6.3, K7)

doc/TASK-C6.md K7, K10. For each program **in any environment**, the evaluator of
`Cleap/Source/Trace.lean` and the reading of the translated program (`Cleap/Bridge/TraceWalk.lean`)
go step by step: the next event of the one is the next open identity of the other, at the same place
and with the same alternative.

**The relation.** A world gives each cell of the heap the lifted value that it stands for, the
**region** of identities that belong to it, and a rank. It is one to one: the regions of cells that
haven't run yet are disjoint, and no identity in them is decided (`Inv.apart`). So the first demand of a
cell meets open choices where the source meets new events, and a second demand finds everything
decided, where the source finds the cell done.

**What the induction needs beyond K7.** A cell that is being computed isn't good in either way: part of
its region is decided and its result isn't there. Such cells are *busy*, and the rank, which is the
cell's fuel, shows that no computation meets a busy cell (`Busy`). And a computation has to
say what it leaves alone: a region apart from its own and from the cells' stays open (`Safe`, the last
part of `After`).
-/

namespace Cleap.Trace

open KicsLean

/-! ## Cells -/

section Cells

theorem cellAt_lt : ∀ {h : List Cell} {p : Nat} {c : Cell}, cellAt h p = some c → p < h.length
  | [], _, _, e => by cases e
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: _, _ + 1, _, e => Nat.succ_lt_succ (cellAt_lt e)

theorem cellAt_append : ∀ {h : List Cell} {p : Nat} (l : List Cell), p < h.length →
    cellAt (h ++ l) p = cellAt h p
  | [], _, _, e => (Nat.not_lt_zero _ e).elim
  | _ :: _, 0, _, _ => rfl
  | _ :: h, _ + 1, l, e => cellAt_append (h := h) l (Nat.lt_of_succ_lt_succ e)

theorem cellAt_new : ∀ (h : List Cell) (c : Cell), cellAt (h ++ [c]) h.length = some c
  | [], _ => rfl
  | _ :: h, c => cellAt_new h c

theorem cellAt_set : ∀ {h : List Cell} {p : Nat} (c : Cell), p < h.length →
    cellAt (h.set p c) p = some c
  | [], _, _, e => (Nat.not_lt_zero _ e).elim
  | _ :: _, 0, _, _ => rfl
  | _ :: h, _ + 1, c, e => cellAt_set (h := h) c (Nat.lt_of_succ_lt_succ e)

theorem cellAt_set_ne : ∀ {h : List Cell} {p q : Nat} (c : Cell), q ≠ p →
    cellAt (h.set p c) q = cellAt h q
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, e => (e rfl).elim
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: h, _ + 1, _ + 1, c, e => cellAt_set_ne (h := h) c fun h => e (congrArg _ h)

end Cells

/-! ## Regions and places -/

/-- The identities of a program that is numbered from `n` up to `m` at the supply `s`: those numbers,
and what runs below them. -/
def Reg (s : Supply) (n m : Nat) (i : ID) : Prop :=
  ∃ (q : List Nat) (k : Nat), i = .prog (q ++ k :: s) ∧ n ≤ k ∧ k < m

theorem Reg.mono {s : Supply} {n m n' m' : Nat} (hn : n' ≤ n) (hm : m ≤ m') {i : ID}
    (h : Reg s n m i) : Reg s n' m' i := by
  obtain ⟨q, k, e, h₁, h₂⟩ := h
  exact ⟨q, k, e, Nat.le_trans hn h₁, Nat.lt_of_lt_of_le h₂ hm⟩

/-- What runs below a number belongs to the number. -/
theorem Reg.inner {s : Supply} {n k m : Nat} {i : ID} (h : Reg (n :: s) k m i) :
    Reg s n (n + 1) i := by
  obtain ⟨q, j, e, _⟩ := h
  exact ⟨q ++ [j], n, by rw [e, List.append_assoc]; rfl, Nat.le_refl _, Nat.lt_succ_self _⟩

/-- **Numbers apart, regions apart.** -/
theorem Reg.apart {s : Supply} {n m n' m' : Nat} (hm : m ≤ n') {i : ID} (h : Reg s n m i) :
    ¬ Reg s n' m' i := by
  rintro ⟨q', k', e', h₁', _⟩
  obtain ⟨q, k, rfl, _, h₂⟩ := h
  have e := ID.prog.inj e'
  rw [← List.singleton_append (l := s) (x := k), ← List.singleton_append (l := s) (x := k'),
    ← List.append_assoc, ← List.append_assoc] at e
  have e := List.append_inj_right' (List.append_cancel_right e) rfl
  cases e
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h₂ (Nat.le_trans hm h₁'))

/-- `P` gives the identities of the program `t` their places. -/
def Placed (P : ID → Option Nat) {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) (s : Supply)
    (n : Nat) : Prop :=
  ∀ k, n ≤ k → k < n + t.sites → ∀ q : List Nat, P (.prog (q ++ k :: s)) = t.place π n k q.reverse

/-! ## Worlds -/

/-- What a cell stands for: a lifted value, its rank, and its region. -/
structure Ent : Type where
  a : Ty
  val : L a
  rank : Nat
  reg : ID → Prop

abbrev World : Type := List Ent

section Sim

/- The places of identities, the level of the lifted functions, and the list of alternatives that the
whole run starts with. -/
variable (P : ID → Option Nat) (lvl : Nat) (ks₀ : List Bool)

/-- An environment and the rows of the translated program say the same. -/
inductive EnvR (W : World) : {Γ : Ctx} → Env Γ → Row kics.Name Γ → Row (fun _ => Nat) Γ →
    Row PlaceName Γ → Prop
  | nil : EnvR W .nil .nil .nil .nil
  | cell {Γ : Ctx} {a : Ty} {ρ : Env Γ} {τ : Row kics.Name Γ} {γ : Row (fun _ => Nat) Γ}
      {π : Row PlaceName Γ} {p r : Nat} {x : L a} {R : ID → Prop} (hp : W[p]? = some ⟨a, x, r, R⟩)
      (h : EnvR W ρ τ γ π) :
      EnvR W (.cell p ρ) (.cons (b := .shared a) x τ) (.cons (b := .shared a) r γ)
        (.cons (b := .shared a) () π)
  | code {Γ : Ctx} {a : Ty} {ρ : Env Γ} {τ : Row kics.Name Γ} {γ : Row (fun _ => Nat) Γ}
      {π : Row PlaceName Γ} (t : Tm Γ a) (h : EnvR W ρ τ γ π) :
      EnvR W (.code t ρ) (.cons (b := .code a) (fun s => tr kics lvl t τ s 0) τ)
        (.cons (b := .code a) (t.cost γ) γ) (.cons (b := .code a) (fun k rest => t.place π 0 k rest) π)

/-- A cell of rank below `r` that stands for `x`. -/
def Below (W : World) (r p : Nat) (a : Ty) (x : L a) : Prop :=
  ∃ r' R, r' < r ∧ W[p]? = some ⟨a, x, r', R⟩

/-- An outermost constructor and an evaluated head say the same. -/
def HeadR (W : World) (r : Nat) : (a : Ty) → Whnf → Head a → Prop
  | .bit, w, b => w = .lit b
  | .pair a b, w, (x, y) => ∃ p q, w = .pair p q ∧ Below W r p a x ∧ Below W r q b y

/-- The lifted value `x` has the head `y`, whatever is decided later. -/
def Settled {a : Ty} (x : L a) (D : DecisionMap) (y : Head a) : Prop :=
  ∀ D', Ext D D' → ∀ ks, walk a x D' ks = .ok y D' ks

/-- A cell that hasn't run is a program in its environment. -/
inductive Todo (W : World) : Susp → Ent → Prop
  | mk {Γ : Ctx} {a : Ty} {t : Tm Γ a} {ρ : Env Γ} {τ : Row kics.Name Γ} {γ : Row (fun _ => Nat) Γ}
      {π : Row PlaceName Γ} {s : Supply} {n : Nat} (hρ : EnvR lvl W ρ τ γ π) (hP : Placed P t π s n) :
      Todo W ⟨t, ρ⟩ ⟨a, tr kics lvl t τ s n, t.cost γ, Reg s n (n + t.sites)⟩

/-- A cell that has run has a head that is settled. -/
inductive Done (W : World) (D : DecisionMap) : Whnf → Ent → Prop
  | mk {a : Ty} {x : L a} {r : Nat} {R : ID → Prop} {w : Whnf} {y : Head a} (hw : HeadR W r a w y)
      (hy : Settled x D y) : Done W D w ⟨a, x, r, R⟩

/-- A cell and what it stands for. -/
def Good (W : World) (D : DecisionMap) : Cell → Ent → Prop
  | .todo c, e => Todo P lvl W c e
  | .done w, e => Done W D w e

/-- The region `Q` is open, and apart from the cells that haven't run and aren't busy. -/
structure Safe (B : Nat → Prop) (Q : ID → Prop) (W : World) (h : List Cell) (D : DecisionMap) : Prop where
  fresh : ∀ i, Q i → D.lookup i = none
  apart : ∀ p e c, W[p]? = some e → ¬ B p → cellAt h p = some (.todo c) → ∀ i, Q i → ¬ e.reg i

/-- An event, as a place and an alternative. -/
def eventView (e : Event) : Option Nat × Bool := (some e.site, e.alt)

/-- A decision, as a place and an alternative. -/
def decisionView (d : ID × Decision) : Option Nat × Bool := (P d.1, altOf d.2)

/-- **The states of the two runs say the same**, up to the busy cells `B`. -/
structure Inv (B : Nat → Prop) (W : World) (st : State) (D : DecisionMap) (ks : List Bool) : Prop where
  len : st.heap.length = W.length
  /-- The same alternatives are left. -/
  input : st.input = ks
  /-- Those used up are the map's. -/
  used : ks₀ = altsOf D ++ ks
  /-- The events are the decisions, with their places, in the same order. -/
  log : st.log.map eventView = D.map (decisionView P)
  /-- No identity is decided twice. -/
  distinct : (D.map Prod.fst).Nodup
  good : ∀ p e, W[p]? = some e → ¬ B p → ∃ c, cellAt st.heap p = some c ∧ Good P lvl W D c e
  /-- **One to one**: the region of a cell that hasn't run is open and apart from the others'. -/
  apart : ∀ p e c, W[p]? = some e → ¬ B p → cellAt st.heap p = some (.todo c) →
    Safe (fun q => B q ∨ q = p) e.reg W st.heap D

/-- The busy cells have at least the rank `r`. -/
def Busy (B : Nat → Prop) (W : World) (r : Nat) : Prop := ∀ p, B p → ∃ e, W[p]? = some e ∧ r ≤ e.rank

/-- **What holds after the value `x` of rank `r` has been evaluated** with the identities `Q₀`: the
invariant in a larger world, a settled head, and every region apart from `Q₀` as safe as before. -/
def After (B : Nat → Prop) (W : World) (h : List Cell) (D : DecisionMap) (Q₀ : ID → Prop) (r : Nat)
    {a : Ty} (x : L a) (w : Whnf) (st' : State) (y : Head a) (D' : DecisionMap) (ks' : List Bool) :
    Prop :=
  ∃ l : World, Inv P lvl ks₀ B (W ++ l) st' D' ks' ∧ Ext D D' ∧ HeadR (W ++ l) r a w y ∧
    Settled x D' y ∧
    ∀ Q : ID → Prop, (∀ i, Q i → ¬ Q₀ i) → Safe B Q W h D → Safe B Q (W ++ l) st'.heap D'

/-- **The two runs, compared**: both have a result, and `Post` holds; or both wait for an alternative
at the same place. Neither has an error. -/
def Same {α β : Type} (Post : α → State → β → DecisionMap → List Bool → Prop) :
    Res α → Walk β → Prop
  | .ok w st, .ok y D ks => Post w st y D ks
  | .need site, .need i => P i = some site
  | _, _ => False

end Sim

/-! ## Small facts -/

section Facts

variable {P : ID → Option Nat} {lvl : Nat} {ks₀ : List Bool}

theorem Same.bind {α β α' β' : Type} {Q : α → State → β → DecisionMap → List Bool → Prop}
    {Q' : α' → State → β' → DecisionMap → List Bool → Prop} {r : Res α} {r' : Walk β}
    {f : α → State → Res α'} {f' : β → DecisionMap → List Bool → Walk β'} (h : Same P Q r r')
    (hf : ∀ w st y D ks, Q w st y D ks → Same P Q' (f w st) (f' y D ks)) :
    Same P Q' (r.bind f) (r'.bind f') := by
  cases r <;> cases r' <;> first | exact h.elim | exact hf _ _ _ _ _ h | exact h

theorem Same.imp {α β : Type} {Q Q' : α → State → β → DecisionMap → List Bool → Prop} {r : Res α}
    {r' : Walk β} (h : Same P Q r r') (hQ : ∀ w st y D ks, Q w st y D ks → Q' w st y D ks) :
    Same P Q' r r' := by
  cases r <;> cases r' <;> first | exact h.elim | exact hQ _ _ _ _ _ h | exact h

theorem Same.not_bad {α β : Type} {Q : α → State → β → DecisionMap → List Bool → Prop} {r : Res α}
    {r' : Walk β} (h : Same P Q r r') : r' ≠ .bad := by
  rintro rfl
  cases r <;> exact h

theorem world_append {W : World} {p : Nat} {e : Ent} (h : W[p]? = some e) (l : World) :
    (W ++ l)[p]? = some e := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem world_lt {W : World} {p : Nat} {e : Ent} (h : W[p]? = some e) : p < W.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem world_new (W : World) (e : Ent) : (W ++ [e])[W.length]? = some e :=
  List.getElem?_concat_length

/-- An entry of the world with one more is an old one or the new one. -/
theorem world_push {W : World} {e e' : Ent} {p : Nat} (h : (W ++ [e])[p]? = some e') :
    W[p]? = some e' ∨ (p = W.length ∧ e' = e) := by
  rcases Nat.lt_or_ge p W.length with hp | hp
  · rw [List.getElem?_append_left hp] at h
    exact .inl h
  · have h₁ := (List.getElem?_eq_some_iff.mp h).1
    rw [List.length_append] at h₁
    have : p = W.length := Nat.le_antisymm (Nat.le_of_lt_succ h₁) hp
    subst this
    rw [world_new] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩

theorem EnvR.mono {W : World} (l : World) {Γ : Ctx} {ρ : Env Γ} {τ : Row kics.Name Γ}
    {γ : Row (fun _ => Nat) Γ} {π : Row PlaceName Γ} (h : EnvR lvl W ρ τ γ π) :
    EnvR lvl (W ++ l) ρ τ γ π := by
  induction h with
  | nil => exact .nil
  | cell hp _ ih => exact .cell (world_append hp l) ih
  | code t _ ih => exact .code t ih

/-- What a shared name stands for. -/
theorem EnvR.shared {W : World} {Γ : Ctx} {ρ : Env Γ} {τ : Row kics.Name Γ}
    {γ : Row (fun _ => Nat) Γ} {π : Row PlaceName Γ} (h : EnvR lvl W ρ τ γ π) {a : Ty}
    (x : Var Γ (.shared a)) : ∃ R, W[ρ.cellOf x]? = some ⟨a, τ.get x, γ.get x, R⟩ := by
  induction h with
  | nil => cases x
  | cell hp _ ih => cases x with
    | here => exact ⟨_, hp⟩
    | there x => exact ih x
  | code t _ ih => cases x with
    | there x => exact ih x

/-- What a name of code stands for. -/
theorem EnvR.named {W : World} {Γ : Ctx} {ρ : Env Γ} {τ : Row kics.Name Γ}
    {γ : Row (fun _ => Nat) Γ} {π : Row PlaceName Γ} (h : EnvR lvl W ρ τ γ π) {a : Ty}
    (x : Var Γ (.code a)) : ∃ (Γ' : Ctx) (t : Tm Γ' a) (ρ' : Env Γ') (τ' : Row kics.Name Γ')
      (γ' : Row (fun _ => Nat) Γ') (π' : Row PlaceName Γ'), ρ.codeOf x = ⟨t, ρ'⟩ ∧
      EnvR lvl W ρ' τ' γ' π' ∧ τ.get x = (fun s => tr kics lvl t τ' s 0) ∧ γ.get x = t.cost γ' ∧
      π.get x = fun k rest => t.place π' 0 k rest := by
  induction h with
  | nil => cases x
  | code t h ih => cases x with
    | here => exact ⟨_, t, _, _, _, _, rfl, h, rfl, rfl, rfl⟩
    | there x => exact ih x
  | cell _ _ ih => cases x with
    | there x => exact ih x

theorem Below.mono {W : World} {r r' p : Nat} {a : Ty} {x : L a} (h : Below W r p a x) (hr : r ≤ r')
    (l : World) : Below (W ++ l) r' p a x := by
  obtain ⟨k, R, hk, hp⟩ := h
  exact ⟨k, R, Nat.lt_of_lt_of_le hk hr, world_append hp l⟩

theorem HeadR.mono {W : World} {r r' : Nat} (hr : r ≤ r') (l : World) : ∀ {a : Ty} {w : Whnf}
    {y : Head a}, HeadR W r a w y → HeadR (W ++ l) r' a w y
  | .bit, _, _, h => h
  | .pair _ _, _, (_, _), ⟨p, q, e, hp, hq⟩ => ⟨p, q, e, hp.mono hr l, hq.mono hr l⟩

theorem HeadR.weaken {W : World} {r r' : Nat} (hr : r ≤ r') {a : Ty} {w : Whnf} {y : Head a}
    (h : HeadR W r a w y) : HeadR W r' a w y := by
  have := h.mono hr []
  rwa [List.append_nil] at this

theorem Settled.ext {a : Ty} {x : L a} {D D' : DecisionMap} {y : Head a} (h : Settled x D y)
    (hD : Ext D D') : Settled x D' y := fun D'' h' ks => h D'' (hD.trans h') ks

theorem Good.mono {W : World} {D D' : DecisionMap} {c : Cell} {e : Ent} (h : Good P lvl W D c e)
    (l : World) (hD : Ext D D') : Good P lvl (W ++ l) D' c e := by
  cases c with
  | todo c => cases h with | mk hρ hP => exact .mk (hρ.mono l) hP
  | done w => cases h with | mk hw hy => exact .mk (hw.mono (Nat.le_refl _) l) (hy.ext hD)

theorem Busy.mono {B : Nat → Prop} {W : World} {r r' : Nat} (h : Busy B W r) (hr : r' ≤ r)
    (l : World) : Busy B (W ++ l) r' := fun p hp => by
  obtain ⟨e, he, h⟩ := h p hp
  exact ⟨e, world_append he l, Nat.le_trans hr h⟩

theorem Busy.weaken {B : Nat → Prop} {W : World} {r r' : Nat} (h : Busy B W r) (hr : r' ≤ r) :
    Busy B W r' := fun p hp => by
  obtain ⟨e, he, h⟩ := h p hp
  exact ⟨e, he, Nat.le_trans hr h⟩

/-- A cell of smaller rank isn't busy. -/
theorem Busy.not {B : Nat → Prop} {W : World} {r p : Nat} {e : Ent} (h : Busy B W r)
    (hp : W[p]? = some e) (hr : e.rank < r) : ¬ B p := fun hB => by
  obtain ⟨e', he, h⟩ := h p hB
  rw [hp] at he
  cases he
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hr h)

theorem Safe.sub {B : Nat → Prop} {Q Q' : ID → Prop} {W : World} {h : List Cell} {D : DecisionMap}
    (hs : Safe B Q W h D) (hQ : ∀ i, Q' i → Q i) : Safe B Q' W h D :=
  ⟨fun i hi => hs.fresh i (hQ i hi), fun p e c hp hB hc i hi => hs.apart p e c hp hB hc i (hQ i hi)⟩

/-- With more cells busy, less is asked. -/
theorem Safe.busier {B B' : Nat → Prop} {Q : ID → Prop} {W : World} {h : List Cell}
    {D : DecisionMap} (hs : Safe B Q W h D) (hB : ∀ p, B p → B' p) : Safe B' Q W h D :=
  ⟨hs.fresh, fun p e c hp hB' hc => hs.apart p e c hp (fun h => hB' (hB p h)) hc⟩

theorem lookup_cons_ne' {D : DecisionMap} {i j : ID} (h : j ≠ i) (d : Decision) :
    DecisionMap.lookup ((i, d) :: D) j = D.lookup j := Grows.lookup_cons_ne h d D

theorem Safe.decide {B : Nat → Prop} {Q : ID → Prop} {W : World} {h : List Cell} {D : DecisionMap}
    (hs : Safe B Q W h D) {i : ID} (hi : ¬ Q i) (d : Decision) : Safe B Q W h ((i, d) :: D) :=
  ⟨fun j hj => (lookup_cons_ne' (fun e => hi (by rw [← e]; exact hj)) d).trans (hs.fresh j hj), hs.apart⟩

theorem nodup_cons_of_open {D : DecisionMap} {i : ID} (h : D.lookup i = none)
    (hD : (D.map Prod.fst).Nodup) (d : Decision) : (((i, d) :: D).map Prod.fst).Nodup := by
  refine List.nodup_cons.mpr ⟨fun hm => ?_, hD⟩
  clear hD
  induction D with
  | nil => cases hm
  | cons e D ih =>
    obtain ⟨j, d'⟩ := e
    by_cases hij : i = j
    · subst hij
      rw [Grows.lookup_cons_self] at h
      cases h
    · rw [lookup_cons_ne' hij] at h
      rcases List.mem_cons.mp hm with e | hm
      · exact hij e
      · exact ih h hm

/-- **One more cell.** A program whose region is safe becomes a cell. -/
theorem Inv.push {B : Nat → Prop} {W : World} {st : State} {D : DecisionMap} {ks : List Bool}
    (hI : Inv P lvl ks₀ B W st D ks) {c : Susp} {e : Ent}
    (hc : Todo P lvl W c e) (hs : Safe B e.reg W st.heap D) :
    Inv P lvl ks₀ B (W ++ [e]) (st.push c) D ks ∧
      ∀ Q : ID → Prop, (∀ i, Q i → ¬ e.reg i) → Safe B Q W st.heap D →
        Safe B Q (W ++ [e]) (st.push c).heap D := by
  have hold : ∀ {p e'}, W[p]? = some e' → cellAt (st.push c).heap p = cellAt st.heap p :=
    fun hp => cellAt_append _ (hI.len ▸ world_lt hp)
  have hsafe : ∀ {B' : Nat → Prop} (Q : ID → Prop), (∀ i, Q i → ¬ e.reg i) →
      Safe B' Q W st.heap D → Safe B' Q (W ++ [e]) (st.push c).heap D := by
    intro B' Q hQ hs
    refine ⟨hs.fresh, fun p e' c' hp hB' hc' => ?_⟩
    rcases world_push hp with hp | ⟨_, rfl⟩
    · exact hs.apart p e' c' hp hB' ((hold hp).symm.trans hc')
    · exact hQ
  have hnew : cellAt (st.push c).heap W.length = some (.todo c) := by
    rw [← hI.len]; exact cellAt_new _ _
  refine ⟨⟨?_, hI.input, hI.used, hI.log, hI.distinct, ?_, ?_⟩, fun Q => hsafe Q⟩
  · show (st.heap ++ [_]).length = (W ++ [e]).length
    rw [List.length_append, List.length_append, hI.len]
    rfl
  · intro p e' hp hBp
    rcases world_push hp with hp | ⟨rfl, rfl⟩
    · obtain ⟨c', hc', hg⟩ := hI.good p e' hp hBp
      exact ⟨c', (hold hp).trans hc', hg.mono _ (Ext.refl D)⟩
    · exact ⟨_, hnew, Good.mono (c := .todo c) hc _ (Ext.refl D)⟩
  · intro p e' c' hp hBp hc'
    rcases world_push hp with hp | ⟨rfl, rfl⟩
    · rw [hold hp] at hc'
      refine hsafe e'.reg (fun i hi hi' => ?_) (hI.apart p e' c' hp hBp hc')
      exact hs.apart p e' c' hp hBp hc' i hi' hi
    · refine ⟨hs.fresh, fun q e₂ c₂ hq hBq hc₂ => ?_⟩
      rcases world_push hq with hq | ⟨rfl, rfl⟩
      · exact hs.apart q e₂ c₂ hq (fun h => hBq (.inl h)) ((hold hq).symm.trans hc₂)
      · exact (hBq (.inr rfl)).elim

/-- **One more choice.** An open identity that is apart from the cells is decided. -/
theorem Inv.take {B : Nat → Prop} {W : World} {st : State} {D : DecisionMap} {ks : List Bool}
    {k : Bool} (hI : Inv P lvl ks₀ B W st D (k :: ks)) {i : ID} {site : Nat} (hi : P i = some site)
    {R : ID → Prop} (hR : R i) (hs : Safe B R W st.heap D) :
    Inv P lvl ks₀ B W { st with input := ks, log := ⟨site, k⟩ :: st.log } ((i, dec k) :: D) ks := by
  have hopen : D.lookup i = none := hs.fresh i hR
  refine ⟨hI.len, rfl, ?_, ?_, nodup_cons_of_open hopen hI.distinct _, ?_, ?_⟩
  · rw [hI.used, altsOf, altsOf, List.map_cons, List.reverse_cons, altOf_dec, List.append_assoc]
    rfl
  · show eventView ⟨site, k⟩ :: st.log.map eventView = decisionView P (i, dec k) :: _
    rw [hI.log]
    show (some site, k) :: _ = (P i, altOf (dec k)) :: _
    rw [hi, altOf_dec]
  · intro p e hp hB
    obtain ⟨c, hc, hg⟩ := hI.good p e hp hB
    refine ⟨c, hc, ?_⟩
    have := hg.mono [] (Ext.cons hopen (dec k))
    rwa [List.append_nil] at this
  · intro p e c hp hB hc
    exact (hI.apart p e c hp hB hc).decide (fun h => hs.apart p e c hp hB hc i hR h) _

theorem Inv.busier {B B' : Nat → Prop} {W : World} {st : State} {D : DecisionMap} {ks : List Bool}
    (hI : Inv P lvl ks₀ B W st D ks) (hB : ∀ p, B p → B' p) : Inv P lvl ks₀ B' W st D ks :=
  ⟨hI.len, hI.input, hI.used, hI.log, hI.distinct, fun p e hp h => hI.good p e hp fun h' => h (hB p h'),
    fun p e c hp h hc => (hI.apart p e c hp (fun h' => h (hB p h')) hc).busier
      fun q hq => hq.imp (hB q) id⟩

/-- **A cell is done.** It isn't busy any more, and nothing is asked of its region. -/
theorem Safe.put {B : Nat → Prop} {Q : ID → Prop} {W : World} {h : List Cell} {D : DecisionMap}
    {p : Nat} (hs : Safe (fun q => B q ∨ q = p) Q W h D) (hp : p < h.length) (w : Whnf) :
    Safe B Q W (h.set p (.done w)) D := by
  refine ⟨hs.fresh, fun q e c hq hB hc => ?_⟩
  by_cases hqp : q = p
  · subst hqp
    rw [cellAt_set _ hp] at hc
    cases hc
  · rw [cellAt_set_ne _ hqp] at hc
    exact hs.apart q e c hq (fun h => h.elim hB hqp) hc

theorem Inv.put {B : Nat → Prop} {W : World} {st : State} {D : DecisionMap} {ks : List Bool} {p : Nat}
    (hI : Inv P lvl ks₀ (fun q => B q ∨ q = p) W st D ks) {e : Ent} (hp : W[p]? = some e) {w : Whnf}
    (hw : Done W D w e) : Inv P lvl ks₀ B W (st.put p w) D ks := by
  have hlt : p < st.heap.length := hI.len ▸ world_lt hp
  refine ⟨?_, hI.input, hI.used, hI.log, hI.distinct, ?_, ?_⟩
  · show (st.heap.set _ _).length = _
    rw [List.length_set]
    exact hI.len
  · intro q e' hq hB
    show ∃ c, cellAt (st.heap.set p (.done w)) q = some c ∧ _
    by_cases hqp : q = p
    · subst hqp
      rw [hp] at hq
      cases hq
      exact ⟨_, cellAt_set _ hlt, hw⟩
    · rw [cellAt_set_ne _ hqp]
      exact hI.good q e' hq fun h => h.elim hB hqp
  · intro q e' c hq hB hc
    change cellAt (st.heap.set p (.done w)) q = _ at hc
    by_cases hqp : q = p
    · subst hqp
      rw [cellAt_set _ hlt] at hc
      cases hc
    · rw [cellAt_set_ne _ hqp] at hc
      refine Safe.put ?_ hlt w
      refine (hI.apart q e' c hq (fun h => h.elim hB hqp) hc).busier fun j hj => ?_
      rcases hj with (h | h) | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)

/-- **One step and then the rest.** -/
theorem After.widen {B : Nat → Prop} {W W₁ : World} {h h₁ : List Cell} {D D₁ D₂ : DecisionMap}
    {Q₁ Q₂ Q₀ : ID → Prop} {r₂ r : Nat} {a : Ty} {x₂ x : L a} {w : Whnf} {st : State} {y : Head a}
    {ks : List Bool} (h₂ : After P lvl ks₀ B W₁ h₁ D₁ Q₂ r₂ x₂ w st y D₂ ks)
    (hW : ∃ l, W₁ = W ++ l) (hD : Ext D D₁)
    (hs : ∀ Q : ID → Prop, (∀ i, Q i → ¬ Q₁ i) → Safe B Q W h D → Safe B Q W₁ h₁ D₁)
    (hQ₁ : ∀ i, Q₁ i → Q₀ i) (hQ₂ : ∀ i, Q₂ i → Q₀ i) (hr : r₂ ≤ r)
    (hx : Ext D₁ D₂ → Settled x₂ D₂ y → Settled x D₂ y) :
    After P lvl ks₀ B W h D Q₀ r x w st y D₂ ks := by
  obtain ⟨l, rfl⟩ := hW
  obtain ⟨l', hI, hD', hw, hy, hs'⟩ := h₂
  rw [List.append_assoc] at hI hw hs'
  exact ⟨l ++ l', hI, hD.trans hD', hw.weaken hr, hx hD' hy, fun Q hQ hsQ =>
    hs' Q (fun i hi h => hQ i hi (hQ₂ i h)) (hs Q (fun i hi h => hQ i hi (hQ₁ i h)) hsQ)⟩

/-- As `Same.bind`, where the other side has nothing more to do. -/
theorem Same.finish {α α' β : Type} {Q : α → State → β → DecisionMap → List Bool → Prop}
    {Q' : α' → State → β → DecisionMap → List Bool → Prop} {r : Res α} {r' : Walk β}
    {f : α → State → Res α'} (h : Same P Q r r')
    (hf : ∀ w st y D ks, Q w st y D ks → Same P Q' (f w st) (.ok y D ks)) :
    Same P Q' (r.bind f) r' := by
  cases r <;> cases r' <;> first | exact h.elim | exact hf _ _ _ _ _ h | exact h

theorem Tm.cost_pos {Γ : Ctx} {a : Ty} (t : Tm Γ a) (γ : Row (fun _ => Nat) Γ) : 0 < t.cost γ := by
  cases t <;> first | exact Nat.succ_pos _ | (simp only [Tm.cost]; omega)

end Facts

/-! ## The places of the parts of a program -/

section Places

variable {P : ID → Option Nat} {Γ : Ctx} {a b : Ty} {π : Row PlaceName Γ} {s : Supply} {n : Nat}

theorem place_choice (i : Nat) (e₀ e₁ : Tm Γ a) (k : Nat) (rest : List Nat) :
    (Tm.choice i e₀ e₁).place π n k rest =
      if k < n + e₀.sites then e₀.place π n k rest
      else if k < n + e₀.sites + e₁.sites then e₁.place π (n + e₀.sites) k rest
      else if k = n + e₀.sites + e₁.sites then match rest with
        | [] => some i
        | _ :: _ => none
      else none := rfl

theorem Placed.choice₀ {i : Nat} {e₀ e₁ : Tm Γ a} (h : Placed P (.choice i e₀ e₁) π s n) :
    Placed P e₀ π s n := fun k h₁ h₂ q => by
  have := h k h₁ (by simp only [Tm.sites]; omega) q
  rwa [place_choice, ite_eq_left h₂] at this

theorem Placed.choice₁ {i : Nat} {e₀ e₁ : Tm Γ a} (h : Placed P (.choice i e₀ e₁) π s n) :
    Placed P e₁ π s (n + e₀.sites) := fun k h₁ h₂ q => by
  have := h k (by omega) (by simp only [Tm.sites]; omega) q
  rwa [place_choice, ite_eq_right (by omega), ite_eq_left h₂] at this

theorem Placed.choice {i : Nat} {e₀ e₁ : Tm Γ a} (h : Placed P (.choice i e₀ e₁) π s n) :
    P (.prog ((n + e₀.sites + e₁.sites) :: s)) = some i := by
  have := h (n + e₀.sites + e₁.sites) (by omega) (by simp only [Tm.sites]; omega) []
  rwa [place_choice, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at this

theorem Placed.cond {c : Tm Γ .bit} {e₀ e₁ : Tm Γ a} (h : Placed P (.ite c e₀ e₁) π s n) :
    Placed P c π s n := fun k h₁ h₂ q => by
  have := h k h₁ (by simp only [Tm.sites]; omega) q
  rwa [Tm.place, ite_eq_left h₂] at this

theorem Placed.ite₀ {c : Tm Γ .bit} {e₀ e₁ : Tm Γ a} (h : Placed P (.ite c e₀ e₁) π s n) :
    Placed P e₀ π s (n + c.sites) := fun k h₁ h₂ q => by
  have := h k (by omega) (by simp only [Tm.sites]; omega) q
  rwa [Tm.place, ite_eq_right (by omega), ite_eq_left h₂] at this

theorem Placed.ite₁ {c : Tm Γ .bit} {e₀ e₁ : Tm Γ a} (h : Placed P (.ite c e₀ e₁) π s n) :
    Placed P e₁ π s (n + c.sites + e₀.sites) := fun k h₁ h₂ q => by
  have := h k (by omega) (by simp only [Tm.sites]; omega) q
  rwa [Tm.place, ite_eq_right (by omega), ite_eq_right (by omega)] at this

theorem Placed.pair₁ {e₁ : Tm Γ a} {e₂ : Tm Γ b} (h : Placed P (.pair e₁ e₂) π s n) :
    Placed P e₁ π s n := fun k h₁ h₂ q => by
  have := h k h₁ (by simp only [Tm.sites]; omega) q
  rwa [Tm.place, ite_eq_left h₂] at this

theorem Placed.pair₂ {e₁ : Tm Γ a} {e₂ : Tm Γ b} (h : Placed P (.pair e₁ e₂) π s n) :
    Placed P e₂ π s (n + e₁.sites) := fun k h₁ h₂ q => by
  have := h k (by omega) (by simp only [Tm.sites]; omega) q
  rwa [Tm.place, ite_eq_right (by omega)] at this

theorem Placed.bound {e : Tm Γ a} {e' : Tm (.shared a :: Γ) b} (h : Placed P (.letS e e') π s n) :
    Placed P e π s n := fun k h₁ h₂ q => by
  have := h k h₁ (by simp only [Tm.sites]; omega) q
  rwa [Tm.place, ite_eq_left h₂] at this

theorem Placed.body {e : Tm Γ a} {e' : Tm (.shared a :: Γ) b} (h : Placed P (.letS e e') π s n) :
    Placed P e' (.cons (b := .shared a) () π) s (n + e.sites) := fun k h₁ h₂ q => by
  have := h k (by omega) (by simp only [Tm.sites]; omega) q
  rwa [Tm.place, ite_eq_right (by omega)] at this

end Places

/-! ## The simulation (K7) -/

section Main

variable (P : ID → Option Nat) (lvl : Nat) (ks₀ : List Bool)

/-- **K7 at the fuel `f`**, for every program, environment, heap, map and list of alternatives. -/
def Sim (f : Nat) : Prop :=
  ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) {ρ : Env Γ} {τ : Row kics.Name Γ} {γ : Row (fun _ => Nat) Γ}
    {π : Row PlaceName Γ} {s : Supply} {n : Nat} {B : Nat → Prop} {W : World} {st : State}
    {D : DecisionMap} {ks : List Bool}, t.cost γ ≤ f → EnvR lvl W ρ τ γ π → Placed P t π s n →
    Busy B W (t.cost γ) → Inv P lvl ks₀ B W st D ks → Safe B (Reg s n (n + t.sites)) W st.heap D →
    Same P (After P lvl ks₀ B W st.heap D (Reg s n (n + t.sites)) (t.cost γ) (tr kics lvl t τ s n))
      (eval f t ρ st) (walk a (tr kics lvl t τ s n) D ks)

variable {P lvl ks₀}

/-- **A demand of a cell.** The first runs it, a later one finds it done; the other side meets open
choices, or none. -/
theorem force_sim {f : Nat} (IH : Sim P lvl ks₀ f) {B : Nat → Prop} {W : World} {st : State}
    {D : DecisionMap} {ks : List Bool} {p : Nat} {a : Ty} {x : L a} {r : Nat} {R : ID → Prop}
    (hp : W[p]? = some ⟨a, x, r, R⟩) (hr : r ≤ f) (hB : Busy B W (r + 1))
    (hI : Inv P lvl ks₀ B W st D ks) :
    Same P (After P lvl ks₀ B W st.heap D (fun _ => False) r x)
      (forceWith (fun c => eval f c.tm c.env) p st) (walk a x D ks) := by
  have hBp : ¬ B p := hB.not hp (Nat.lt_succ_self r)
  obtain ⟨c, hc, hg⟩ := hI.good p _ hp hBp
  unfold forceWith
  rw [hc]
  cases c with
  | done w =>
    cases hg with | mk hw hy =>
    rw [hy D (Ext.refl D) ks]
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    exact ⟨hI, Ext.refl D, hw, hy, fun Q _ hs => hs⟩
  | todo c =>
    have hs := hI.apart p _ c hp hBp hc
    cases hg with | @mk Γ _ t ρ τ γ π s n hρ hP =>
    have hB' : Busy (fun q => B q ∨ q = p) W (t.cost γ) := by
      rintro q (hq | rfl)
      · obtain ⟨e, he, h⟩ := hB q hq
        exact ⟨e, he, Nat.le_of_succ_le h⟩
      · exact ⟨_, hp, Nat.le_refl _⟩
    refine Same.finish (IH t hr hρ hP hB' (hI.busier fun _ => .inl) hs) ?_
    rintro w st' y D' ks' ⟨l, hI', hD, hw, hy, hf⟩
    have hp' := world_append hp l
    refine ⟨l, hI'.put hp' (.mk hw hy), hD, hw, hy, fun Q _ hsQ => ?_⟩
    exact (hf Q (hsQ.apart p _ _ hp hBp hc) (hsQ.busier fun _ => .inl)).put (hI'.len ▸ world_lt hp') w

theorem Settled.fst {a b : Ty} {x : L (.pair a b)} {D : DecisionMap} {u : L a} {v : L b}
    (h : Settled x D (u, v)) {y : Head a} (h' : Settled u D y) :
    Settled (fst.L lvl (show Pair.L (L a) (L b) from x)) D y := fun D' hD ks => by
  have e : walkPair (show Pair.L (L a) (L b) from x) D' ks = .ok (u, v) D' ks := h D' hD ks
  rw [walk_fst _ _ _ _ (by rw [e]; nofun), e]
  exact h' D' hD ks

theorem Settled.snd {a b : Ty} {x : L (.pair a b)} {D : DecisionMap} {u : L a} {v : L b}
    (h : Settled x D (u, v)) {y : Head b} (h' : Settled v D y) :
    Settled (sndL lvl (show Pair.L (L a) (L b) from x)) D y := fun D' hD ks => by
  have e : walkPair (show Pair.L (L a) (L b) from x) D' ks = .ok (u, v) D' ks := h D' hD ks
  rw [walk_snd _ _ _ _ (by rw [e]; nofun), e]
  exact h' D' hD ks

theorem Settled.ite {a : Ty} {c : Bool.L} {e₀ e₁ : Unit → L a} {D : DecisionMap} {b : Bool}
    (h : Settled (a := .bit) c D b) {y : Head a}
    (h' : Settled (match b with | false => e₀ () | true => e₁ ()) D y) :
    Settled (iteL lvl e₀ e₁ c) D y := fun D' hD ks => by
  have e : walkBit c D' ks = .ok b D' ks := h D' hD ks
  rw [walk_ite _ _ _ _ _ _ (by rw [e]; nofun), e]
  cases b <;> exact h' D' hD ks

theorem Settled.choice {a : Ty} {i : ID} {x y : Unit → L a} {D : DecisionMap} {k : Bool}
    (hi : D.lookup i = some (dec k)) {z : Head a}
    (h : Settled (match k with | false => x () | true => y ()) D z) : Settled (choice2 i x y) D z :=
  fun D' hD ks => by
    refine (walk_choice ..).trans ?_
    unfold atChoice
    rw [hD _ _ hi]
    cases k <;> exact h D' hD ks

/-- Going on with a part `t'` of a program after a step. -/
theorem Sim.next {f : Nat} (IH : Sim P lvl ks₀ f) {B : Nat → Prop} {W W₁ : World} {h : List Cell}
    {st₁ : State} {D D₁ : DecisionMap} {ks₁ : List Bool} {Q₁ Q₀ : ID → Prop} {r : Nat} {a : Ty}
    {x : L a} {Γ : Ctx} {t : Tm Γ a} {ρ : Env Γ} {τ : Row kics.Name Γ} {γ : Row (fun _ => Nat) Γ}
    {π : Row PlaceName Γ} {s : Supply} {n : Nat} (hf : t.cost γ ≤ f) (hρ : EnvR lvl W₁ ρ τ γ π)
    (hP : Placed P t π s n) (hB : Busy B W₁ r) (hI : Inv P lvl ks₀ B W₁ st₁ D₁ ks₁)
    (hs₁ : Safe B (Reg s n (n + t.sites)) W₁ st₁.heap D₁) (hW : ∃ l, W₁ = W ++ l) (hD : Ext D D₁)
    (hs : ∀ Q : ID → Prop, (∀ i, Q i → ¬ Q₁ i) → Safe B Q W h D → Safe B Q W₁ st₁.heap D₁)
    (hQ₁ : ∀ i, Q₁ i → Q₀ i) (hQ₂ : ∀ i, Reg s n (n + t.sites) i → Q₀ i) (hr : t.cost γ ≤ r)
    (hx : ∀ {D₂ y}, Ext D₁ D₂ → Settled (tr kics lvl t τ s n) D₂ y → Settled x D₂ y) :
    Same P (After P lvl ks₀ B W h D Q₀ r x) (eval f t ρ st₁)
      (walk a (tr kics lvl t τ s n) D₁ ks₁) :=
  (IH t hf hρ hP (hB.weaken hr) hI hs₁).imp fun _ _ _ _ _ h₂ =>
    h₂.widen hW hD hs hQ₁ hQ₂ hr hx

/-- **K7.** The evaluator and the search go step by step, for every program in every environment. -/
theorem eval_sim : ∀ f : Nat, Sim P lvl ks₀ f
  | 0 => by
    intro t ρ τ γ π s n B W st D ks hf
    exact absurd hf (by have := t.cost_pos γ; omega)
  | f + 1 => by
    rename_i Γ a
    have IH := @eval_sim f
    intro t ρ τ γ π s n B W st D ks hf hρ hP hB hI hs
    cases t with
    | lit b =>
      cases b <;> exact ⟨[], by
        rw [List.append_nil]
        exact ⟨hI, Ext.refl D, rfl, fun _ _ _ => rfl, fun _ _ h => h⟩⟩
    | choice i e₀ e₁ =>
      simp only [Tm.cost] at hf hB ⊢
      have hopen : Reg s n (n + (Tm.choice i e₀ e₁).sites)
          (.prog ((n + e₀.sites + e₁.sites) :: s)) :=
        ⟨[], _, rfl, by omega, by simp only [Tm.sites]; omega⟩
      have hl := hs.fresh _ hopen
      have key : walk a (tr kics lvl (.choice i e₀ e₁) τ s n) D ks = match ks with
          | [] => .need (.prog ((n + e₀.sites + e₁.sites) :: s))
          | k :: ks => walk a (match k with
              | false => tr kics lvl e₀ τ s n
              | true => tr kics lvl e₁ τ s (n + e₀.sites))
              ((.prog ((n + e₀.sites + e₁.sites) :: s), dec k) :: D) ks := by
        refine (walk_choice (a := a) (.prog ((n + e₀.sites + e₁.sites) :: s)) [0, 0] _ D ks).trans ?_
        unfold atChoice
        rw [hl]
        cases ks with
        | nil => rfl
        | cons k ks => cases k <;> rfl
      rw [key]
      obtain ⟨hp, input, lg⟩ := st
      cases hI.input
      cases input with
      | nil => exact hP.choice
      | cons k ks =>
        have hI' := hI.take hP.choice hopen hs
        have hD : Ext D ((_, dec k) :: D) := Ext.cons hl (dec k)
        have hk : DecisionMap.lookup ((.prog ((n + e₀.sites + e₁.sites) :: s), dec k) :: D)
            (.prog ((n + e₀.sites + e₁.sites) :: s)) = some (dec k) := Grows.lookup_cons_self ..
        have hW : ∃ l, W = W ++ l := ⟨[], (List.append_nil W).symm⟩
        cases k
        · refine Sim.next IH (Q₁ := fun j => j = .prog ((n + e₀.sites + e₁.sites) :: s)) (by omega) hρ
            hP.choice₀ hB hI' ?_ hW hD (fun Q hQ h => h.decide (fun h => hQ _ h rfl) _) ?_ ?_ (by omega)
            fun hD₂ h => Settled.choice (x := fun _ => tr kics lvl e₀ τ s n)
              (y := fun _ => tr kics lvl e₁ τ s (n + e₀.sites)) (hD₂ _ _ hk) h
          · refine (hs.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega)).decide ?_ _
            exact fun h => h.apart (Nat.le_refl (n + e₀.sites)) ⟨[], _, rfl, by omega, Nat.lt_succ_self _⟩
          · rintro _ rfl; exact hopen
          · exact fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega)
        · refine Sim.next IH (Q₁ := fun j => j = .prog ((n + e₀.sites + e₁.sites) :: s)) (by omega) hρ
            hP.choice₁ hB hI' ?_ hW hD (fun Q hQ h => h.decide (fun h => hQ _ h rfl) _) ?_ ?_ (by omega)
            fun hD₂ h => Settled.choice (x := fun _ => tr kics lvl e₀ τ s n)
              (y := fun _ => tr kics lvl e₁ τ s (n + e₀.sites)) (hD₂ _ _ hk) h
          · refine (hs.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)).decide ?_ _
            exact fun h => h.apart (Nat.le_refl (n + e₀.sites + e₁.sites))
              ⟨[], _, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
          · rintro _ rfl; exact hopen
          · exact fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)
    | ite c e₀ e₁ =>
      simp only [Tm.cost] at hf hB ⊢
      have hc := IH c (by omega) hρ hP.cond (hB.weaken (by omega)) hI
        (hs.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
      rw [show walk a (tr kics lvl (.ite c e₀ e₁) τ s n) D ks = _ from
        walk_ite lvl (fun _ => tr kics lvl e₀ τ s (n + c.sites))
          (fun _ => tr kics lvl e₁ τ s (n + c.sites + e₀.sites)) (tr kics lvl c τ s n) D ks hc.not_bad]
      refine Same.bind hc ?_
      rintro w st₁ b D₁ ks₁ ⟨l, hI₁, hD, hw, hy, hs₁⟩
      cases (show w = .lit b from hw)
      cases b
      · refine Sim.next IH (Q₁ := Reg s n (n + c.sites)) (by omega) (hρ.mono l) hP.ite₀
          (hB.mono (Nat.le_refl _) l) hI₁ ?_ ⟨l, rfl⟩ hD hs₁
          (fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
          (fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)) (by omega)
          fun hD₂ h => Settled.ite (hy.ext hD₂) h
        exact hs₁ _ (fun i h h' => h'.apart (Nat.le_refl _) h)
          (hs.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
      · refine Sim.next IH (Q₁ := Reg s n (n + c.sites)) (by omega) (hρ.mono l) hP.ite₁
          (hB.mono (Nat.le_refl _) l) hI₁ ?_ ⟨l, rfl⟩ hD hs₁
          (fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
          (fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)) (by omega)
          fun hD₂ h => Settled.ite (hy.ext hD₂) h
        exact hs₁ _ (fun i h h' => h'.apart (by omega) h)
          (hs.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
    | pair e₁ e₂ =>
      simp only [Tm.cost] at hf hB ⊢
      obtain ⟨hI₁, hs₁⟩ := hI.push (.mk hρ hP.pair₁)
        (hs.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
      obtain ⟨hI₂, hs₂⟩ := hI₁.push (.mk (hρ.mono _) hP.pair₂)
        (hs₁ _ (fun i h h' => h'.apart (Nat.le_refl _) h)
          (hs.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)))
      rw [List.append_assoc] at hI₂ hs₂
      refine ⟨_, hI₂, Ext.refl D, ⟨_, _, rfl, ⟨e₁.cost γ, Reg s n (n + e₁.sites), by omega, ?_⟩,
        ⟨e₂.cost γ, Reg s (n + e₁.sites) (n + e₁.sites + e₂.sites), by omega, ?_⟩⟩, fun _ _ _ => rfl,
        fun Q hQ h => hs₂ Q (fun i hi h' => hQ i hi ?_) (hs₁ Q (fun i hi h' => hQ i hi ?_) h)⟩
      · rw [hI.len, ← List.append_assoc]
        exact world_append (world_new W _) _
      · rw [hI.len, ← List.append_assoc]
        have := world_new (W ++ [⟨_, tr kics lvl e₁ τ s n, e₁.cost γ, Reg s n (n + e₁.sites)⟩])
          ⟨_, tr kics lvl e₂ τ s (n + e₁.sites), e₂.cost γ, Reg s (n + e₁.sites) (n + e₁.sites + e₂.sites)⟩
        rwa [List.length_append] at this
      · exact Reg.mono (by omega) (by simp only [Tm.sites]; omega) h'
      · exact Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega) h'
    | fst e =>
      simp only [Tm.cost] at hf hB ⊢
      have he := IH e (by omega) hρ hP (hB.weaken (by omega)) hI hs
      rw [show walk a (tr kics lvl (.fst e) τ s n) D ks = _ from walk_fst lvl _ D ks he.not_bad]
      refine Same.bind he ?_
      rintro w st₁ ⟨u, v⟩ D₁ ks₁ ⟨l, hI₁, hD, ⟨p, q, rfl, ⟨r, R, hr, hp⟩, _⟩, hy, hs₁⟩
      refine (force_sim IH hp (by omega) (hB.mono (by omega) l) hI₁).imp fun _ _ _ _ _ h₂ => ?_
      exact h₂.widen ⟨l, rfl⟩ hD hs₁ (fun _ h => h) (fun _ h => h.elim) (by omega)
        fun hD₂ h => (hy.ext hD₂).fst h
    | snd e =>
      simp only [Tm.cost] at hf hB ⊢
      have he := IH e (by omega) hρ hP (hB.weaken (by omega)) hI hs
      rw [show walk a (tr kics lvl (.snd e) τ s n) D ks = _ from walk_snd lvl _ D ks he.not_bad]
      refine Same.bind he ?_
      rintro w st₁ ⟨u, v⟩ D₁ ks₁ ⟨l, hI₁, hD, ⟨p, q, rfl, _, ⟨r, R, hr, hp⟩⟩, hy, hs₁⟩
      refine (force_sim IH hp (by omega) (hB.mono (by omega) l) hI₁).imp fun _ _ _ _ _ h₂ => ?_
      exact h₂.widen ⟨l, rfl⟩ hD hs₁ (fun _ h => h) (fun _ h => h.elim) (by omega)
        fun hD₂ h => (hy.ext hD₂).snd h
    | var x =>
      simp only [Tm.cost] at hf hB ⊢
      obtain ⟨R, hp⟩ := hρ.shared x
      refine (force_sim IH hp (by omega) (hB.weaken (by omega)) hI).imp fun _ _ _ _ _ h₂ => ?_
      exact h₂.widen (Q₁ := fun _ => False) ⟨[], (List.append_nil W).symm⟩ (Ext.refl D) (fun _ _ h => h)
        (fun _ h => h.elim) (fun _ h => h.elim) (by omega) fun _ h => h
    | call x =>
      simp only [Tm.cost] at hf hB ⊢
      obtain ⟨Γ', t, ρ', τ', γ', π', e, hρ', hτ, hγ, hπ⟩ := hρ.named x
      show Same P _ (eval f (ρ.codeOf x).tm (ρ.codeOf x).env st) (walk a (τ.get x (n :: s)) D ks)
      rw [show tr kics lvl (.call x) τ s n = τ.get x (n :: s) from rfl]
      rw [e, hτ]
      rw [hγ] at hf hB ⊢
      refine Sim.next IH (t := t) (Q₁ := fun _ => False) (by omega) hρ' ?_ hB hI
        (hs.sub fun i h => h.inner) ⟨[], (List.append_nil W).symm⟩ (Ext.refl D) (fun _ _ h => h)
        (fun _ h => h.elim) (fun i h => h.inner) (by omega) fun _ h => h
      intro k _ hk q
      have := hP n (Nat.le_refl _) (Nat.lt_succ_self _) (q ++ [k])
      rw [List.append_assoc, List.reverse_append] at this
      refine this.trans ?_
      refine (ite_eq_left rfl).trans ?_
      show π.get x k q.reverse = _
      rw [hπ]
    | letS e e' =>
      simp only [Tm.cost] at hf hB ⊢
      obtain ⟨hI₁, hs₁⟩ := hI.push (.mk hρ hP.bound)
        (hs.sub fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
      have hr : e'.cost (.cons (e.cost γ) γ) ≤ max (e.cost γ) (e'.cost (.cons (e.cost γ) γ)) :=
        Nat.le_max_right ..
      refine Sim.next IH (Q₁ := Reg s n (n + e.sites)) (Nat.le_trans hr (by omega))
        (.cell (by rw [hI.len]; exact world_new W _) (hρ.mono _)) hP.body
        (hB.mono (Nat.le_refl _) _) hI₁ ?_ ⟨_, rfl⟩ (Ext.refl D) hs₁
        (fun i => Reg.mono (Nat.le_refl _) (by simp only [Tm.sites]; omega))
        (fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega)) (Nat.le_trans hr (by omega))
        fun _ h => h
      exact hs₁ _ (fun i h h' => h'.apart (Nat.le_refl _) h)
        (hs.sub fun i => Reg.mono (by omega) (by simp only [Tm.sites]; omega))
    | letN e e' =>
      simp only [Tm.cost] at hf hB ⊢
      have hr : e'.cost (.cons (e.cost γ) γ) ≤ max (e.cost γ) (e'.cost (.cons (e.cost γ) γ)) :=
        Nat.le_max_right ..
      exact Sim.next IH (Q₁ := fun _ => False) (Nat.le_trans hr (by omega)) (.code e hρ) hP hB hI hs
        ⟨[], (List.append_nil W).symm⟩ (Ext.refl D) (fun _ _ h => h) (fun _ h => h.elim) (fun _ h => h)
        (Nat.le_trans hr (by omega)) fun _ h => h

end Main

end Cleap.Trace
