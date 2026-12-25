import Cleap.Bridge.REP19Label
import Cleap.Bridge.REP22Alias

/-!
# Cleap.Bridge.REP22Drop: the direction of an alias never decides whether a branch is dropped (step REP22)

doc/TASK-LEAN-AFTER-526.md, "REP22". `label S r f b` is the label that the leaf check gives a finished branch, with the solver of
the default schedule at radius `r` and credit `f` (`Cleap.Bridge.REP19Label`). `none` is "dropped".

* **More recorded, never fewer drops** (`dropped_known`): if `c` records every entry of `b`'s map and has every atom of `b`'s log,
  and `b` is dropped, then so is `c`. In particular a branch that is dropped stays so when it grows (`dropped_extends`).
* **Twins are dropped together** (`dropped_twin`), at every credit. So reversing aliases never matters.
* **Nothing weaker will do** (`separates`): where one map joins two numbers and the other doesn't, there is a log of one atom that
  is dropped on the first and never on the second, even if the maps have the same models.

The reason (`crossing_log`): of the two atoms that refute a store, one always comes from the log. So the column in question is a
representative that the log mentions, and the extra columns that a direction may add never take part.
-/

namespace Cleap.REP22

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP19 Cleap.REP10

/-! ## Atoms that bound one column -/

/-- The atom has one column, with the coefficient 1 or -1. -/
def Single (a : Atom) (k : Nat) : Prop := ∃ c : Int, (c = 1 ∨ c = -1) ∧ single a.lin.coeffs = some (k, c)

theorem single_upper {a : Atom} {k : Nat} {m u : Int} (h : upperB a = some (k, m, u)) : Single a k := by
  rcases upperB_eq_some_iff.mp h with ⟨s, _⟩ | ⟨p, rfl, s, _⟩
  · exact ⟨1, .inl rfl, s⟩
  · exact ⟨-1, .inr rfl, s⟩

theorem single_lower {a : Atom} {k : Nat} {m l : Int} (h : lowerB a = some (k, m, l)) : Single a k := by
  rcases lowerB_eq_some_iff.mp h with ⟨s, _⟩ | ⟨p, rfl, s, _⟩
  · exact ⟨-1, .inr rfl, s⟩
  · exact ⟨1, .inl rfl, s⟩

/-- What such an atom says about any two valuations. -/
theorem Single.eval {a : Atom} {k : Nat} (h : Single a k) :
    ∃ c : Int, (c = 1 ∨ c = -1) ∧ ∀ ρ, a.lin.eval ρ = c * ρ k + a.lin.const := by
  obtain ⟨c, u, s⟩ := h
  exact ⟨c, u, fun ρ => by rw [Lin.eval, single_dot _ s]⟩

/-- The valuation that is 1 at `k` and 0 elsewhere. -/
def unit (k : Nat) : Nat → Int := fun n => if n = k then 1 else 0

theorem nonneg_eval (i : Nat) (ρ : Nat → Int) : (nonneg i).lin.eval ρ = - ρ i := by
  simp only [nonneg, Atom.lin, Lin.eval_sub, Lin.eval_const', Lin.eval_var]; omega

/-- A row whose form is `d · x_i` for a `d` that isn't 0 has the column `i`. -/
theorem col_of_eval {a : Atom} {k i : Nat} {d : Int} (_ : d ≠ 0) (e : ∀ ρ, a.lin.eval ρ = d * ρ i) (h : Single a k) : k = i := by
  obtain ⟨c, u, s⟩ := h.eval
  have z := s fun _ => 0
  have o := s (unit k)
  rw [e] at z o
  simp only [unit, ite_true] at o
  by_cases q : k = i
  · exact q
  · rw [ite_eq_right fun x => q x.symm] at o; omega

section Rows

variable {D : DecisionMap} {U : List ID} {w : ID}

/-- **The rows of a map bound a column in two ways only**: `0 ≤ x`, and `x = 0` for an unknown that is decided to be zero. An
alias and a successor have two columns. -/
theorem row_single {a : Atom} {k : Nat} (m : a ∈ entryAtoms D U w) (h : Single a k) : k = idxIn U w ∧
    (a = nonneg (idxIn U w) ∨ a = .eq (Lin.var (idxIn U w)) ∧ lookupDec w D = some (.ctor 0 0)) := by
  have two : ∀ (i j : Nat) (d : Int), (∀ ρ, a.lin.eval ρ = ρ i - ρ j - d) → False := fun i j d e => by
    obtain ⟨c, u, s⟩ := h.eval
    have z := s fun _ => 0
    have o := s fun _ => 1
    rw [e] at z o
    omega
  unfold entryAtoms at m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨col_of_eval (d := -1) (by decide) (fun ρ => by rw [nonneg_eval]; omega) h, .inl rfl⟩
  · split at m
    · rename_i j _
      cases List.mem_singleton.mp m
      exact (two (idxIn U w) (idxIn U j) 0 fun ρ => by simp only [Atom.lin, Lin.eval_sub, Lin.eval_var, Int.sub_zero]).elim
    · rename_i l
      cases List.mem_singleton.mp m
      exact ⟨col_of_eval (d := 1) (by decide) (fun ρ => by simp only [Atom.lin, Lin.eval_var, Int.one_mul]) h, .inr ⟨rfl, l⟩⟩
    · cases List.mem_singleton.mp m
      exact (two (idxIn U w) (idxIn U (.arg 0 w)) 1 fun ρ => by simp only [Atom.lin, Lin.eval_sub, Lin.eval_var, Lin.eval_const']).elim
    · cases m

theorem row_zero {a : Atom} {k : Nat} (m : a ∈ entryAtoms D U w) (h : Single a k) : a.holds fun _ => 0 := by
  rcases (row_single m h).2 with rfl | ⟨rfl, _⟩
  · have := nonneg_eval (idxIn U w) fun _ => 0
    simp only [nonneg, Atom.lin, Atom.holds] at this ⊢; omega
  · simp only [Atom.holds, Lin.eval_var]

end Rows

/-! ## The store of a branch -/

/-- What the store consists of: rows of the map, and atoms of the log over representatives. -/
theorem mem_store {S : TypingCtx} {b : Branch} {Γ : List Atom} (e : store S b = some Γ) {a : Atom} : a ∈ Γ ↔
    (∃ w ∈ interned b.map b.clog.cols, a ∈ entryAtoms b.map (interned b.map b.clog.cols) w) ∨
    ∃ x ∈ b.log.map Prod.snd, a = (x.rename b.map.canon).toAtom b.clog.cols := by
  obtain ⟨E, x, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [List.mem_append, (exactStore_spec x).2.2]
  refine or_congr ?_ ?_
  · simp only [List.mem_flatMap, mem_nubID]
  · constructor
    · intro h
      obtain ⟨⟨g, y⟩, m, rfl⟩ := List.mem_map.mp h
      obtain ⟨z, mz, q⟩ := mem_clog.mp ⟨g, m⟩
      exact ⟨z, mz, by rw [q]⟩
    · rintro ⟨z, mz, rfl⟩
      obtain ⟨g, m⟩ := mem_clog.mpr ⟨z, mz, rfl⟩
      exact List.mem_map_of_mem m

/-- A log atom with one column has a column of the log. -/
theorem log_col {b : Branch} {x : LinAtom} (m : x ∈ b.log.map Prod.snd) {k : Nat}
    (h : Single ((x.rename b.map.canon).toAtom b.clog.cols) k) : k < b.clog.cols.length := by
  obtain ⟨_, _, s⟩ := h
  obtain ⟨g, m⟩ := mem_clog.mpr ⟨x, m, rfl⟩
  exact Nat.lt_of_lt_of_le (single_lt _ s) (atomsWithin_iff.mp (AtomLog.atomsWithin b.clog) _ (List.mem_map_of_mem m))

/-- **One of the two crossing atoms comes from the log.** The rows of a map alone never cross, since all their one-column rows
hold at zero. -/
theorem crossing_log {S : TypingCtx} {b : Branch} {Γ : List Atom} (e : store S b = some Γ) {p q : Atom} (mp : p ∈ Γ) (mq : q ∈ Γ)
    {k : Nat} {m u m' l : Int} (hp : upperB p = some (k, m, u)) (hq : lowerB q = some (k, m', l)) (lt : u < l) :
    k < b.clog.cols.length ∧ ∃ x ∈ b.log.map Prod.snd, Single ((x.rename b.map.canon).toAtom b.clog.cols) k := by
  have sp := single_upper hp
  have sq := single_lower hq
  rcases (mem_store e).mp mp with ⟨w, _, r⟩ | ⟨x, h, rfl⟩
  · rcases (mem_store e).mp mq with ⟨w', _, r'⟩ | ⟨x, h, rfl⟩
    · obtain ⟨c, e, _⟩ := crossing_closes (Γ := [p, q])
        ⟨p, List.mem_cons_self, q, List.mem_cons_of_mem _ List.mem_cons_self, k, m, u, m', l, hp, hq, lt⟩ 0
      refine absurd (fun a h => ?_) (checkClose_sound e fun _ => 0)
      rcases List.mem_cons.mp h with rfl | h
      · exact row_zero r sp
      · cases List.mem_singleton.mp h; exact row_zero r' sq
    · exact ⟨log_col h sq, x, h, sq⟩
  · exact ⟨log_col h sp, x, h, sp⟩

/-! ## From one map to another that records it -/

theorem linOf_map {V W : List ID} {g : ID → ID} {f : Nat → Nat} (ρ : Nat → Int) : ∀ {ts : List (ID × Int)},
    (∀ t ∈ ts, f (idxIn V t.1) = idxIn W (g t.1)) →
    (LinAtom.linOf W (ts.map fun t => (g t.1, t.2))).eval ρ = (LinAtom.linOf V ts).eval (ρ ∘ f)
  | [], _ => rfl
  | (x, c) :: ts, h => by
    simp only [List.map_cons, LinAtom.linOf, Lin.eval_add, Lin.eval_scale, linOf_map ρ fun t m => h t (List.mem_cons_of_mem _ m),
      ← h _ List.mem_cons_self, var_ren]

theorem toAtom_map {V W : List ID} {g : ID → ID} {f : Nat → Nat} {a : LinAtom} (h : ∀ x ∈ a.refs, f (idxIn V x) = idxIn W (g x)) :
    Carries f (a.toAtom V) ((a.rename g).toAtom W) := by
  have k : ∀ ρ, (LinAtom.linOf W (a.rename g).terms).eval ρ = (LinAtom.linOf V a.terms).eval (ρ ∘ f) := fun ρ =>
    linOf_map ρ fun t m => h _ (List.mem_map_of_mem m)
  unfold LinAtom.toAtom
  rw [show (a.rename g).rel = a.rel from rfl, show (a.rename g).const = a.const from rfl]
  cases a.rel <;> intro ρ <;> simp only [Lin.eval_add, Lin.eval_const', k ρ]

/-- **A crossing goes along with what is recorded.** No premise on the maps. -/
theorem crossing_known {S : TypingCtx} {b c : Branch} (h : Known b.map c.map)
    (sub : ∀ a ∈ b.log.map Prod.snd, a ∈ c.log.map Prod.snd) {Γ Δ : List Atom} (e : store S b = some Γ) (e' : store S c = some Δ) :
    Crossing Γ → Crossing Δ := by
  rintro ⟨p, mp, q, mq, k, m, u, m', l, hp, hq, lt⟩
  have small := (crossing_log e mp mq hp hq lt).1
  -- a column of `b`'s log goes to the column of the name's representative in `c`
  let φ : Nat → Nat := fun i => idxIn c.clog.cols (c.map.canon (b.clog.cols.getD i (.prog [])))
  have at' : ∀ {x}, x ∈ b.clog.cols → φ (idxIn b.clog.cols x) = idxIn c.clog.cols (c.map.canon x) := fun {x} m => by
    dsimp only [φ]; rw [List.getD_eq_getElem?_getD, getElem?_idxIn m]; rfl
  have there : ∀ {x}, x ∈ b.clog.cols → c.map.canon x ∈ c.clog.cols := fun {x} m => by
    obtain ⟨a, ma, r⟩ := mem_cols.mp m
    obtain ⟨y, my, q⟩ := mem_clog.mp ma
    subst q
    rw [LinAtom.refs_rename] at r
    obtain ⟨z, r, q⟩ := List.mem_map.mp r
    rw [← q, h.canon]
    refine mem_cols.mpr ⟨_, mem_clog.mpr ⟨y, sub y my, rfl⟩, ?_⟩
    rw [LinAtom.refs_rename]; exact List.mem_map_of_mem r
  have carry : ∀ a ∈ Γ, Single a k → ∃ a' ∈ Δ, Carries φ a a' := by
    intro a m s
    rcases (mem_store e).mp m with ⟨w, mw, r⟩ | ⟨x, mx, rfl⟩
    · obtain ⟨rfl, r⟩ := row_single r s
      have w' : w ∈ b.clog.cols := by
        have i := getElem?_idxIn mw
        exact List.mem_of_getElem? ((List.getElem?_append_left small).symm.trans i)
      have col : idxIn (interned b.map b.clog.cols) w = idxIn b.clog.cols w := idx_prefix w'
      have col' : idxIn (interned c.map c.clog.cols) (c.map.canon w) = idxIn c.clog.cols (c.map.canon w) := idx_prefix (there w')
      have mc : c.map.canon w ∈ interned c.map c.clog.cols := List.mem_append_left _ (there w')
      rcases r with rfl | ⟨rfl, l⟩
      · refine ⟨nonneg (idxIn c.clog.cols (c.map.canon w)), (mem_store e').mpr (.inl ⟨_, mc, ?_⟩), fun ρ => ?_⟩
        · rw [← col']; exact List.mem_cons_self
        · simp only [Lin.eval_sub, Lin.eval_const', Lin.eval_var, col, Function.comp_apply, at' w']
      · refine ⟨.eq (Lin.var (idxIn c.clog.cols (c.map.canon w))), (mem_store e').mpr (.inl ⟨_, mc, ?_⟩), fun ρ => ?_⟩
        · have d : lookupDec (c.map.canon w) c.map = some (.ctor 0 0) :=
            (lookupDec_eq _ _).trans (h _ (lookupDec_mem l))
          simp only [entryAtoms, d, col']
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · simp only [Lin.eval_var, col, Function.comp_apply, at' w']
    · refine ⟨(x.rename c.map.canon).toAtom c.clog.cols, (mem_store e').mpr (.inr ⟨x, sub x mx, rfl⟩), ?_⟩
      have two : x.rename c.map.canon = (x.rename b.map.canon).rename c.map.canon := by
        simp only [LinAtom.rename, List.map_map, Function.comp_def, h.canon]
      rw [two]
      refine toAtom_map fun y r => at' ?_
      exact mem_cols.mpr ⟨_, mem_clog.mpr ⟨x, mx, rfl⟩, r⟩
  obtain ⟨p', mp', cp⟩ := carry p mp (single_upper hp)
  obtain ⟨q', mq', cq⟩ := carry q mq (single_lower hq)
  exact ⟨p', mp', q', mq', φ k, m, u, m', l, cp.upperB hp, cq.lowerB hq, lt⟩

/-! ## Labels -/

section Labels

variable {S : TypingCtx} {b c : Branch}

/-- **What is dropped stays dropped where more is recorded**, at every radius and credit. -/
theorem dropped_known (vc : c.Valid S) (h : Known b.map c.map) (sub : ∀ a ∈ b.log.map Prod.snd, a ∈ c.log.map Prod.snd)
    {r f : Nat} (d : label S r f b = none) : label S r f c = none := by
  obtain ⟨n, Γ, e, p, x⟩ := label_dropped.mp d
  obtain ⟨Δ, e'⟩ := store_valid vc
  refine label_dropped.mpr ⟨fun z => ?_, Δ, e', p, crossing_known h sub e e' x⟩
  cases y : b.log with
  | nil => exact n y
  | cons a A => have := sub a.2 (by rw [y]; exact List.mem_cons_self); rw [z] at this; cases this

/-- **A dropped branch can't come back**: a valid branch with more entries and more atoms is dropped too. -/
theorem dropped_extends (vc : c.Valid S) (map : ∀ e ∈ b.map, e ∈ c.map) (log : ∀ e ∈ b.log, e ∈ c.log) {r f : Nat}
    (d : label S r f b = none) : label S r f c = none :=
  dropped_known vc (.of_sub vc.ws map) (fun _ m => let ⟨e, m, q⟩ := List.mem_map.mp m; q ▸ List.mem_map_of_mem (log e m)) d

/-- **Twins are dropped together**, at every radius and credit. The logs need the same atoms; order, keys and repetitions are free. -/
theorem dropped_twin (vb : b.Valid S) (vc : c.Valid S) (h : Twin b.map c.map)
    (atoms : ∀ a, a ∈ b.log.map Prod.snd ↔ a ∈ c.log.map Prod.snd) (r f : Nat) : label S r f b = none ↔ label S r f c = none :=
  ⟨dropped_known vc h.to fun a => (atoms a).mp, dropped_known vb h.back fun a => (atoms a).mpr⟩

/-- With one log, twins are also related as REP10 asks, so a point that one has at some credit the other has from `enough` on. -/
theorem same_twin (h : Twin b.map c.map) (log : c.log = b.log) (keys : (b.log.map Prod.fst).Nodup) : SameBranch b c :=
  ⟨h.same, keys, log ▸ keys, fun g => by rw [log]⟩

end Labels

/-! ## Nothing weaker will do -/

/-- `2x - y ≤ -1`. If `x` and `y` are one number this is `x ≤ -1`. -/
def tie (x y : ID) : LinAtom := ⟨[(x, 2), (y, -1)], 1, .le⟩

theorem tie_eval (V : List ID) (x y : ID) (ρ : Nat → Int) :
    ((tie x y).toAtom V).lin.eval ρ = 2 * ρ (idxIn V x) - ρ (idxIn V y) + 1 := by
  simp only [tie, LinAtom.toAtom, Atom.lin, LinAtom.linOf, Lin.eval_add, Lin.eval_scale, Lin.eval_var, Lin.eval_const']
  simp only [Lin.eval, dot]
  omega

/-- **Two numbers joined in one map and not in the other**: one atom tells the maps apart. It is dropped by the first call where they
are joined, and at no credit where they aren't. -/
theorem separates {S : TypingCtx} {D E : DecisionMap} {x y g : ID} (vD : Branch.Valid S ⟨D, [(g, tie x y)]⟩)
    (j : D.canon x = D.canon y) (n : E.canon x ≠ E.canon y) (r f : Nat) :
    label S r (f + 1) ⟨D, [(g, tie x y)]⟩ = none ∧ label S r f ⟨E, [(g, tie x y)]⟩ ≠ none := by
  constructor
  · obtain ⟨Γ, e⟩ := store_valid vD
    refine label_dropped.mpr ⟨by simp, Γ, e, Nat.succ_pos _, ?_⟩
    have m : D.canon x ∈ (Branch.clog ⟨D, [(g, tie x y)]⟩).cols :=
      mem_cols.mpr ⟨(tie x y).rename D.canon, ⟨g, List.mem_cons_self⟩, List.mem_cons_self⟩
    have hi := (mem_store e).mpr (.inr ⟨tie x y, List.mem_cons_self, rfl⟩)
    have lo := (mem_store e (a := nonneg (idxIn (Branch.clog ⟨D, [(g, tie x y)]⟩).cols (D.canon x)))).mpr
      (.inl ⟨D.canon x, List.mem_append_left _ m, by
        rw [← show idxIn (interned D (Branch.clog ⟨D, [(g, tie x y)]⟩).cols) (D.canon x) = _ from idx_prefix m]
        exact List.mem_cons_self⟩)
    generalize (Branch.clog ⟨D, [(g, tie x y)]⟩).cols = V at hi lo
    have ev := tie_eval V (D.canon x) (D.canon y)
    rw [← j] at ev
    have k : ((tie (D.canon x) (D.canon x)).toAtom V).lin.const = 1 := by
      have := ev fun _ => 0
      rw [Lin.eval, REP19.dot_zero] at this; omega
    have k' : (nonneg (idxIn V (D.canon x))).lin.const = 0 := by
      have := nonneg_eval (idxIn V (D.canon x)) fun _ => 0
      rw [Lin.eval, REP19.dot_zero] at this; omega
    refine ⟨_, hi, _, lo, idxIn V (D.canon x), 1, -1, 1, 0, upperB_eq_some_iff.mpr (.inl ⟨?_, rfl, ?_⟩),
      lowerB_eq_some_iff.mpr (.inl ⟨?_, rfl, ?_⟩), by decide⟩
    · show single ((tie (D.canon x) (D.canon y)).toAtom V).lin.coeffs = _
      rw [← j]
      refine single_of_dot (by decide) fun ρ => ?_
      have := ev ρ
      rw [Lin.eval, k] at this; omega
    · show _ = -((tie (D.canon x) (D.canon y)).toAtom V).lin.const
      rw [← j, k]
    · refine single_of_dot (by decide) fun ρ => ?_
      have := nonneg_eval (idxIn V (D.canon x)) ρ
      rw [Lin.eval, k'] at this; omega
    · exact k'.symm
  · intro d
    obtain ⟨_, Γ, e, _, p, mp, q, mq, k, m, u, m', l, hp, hq, lt⟩ := label_dropped.mp d
    obtain ⟨_, z, mz, s⟩ := crossing_log e mp mq hp hq lt
    cases List.mem_singleton.mp mz
    have mx : E.canon x ∈ (Branch.clog ⟨E, [(g, tie x y)]⟩).cols :=
      mem_cols.mpr ⟨(tie x y).rename E.canon, ⟨g, List.mem_cons_self⟩, List.mem_cons_self⟩
    have my : E.canon y ∈ (Branch.clog ⟨E, [(g, tie x y)]⟩).cols :=
      mem_cols.mpr ⟨(tie x y).rename E.canon, ⟨g, List.mem_cons_self⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
    change Single ((tie (E.canon x) (E.canon y)).toAtom (Branch.clog ⟨E, [(g, tie x y)]⟩).cols) k at s
    generalize (Branch.clog ⟨E, [(g, tie x y)]⟩).cols = V at s mx my
    have ne : idxIn V (E.canon y) ≠ idxIn V (E.canon x) := fun q => n (by
      have a := getElem?_idxIn mx
      have b := getElem?_idxIn my
      rw [q, a] at b; exact Option.some.inj b)
    obtain ⟨c, o, ev⟩ := s.eval
    have z := ev fun _ => 0
    have w := ev (unit (idxIn V (E.canon x)))
    rw [tie_eval] at z w
    simp only [unit, ite_true, ite_eq_right ne] at w
    split at w <;> omega

end Cleap.REP22
