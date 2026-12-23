import KicsLean.Canonize
import KicsLean.SortedSearch
import KicsLean.SplitComplete
theorem CleapLibraryModule.KicsLean.Branch.runtime : True := trivial

/-!
# KicsLean.Branch: the branch record, its meaning, and the branch-aware probe (step C3a)

doc/TASK-C3a.md C3a.1–C3a.2, K4–K7, V1–V3; doc/DESIGN.md D37.

**The branch (K4).** A branch is the binding map and `log`, the path-local log of demanded atoms:
guard keys (the guard's ID) and the atoms they assert. Solver allowance, caches and scheduling
are not part of it.

**Validity and meaning are separate (K5, K6).** `Branch.Valid S b`: the map is well-scoped and
compatible with the typing context `S`, every logged atom refers to IDs that are live under the
map (`ScopedIn`) and have the number type code, and no key has two payloads. `Branch.Holds S σ b`: `σ`
is coherent and well-typed for `S`, satisfies the map in the existing sense (`σ ⊨ D`), and makes every
logged atom true (`LinAtom.truth`, K3). A valid branch need not hold (V2, `Cleap/Tests/Branch.lean`).

**The probe (K7).** `bprobe b t` is the binding-only `probe` with one more case. At an atom guard
it looks the guard's key up in the log: absent, it asks the search to **post** the atom
(`post g a`), and the search re-probes under the extended branch, as the `assume` child does for
bindings; present with the same payload, it goes on; present with another payload, it reports a
**clash**, an invalid translation, which is neither a failure nor a skip. Only demanded guards
post: the probe meets a guard only on the path it evaluates.

**The joint semantics.** `semA σ t` is `sem` with atom guards interpreted by `LinAtom.truth`.
The binding-only `sem` gives an atom no meaning (it fails, `Constraint.holds`), so every theorem
about the binding-only search keeps its statement (K12 of the brief; see REPORT-C3a for the
proposal to merge the two). Two transformations connect the levels:

* `erase t` drops every atom guard: on a branch whose log covers the path, `bprobe` is the
  binding-only probe of `erase t` (`BranchTerm.bprobe_cases`).
* `realize σ t` replaces every atom guard by its body if the atom is true under `σ`, by `fail`
  otherwise: `semA σ t = sem σ (realize σ t)` (`BranchTerm.semA_realize`), and under a log that is
  true under `σ`, `bprobe` agrees with the binding-only probe of `realize σ t`
  (`BranchTerm.bprobe_realize`).

Both keep good and typed terms good and typed, so the binding-only theorems (`Simulates` at the
empty scope, `TermTyping`) apply to them. Instances: `N.L`, `Bool.L`.

**The interface (step P6, doc/TASK-P6.md J1, J3).** The probe is its own class, `BranchProbe`,
with no semantic class as a parameter, so that a law about the probe alone (`LawfulAlts`) can be
stated over it. `BranchTerm` extends it with the laws, over scoped simulation (`Simulates`) and
typing (`TermTyping`): goodness is `Simulates.Good []`. `Completes` is no longer assumed; for the
flat types the two goodness predicates are the same by definition.
-/

namespace KicsLean

/-! ## The branch (K4–K6) -/

/-- **K4. A branch**: the binding map and the path-local log of demanded atoms. -/
structure Branch where
  map : DecisionMap
  log : AtomLog

/-- The root branch. -/
def Branch.root : Branch := ⟨[], []⟩

/-- **K5. Validity**, through representatives (step S7, X2). -/
structure Branch.Valid (S : TypingCtx) (b : Branch) : Prop where
  /-- The bindings are well-scoped (G8). -/
  ws : b.map.WellScoped
  /-- The bindings are compatible with the typing context (D28). -/
  compat : Compatible S b.map
  /-- Every atom refers to reachable IDs (G9's `Reach`) of the number type code. -/
  refs : ∀ e ∈ b.log, ∀ x ∈ e.2.refs, b.map.Reach [] x ∧ typeCodeOf S x = some .nat
  /-- No key has two payloads: each key is logged once. -/
  keys : (b.log.map Prod.fst).Nodup

/-- **The raw-scope validity** of steps C3a to S5: references in the raw scope of the map
(`ScopedIn`). It is what the exact store of a log's columns needs; a valid branch's **canonized**
log has it (`Branch.Valid.canonize`), and without aliases it is validity (`Branch.valid_iff_scoped`). -/
structure Branch.ScopedValid (S : TypingCtx) (b : Branch) : Prop where
  ws : b.map.WellScoped
  compat : Compatible S b.map
  refs : ∀ e ∈ b.log, ∀ x ∈ e.2.refs, b.map.ScopedIn x ∧ typeCodeOf S x = some .nat
  keys : (b.log.map Prod.fst).Nodup

/-- **K6. The joint meaning of a branch.** -/
structure Branch.Holds (S : TypingCtx) (σ : Valuation) (b : Branch) : Prop where
  coherent : Coherent σ
  wellTyped : WellTypedValuation S σ
  sat : σ ⊨ b.map
  atoms : b.log.AllTrue σ

/-- **The canonized log of a branch (X4)**: its log read through the representatives of its map.
The store of the branch is built from its columns. -/
def Branch.clog (b : Branch) : AtomLog := b.log.canonize b.map

/-- A valid branch's log is true exactly when its canonized log is. -/
theorem Branch.Valid.allTrue_clog {S : TypingCtx} {b : Branch} (hV : b.Valid S) {σ : Valuation}
    (hc : Coherent σ) (hs : σ ⊨ b.map) : b.clog.AllTrue σ ↔ b.log.AllTrue σ :=
  allTrue_canonize_iff hV.ws (fun e he x hx => (hV.refs e he x hx).1) hc hs

/-- A valid branch whose log is read through representatives has every reference in raw scope. -/
theorem Branch.Valid.canonize {S : TypingCtx} {b : Branch} (hV : b.Valid S) :
    Branch.ScopedValid S ⟨b.map, b.clog⟩ where
  ws := hV.ws
  compat := hV.compat
  refs := by
    intro e he x hx
    simp only [Branch.clog, AtomLog.canonize, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    rw [LinAtom.refs_rename] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hre, hty⟩ := hV.refs e₀ he₀ x₀ hx₀
    exact ⟨canon_scopedIn hV.ws hre, by rw [typeCodeOf_canon hV.compat]; exact hty⟩
  keys := by rw [Branch.clog, AtomLog.keys_canonize]; exact hV.keys

/-- A raw-scope valid branch is valid. -/
theorem Branch.ScopedValid.valid {S : TypingCtx} {b : Branch} (h : b.ScopedValid S) : b.Valid S :=
  ⟨h.ws, h.compat, fun e he x hx => ⟨DecisionMap.ScopedIn.reach h.ws (h.refs e he x hx).1,
    (h.refs e he x hx).2⟩, h.keys⟩

/-- **X5 for validity.** Without aliases, validity is raw-scope validity. -/
theorem Branch.valid_iff_scoped {S : TypingCtx} {b : Branch} (h : b.map.hasAlias = false) :
    b.Valid S ↔ b.ScopedValid S :=
  ⟨fun hV => ⟨hV.ws, hV.compat, fun e he x hx =>
      ⟨(reach_iff_scopedIn hV.ws h x).mp (hV.refs e he x hx).1, (hV.refs e he x hx).2⟩, hV.keys⟩,
    Branch.ScopedValid.valid⟩

/-- Without aliases the canonized log is the log. -/
theorem Branch.clog_noAlias {b : Branch} (h : b.map.hasAlias = false) : b.clog = b.log :=
  AtomLog.canonize_noAlias h b.log

theorem Branch.valid_root (S : TypingCtx) : Branch.root.Valid S where
  ws := DecisionMap.wellScoped_nil
  compat := Compatible.nil S
  refs := fun _ h => by cases h
  keys := List.nodup_nil

/-! ## Probes on branches -/

/-- What a probe on a branch asks of the search (K7): the outcomes of `Probe`, a fresh atom to
post, or a clash of a logged key with another payload. -/
inductive BProbe (α : Type) where
  | value (v : α)
  | fail
  | cut
  | need (i : ID) (ars : List Nat)
  | assume (i : ID) (D' : DecisionMap)
  /-- The guard `g` asserts `a`, and `g` is not in the log: post it. -/
  | post (g : ID) (a : LinAtom)
  /-- The guard `g` asserts `a`, and the log has `g` with another payload: an invalid
  translation. -/
  | clash (g : ID) (a : LinAtom)

namespace BProbe

variable {α β : Type}

/-- A binding-only probe as a branch probe. -/
def lift : Probe α → BProbe α
  | .value v => value v
  | .fail => fail
  | .cut => cut
  | .need i ars => need i ars
  | .assume i D' => assume i D'

/-- Map over a value. -/
def map (f : α → β) : BProbe α → BProbe β
  | value v => value (f v)
  | fail => fail
  | cut => cut
  | need i ars => need i ars
  | assume i D' => assume i D'
  | post g a => post g a
  | clash g a => clash g a

theorem lift_map (f : α → β) (p : Probe α) : (lift p).map f = lift (p.map f) := by
  cases p <;> rfl

theorem lift_inj {p q : Probe α} (h : lift p = lift q) : p = q := by
  cases p <;> cases q <;> simp_all [lift]

theorem map_eq_lift {f : α → β} {q : BProbe α} {p : Probe β} (h : q.map f = lift p) :
    ∃ p', q = lift p' ∧ p = p'.map f := by
  cases q with
  | value v =>
    refine ⟨.value v, rfl, ?_⟩
    cases p <;> simp [map, lift] at h
    simp [Probe.map, h]
  | fail => refine ⟨.fail, rfl, ?_⟩; cases p <;> simp [map, lift] at h; rfl
  | cut => refine ⟨.cut, rfl, ?_⟩; cases p <;> simp [map, lift] at h; rfl
  | need i ars =>
    refine ⟨.need i ars, rfl, ?_⟩
    cases p <;> simp [map, lift] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | assume i D' =>
    refine ⟨.assume i D', rfl, ?_⟩
    cases p <;> simp [map, lift] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | post g a => cases p <;> simp [map, lift] at h
  | clash g a => cases p <;> simp [map, lift] at h

theorem map_eq_post {f : α → β} {q : BProbe α} {g : ID} {a : LinAtom} (h : q.map f = post g a) :
    q = post g a := by
  cases q <;> simp_all [map]

theorem map_eq_clash {f : α → β} {q : BProbe α} {g : ID} {a : LinAtom}
    (h : q.map f = clash g a) : q = clash g a := by
  cases q <;> simp_all [map]

theorem lift_ne_post {p : Probe α} {g : ID} {a : LinAtom} : lift p ≠ post g a := by
  cases p <;> simp [lift]

theorem lift_ne_clash {p : Probe α} {g : ID} {a : LinAtom} : lift p ≠ clash g a := by
  cases p <;> simp [lift]

/-- A branch probe that is a lifted probe `q`, next to a binding-only probe that is `q`. -/
theorem realize_of_eq {T : ID → LinAtom → Prop} {x : BProbe α} {q r : Probe α} (hx : x = lift q)
    (hr : r = q) : (∀ p, x = lift p → r = p) ∧ (∀ g a, x = post g a → T g a ∨ r = .fail) :=
  ⟨fun p h => by rw [hx] at h; rw [hr]; exact lift_inj h,
    fun g a h => by rw [hx] at h; exact absurd h lift_ne_post⟩

/-- A branch probe that is a clash. -/
theorem realize_of_clash {T : ID → LinAtom → Prop} {x : BProbe α} {r : Probe α} {g : ID}
    {a : LinAtom} (hx : x = clash g a) :
    (∀ p, x = lift p → r = p) ∧ (∀ g a, x = post g a → T g a ∨ r = .fail) :=
  ⟨fun p h => by rw [hx] at h; exact absurd h.symm lift_ne_clash,
    fun g a h => by rw [hx] at h; cases h⟩

end BProbe

/-- A logged key's payload is in the log. -/
theorem AtomLog.mem_of_lookup : ∀ {A : AtomLog} {g : ID} {a : LinAtom}, A.lookup g = some a →
    (g, a) ∈ A
  | [], _, _, h => by simp at h
  | (g', a') :: A, g, a, h => by
    by_cases e : g = g'
    · subst e
      simp [List.lookup] at h
      subst h; exact List.mem_cons_self
    · have : (g == g') = false := by simp [e]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (AtomLog.mem_of_lookup h)

/-- A guard's bindings that are missing extend the map. -/
theorem checkConstraint_missing_extends {D D' : DecisionMap} {c : Constraint} {j : ID}
    (h : checkConstraint D c = .missing j D') : Extends D' D := by
  cases c with
  | atom _ => simp [checkConstraint] at h
  | bind bs =>
    simp only [checkConstraint] at h
    split at h
    · cases h
    · rename_i D₁ h₁
      split at h
      · cases h
      · split at h
        · cases h; exact addBinds_extends h₁
        · cases h

theorem N.L.resolve_ne_assume {D : DecisionMap} {j : ID} {D' : DecisionMap} :
    ∀ (f : Nat) (i : ID), N.L.resolve D f i ≠ .assume j D'
  | 0, _ => by simp [N.L.resolve]
  | f + 1, i => by
    simp only [N.L.resolve]
    split
    · simp
    · simp
    · intro h
      cases hr : N.L.resolve D f (i.child 0) <;> rw [hr] at h <;> simp [Probe.map] at h
      exact N.L.resolve_ne_assume f _ hr
    · simp

theorem Bool.L.resolve_ne_assume {D : DecisionMap} {j : ID} {D' : DecisionMap} (i : ID) :
    Bool.L.resolve D i ≠ .assume j D' := by
  simp only [Bool.L.resolve]
  split <;> (try split) <;> simp

/-! ## `N.L` -/

namespace N.L

/-- **K7. The probe on a branch.** -/
def bprobe (b : Branch) : N.L → BProbe N.L
  | .zero => .value .zero
  | .succ x => (bprobe b x).map .succ
  | .choice i ars alts =>
    let c := b.map.canon i
    match b.map.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => bprobe b (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => .lift (resolve b.map (b.map.length + 1) i)
  | .guard _ (.bind bs) x => match checkConstraint b.map (.bind bs) with
    | .ok => bprobe b x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
  | .guard g (.atom a) x => match b.log.lookup g with
    | none => .post g a
    | some a' => if a' = a then bprobe b x else .clash g a
  | .cut => .cut

/-- Drop every atom guard. -/
def erase : N.L → N.L
  | .zero => .zero
  | .succ x => .succ (erase x)
  | .choice i ars alts => .choice i ars fun k => erase (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard g (.bind bs) x => .guard g (.bind bs) (erase x)
  | .guard _ (.atom _) x => erase x
  | .cut => .cut

/-- Replace every atom guard by its body if the atom is true under `σ`, by `fail` otherwise. -/
def realize (σ : Valuation) : N.L → N.L
  | .zero => .zero
  | .succ x => .succ (realize σ x)
  | .choice i ars alts => .choice i ars fun k => realize σ (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard g (.bind bs) x => .guard g (.bind bs) (realize σ x)
  | .guard _ (.atom a) x => if a.truth σ then realize σ x else .fail
  | .cut => .cut

/-- **The joint semantics**: `sem`, with an atom guard passed when its atom is true (K3). -/
def semA (σ : Valuation) : N.L → Sem Nat
  | .zero => .value 0
  | .succ x => (semA σ x).map (· + 1)
  | .choice i ars alts => match choose σ i ars with
    | some k => semA σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decode (σ i))
  | .guard _ (.bind bs) x => if (Constraint.bind bs).holds σ then semA σ x else .fail
  | .guard _ (.atom a) x => if a.truth σ then semA σ x else .fail
  | .cut => .cut

/-- A term without atom guards. -/
inductive NoAtom : N.L → Prop
  | zero : NoAtom .zero
  | succ {x : N.L} : NoAtom x → NoAtom (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → N.L} : (∀ k, NoAtom (alts k)) →
      NoAtom (.choice i ars alts)
  | fail : NoAtom .fail
  | hole {i : ID} : NoAtom (.hole i)
  | guard {g : ID} {bs : Binds} {x : N.L} : NoAtom x → NoAtom (.guard g (.bind bs) x)
  | cut : NoAtom .cut

theorem semA_realize (σ : Valuation) : ∀ t : N.L, semA σ t = sem σ (realize σ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ x ih => simp only [semA, realize, sem, ih]
  | choice i ars alts ih =>
    simp only [semA, realize, sem]
    split <;> simp_all
  | fail => rfl
  | hole i => rfl
  | guard g c x ih =>
    cases c with
    | bind bs => simp only [semA, realize, sem, Constraint.gate, ih]
    | atom a =>
      simp only [semA, realize]
      split
      · exact ih
      · rfl
  | cut => rfl

theorem bprobe_cases (b : Branch) : ∀ t : N.L,
    (∃ g a, bprobe b t = .post g a ∧ b.log.lookup g = none) ∨
    (∃ g a a', bprobe b t = .clash g a ∧ b.log.lookup g = some a' ∧ a' ≠ a) ∨
    bprobe b t = .lift (probe b.map (erase t)) := by
  intro t
  induction t with
  | zero => exact .inr (.inr rfl)
  | succ x ih =>
    rcases ih with ⟨g, a, h, hl⟩ | ⟨g, a, a', h, hl, hne⟩ | h
    · exact .inl ⟨g, a, by simp [bprobe, h, BProbe.map], hl⟩
    · exact .inr (.inl ⟨g, a, a', by simp [bprobe, h, BProbe.map], hl, hne⟩)
    · refine .inr (.inr ?_)
      simp only [bprobe, h, erase, probe, BProbe.lift_map]
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => exact .inr (.inr (by simp [bprobe, erase, probe, hl, BProbe.lift]))
    | some d =>
      cases hk : d.pick ars with
      | none => exact .inr (.inr (by simp [bprobe, erase, probe, hl, hk, BProbe.lift]))
      | some k => simpa [bprobe, erase, probe, hl, hk] using ih k
  | fail => exact .inr (.inr rfl)
  | hole i => exact .inr (.inr rfl)
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => simpa [bprobe, erase, probe, hc] using ih
      | bad => exact .inr (.inr (by simp [bprobe, erase, probe, hc, BProbe.lift]))
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j D' => exact .inr (.inr (by simp [bprobe, erase, probe, hc, BProbe.lift]))
    | atom a =>
      cases hl : b.log.lookup g with
      | none => exact .inl ⟨g, a, by simp [bprobe, hl], hl⟩
      | some a' =>
        by_cases he : a' = a
        · subst he; simpa [bprobe, erase, hl] using ih
        · exact .inr (.inl ⟨g, a, a', by simp [bprobe, hl, he], hl, he⟩)
  | cut => exact .inr (.inr rfl)

theorem bprobe_realize {σ : Valuation} {b : Branch} (hA : b.log.AllTrue σ) : ∀ t : N.L,
    (∀ p, bprobe b t = .lift p → probe b.map (realize σ t) = p) ∧
    (∀ g a, bprobe b t = .post g a → a.truth σ = true ∨ probe b.map (realize σ t) = .fail) := by
  intro t
  induction t with
  | zero => apply BProbe.realize_of_eq (q := Probe.value N.L.zero) <;> rfl
  | succ x ih =>
    refine ⟨fun p h => ?_, fun g a h => ?_⟩
    · obtain ⟨p', h1, rfl⟩ := BProbe.map_eq_lift h
      simp only [realize, probe, ih.1 p' h1]
    · have h1 := BProbe.map_eq_post h
      rcases ih.2 g a h1 with h2 | h2
      · exact .inl h2
      · exact .inr (by simp [realize, probe, h2, Probe.map])
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none =>
      apply BProbe.realize_of_eq (q := .need (b.map.canon i) ars)
      · simp [bprobe, hl, BProbe.lift]
      · simp [realize, probe, hl]
    | some d =>
      cases hk : d.pick ars with
      | none =>
        apply BProbe.realize_of_eq (q := .fail)
        · simp [bprobe, hl, hk, BProbe.lift]
        · simp [realize, probe, hl, hk]
      | some k => simpa [bprobe, realize, probe, hl, hk] using ih k
  | fail => apply BProbe.realize_of_eq (q := .fail) <;> rfl
  | hole i => apply BProbe.realize_of_eq (q := resolve b.map (b.map.length + 1) i) <;> rfl
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => simpa [bprobe, realize, probe, hc] using ih
      | bad =>
        apply BProbe.realize_of_eq (q := .fail)
        · simp [bprobe, hc, BProbe.lift]
        · simp [realize, probe, hc]
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j D' =>
        apply BProbe.realize_of_eq (q := .assume j D')
        · simp [bprobe, hc, BProbe.lift]
        · simp [realize, probe, hc]
    | atom a =>
      cases hl : b.log.lookup g with
      | none =>
        refine ⟨fun p h => by simp [bprobe, hl] at h; exact absurd h.symm BProbe.lift_ne_post,
          fun g' a' h => ?_⟩
        simp [bprobe, hl] at h
        obtain ⟨rfl, rfl⟩ := h
        cases ht : a.truth σ
        · exact .inr (by simp [realize, ht, probe])
        · exact Or.inl rfl
      | some a' =>
        by_cases he : a' = a
        · subst he
          have ht : a'.truth σ = true := hA (g, a') (AtomLog.mem_of_lookup hl)
          simpa [bprobe, realize, hl, ht] using ih
        · apply BProbe.realize_of_clash (g := g) (a := a)
          simp [bprobe, hl, he]
  | cut => apply BProbe.realize_of_eq (q := .cut) <;> rfl

theorem assume_extends (b : Branch) {j : ID} {D' : DecisionMap} : ∀ {t : N.L},
    bprobe b t = .assume j D' → Extends D' b.map := by
  intro t h
  induction t with
  | zero => simp [bprobe] at h
  | succ x ih =>
    exact ih (BProbe.map_eq_lift (p := .assume j D') h |>.elim fun p' ⟨h1, h2⟩ => by
      cases p' <;> simp [Probe.map] at h2; obtain ⟨rfl, rfl⟩ := h2; exact h1)
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => simp [bprobe, hl] at h
    | some d =>
      cases hk : d.pick ars with
      | none => simp [bprobe, hl, hk] at h
      | some k => exact ih k (by simpa [bprobe, hl, hk] using h)
  | fail => simp [bprobe] at h
  | hole i =>
    simp only [bprobe] at h
    cases hr : N.L.resolve b.map (b.map.length + 1) i <;> rw [hr] at h <;> simp [BProbe.lift] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hr (N.L.resolve_ne_assume _ _)
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => exact ih (by simpa [bprobe, hc] using h)
      | bad => simp [bprobe, hc] at h
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j' D₁ =>
        simp [bprobe, hc] at h
        obtain ⟨rfl, rfl⟩ := h
        exact checkConstraint_missing_extends hc
    | atom a =>
      cases hl : b.log.lookup g with
      | none => simp [bprobe, hl] at h
      | some a' =>
        by_cases he : a' = a
        · subst he; exact ih (by simpa [bprobe, hl] using h)
        · simp [bprobe, hl, he] at h
  | cut => simp [bprobe] at h

theorem erase_good : ∀ {Γ : Scope} {t : N.L}, N.L.Good Γ t → N.L.Good Γ (erase t) := by
  intro Γ t h
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | @guard Γ g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a => exact ih
  | cut => exact .cut

theorem realize_good (σ : Valuation) : ∀ {Γ : Scope} {t : N.L}, N.L.Good Γ t →
    N.L.Good Γ (realize σ t) := by
  intro Γ t h
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | @guard Γ g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a =>
      simp only [realize]
      split
      · exact ih
      · exact .fail
  | cut => exact .cut

theorem erase_typed {S : TypingCtx} : ∀ {t : N.L}, N.L.Typed S t → N.L.Typed S (erase t) := by
  intro t h
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | choice hc _ ih => exact .choice hc ih
  | fail => exact .fail
  | hole hs => exact .hole hs
  | @guard g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a => exact ih
  | cut => exact .cut

theorem noAtom_bprobe (b : Branch) : ∀ {t : N.L}, NoAtom t → bprobe b t = .lift (probe b.map t) := by
  intro t h
  induction h with
  | zero => rfl
  | succ _ ih => simp only [bprobe, probe, ih, BProbe.lift_map]
  | @choice i ars alts _ ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => simp [bprobe, probe, hl, BProbe.lift]
    | some d =>
      cases hk : d.pick ars with
      | none => simp [bprobe, probe, hl, hk, BProbe.lift]
      | some k => simpa [bprobe, probe, hl, hk] using ih k
  | fail => rfl
  | hole => rfl
  | @guard g bs x _ ih =>
    cases hc : checkConstraint b.map (.bind bs) with
    | ok => simpa [bprobe, probe, hc] using ih
    | bad => simp [bprobe, probe, hc, BProbe.lift]
    | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
    | missing j D' => simp [bprobe, probe, hc, BProbe.lift]
  | cut => rfl

/-- **K12 as a theorem.** The binding-only meaning approximates the joint one: where `sem` is not
a cut, `semA` agrees with it. An atom guard cuts in `sem`, so it never claims a value or a
failure that the atom's truth could change. -/
theorem sem_semA (σ : Valuation) : ∀ t : N.L, sem σ t ≠ .cut → semA σ t = sem σ t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ x ih =>
    intro h
    simp only [sem] at h
    simp only [semA, sem]
    cases hs : sem σ x with
    | cut => rw [hs] at h; exact absurd rfl h
    | value w => rw [ih (by rw [hs]; nofun), hs]
    | fail => rw [ih (by rw [hs]; nofun), hs]
  | choice i ars alts ih =>
    intro h
    simp only [sem] at h
    simp only [semA, sem]
    cases hc : choose σ i ars with
    | none => rfl
    | some k => rw [hc] at h; exact ih k h
  | fail => intro _; rfl
  | hole i => intro _; rfl
  | guard g c x ih =>
    intro h
    cases c with
    | atom a => exact absurd rfl h
    | bind bs =>
      simp only [sem, Constraint.gate_bind] at h
      simp only [semA, sem, Constraint.gate_bind]
      cases hb : (Constraint.bind bs).holds σ with
      | true => rw [hb, ite_eq_left rfl] at h; rw [ite_eq_left rfl, ite_eq_left rfl, ih h]
      | false => rfl
  | cut => intro h; exact absurd rfl h

theorem noAtom_semA (σ : Valuation) : ∀ {t : N.L}, NoAtom t → semA σ t = sem σ t := by
  intro t h
  induction h with
  | zero => rfl
  | succ _ ih => simp only [semA, sem, ih]
  | @choice i ars alts _ ih =>
    cases hc : choose σ i ars with
    | none => simp [semA, sem, hc]
    | some k => simpa [semA, sem, hc] using ih k
  | fail => rfl
  | hole => rfl
  | guard _ ih => simp only [semA, sem, Constraint.gate, ih]
  | cut => rfl

end N.L

/-! ## `Bool.L` -/

namespace Bool.L

/-- **K7. The probe on a branch.** -/
def bprobe (b : Branch) : Bool.L → BProbe Bool.L
  | .false => .value .false
  | .true => .value .true
  | .choice i ars alts =>
    let c := b.map.canon i
    match b.map.lookup c with
    | none => .need c ars
    | some d => match d.pick ars with
      | some k => bprobe b (alts k)
      | none => .fail
  | .fail => .fail
  | .hole i => .lift (resolve b.map i)
  | .guard _ (.bind bs) x => match checkConstraint b.map (.bind bs) with
    | .ok => bprobe b x
    | .bad => .fail
    | .atom => .cut
    | .missing j D' => .assume j D'
  | .guard g (.atom a) x => match b.log.lookup g with
    | none => .post g a
    | some a' => if a' = a then bprobe b x else .clash g a
  | .cut => .cut

/-- Drop every atom guard. -/
def erase : Bool.L → Bool.L
  | .false => .false
  | .true => .true
  | .choice i ars alts => .choice i ars fun k => erase (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard g (.bind bs) x => .guard g (.bind bs) (erase x)
  | .guard _ (.atom _) x => erase x
  | .cut => .cut

/-- Replace every atom guard by its body if the atom is true under `σ`, by `fail` otherwise. -/
def realize (σ : Valuation) : Bool.L → Bool.L
  | .false => .false
  | .true => .true
  | .choice i ars alts => .choice i ars fun k => realize σ (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard g (.bind bs) x => .guard g (.bind bs) (realize σ x)
  | .guard _ (.atom a) x => if a.truth σ then realize σ x else .fail
  | .cut => .cut

/-- **The joint semantics.** -/
def semA (σ : Valuation) : Bool.L → Sem Bool
  | .false => .value Bool.false
  | .true => .value Bool.true
  | .choice i ars alts => match choose σ i ars with
    | some k => semA σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decode (σ i))
  | .guard _ (.bind bs) x => if (Constraint.bind bs).holds σ then semA σ x else .fail
  | .guard _ (.atom a) x => if a.truth σ then semA σ x else .fail
  | .cut => .cut

/-- A term without atom guards. -/
inductive NoAtom : Bool.L → Prop
  | false : NoAtom .false
  | true : NoAtom .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : (∀ k, NoAtom (alts k)) →
      NoAtom (.choice i ars alts)
  | fail : NoAtom .fail
  | hole {i : ID} : NoAtom (.hole i)
  | guard {g : ID} {bs : Binds} {x : Bool.L} : NoAtom x → NoAtom (.guard g (.bind bs) x)
  | cut : NoAtom .cut

theorem semA_realize (σ : Valuation) : ∀ t : Bool.L, semA σ t = sem σ (realize σ t) := by
  intro t
  induction t with
  | false => rfl
  | true => rfl
  | choice i ars alts ih =>
    simp only [semA, realize, sem]
    split <;> simp_all
  | fail => rfl
  | hole i => rfl
  | guard g c x ih =>
    cases c with
    | bind bs => simp only [semA, realize, sem, Constraint.gate, ih]
    | atom a =>
      simp only [semA, realize]
      split
      · exact ih
      · rfl
  | cut => rfl

theorem bprobe_cases (b : Branch) : ∀ t : Bool.L,
    (∃ g a, bprobe b t = .post g a ∧ b.log.lookup g = none) ∨
    (∃ g a a', bprobe b t = .clash g a ∧ b.log.lookup g = some a' ∧ a' ≠ a) ∨
    bprobe b t = .lift (probe b.map (erase t)) := by
  intro t
  induction t with
  | false => exact .inr (.inr rfl)
  | true => exact .inr (.inr rfl)
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => exact .inr (.inr (by simp [bprobe, erase, probe, hl, BProbe.lift]))
    | some d =>
      cases hk : d.pick ars with
      | none => exact .inr (.inr (by simp [bprobe, erase, probe, hl, hk, BProbe.lift]))
      | some k => simpa [bprobe, erase, probe, hl, hk] using ih k
  | fail => exact .inr (.inr rfl)
  | hole i => exact .inr (.inr rfl)
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => simpa [bprobe, erase, probe, hc] using ih
      | bad => exact .inr (.inr (by simp [bprobe, erase, probe, hc, BProbe.lift]))
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j D' => exact .inr (.inr (by simp [bprobe, erase, probe, hc, BProbe.lift]))
    | atom a =>
      cases hl : b.log.lookup g with
      | none => exact .inl ⟨g, a, by simp [bprobe, hl], hl⟩
      | some a' =>
        by_cases he : a' = a
        · subst he; simpa [bprobe, erase, hl] using ih
        · exact .inr (.inl ⟨g, a, a', by simp [bprobe, hl, he], hl, he⟩)
  | cut => exact .inr (.inr rfl)

theorem bprobe_realize {σ : Valuation} {b : Branch} (hA : b.log.AllTrue σ) : ∀ t : Bool.L,
    (∀ p, bprobe b t = .lift p → probe b.map (realize σ t) = p) ∧
    (∀ g a, bprobe b t = .post g a → a.truth σ = Bool.true ∨ probe b.map (realize σ t) = .fail) := by
  intro t
  induction t with
  | false => apply BProbe.realize_of_eq (q := Probe.value Bool.L.false) <;> rfl
  | true => apply BProbe.realize_of_eq (q := Probe.value Bool.L.true) <;> rfl
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none =>
      apply BProbe.realize_of_eq (q := .need (b.map.canon i) ars)
      · simp [bprobe, hl, BProbe.lift]
      · simp [realize, probe, hl]
    | some d =>
      cases hk : d.pick ars with
      | none =>
        apply BProbe.realize_of_eq (q := .fail)
        · simp [bprobe, hl, hk, BProbe.lift]
        · simp [realize, probe, hl, hk]
      | some k => simpa [bprobe, realize, probe, hl, hk] using ih k
  | fail => apply BProbe.realize_of_eq (q := .fail) <;> rfl
  | hole i => apply BProbe.realize_of_eq (q := resolve b.map i) <;> rfl
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => simpa [bprobe, realize, probe, hc] using ih
      | bad =>
        apply BProbe.realize_of_eq (q := .fail)
        · simp [bprobe, hc, BProbe.lift]
        · simp [realize, probe, hc]
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j D' =>
        apply BProbe.realize_of_eq (q := .assume j D')
        · simp [bprobe, hc, BProbe.lift]
        · simp [realize, probe, hc]
    | atom a =>
      cases hl : b.log.lookup g with
      | none =>
        refine ⟨fun p h => by simp [bprobe, hl] at h; exact absurd h.symm BProbe.lift_ne_post,
          fun g' a' h => ?_⟩
        simp [bprobe, hl] at h
        obtain ⟨rfl, rfl⟩ := h
        cases ht : a.truth σ
        · exact .inr (by simp [realize, ht, probe])
        · exact Or.inl rfl
      | some a' =>
        by_cases he : a' = a
        · subst he
          have ht : a'.truth σ = Bool.true := hA (g, a') (AtomLog.mem_of_lookup hl)
          simpa [bprobe, realize, hl, ht] using ih
        · apply BProbe.realize_of_clash (g := g) (a := a)
          simp [bprobe, hl, he]
  | cut => apply BProbe.realize_of_eq (q := .cut) <;> rfl

theorem assume_extends (b : Branch) {j : ID} {D' : DecisionMap} : ∀ {t : Bool.L},
    bprobe b t = .assume j D' → Extends D' b.map := by
  intro t h
  induction t with
  | false => simp [bprobe] at h
  | true => simp [bprobe] at h
  | choice i ars alts ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => simp [bprobe, hl] at h
    | some d =>
      cases hk : d.pick ars with
      | none => simp [bprobe, hl, hk] at h
      | some k => exact ih k (by simpa [bprobe, hl, hk] using h)
  | fail => simp [bprobe] at h
  | hole i =>
    simp only [bprobe] at h
    cases hr : Bool.L.resolve b.map i <;> rw [hr] at h <;> simp [BProbe.lift] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hr (Bool.L.resolve_ne_assume _)
  | guard g c x ih =>
    cases c with
    | bind bs =>
      cases hc : checkConstraint b.map (.bind bs) with
      | ok => exact ih (by simpa [bprobe, hc] using h)
      | bad => simp [bprobe, hc] at h
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j' D₁ =>
        simp [bprobe, hc] at h
        obtain ⟨rfl, rfl⟩ := h
        exact checkConstraint_missing_extends hc
    | atom a =>
      cases hl : b.log.lookup g with
      | none => simp [bprobe, hl] at h
      | some a' =>
        by_cases he : a' = a
        · subst he; exact ih (by simpa [bprobe, hl] using h)
        · simp [bprobe, hl, he] at h
  | cut => simp [bprobe] at h

theorem erase_good : ∀ {Γ : Scope} {t : Bool.L}, Bool.L.Good Γ t → Bool.L.Good Γ (erase t) := by
  intro Γ t h
  induction h with
  | false => exact .false
  | true => exact .true
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | @guard Γ g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a => exact ih
  | cut => exact .cut

theorem realize_good (σ : Valuation) : ∀ {Γ : Scope} {t : Bool.L}, Bool.L.Good Γ t →
    Bool.L.Good Γ (realize σ t) := by
  intro Γ t h
  induction h with
  | false => exact .false
  | true => exact .true
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | @guard Γ g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a =>
      simp only [realize]
      split
      · exact ih
      · exact .fail
  | cut => exact .cut

theorem erase_typed {S : TypingCtx} : ∀ {t : Bool.L}, Bool.L.Typed S t →
    Bool.L.Typed S (erase t) := by
  intro t h
  induction h with
  | false => exact .false
  | true => exact .true
  | choice hc _ ih => exact .choice hc ih
  | fail => exact .fail
  | hole hs => exact .hole hs
  | @guard g c x hc _ ih =>
    cases c with
    | bind bs => exact .guard hc ih
    | atom a => exact ih
  | cut => exact .cut

theorem noAtom_bprobe (b : Branch) : ∀ {t : Bool.L}, NoAtom t →
    bprobe b t = .lift (probe b.map t) := by
  intro t h
  induction h with
  | false => rfl
  | true => rfl
  | @choice i ars alts _ ih =>
    cases hl : b.map.lookup (b.map.canon i) with
    | none => simp [bprobe, probe, hl, BProbe.lift]
    | some d =>
      cases hk : d.pick ars with
      | none => simp [bprobe, probe, hl, hk, BProbe.lift]
      | some k => simpa [bprobe, probe, hl, hk] using ih k
  | fail => rfl
  | hole => rfl
  | @guard g bs x _ ih =>
    cases hc : checkConstraint b.map (.bind bs) with
    | ok => simpa [bprobe, probe, hc] using ih
    | bad => simp [bprobe, probe, hc, BProbe.lift]
    | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
    | missing j D' => simp [bprobe, probe, hc, BProbe.lift]
  | cut => rfl

/-- **K12 as a theorem.** The binding-only meaning approximates the joint one: where `sem` is not
a cut, `semA` agrees with it. An atom guard cuts in `sem`, so it never claims a value or a
failure that the atom's truth could change. -/
theorem sem_semA (σ : Valuation) : ∀ t : Bool.L, sem σ t ≠ .cut → semA σ t = sem σ t := by
  intro t
  induction t with
  | false => intro _; rfl
  | true => intro _; rfl
  | choice i ars alts ih =>
    intro h
    simp only [sem] at h
    simp only [semA, sem]
    cases hc : choose σ i ars with
    | none => rfl
    | some k => rw [hc] at h; exact ih k h
  | fail => intro _; rfl
  | hole i => intro _; rfl
  | guard g c x ih =>
    intro h
    cases c with
    | atom a => exact absurd rfl h
    | bind bs =>
      simp only [sem, Constraint.gate_bind] at h
      simp only [semA, sem, Constraint.gate_bind]
      cases hb : (Constraint.bind bs).holds σ with
      | true => rw [hb, ite_eq_left rfl] at h; rw [ite_eq_left rfl, ite_eq_left rfl, ih h]
      | false => rfl
  | cut => intro h; exact absurd rfl h

theorem noAtom_semA (σ : Valuation) : ∀ {t : Bool.L}, NoAtom t → semA σ t = sem σ t := by
  intro t h
  induction h with
  | false => rfl
  | true => rfl
  | @choice i ars alts _ ih =>
    cases hc : choose σ i ars with
    | none => simp [semA, sem, hc]
    | some k => simpa [semA, sem, hc] using ih k
  | fail => rfl
  | hole => rfl
  | guard _ ih => simp only [semA, sem, Constraint.gate, ih]
  | cut => rfl

end Bool.L

/-! ## Types with a branch probe -/

/-- The branch probe of a lifted type (K7), with no semantic class as a parameter (step P6, J3):
the operation that the bound law `LawfulAlts` reads. -/
class BranchProbe (α : Type) where
  /-- K7. -/
  bprobe : Branch → α → BProbe α

/-- What the branch search needs of a lifted type: the probe and its laws, over scoped simulation
(`Simulates`, goodness at the empty scope) and typing (`TermTyping`) (step P6, J1). Instances:
`N.L`, `Bool.L`, and by transport every generated flat type. -/
class BranchTerm (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] [TermTyping α β] extends BranchProbe α where
  /-- Drop every atom guard. -/
  erase : α → α
  /-- Interpret every atom guard under a valuation. -/
  realize : Valuation → α → α
  /-- The joint semantics. -/
  semA : Valuation → α → Sem β
  /-- Terms without atom guards. -/
  NoAtom : α → Prop
  semA_realize : ∀ (σ : Valuation) (t : α), semA σ t = Semantics.sem σ (realize σ t)
  bprobe_cases : ∀ (b : Branch) (t : α),
    (∃ g a, bprobe b t = .post g a ∧ b.log.lookup g = none) ∨
    (∃ g a a', bprobe b t = .clash g a ∧ b.log.lookup g = some a' ∧ a' ≠ a) ∨
    bprobe b t = .lift (Normalize.probe b.map (erase t))
  bprobe_realize : ∀ {σ : Valuation} {b : Branch}, b.log.AllTrue σ → ∀ t : α,
    (∀ p, bprobe b t = .lift p → Normalize.probe b.map (realize σ t) = p) ∧
    (∀ g a, bprobe b t = .post g a → a.truth σ = true ∨
      Normalize.probe b.map (realize σ t) = .fail)
  /-- Erasure keeps goodness at **every** scope (step P8, M1): a field of a pair below a choice
  is good at the scope the choice extends, not at the empty one. -/
  erase_good : ∀ {Γ : Scope} {t : α}, Simulates.Good Γ t → Simulates.Good Γ (erase t)
  /-- Realisation keeps goodness at every scope (step P8, M1). -/
  realize_good : ∀ (σ : Valuation) {Γ : Scope} {t : α}, Simulates.Good Γ t →
    Simulates.Good Γ (realize σ t)
  erase_typed : ∀ {S : TypingCtx} {t : α}, TermTyping.Typed S t → TermTyping.Typed S (erase t)
  noAtom_bprobe : ∀ (b : Branch) {t : α}, NoAtom t → bprobe b t = .lift (Normalize.probe b.map t)
  noAtom_semA : ∀ (σ : Valuation) {t : α}, NoAtom t → semA σ t = Semantics.sem σ t
  /-- A hole has no atom guard (step P8): what a pair's hole case needs of its field types, whose
  holes it probes. -/
  noAtom_hole : ∀ i : ID, NoAtom (NonDet.hole i : α)
  /-- The only map an `assume` asks for extends the branch's map. -/
  assume_extends : ∀ (b : Branch) {j : ID} {D' : DecisionMap} {t : α},
    bprobe b t = .assume j D' → Extends D' b.map
  /-- An atom guard whose key is logged with its payload is passed. -/
  guard_logged : ∀ (b : Branch) {g : ID} {a : LinAtom} (x : α), b.log.lookup g = some a →
    bprobe b (NonDet.guard g (.atom a) x) = bprobe b x
  /-- An atom guard whose key is not logged is posted. -/
  guard_fresh : ∀ (b : Branch) {g : ID} {a : LinAtom} (x : α), b.log.lookup g = none →
    bprobe b (NonDet.guard g (.atom a) x) = .post g a
  /-- The joint meaning of an atom guard. -/
  semA_guard : ∀ (σ : Valuation) (g : ID) (a : LinAtom) (x : α),
    semA σ (NonDet.guard g (.atom a) x) = if a.truth σ then semA σ x else .fail

instance : BranchTerm N.L Nat where
  bprobe := N.L.bprobe
  erase := N.L.erase
  realize := N.L.realize
  semA := N.L.semA
  NoAtom := N.L.NoAtom
  semA_realize := N.L.semA_realize
  bprobe_cases := N.L.bprobe_cases
  bprobe_realize hA := N.L.bprobe_realize hA
  erase_good h := N.L.erase_good h
  realize_good σ _ _ h := N.L.realize_good σ h
  erase_typed h := N.L.erase_typed h
  noAtom_bprobe b _ h := N.L.noAtom_bprobe b h
  noAtom_semA σ _ h := N.L.noAtom_semA σ h
  noAtom_hole _ := .hole
  assume_extends b _ _ _ h := N.L.assume_extends b h
  guard_logged b g a x h := by
    show N.L.bprobe b (.guard g (.atom a) x) = N.L.bprobe b x; simp [N.L.bprobe, h]
  guard_fresh b g a x h := by
    show N.L.bprobe b (.guard g (.atom a) x) = _; simp [N.L.bprobe, h]
  semA_guard _ _ _ _ := rfl

instance : BranchTerm Bool.L Bool where
  bprobe := Bool.L.bprobe
  erase := Bool.L.erase
  realize := Bool.L.realize
  semA := Bool.L.semA
  NoAtom := Bool.L.NoAtom
  semA_realize := Bool.L.semA_realize
  bprobe_cases := Bool.L.bprobe_cases
  bprobe_realize hA := Bool.L.bprobe_realize hA
  erase_good h := Bool.L.erase_good h
  realize_good σ _ _ h := Bool.L.realize_good σ h
  erase_typed h := Bool.L.erase_typed h
  noAtom_bprobe b _ h := Bool.L.noAtom_bprobe b h
  noAtom_semA σ _ h := Bool.L.noAtom_semA σ h
  noAtom_hole _ := .hole
  assume_extends b _ _ _ h := Bool.L.assume_extends b h
  guard_logged b g a x h := by
    show Bool.L.bprobe b (.guard g (.atom a) x) = Bool.L.bprobe b x; simp [Bool.L.bprobe, h]
  guard_fresh b g a x h := by
    show Bool.L.bprobe b (.guard g (.atom a) x) = _; simp [Bool.L.bprobe, h]
  semA_guard _ _ _ _ := rfl

/-! ## The closed laws (step P8, G1)

The laws at the empty scope, as before step P8: the specialisations of the laws at every scope. -/

section Closed

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β]

/-- **G1, the closed erasure law.** -/
theorem BranchTerm.erase_good_nil {t : α} (h : Simulates.Good [] t) :
    Simulates.Good [] (BranchTerm.erase t) :=
  BranchTerm.erase_good h

/-- **G1, the closed realisation law.** -/
theorem BranchTerm.realize_good_nil (σ : Valuation) {t : α} (h : Simulates.Good [] t) :
    Simulates.Good [] (BranchTerm.realize σ t) :=
  BranchTerm.realize_good σ h

end Closed

/-! ## Posting (K7, V3) -/

section Posting

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β]

/-- **V3, idempotence.** A key already logged with the same payload changes nothing: the probe
passes the guard, with the same branch. -/
theorem N.L.post_idem (b : Branch) {g : ID} {a : LinAtom} (h : b.log.lookup g = some a) (x : N.L) :
    N.L.bprobe b (.guard g (.atom a) x) = N.L.bprobe b x := by
  simp [N.L.bprobe, h]

/-- **V3, the incompatible reuse is detected**: a logged key with another payload is a clash. -/
theorem N.L.post_clash (b : Branch) {g : ID} {a a' : LinAtom} (h : b.log.lookup g = some a')
    (hne : a' ≠ a) (x : N.L) : N.L.bprobe b (.guard g (.atom a) x) = .clash g a := by
  simp [N.L.bprobe, h, hne]

/-- **V3, progress.** A probe posts only a key that is not logged; after posting it, the key is
logged, so no replay posts it again. -/
theorem post_fresh (b : Branch) (t : α) {g : ID} {a : LinAtom}
    (h : BranchProbe.bprobe b t = .post g a) : b.log.lookup g = none := by
  rcases BranchTerm.bprobe_cases b t with ⟨g', a', h', hl⟩ | ⟨g', a', _, h', _, _⟩ | h'
  · rw [h] at h'; cases h'; exact hl
  · rw [h] at h'; cases h'
  · rw [h] at h'; exact absurd h'.symm BProbe.lift_ne_post

theorem post_not_again (b : Branch) (t : α) {g : ID} {a : LinAtom}
    (h : BranchProbe.bprobe ⟨b.map, (g, a) :: b.log⟩ t = .post g a) : False := by
  have := post_fresh _ t h
  simp [List.lookup] at this

end Posting

/-! ## V1: steps preserve validity -/

theorem lookup_none_not_mem {A : AtomLog} {g : ID} (h : A.lookup g = none) :
    g ∉ A.map Prod.fst := by
  intro hm
  obtain ⟨⟨g', a⟩, he, rfl⟩ := List.mem_map.mp hm
  have := List.lookup_eq_none_iff.mp h
  exact absurd (this (g', a) he) (by simp)

/-- **V1, posting.** Posting a fresh key whose atom passes the reference check keeps a branch
valid. -/
theorem Branch.Valid.post {S : TypingCtx} {b : Branch} (hb : b.Valid S) {g : ID} {a : LinAtom}
    (hl : b.log.lookup g = none) (hr : a.refsOK S b.map = true) :
    Branch.Valid S ⟨b.map, (g, a) :: b.log⟩ where
  ws := hb.ws
  compat := hb.compat
  refs := by
    intro e he x hx
    rcases List.mem_cons.mp he with rfl | he
    · exact LinAtom.refsOK_spec hr x hx
    · exact hb.refs e he x hx
  keys := List.nodup_cons.mpr ⟨lookup_none_not_mem hl, hb.keys⟩

/-- **V1, binding.** Moving to a well-scoped compatible map that extends the old one keeps a
branch valid: references stay reachable (`Reach.extends`, aliases included), though their
representatives may change, and type codes do not depend on the map. -/
theorem Branch.Valid.extend {S : TypingCtx} {b : Branch} (hb : b.Valid S) {D' : DecisionMap}
    (hws : D'.WellScoped) (hC : Compatible S D') (hsub : ∀ e ∈ b.map, e ∈ D') :
    Branch.Valid S ⟨D', b.log⟩ where
  ws := hws
  compat := hC
  refs := fun e he x hx =>
    ⟨DecisionMap.Reach.extends hb.ws hws hsub (hb.refs e he x hx).1, (hb.refs e he x hx).2⟩
  keys := hb.keys

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.N.L.bprobe_realize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.bprobe_realize
/-- info: 'KicsLean.Branch.Valid.post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Branch.Valid.post
/-- info: 'KicsLean.N.L.bprobe' does not depend on any axioms -/
#guard_msgs in #print axioms N.L.bprobe
/-- info: 'KicsLean.N.L.sem_semA' does not depend on any axioms -/
#guard_msgs in #print axioms N.L.sem_semA
/-- info: 'KicsLean.Bool.L.sem_semA' does not depend on any axioms -/
#guard_msgs in #print axioms Bool.L.sem_semA
/-- info: 'KicsLean.Constraint.gate_value' does not depend on any axioms -/
#guard_msgs in #print axioms Constraint.gate_value

end KicsLean
