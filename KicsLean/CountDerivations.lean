import KicsLean.Capsule
import KicsLean.Levels
import KicsLean.Accumulated
theorem CleapLibraryModule.KicsLean.CountDerivations.runtime : True := trivial

/-!
# KicsLean.CountDerivations: a count counts each derivation once (step C5)

doc/TASK-C5.md; doc/DESIGN.md D23, D24, D33, Q22, L18, L24.

A counted capsule reports how often a value occurs among the answers of an exhaustive search. This
module proves what that number is: the number of derivations of the value.

* **The answers of a round differ (C5.1).** `searchAt_differ`: for any two answers of one round
  there is a choice that was open where their paths part, and to which their maps give different
  alternatives (`Differ`). So their maps differ as lists and as sets of entries (`sameAs`), at any
  budget, whether or not the round was cut.
* **Answers and derivations correspond (C5.2).** `searchAt_enumerates`: the answers of a round
  whose node budget sufficed are a list of the derivations with no repeats and none left out
  (`Enumerates`). For a round that was cut, `searchAt_derives` and `searchAt_differ` still give
  each answer a derivation, and no two the same.
* **The count (C5.3).** `groundAnswers_count_derivations`: `v` occurs among the ground answers of
  an exhaustive search as often as it has derivations, at every fuel from the search's own on. The
  public claim, on `CountedBag.count` and through the gate, is
  `capsuleCounted_count_derivations` in `KicsLean/CapsuleCount.lean`: a lemma that takes a gate
  belongs there, since `#count_gate_audit` reports it anywhere else.

**Hypotheses.** Nothing is asked of the program. The type's probe must be lawful (`OpenSteps`): it
stops only at a choice that is open, and a guard only adds entries for open IDs. The built-in types
satisfy this for every term and every map, and so does a type the generator connects to one of them
(`Transport.openSteps`). That a choice's list of arities repeats a number does no
harm: the search numbers the alternatives by position. The search over rounds also needs
`LawfulProbe`, as its early stop does: an answer kept from an earlier round is a derivation of the
last round only because the program refines with fuel.

A derivation here is one of the **target**: a node of the search tree where the program has a
value. Whether that is what a user means by a way to get a value is Q22, which stays open.
-/

namespace KicsLean

/-! ## Maps that grow, and maps that differ -/

/-- `Grows D D'`: `D'` is `D` with entries added, each for an ID that had none. -/
inductive Grows (D : DecisionMap) : DecisionMap → Prop
  | refl : Grows D D
  | step {D' : DecisionMap} (i : ID) (d : Decision) :
      Grows D D' → D'.lookup i = none → Grows D ((i, d) :: D')

/-- **Two maps give different alternatives to one choice.** -/
def Differ (D D' : DecisionMap) : Prop :=
  ∃ i k a k' a', k ≠ k' ∧ D.lookup i = some (.ctor k a) ∧ D'.lookup i = some (.ctor k' a')

theorem Grows.lookup_cons_self (i : ID) (d : Decision) (D : DecisionMap) :
    DecisionMap.lookup ((i, d) :: D) i = some d := by
  simp only [DecisionMap.lookup, List.lookup, beq_self_eq_true]

theorem Grows.lookup_cons_ne {i j : ID} (h : j ≠ i) (d : Decision) (D : DecisionMap) :
    DecisionMap.lookup ((i, d) :: D) j = D.lookup j := by
  simp only [DecisionMap.lookup, List.lookup, ID.beq_of_ne h]

namespace Grows

variable {D D' D'' : DecisionMap}

theorem trans (h : Grows D D') (h' : Grows D' D'') : Grows D D'' := by
  induction h' with
  | refl => exact h
  | step i d _ hn ih => exact .step i d ih hn

/-- What is decided stays decided. -/
theorem lookup (h : Grows D D') {i : ID} {d : Decision} (hi : D.lookup i = some d) :
    D'.lookup i = some d := by
  induction h with
  | refl => exact hi
  | step j e _ hn ih =>
    rcases Decidable.em (i = j) with rfl | hij
    · rw [ih] at hn; cases hn
    · rw [Grows.lookup_cons_ne hij]; exact ih

/-- A map grown from one with one entry per ID has one entry per ID. -/
theorem nodup (h : Grows D D') (hD : (D.map Prod.fst).Nodup) : (D'.map Prod.fst).Nodup := by
  induction h with
  | refl => exact hD
  | step i d _ hn ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih⟩
    obtain ⟨⟨_, e⟩, he, rfl⟩ := List.mem_map.mp hm
    exact DecisionMap.lookup_none hn he

end Grows

namespace Differ

variable {D D' E E' : DecisionMap}

theorem symm (h : Differ D D') : Differ D' D :=
  let ⟨i, k, a, k', a', hk, h₁, h₂⟩ := h
  ⟨i, k', a', k, a, hk.symm, h₂, h₁⟩

/-- **Paths that have parted stay apart.** -/
theorem grow (h : Differ D D') (g : Grows D E) (g' : Grows D' E') : Differ E E' :=
  let ⟨i, k, a, k', a', hk, h₁, h₂⟩ := h
  ⟨i, k, a, k', a', hk, g.lookup h₁, g'.lookup h₂⟩

theorem irrefl (h : Differ D D) : False := by
  obtain ⟨i, k, a, k', a', hk, h₁, h₂⟩ := h
  rw [h₁] at h₂
  cases h₂
  exact hk rfl

theorem ne (h : Differ D D') : D ≠ D' := fun e => (e ▸ h : Differ D D).irrefl

/-- **Maps that differ aren't the same set of entries**, so the search over rounds never takes one
derivation for another. -/
theorem not_sameAs (h : Differ D D') (hD' : (D'.map Prod.fst).Nodup) : D.sameAs D' = false := by
  cases hs : D.sameAs D' with
  | false => rfl
  | true =>
    obtain ⟨i, k, a, k', a', hk, h₁, h₂⟩ := h
    have hm := (DecisionMap.sameAs_mem hs _).mp (DecisionMap.lookup_mem h₁)
    have := DecisionMap.lookup_of_mem hD' hm
    rw [h₂] at this
    cases this
    exact absurd rfl hk

end Differ

/-! ## Adding a binding grows the map -/

theorem Grows.of_aliasArgs {rec : DecisionMap → ID → ID → Option DecisionMap}
    (hrec : ∀ {D i j D'}, rec D i j = some D' → Grows D D') (ci cj : ID) :
    ∀ (ts : List Nat) {D D' : DecisionMap}, DecisionMap.aliasArgs rec ci cj ts D = some D' →
      Grows D D'
  | [], D, D', h => by cases h; exact .refl
  | t :: ts, D, D', h => by
    simp only [DecisionMap.aliasArgs] at h
    split at h
    · rename_i E hE
      exact (hrec hE).trans (Grows.of_aliasArgs hrec ci cj ts h)
    · cases h

theorem Grows.of_addAliasF : ∀ (f : Nat) {D : DecisionMap} {i j : ID} {D' : DecisionMap},
    D.addAliasF f i j = some D' → Grows D D'
  | 0, _, _, _, _, h => nomatch h
  | f + 1, D, i, j, D', h => by
    simp only [DecisionMap.addAliasF] at h
    split at h
    · cases h; exact .refl
    · split at h
      · rename_i hn
        split at h
        · cases h
        · cases h; exact .step _ _ .refl hn
      · rename_i hn _
        split at h
        · cases h
        · cases h; exact .step _ _ .refl hn
      · split at h
        · exact Grows.of_aliasArgs (fun h => Grows.of_addAliasF f h) _ _ _ h
        · cases h
      · cases h

theorem Grows.of_addBind {D : DecisionMap} {b : ID × Decision} {D' : DecisionMap}
    (h : D.addBind b = some D') : Grows D D' := by
  rcases b with ⟨i, ⟨k, a⟩ | j⟩
  · simp only [DecisionMap.addBind] at h
    split at h
    · rename_i hn; cases h; exact .step _ _ .refl hn
    · split at h
      · cases h; exact .refl
      · cases h
    · cases h
  · exact Grows.of_addAliasF _ h

theorem Grows.of_addBinds : ∀ (bs : Binds) {D D' : DecisionMap}, D.addBinds bs = some D' → Grows D D'
  | [], _, _, h => by cases h; exact .refl
  | b :: bs, D, D', h => by
    simp only [DecisionMap.addBinds] at h
    split at h
    · rename_i E hE; exact (Grows.of_addBind hE).trans (Grows.of_addBinds bs h)
    · cases h

theorem Grows.of_checkConstraint {D : DecisionMap} {c : Constraint} {i : ID} {D' : DecisionMap}
    (h : checkConstraint D c = .missing i D') : Grows D D' := by
  cases c with
  | atom => cases h
  | bind bs =>
    simp only [checkConstraint] at h
    split at h
    · cases h
    · rename_i E hE
      split at h
      · cases h
      · split at h
        · cases h; exact Grows.of_addBinds bs hE
        · cases h

/-! ## The law of a probe -/

/-- What one probe may ask of the search under `D`: to decide an ID that is open, or to go on under
a map that has grown. -/
def Probe.Open {α : Type} (D : DecisionMap) : Probe α → Prop
  | .need i _ => D.lookup i = none
  | .assume _ D' => Grows D D'
  | _ => True

/-- **A lawful probe** (the hypothesis of this module, K2 of doc/TASK-C5.md). It is a law of the
type and says nothing of a program. `Cleap/Tests/CountDerivations.lean` has a probe without it,
for which one map is reported twice. -/
class OpenSteps (α : Type) [Normalize α] : Prop where
  probe_open : ∀ (D : DecisionMap) (t : α), (Normalize.probe D t).Open D

theorem Probe.Open.map {α β : Type} {D : DecisionMap} {p : Probe α} (f : α → β) (h : p.Open D) :
    (p.map f).Open D := by
  cases p <;> exact h

theorem Probe.Open.seq2 {α β γ : Type} {D : DecisionMap} {p : Probe α} {q : Probe β}
    (f : α → β → γ) (h : p.Open D) (h' : q.Open D) : (Probe.seq2 f p q).Open D := by
  cases p with
  | value a => exact h'.map (f a)
  | _ => exact h

/-- A type whose probe is that of a reference type, mapped: every type the generator connects to
one (`Transport.normalize`). -/
theorem Transport.openSteps {α ρ : Type} [Normalize ρ] [OpenSteps ρ] (I : RefMaps α ρ) :
    @OpenSteps α (Transport.normalize I) :=
  @OpenSteps.mk α (Transport.normalize I) fun D t =>
    (OpenSteps.probe_open D (I.toRef t)).map I.ofRef

theorem N.L.resolve_open (D : DecisionMap) : ∀ (f : Nat) (i : ID), (N.L.resolve D f i).Open D
  | 0, _ => trivial
  | f + 1, i => by
    simp only [N.L.resolve]
    split
    · trivial
    · trivial
    · exact (N.L.resolve_open D f _).map _
    · trivial

theorem N.L.probe_open (D : DecisionMap) : ∀ t : N.L, (N.L.probe D t).Open D
  | .zero | .fail | .cut => trivial
  | .succ x => (N.L.probe_open D x).map _
  | .hole i => N.L.resolve_open D _ i
  | .choice i ars alts => by
    simp only [N.L.probe]
    split
    · rename_i h; exact h
    · split
      · exact N.L.probe_open D _
      · trivial
  | .guard _ c x => by
    simp only [N.L.probe]
    split
    · exact N.L.probe_open D x
    · trivial
    · trivial
    · rename_i h; exact Grows.of_checkConstraint h

instance : OpenSteps N.L := ⟨N.L.probe_open⟩

theorem Bool.L.resolve_open (D : DecisionMap) (i : ID) : (Bool.L.resolve D i).Open D := by
  simp only [Bool.L.resolve]
  split <;> trivial

theorem Bool.L.probe_open (D : DecisionMap) : ∀ t : Bool.L, (Bool.L.probe D t).Open D
  | .false | .true | .fail | .cut => trivial
  | .hole i => Bool.L.resolve_open D i
  | .choice i ars alts => by
    simp only [Bool.L.probe]
    split
    · rename_i h; exact h
    · split
      · exact Bool.L.probe_open D _
      · trivial
  | .guard _ c x => by
    simp only [Bool.L.probe]
    split
    · exact Bool.L.probe_open D x
    · trivial
    · trivial
    · rename_i h; exact Grows.of_checkConstraint h

instance : OpenSteps Bool.L := ⟨Bool.L.probe_open⟩

section Pairs

variable {α β : Type} [Normalize α] [NonDet α] [Normalize β] [NonDet β] [OpenSteps α] [OpenSteps β]

theorem Pair.L.resolve_open (D : DecisionMap) (i : ID) :
    (Pair.L.resolve D i : Probe (Pair.L α β)).Open D := by
  simp only [Pair.L.resolve]
  split
  · trivial
  · exact (OpenSteps.probe_open D _).seq2 _ (OpenSteps.probe_open D _)
  · trivial

theorem Pair.L.probe_open (D : DecisionMap) : ∀ t : Pair.L α β, (Pair.L.probe D t).Open D
  | .mk a b => (OpenSteps.probe_open D a).seq2 _ (OpenSteps.probe_open D b)
  | .fail | .cut => trivial
  | .hole i => Pair.L.resolve_open D i
  | .choice i ars alts => by
    simp only [Pair.L.probe]
    split
    · rename_i h; exact h
    · split
      · exact Pair.L.probe_open D _
      · trivial
  | .guard _ c x => by
    simp only [Pair.L.probe]
    split
    · exact Pair.L.probe_open D x
    · trivial
    · trivial
    · rename_i h; exact Grows.of_checkConstraint h

instance : OpenSteps (Pair.L α β) := ⟨Pair.L.probe_open⟩

end Pairs

section Lists

variable {α : Type} [Normalize α] [NonDet α] [OpenSteps α]

theorem List.L.resolve_open (D : DecisionMap) :
    ∀ (f : Nat) (i : ID), (List.L.resolve D f i : Probe (List.L α)).Open D
  | 0, _ => trivial
  | f + 1, i => by
    simp only [List.L.resolve]
    split
    · trivial
    · trivial
    · exact (OpenSteps.probe_open D _).seq2 _ (List.L.resolve_open D f _)
    · trivial

theorem List.L.probe_open (D : DecisionMap) : ∀ t : List.L α, (List.L.probe D t).Open D
  | .nil | .fail | .cut => trivial
  | .cons h t => (OpenSteps.probe_open D h).seq2 _ (List.L.probe_open D t)
  | .hole i => List.L.resolve_open D _ i
  | .choice i ars alts => by
    simp only [List.L.probe]
    split
    · rename_i h; exact h
    · split
      · exact List.L.probe_open D _
      · trivial
  | .guard _ c x => by
    simp only [List.L.probe]
    split
    · exact List.L.probe_open D x
    · trivial
    · trivial
    · rename_i h; exact Grows.of_checkConstraint h

instance : OpenSteps (List.L α) := ⟨List.L.probe_open⟩

end Lists

/-! ## The nodes of the tree -/

theorem pairwise_eq_or {γ : Type} {R : γ → γ → Prop} (hs : ∀ {x y}, R x y → R y x) :
    ∀ {l : List γ}, l.Pairwise R → ∀ {x y}, x ∈ l → y ∈ l → x = y ∨ R x y
  | [], _, _, _, h, _ => nomatch h
  | z :: l, hp, x, y, hx, hy => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hx with ex | hx <;> rcases List.mem_cons.mp hy with ey | hy
    · exact .inl (ex.trans ey.symm)
    · exact .inr (ex ▸ hp.1 y hy)
    · exact .inr (ey ▸ hs (hp.1 x hx))
    · exact pairwise_eq_or hs hp.2 hx hy

theorem branchMaps_mem {i : ID} {D E : DecisionMap} : ∀ {ars : List Nat} {k : Nat},
    E ∈ branchMaps i D k ars → ∃ k' a, k ≤ k' ∧ E = (i, .ctor k' a) :: D
  | [], _, h => nomatch h
  | a :: ars, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, a, Nat.le_refl k, rfl⟩
    · obtain ⟨k', a', hk, e⟩ := branchMaps_mem h
      exact ⟨k', a', Nat.le_of_succ_le hk, e⟩

/-- **The alternatives of one choice differ**, whatever its list of arities: they are numbered by
position. -/
theorem branchMaps_differ (i : ID) (D : DecisionMap) :
    ∀ (ars : List Nat) (k : Nat), (branchMaps i D k ars).Pairwise Differ
  | [], _ => .nil
  | a :: ars, k => by
    refine List.pairwise_cons.mpr ⟨fun E hE => ?_, branchMaps_differ i D ars (k + 1)⟩
    obtain ⟨k', a', hk, rfl⟩ := branchMaps_mem hE
    exact ⟨i, k, a, k', a', Nat.ne_of_lt hk, Grows.lookup_cons_self .., Grows.lookup_cons_self ..⟩

section Tree

variable {α : Type} [Normalize α]

/-- **A derivation of `t`** (K1 of doc/TASK-F1.md, at some depth): an answer whose map is a node of
the search tree and whose value is the program's there. The map determines the depth
(`Derivation.unique`) and the value, so an `Answer` says all that a derivation does. -/
def HasDerivation (t : α) (a : Answer α) : Prop := ∃ d, Derivation t d a.map a.value

theorem HasDerivation.value_eq {t : α} {a b : Answer α} (ha : HasDerivation t a) (hb : HasDerivation t b)
    (h : a.map = b.map) : a = b := by
  obtain ⟨_, _, ha⟩ := ha
  obtain ⟨_, _, hb⟩ := hb
  rcases a with ⟨v, D⟩
  rcases b with ⟨w, E⟩
  cases h
  rw [ha] at hb
  cases hb
  rfl

/-- **The list `l` has each answer with `p` exactly once** (K3 of doc/TASK-C5.md): no map occurs
twice, and the members are the answers with `p`. The list is the correspondence as data: its
positions are the answers with `p`. -/
structure Enumerates (p : Answer α → Prop) (l : List (Answer α)) : Prop where
  distinct : (l.map Answer.map).Nodup
  mem_iff : ∀ a, a ∈ l ↔ p a

omit [Normalize α] in
/-- **How many there are doesn't depend on the list.** -/
theorem Enumerates.length_eq {p : Answer α → Prop} {l l' : List (Answer α)}
    (h : Enumerates p l) (h' : Enumerates p l') : l.length = l'.length := by
  have le : ∀ {l l' : List (Answer α)}, Enumerates p l → Enumerates p l' →
      l.length ≤ l'.length := by
    intro l l' h h'
    rw [← List.length_map (f := Answer.map) (as := l), ← List.length_map (f := Answer.map) (as := l')]
    refine DecisionMap.nodup_length_le _ h.distinct fun D hD => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
    exact List.mem_map.mpr ⟨a, (h'.mem_iff a).mpr ((h.mem_iff a).mp ha), rfl⟩
  exact Nat.le_antisymm (le h h') (le h' h)

omit [Normalize α] in
theorem Enumerates.filter {p : Answer α → Prop} {l : List (Answer α)} (h : Enumerates p l)
    (q : Answer α → Bool) : Enumerates (fun a => p a ∧ q a = true) (l.filter q) where
  distinct := h.distinct.sublist (List.filter_sublist.map _)
  mem_iff a := by rw [List.mem_filter, h.mem_iff]

variable [OpenSteps α]

theorem kids_grows {t : α} {D E : DecisionMap} (h : E ∈ kids t D) : Grows D E := by
  have ho := OpenSteps.probe_open D t
  unfold kids at h
  cases hp : Normalize.probe D t with
  | need i ars =>
    rw [hp] at h ho
    obtain ⟨k, a, _, rfl⟩ := branchMaps_mem h
    exact .step _ _ .refl ho
  | assume i D' =>
    rw [hp] at h ho
    cases List.mem_singleton.mp h
    exact ho
  | _ => rw [hp] at h; cases h

omit [OpenSteps α] in
theorem kids_differ (t : α) (D : DecisionMap) : (kids t D).Pairwise Differ := by
  unfold kids
  cases Normalize.probe D t with
  | need i ars => exact branchMaps_differ i D ars 0
  | assume i D' => exact List.pairwise_singleton _ _
  | _ => exact .nil

theorem levels_nodup (t : α) : ∀ (d : Nat), ∀ D ∈ levels t d, (D.map Prod.fst).Nodup
  | 0, D, h => by cases List.mem_singleton.mp h; exact List.nodup_nil
  | d + 1, D, h => by
    obtain ⟨E, hE, hD⟩ := List.mem_flatMap.mp h
    exact (kids_grows hD).nodup (levels_nodup t d E hE)

theorem flatMap_kids_differ (t : α) : ∀ {l : List DecisionMap}, l.Pairwise Differ →
    (l.flatMap (kids t)).Pairwise Differ
  | [], _ => .nil
  | D :: l, h => by
    rw [List.pairwise_cons] at h
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨kids_differ t D, flatMap_kids_differ t h.2, fun A hA B hB => ?_⟩
    obtain ⟨E, hE, hB⟩ := List.mem_flatMap.mp hB
    exact (h.1 E hE).grow (kids_grows hA) (kids_grows hB)

/-- The nodes of one level differ. -/
theorem levels_differ (t : α) : ∀ d, (levels t d).Pairwise Differ
  | 0 => List.pairwise_singleton _ _
  | d + 1 => flatMap_kids_differ t (levels_differ t d)

/-- A node with a value has nothing below it: any node at its level or deeper is the node itself
or differs from it. -/
theorem below_value {t : α} {d : Nat} {D : DecisionMap} {x : α} (h : Derivation t d D x) :
    ∀ (e : Nat), ∀ E ∈ levels t (d + e), (e = 0 ∧ E = D) ∨ Differ D E
  | 0, E, hE => (pairwise_eq_or Differ.symm (levels_differ t d) h.1 hE).imp (fun e => ⟨rfl, e.symm⟩) id
  | e + 1, E, hE => by
    obtain ⟨A, hA, hE⟩ := List.mem_flatMap.mp hE
    rcases below_value h e A hA with ⟨_, rfl⟩ | hd
    · unfold kids at hE; rw [h.2] at hE; cases hE
    · exact .inr (hd.grow .refl (kids_grows hE))

/-- **Two derivations with one map are one derivation**, its depth included. -/
theorem Derivation.unique {t : α} {d d' : Nat} {D : DecisionMap} {x x' : α}
    (h : Derivation t d D x) (h' : Derivation t d' D x') : d = d' ∧ x = x' := by
  refine ⟨?_, Probe.value.inj (h.2.symm.trans h'.2)⟩
  rcases Nat.le_total d d' with hl | hl <;> obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  · rcases below_value h e D h'.1 with ⟨rfl, _⟩ | hd
    · rfl
    · exact hd.irrefl.elim
  · rcases below_value h' e D h.1 with ⟨rfl, _⟩ | hd
    · rfl
    · exact hd.irrefl.elim

/-- **Two derivations are one, or they differ at a choice.** -/
theorem HasDerivation.eq_or_differ {t : α} {a b : Answer α} (ha : HasDerivation t a)
    (hb : HasDerivation t b) : a = b ∨ Differ a.map b.map := by
  have ha' := ha
  have hb' := hb
  obtain ⟨d, hd⟩ := ha
  obtain ⟨d', hd'⟩ := hb
  rcases Nat.le_total d d' with hl | hl <;> obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  · rcases below_value hd e _ hd'.1 with ⟨_, h⟩ | h
    · exact .inl (ha'.value_eq hb' h.symm)
    · exact .inr h
  · rcases below_value hd' e _ hd.1 with ⟨_, h⟩ | h
    · exact .inl (ha'.value_eq hb' h)
    · exact .inr h.symm

theorem HasDerivation.nodup {t : α} {a : Answer α} (h : HasDerivation t a) : (a.map.map Prod.fst).Nodup :=
  let ⟨d, hd⟩ := h
  levels_nodup t d _ hd.1

end Tree

/-! ## C5.1: the answers of a round differ -/

section Round

variable {α : Type} [Normalize α]

/-- The maps the search still has to do with: those of the answers so far, and those that wait. -/
def liveMaps (r : Result α) (queue : List DecisionMap) : List DecisionMap :=
  r.answers.map Answer.map ++ queue

/-- One visit keeps the invariant: the node visited gives way to an answer or to its children. -/
theorem liveMaps_visit [OpenSteps α] (t : α) (D : DecisionMap) (rest : List DecisionMap)
    (r : Result α) (h : (liveMaps r (D :: rest)).Pairwise Differ) :
    (liveMaps (visit t D r).2 (rest ++ (visit t D r).1)).Pairwise Differ := by
  unfold liveMaps at h ⊢
  rw [List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨hr, ⟨hD, hrest⟩, hx⟩ := h
  have hgrow : ∀ E ∈ (visit t D r).1, Grows D E := fun E hE => kids_grows (t := t) hE
  have hq : (rest ++ (visit t D r).1).Pairwise Differ :=
    List.pairwise_append.mpr ⟨hrest, kids_differ t D, fun A hA E hE =>
      (hD A hA).symm.grow .refl (hgrow E hE)⟩
  have hrq : ∀ A ∈ r.answers.map Answer.map, ∀ B ∈ rest ++ (visit t D r).1, Differ A B := by
    intro A hA B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact hx A hA B (List.mem_cons_of_mem _ hB)
    · exact (hx A hA D List.mem_cons_self).grow .refl (hgrow B hB)
  cases hp : Normalize.probe D t with
  | value v =>
    have e₁ : (visit t D r).1 = [] := by simp only [visit, hp, children]
    have e₂ : (visit t D r).2.answers = ⟨v, D⟩ :: r.answers := by simp only [visit, hp, record]
    rw [e₁] at hq ⊢
    rw [e₂, List.map_cons, List.append_nil]
    rw [List.append_nil] at hq
    refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr
      ⟨fun A hA => (hx A hA D List.mem_cons_self).symm, hr⟩, hq, fun A hA B hB => ?_⟩
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hD B hB
    · exact hx A hA B (List.mem_cons_of_mem _ hB)
  | _ =>
    have e₂ : (visit t D r).2.answers = r.answers := by simp only [visit, hp, record]
    rw [e₂]
    exact List.pairwise_append.mpr ⟨hr, hq, hrq⟩

/-- **The invariant of the search**: the maps of its answers and of its queue differ pairwise. -/
theorem bfs_differ [OpenSteps α] (t : α) :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
      (liveMaps r (front ++ back.reverse)).Pairwise Differ →
      ((bfs t b front back r).answers.map Answer.map).Pairwise Differ
  | 0, front, back, r, h => by
    have := (List.pairwise_append.mp h).1
    cases front <;> cases back <;> exact this
  | b + 1, D :: front, back, r, h => by
    simp only [bfs]
    apply bfs_differ t b
    rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc]
    exact liveMaps_visit t D (front ++ back.reverse) r h
  | b + 1, [], back, r, h => by
    simp only [bfs]
    split
    · exact (List.pairwise_append.mp h).1
    · rename_i D front hb
      apply bfs_differ t b
      rw [List.reverse_reverse]
      rw [List.nil_append, hb] at h
      exact liveMaps_visit t D front r h

/-- **C5.1: any two answers of one round differ at a choice that was open**, at any budget and any
flags. -/
theorem searchAt_differ [OpenSteps α] (P : Program α) (n budget : Nat) :
    ((searchAt P n budget).answers.map Answer.map).Pairwise Differ := by
  simp only [searchAt, List.map_reverse, List.pairwise_reverse]
  exact (bfs_differ _ budget [[]] [] _ (List.pairwise_singleton _ _)).imp Differ.symm

/-- So no map is reported twice. -/
theorem searchAt_distinct [OpenSteps α] (P : Program α) (n budget : Nat) :
    ((searchAt P n budget).answers.map Answer.map).Nodup :=
  (searchAt_differ P n budget).imp Differ.ne

/-! ## C5.2: answers and derivations -/

/-- **Every answer has a derivation**, at any budget. -/
theorem searchAt_derives (P : Program α) (n budget : Nat) :
    ∀ a ∈ (searchAt P n budget).answers, HasDerivation (P n Supply.root) a := by
  intro a ha
  have hv := probe_of_eval (searchAt_sound P n budget a ha)
  simp only [searchAt, List.mem_reverse] at ha
  obtain ⟨d, hd⟩ := bfs_answers_inv (P n Supply.root) (fun D => ∃ d, D ∈ levels (P n Supply.root) d)
    (fun D ⟨d, hd⟩ D' hD' => ⟨d + 1, List.mem_flatMap.mpr ⟨D, hd, hD'⟩⟩) budget [[]] [] _
    (fun D hD => ⟨0, hD⟩) (fun _ h => absurd h List.not_mem_nil) a ha
  exact ⟨d, hd, hv⟩

/-- A search whose budget sufficed is not changed by a larger one. -/
theorem bfs_budget (t : α) (c : Nat) :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
      (bfs t b front back r).flags.budgetCut = false →
      bfs t (b + c) front back r = bfs t b front back r
  | 0, front, back, r, h => by
    cases front with
    | cons => cases h
    | nil => cases back with
      | cons => cases h
      | nil => cases c with
        | zero => rfl
        | succ c => rw [Nat.zero_add]; rfl
  | b + 1, D :: front, back, r, h => by
    rw [Nat.succ_add]
    simp only [bfs] at h ⊢
    exact bfs_budget t c b _ _ _ h
  | b + 1, [], back, r, h => by
    rw [Nat.succ_add]
    simp only [bfs] at h ⊢
    split
    · rfl
    · rename_i hb
      rw [hb] at h
      exact bfs_budget t c b _ _ _ h

/-- **C5.2: the answers of a round are its derivations, each once**, when the node budget
sufficed. A cut of the fuel does no harm here: the statement is about the tree at fuel `n`. -/
theorem searchAt_enumerates [OpenSteps α] (P : Program α) (n budget : Nat)
    (h : (searchAt P n budget).flags.budgetCut = false) :
    Enumerates (HasDerivation (P n Supply.root)) (searchAt P n budget).answers where
  distinct := searchAt_distinct P n budget
  mem_iff a := by
    refine ⟨searchAt_derives P n budget a, fun ⟨d, hd⟩ => ?_⟩
    simp only [searchAt, List.mem_reverse] at h ⊢
    rw [← bfs_budget _ (levelCount (P n Supply.root) d) budget _ _ _ h]
    exact bfs_levels _ (Nat.le_add_left _ _) (Nat.le_refl d) hd _

end Round

/-! ## The search over rounds -/

theorem Flags.exhaustive_cuts {f : Flags} (h : f.exhaustive = true) :
    f.narrowingCut = false ∧ f.budgetCut = false := by
  rcases f with ⟨_ | _, _ | _, _ | _⟩ <;> first | exact ⟨rfl, rfl⟩ | cases h

section Rounds

variable {α : Type} [Normalize α]

omit [Normalize α] in
theorem rounds_le {k n : Nat} (h : n ∈ rounds k) : n ≤ k := by
  unfold rounds at h
  split at h
  · exact Nat.le_of_eq ((List.mem_singleton.mp h).trans (Eq.symm ‹k = 0›))
  · rename_i hk
    have hp : ∀ {n}, n ∈ (List.range (Nat.log2 k + 1)).map (2 ^ ·) → n ≤ k := fun h => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_lt_succ (List.mem_range.mp hi))) (Nat.log2_self_le hk)
    dsimp only at h
    split at h
    · exact hp h
    · rcases List.mem_append.mp h with h | h
      · exact hp h
      · exact Nat.le_of_eq (List.mem_singleton.mp h)

/-- A node of the tree at one fuel is a node at every larger fuel. -/
theorem levels_below {t t' : α} (h : ProbeBelow t t') :
    ∀ (d : Nat), ∀ D ∈ levels t d, D ∈ levels t' d
  | 0, _, hD => hD
  | d + 1, D, hD => by
    obtain ⟨E, hE, hD⟩ := List.mem_flatMap.mp hD
    refine List.mem_flatMap.mpr ⟨E, levels_below h d E hE, ?_⟩
    unfold kids at hD ⊢
    rcases h E with hc | he
    · rw [hc] at hD; cases hD
    · rw [he]; exact hD

/-- A derivation at one fuel is a derivation at every larger fuel. -/
theorem HasDerivation.below {t t' : α} (h : ProbeBelow t t') {a : Answer α} (ha : HasDerivation t a) :
    HasDerivation t' a := by
  obtain ⟨d, hd, hv⟩ := ha
  refine ⟨d, levels_below h d _ hd, ?_⟩
  rcases h a.map with hc | he
  · rw [hv] at hc; cases hc
  · rw [he, hv]

/-- The search over rounds never reports a map twice. -/
theorem searchRounds_distinct [OpenSteps α] (stop : Bool) (P : Program α) (budget : Nat) :
    ∀ (ns : List Nat) (acc : SearchResult α), (acc.answers.map Answer.map).Nodup →
      ((searchRounds stop P budget ns acc).answers.map Answer.map).Nodup
  | [], _, h => h
  | n :: ns, acc, h => by
    have h' : ((acc.answers ++ (searchAt P n budget).answers.filter
        (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))).map Answer.map).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨h, (searchAt_distinct P n budget).sublist (List.filter_sublist.map _), ?_⟩
      intro D hD E hE he
      subst he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hD
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hE
      have hn := (List.mem_filter.mp hb).2
      rw [List.any_eq_true.mpr ⟨a, ha, by rw [hba]; exact sameAs_refl _⟩] at hn
      cases hn
    simp only [searchRounds]
    split
    · exact h'
    · exact searchRounds_distinct stop P budget ns _ h'

variable [ApproxOrder α] [LawfulProbe α] [OpenSteps α]

/-- **The answers of an exhaustive search are the derivations, each once**, at every fuel from the
search's own on. -/
theorem Refining.search_enumerates (P : Refining α) {k m budget : Nat} (hkm : k ≤ m)
    (hex : (P.search k budget).flags.exhaustive = true) :
    Enumerates (HasDerivation (P.run m Supply.root)) (P.search k budget).answers := by
  obtain ⟨n, hn, hexn, hcov, hfr⟩ := searchRounds_stop P.run budget (rounds k) ⟨[], Flags.none, []⟩
    (rounds_ne_nil k) (fun _ _ _ h => nomatch h) (rounds_sorted k) hex
  obtain ⟨hnc, hbc⟩ := Flags.exhaustive_cuts hexn
  have hnk : n ≤ k := rounds_le hn
  have hstable := Refining.searchAt_stable P budget (Nat.le_trans hnk hkm) hnc
  have hall : Enumerates (HasDerivation (P.run m Supply.root)) (searchAt P.run n budget).answers :=
    hstable ▸ searchAt_enumerates P.run m budget (hstable ▸ hbc)
  have hder : ∀ b ∈ (P.search k budget).answers, HasDerivation (P.run m Supply.root) b := by
    intro b hb
    obtain ⟨n', hn', hb'⟩ := hfr b hb
    exact (searchAt_derives P.run n' budget b hb').below fun D =>
      LawfulProbe.probe_approx D
        (P.refines Supply.root (Nat.le_trans hn' (Nat.le_trans hnk hkm)))
  refine ⟨searchRounds_distinct true P.run budget _ _ List.nodup_nil, fun a => ⟨hder a, fun ha => ?_⟩⟩
  obtain ⟨b, hb, hs⟩ := hcov a ((hall.mem_iff a).mpr ha)
  rcases ha.eq_or_differ (hder b hb) with rfl | hd
  · exact hb
  · rw [hd.not_sameAs (hder b hb).nodup] at hs; cases hs

end Rounds

/-! ## C5.3: the count -/

section Count

variable {α β : Type} [Semantics α β] [GroundRead α β] [DecidableEq β]

/-- Whether an answer reads as `v`. -/
def Answer.reads (v : β) (a : Answer α) : Bool := decide (GroundRead.read a.value = some v)

theorem readAll_count (v : β) : ∀ {as : List (Answer α)} {vs : List β}, readAll as = some vs →
    vs.count v = (as.filter (Answer.reads v)).length
  | [], vs, h => by cases h; rfl
  | a :: as, vs, h => by
    simp only [readAll] at h
    split at h
    · rename_i w ws hw hws
      cases h
      rcases Decidable.em (w = v) with e | e
      · have hr : Answer.reads v a = true := by
          simp only [Answer.reads, hw, e, decide_true]
        rw [List.filter_cons_of_pos hr, List.length_cons, ← readAll_count v hws, e,
          List.count_cons_self]
      · have hr : ¬ Answer.reads v a = true := by
          simp only [Answer.reads, hw, Option.some.injEq, e, decide_false, Bool.false_eq_true,
            not_false_eq_true]
        rw [List.filter_cons_of_neg hr, ← readAll_count v hws, List.count_cons_of_ne e]
    · cases h

omit [DecidableEq β] in
theorem readAll_length : ∀ {as : List (Answer α)} {vs : List β}, readAll as = some vs →
    vs.length = as.length
  | [], _, h => by cases h; rfl
  | a :: as, vs, h => by
    simp only [readAll] at h
    split at h
    · rename_i w ws _ hws
      cases h
      rw [List.length_cons, List.length_cons, readAll_length hws]
    · cases h

/-- **A derivation of `v`**: a derivation of `t` whose value reads as `v`. -/
def DerivationOf [Normalize α] (t : α) (v : β) (a : Answer α) : Prop :=
  HasDerivation t a ∧ GroundRead.read a.value = some v

variable [Normalize α] [ApproxOrder α] [LawfulProbe α] [OpenSteps α]

/-- The derivations of `v` that a search reports, as data. -/
def derivationsOf (P : Refining α) (k budget : Nat) (v : β) : List (Answer α) :=
  (P.search k budget).answers.filter (Answer.reads v)

/-- `derivationsOf` has each derivation of `v` once, when the search is exhaustive. -/
theorem derivationsOf_enumerates (P : Refining α) {k m budget : Nat} (hkm : k ≤ m)
    (hex : (P.search k budget).flags.exhaustive = true) (v : β) :
    Enumerates (DerivationOf (P.run m Supply.root) v) (derivationsOf P k budget v) := by
  have h := (Refining.search_enumerates P hkm hex).filter (Answer.reads v)
  refine ⟨h.distinct, fun a => (h.mem_iff a).trans (and_congr_right fun _ => ?_)⟩
  exact decide_eq_true_iff

/-- The count in the list of ground answers, for a program that has no gate. -/
theorem groundAnswers_count_derivations (P : Refining α) {k m budget : Nat} (hkm : k ≤ m)
    {vs : List β} (h : groundAnswers P k budget = some vs) (v : β) {l : List (Answer α)}
    (hl : Enumerates (DerivationOf (P.run m Supply.root) v) l) :
    vs.count v = l.length := by
  obtain ⟨hex, hr⟩ := groundAnswers_some h
  rw [readAll_count v hr]
  exact (derivationsOf_enumerates P hkm hex v).length_eq hl

omit [DecidableEq β] in
/-- As many ground answers as derivations. -/
theorem groundAnswers_length_derivations (P : Refining α) {k m budget : Nat} (hkm : k ≤ m)
    {vs : List β} (h : groundAnswers P k budget = some vs) {l : List (Answer α)}
    (hl : Enumerates (HasDerivation (P.run m Supply.root)) l) : vs.length = l.length := by
  obtain ⟨hex, hr⟩ := groundAnswers_some h
  exact (readAll_length hr).trans ((Refining.search_enumerates P hkm hex).length_eq hl)

end Count

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.searchAt_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchAt_differ
/-- info: 'KicsLean.searchAt_enumerates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchAt_enumerates
/-- info: 'KicsLean.Refining.search_enumerates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.search_enumerates
/-- info: 'KicsLean.groundAnswers_count_derivations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms groundAnswers_count_derivations
/-- info: 'KicsLean.derivationsOf' does not depend on any axioms -/
#guard_msgs in #print axioms derivationsOf

end KicsLean
