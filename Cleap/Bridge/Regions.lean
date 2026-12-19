import Cleap.Bridge.RecSupply
import Cleap.Bridge.StableIdentity

/-!
# Cleap.Bridge.Regions: regions by suffix, their typing and the overlap check (step V10.2)

doc/TASK-V10.md H2, H3, H4, L3, L4. Paths are prepended (`Cleap.Supply.site n s = n :: s`), so the
paths a supply `s` hands out are exactly those with suffix `s`: a **region** is a suffix. An
allocating recursion's context types a region, not a list of roots (REPORT-V8 F6, P4).

Two obligations, kept apart (H2); no lemma here passes from one to the other.

* **Across fuel: typing.** `regionCtx` types every path of every region of an entry list, whatever
  the fuel (`regionCtx_covers`, H3). A site first exposed at a larger fuel was typed at every fuel
  (`typed_every_fuel`, L3), where a context listing the roots read at one fuel misses it
  (`V10Tests.listCtx_misses`). The context types a site when it is present; it says nothing about whether
  the site is allocated or fresh.
* **Within a run: ownership.** An `Entry` is an owner's claim on a region; `parent` names the owner
  that delegated it. `firstClash` checks every pair of entries (nested suffixes included: a suffix
  of a suffix is inside the outer region, `meet_iff`). A subregion delegated, directly or through a
  chain of delegations, by the outer owner is accepted; two independent owners whose regions meet
  are a fault, and the check names a site both claim (L4: `firstClash_none`,
  `firstClash_some`; instances in `Cleap.Bridge.V10Tests`).

**Step V12.1** (doc/TASK-V12.md Z1, Z2, A1): `check` also looks at the parent each entry names
(`parentFault`: an owner of the table, not the entry itself, no cycle, a strictly containing
region; `check_ok`), and `edgeCheck` compares a generated table's parent edges with the call sites
of the lifted term (`CallSites`, the generator `layoutOf`, `edgeCheck_ok`). **Step V12.5** (Z6,
A5): `typed_every_fuel` states the owner of each exposed site (the innermost entry holding it) and
the sort the context gives it.

Vocabulary (H5): `AllocRec.Fresh` for "no path of a list lies in a region"; `Supp`/`AgreeOn` for
support on root assignments. Nothing here is a new name for either.
-/

namespace Cleap.Bridge

namespace Regions

open KicsLean (Site TypingCtx ID)
open AllocRec (Fresh deep)
open StableIdentity (Exposes)
open PairComplete (rootOf)

/-! ## Regions meet exactly when one suffix is a suffix of the other -/

/-- **H4, nested suffixes.** Two regions share a path iff one suffix is a suffix of the other;
then the longer suffix is a shared path. -/
theorem meet_iff {a b : List Nat} : (∃ c, a <:+ c ∧ b <:+ c) ↔ a <:+ b ∨ b <:+ a := by
  constructor
  · rintro ⟨c, ha, hb⟩
    rcases Nat.le_total a.length b.length with h | h
    · exact .inl (List.suffix_of_suffix_length_le ha hb h)
    · exact .inr (List.suffix_of_suffix_length_le hb ha h)
  · rintro (h | h)
    · exact ⟨b, h, List.suffix_refl b⟩
    · exact ⟨a, List.suffix_refl a, h⟩

/-- A path in a nested region is in the outer one. -/
theorem nested_mem {a b c : List Nat} (hab : a <:+ b) (hb : b <:+ c) : a <:+ c := hab.trans hb

/-- `Fresh` is disjointness from a region: a region inside a fresh one is fresh. -/
theorem fresh_of_nested {a b : List Nat} {L : List (List Nat)} (hab : a <:+ b) (h : Fresh a L) :
    Fresh b L := Fresh.below hab h

/-! ## Entries and the typing they give (across fuel) -/

/-- An owner's claim on the region of `suffix`, typed `site`. `parent` is the owner that delegated
the region, if any. -/
structure Entry where
  owner : Nat
  suffix : List Nat
  site : Site
  parent : Option Nat := none
  deriving DecidableEq, Repr

/-- The innermost (longest-suffix) entry whose region holds `c`. -/
def innermost : List Entry → List Nat → Option Entry
  | [], _ => none
  | e :: es, c =>
    if e.suffix <:+ c then
      match innermost es c with
      | some e' => if e.suffix.length < e'.suffix.length then some e' else some e
      | none => some e
    else innermost es c

theorem innermost_isSome {c : List Nat} :
    ∀ {es : List Entry}, (innermost es c).isSome ↔ ∃ e ∈ es, e.suffix <:+ c
  | [] => by simp [innermost]
  | e :: es => by
    have ih := @innermost_isSome c es
    unfold innermost
    by_cases h : e.suffix <:+ c
    · rw [if_pos h]
      constructor
      · intro _; exact ⟨e, List.mem_cons_self, h⟩
      · intro _
        rcases innermost es c with _ | e'
        · rfl
        · show (if _ then _ else _ : Option Entry).isSome
          split <;> rfl
    · rw [if_neg h, ih]
      constructor
      · rintro ⟨e', he', h'⟩; exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
      · rintro ⟨e', he', h'⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact absurd h' h
        · exact ⟨e', he', h'⟩

/-- **The context of a list of region entries**: a path is typed by the innermost entry whose
region holds it. It does not depend on the fuel. -/
def regionCtx (es : List Entry) : TypingCtx := fun c => (innermost es c).map (·.site)

theorem regionCtx_isSome {es : List Entry} {c : List Nat} :
    (regionCtx es c).isSome ↔ ∃ e ∈ es, e.suffix <:+ c := by
  unfold regionCtx
  rw [Option.isSome_map]
  exact innermost_isSome

/-- **H3.** A region's entry covers every path with that suffix. -/
theorem regionCtx_covers {es : List Entry} {e : Entry} (he : e ∈ es) {c : List Nat}
    (hc : e.suffix <:+ c) : (regionCtx es c).isSome :=
  regionCtx_isSome.mpr ⟨e, he, hc⟩

/-- The innermost entry is an entry of the list whose region holds the path, and no entry whose
region holds the path has a longer suffix. -/
theorem innermost_spec {c : List Nat} :
    ∀ {es : List Entry} {e : Entry}, innermost es c = some e →
      e ∈ es ∧ e.suffix <:+ c ∧ ∀ e' ∈ es, e'.suffix <:+ c → e'.suffix.length ≤ e.suffix.length
  | [], _, h => nomatch h
  | e₀ :: es, e, h => by
    unfold innermost at h
    by_cases h₀ : e₀.suffix <:+ c
    · rw [if_pos h₀] at h
      rcases hi : innermost es c with _ | e₁
      · rw [hi] at h; cases h
        refine ⟨List.mem_cons_self, h₀, fun e' he' hc => ?_⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Nat.le_refl _
        · exact absurd (innermost_isSome.mpr ⟨e', he', hc⟩) (by rw [hi]; simp)
      · rw [hi] at h
        obtain ⟨h₁, h₂, h₃⟩ := innermost_spec hi
        simp only at h
        split at h
        · rename_i hl; cases h
          refine ⟨List.mem_cons_of_mem _ h₁, h₂, fun e' he' hc => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact Nat.le_of_lt hl
          · exact h₃ e' he' hc
        · rename_i hl; cases h
          refine ⟨List.mem_cons_self, h₀, fun e' he' hc => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact Nat.le_refl _
          · exact Nat.le_trans (h₃ e' he' hc) (Nat.le_of_not_lt hl)
    · rw [if_neg h₀] at h
      obtain ⟨h₁, h₂, h₃⟩ := innermost_spec h
      refine ⟨List.mem_cons_of_mem _ h₁, h₂, fun e' he' hc => ?_⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact absurd hc h₀
      · exact h₃ e' he' hc

/-- **L3, Z6: sort and owner at every fuel.** The region context is a function of the path
alone, so it is the same context at every fuel (by construction). A site that a family `T`
exposes at **any** fuel `m` inside a region, in particular a site first exposed at a larger fuel,
has an owner: the innermost entry `e` of the table whose region holds it (no entry holding it
has a longer suffix). The context gives the site that entry's sort, `e.site`. Whether `e.site`
is the sort the site **needs** is per instance (`V10Tests.allocT_region_typed`). -/
theorem typed_every_fuel {es : List Entry} (T : Nat → KicsLean.N.L)
    (hreg : ∀ m j bs, Exposes (T m) j bs → ∃ e ∈ es, e.suffix <:+ rootOf j)
    {m : Nat} {j : ID} {bs : List Nat} (h : Exposes (T m) j bs) :
    ∃ e ∈ es, e.suffix <:+ rootOf j ∧ regionCtx es (rootOf j) = some e.site ∧
      ∀ e' ∈ es, e'.suffix <:+ rootOf j → e'.suffix.length ≤ e.suffix.length := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (innermost_isSome.mpr (hreg m j bs h))
  obtain ⟨h₁, h₂, h₃⟩ := innermost_spec he
  exact ⟨e, h₁, h₂, by unfold regionCtx; rw [he]; rfl, h₃⟩

/-- Step V10's form of L3, derived: the site is typed. -/
theorem typed_every_fuel_isSome {es : List Entry} (T : Nat → KicsLean.N.L)
    (hreg : ∀ m j bs, Exposes (T m) j bs → ∃ e ∈ es, e.suffix <:+ rootOf j)
    {m : Nat} {j : ID} {bs : List Nat} (h : Exposes (T m) j bs) :
    (regionCtx es (rootOf j)).isSome := by
  obtain ⟨e, -, -, he, -⟩ := typed_every_fuel T hreg h
  rw [he]; rfl

/-- The context listing a finite list of roots (what a context per fuel would give). -/
def listCtx (L : List (List Nat)) (st : Site) : TypingCtx := fun c => if c ∈ L then some st else none

theorem deep_suffix : ∀ (k : Nat) (s : List Nat), s <:+ deep k s
  | 0, s => List.suffix_refl s
  | k + 1, s => (List.suffix_cons 0 s).trans (deep_suffix k (0 :: s))

/-! ## Ownership within a run: the overlap check -/

/-- Whether `outer` is reached from `inner` by following `parent` links through entries whose
regions nest, in at most `k` steps. -/
def reaches (es : List Entry) (outer : Entry) : Nat → Entry → Bool
  | 0, _ => false
  | k + 1, inner =>
    match inner.parent with
    | none => false
    | some p => es.any fun e =>
        e.owner == p && decide (e.suffix <:+ inner.suffix) && (e == outer || reaches es outer k e)

/-- `inner` is a **strict** subregion that `outer`'s owner delegated, directly or through a chain.
Strict nesting (REPORT-V10 F2): two entries with one suffix are always a clash, whatever their
sorts or parent links, so typing never depends on the order of the list and no cycle of
delegations is accepted. -/
def Delegated (es : List Entry) (outer inner : Entry) : Bool :=
  decide (outer.suffix <:+ inner.suffix) && decide (outer.suffix.length < inner.suffix.length) &&
    reaches es outer es.length inner

/-- Two entries are compatible when their regions don't meet, or one is delegated by the other. -/
def compatible (es : List Entry) (e₁ e₂ : Entry) : Bool :=
  !(decide (e₁.suffix <:+ e₂.suffix) || decide (e₂.suffix <:+ e₁.suffix)) ||
    Delegated es e₁ e₂ || Delegated es e₂ e₁

/-- The site the check names for two meeting regions: the longer suffix, in both. -/
def clashSite (e₁ e₂ : Entry) : List Nat :=
  if e₁.suffix.length ≤ e₂.suffix.length then e₂.suffix else e₁.suffix

/-- The pairs checked: each entry against every later one. -/
def firstClashAux (es : List Entry) : List Entry → Option (Entry × Entry × List Nat)
  | [] => none
  | e :: rest =>
    match rest.find? (fun e' => !compatible es e e') with
    | some e' => some (e, e', clashSite e e')
    | none => firstClashAux es rest

/-- **The overlap check (H4)**: the first two entries claiming one site with neither delegated by
the other, and the site; `none` when every pair is compatible. -/
def firstClash (es : List Entry) : Option (Entry × Entry × List Nat) := firstClashAux es es

theorem compatible_spec {es : List Entry} {e₁ e₂ : Entry} (h : compatible es e₁ e₂ = true) :
    (∀ c, ¬ (e₁.suffix <:+ c ∧ e₂.suffix <:+ c)) ∨ Delegated es e₁ e₂ = true ∨
      Delegated es e₂ e₁ = true := by
  unfold compatible at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    at h
  rcases h with (⟨h₁, h₂⟩ | h) | h
  · exact .inl fun c hc => (meet_iff.mp ⟨c, hc⟩).elim h₁ h₂
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem firstClashAux_none {es : List Entry} :
    ∀ {l : List Entry}, firstClashAux es l = none → l.Pairwise (fun a b => compatible es a b = true)
  | [], _ => .nil
  | e :: rest, h => by
    unfold firstClashAux at h
    split at h
    · cases h
    · rename_i hf
      refine List.Pairwise.cons (fun e' he' => ?_) (firstClashAux_none h)
      have := List.find?_eq_none.mp hf e' he'
      simpa using this

/-- **L4, soundness for disjointness.** When the check passes, any two entries (each against
every later one) either own disjoint regions or one is delegated by the other. -/
theorem firstClash_none {es : List Entry} (h : firstClash es = none) :
    es.Pairwise fun e₁ e₂ => (∀ c, ¬ (e₁.suffix <:+ c ∧ e₂.suffix <:+ c)) ∨
      Delegated es e₁ e₂ = true ∨ Delegated es e₂ e₁ = true :=
  (firstClashAux_none h).imp compatible_spec

theorem clashSite_mem {e₁ e₂ : Entry} (hm : e₁.suffix <:+ e₂.suffix ∨ e₂.suffix <:+ e₁.suffix) :
    e₁.suffix <:+ clashSite e₁ e₂ ∧ e₂.suffix <:+ clashSite e₁ e₂ := by
  unfold clashSite
  split
  · rename_i hl
    refine ⟨?_, List.suffix_refl _⟩
    rcases hm with h | h
    · exact h
    · have := h.length_le
      have e : e₁.suffix.length = e₂.suffix.length := by omega
      exact (List.IsSuffix.eq_of_length h e.symm) ▸ List.suffix_refl _
  · rename_i hl
    refine ⟨List.suffix_refl _, ?_⟩
    rcases hm with h | h
    · exact absurd h.length_le hl
    · exact h

theorem firstClashAux_some {es : List Entry} :
    ∀ {l : List Entry} {e₁ e₂ : Entry} {c : List Nat}, firstClashAux es l = some (e₁, e₂, c) →
      e₁ ∈ l ∧ e₂ ∈ l ∧ e₁.suffix <:+ c ∧ e₂.suffix <:+ c ∧ Delegated es e₁ e₂ = false ∧
        Delegated es e₂ e₁ = false
  | [], _, _, _, h => nomatch h
  | e :: rest, e₁, e₂, c, h => by
    unfold firstClashAux at h
    split at h
    · rename_i e' hf
      cases h
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [compatible, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false',
        Bool.or_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨hmeet, hd₁⟩, hd₂⟩ := hp
      obtain ⟨hc₁, hc₂⟩ := clashSite_mem hmeet
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hm, hc₁, hc₂, hd₁, hd₂⟩
    · obtain ⟨h₁, h₂, h₃⟩ := firstClashAux_some h
      exact ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂, h₃⟩

/-- **L4, a clash is named.** When the check fails, it returns two entries of the list, a site in
both regions, and neither entry is delegated by the other. -/
theorem firstClash_some {es : List Entry} {e₁ e₂ : Entry} {c : List Nat}
    (h : firstClash es = some (e₁, e₂, c)) :
    e₁ ∈ es ∧ e₂ ∈ es ∧ e₁.suffix <:+ c ∧ e₂.suffix <:+ c ∧ Delegated es e₁ e₂ = false ∧
      Delegated es e₂ e₁ = false :=
  firstClashAux_some h

theorem firstClashAux_split {es : List Entry} :
    ∀ {l : List Entry} {e₁ e₂ : Entry} {c : List Nat}, firstClashAux es l = some (e₁, e₂, c) →
      ∃ pre rest, l = pre ++ e₁ :: rest ∧ e₂ ∈ rest
  | [], _, _, _, h => nomatch h
  | e :: rest, e₁, e₂, c, h => by
    unfold firstClashAux at h
    split at h
    · rename_i e' hf
      cases h
      exact ⟨[], rest, rfl, List.mem_of_find?_eq_some hf⟩
    · obtain ⟨pre, rest', hl, hm⟩ := firstClashAux_split h
      exact ⟨e :: pre, rest', by rw [hl]; rfl, hm⟩

/-- **L4, two owners.** Where owner ids are unique (one entry per owner), the two entries a clash
names belong to **two** owners. -/
theorem firstClash_two_owners {es : List Entry} (hu : (es.map (·.owner)).Nodup) {e₁ e₂ : Entry}
    {c : List Nat} (h : firstClash es = some (e₁, e₂, c)) : e₁.owner ≠ e₂.owner := by
  obtain ⟨pre, rest, rfl, hm⟩ := firstClashAux_split h
  rw [List.map_append, List.map_cons, List.nodup_append] at hu
  have hn := (List.nodup_cons.mp hu.2.1).1
  intro e
  exact hn (e ▸ List.mem_map_of_mem hm)

/-! ## Parents (step V12.1, doc/TASK-V12.md Z1, A1)

`firstClash` compares regions pairwise, and a parent link only matters there when it excuses a
nesting. Step V10's check therefore passed a parent that is not in the table and an entry that is
its own parent (doc/TASK-V12.md, "What was checked before this brief"). The check below looks at
the parent it is given: it is an owner of the table, it is not the entry itself, following parent
links never comes back to the entry, and the parent's region strictly contains the child's. -/

/-- Following parent links from `e`, for at most `k` steps, reaches owner `o`. -/
def parentChainHits (es : List Entry) (o : Nat) : Nat → Entry → Bool
  | 0, _ => false
  | k + 1, e =>
    match e.parent with
    | none => false
    | some p => p == o ||
      match es.find? (·.owner == p) with
      | some e' => parentChainHits es o k e'
      | none => false

/-- Every entry of owner `p` has a region that strictly contains `c`'s. -/
def strictlyContains (es : List Entry) (p : Nat) (c : List Nat) : Bool :=
  es.all fun e' => e'.owner != p ||
    (decide (e'.suffix <:+ c) && decide (e'.suffix.length < c.length))

/-- The fault of `e`'s parent link, with its own message for each of Z1's failures; `none` when
`e` has no parent or the link is sound. -/
def parentFaultOf (es : List Entry) (e : Entry) : Option String :=
  match e.parent with
  | none => none
  | some p =>
    if !(es.any (·.owner == p)) then
      some s!"the parent {p} of owner {e.owner} is not an owner in the table"
    else if p == e.owner then
      some s!"owner {e.owner} is its own parent"
    else if parentChainHits es e.owner es.length e then
      some s!"owner {e.owner} is on a cycle of parent links"
    else if !(strictlyContains es p e.suffix) then
      some s!"the region of owner {p} does not strictly contain the region {e.suffix} of its \
        child, owner {e.owner}"
    else none

/-- The first parent fault of the table, in list order. -/
def parentFault (es : List Entry) : Option String := (es.filterMap (parentFaultOf es)).head?

/-- `a` is `b`'s parent in the table. -/
def ParentOf (es : List Entry) (a b : Entry) : Prop := a ∈ es ∧ b ∈ es ∧ b.parent = some a.owner

/-- **Z1's three properties.** A declared parent is an owner of the table; it isn't the entry
itself, and parent links have no cycle; the parent's region strictly contains the child's. -/
structure ParentsOK (es : List Entry) : Prop where
  mem : ∀ e ∈ es, ∀ p, e.parent = some p → ∃ e' ∈ es, e'.owner = p
  irrefl : ∀ e ∈ es, e.parent ≠ some e.owner
  acyclic : ∀ e ∈ es, ¬ Relation.TransGen (ParentOf es) e e
  strict : ∀ e ∈ es, ∀ p, e.parent = some p → ∀ e' ∈ es, e'.owner = p →
    e'.suffix <:+ e.suffix ∧ e'.suffix.length < e.suffix.length

theorem parentFaultOf_none {es : List Entry} {e : Entry} (h : parentFaultOf es e = none) :
    ∀ p, e.parent = some p → (∃ e' ∈ es, e'.owner = p) ∧ p ≠ e.owner ∧
      ∀ e' ∈ es, e'.owner = p → e'.suffix <:+ e.suffix ∧ e'.suffix.length < e.suffix.length := by
  intro p hp
  unfold parentFaultOf at h
  rw [hp] at h
  simp only at h
  split at h
  · cases h
  rename_i h₁
  split at h
  · cases h
  rename_i h₂
  split at h
  · cases h
  split at h
  · cases h
  rename_i h₄
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at h₁
  simp only [beq_iff_eq] at h₂
  simp only [Bool.not_eq_true', Bool.not_eq_false, strictlyContains, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h₄
  refine ⟨h₁, h₂, fun e' he' ho => ?_⟩
  rcases h₄ e' he' with h | h
  · exact absurd ho h
  · exact h

/-- Along parent links the region strictly shrinks. -/
theorem ParentOf.length_lt {es : List Entry} (hs : ∀ e ∈ es, parentFaultOf es e = none)
    {a b : Entry} (h : Relation.TransGen (ParentOf es) a b) : a.suffix.length < b.suffix.length := by
  induction h with
  | single h =>
    obtain ⟨ha, hb, hp⟩ := h
    exact ((parentFaultOf_none (hs _ hb) _ hp).2.2 _ ha rfl).2
  | tail _ h ih =>
    obtain ⟨ha, hb, hp⟩ := h
    exact Nat.lt_trans ih ((parentFaultOf_none (hs _ hb) _ hp).2.2 _ ha rfl).2

theorem parentFault_none {es : List Entry} (h : parentFault es = none) :
    ∀ e ∈ es, parentFaultOf es e = none := by
  intro e he
  unfold parentFault at h
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
  exact h e he

/-- **A1 for parents.** When no entry has a parent fault, Z1's three properties hold. -/
theorem parentsOK_of_parentFault {es : List Entry} (h : parentFault es = none) : ParentsOK es where
  mem e he p hp := (parentFaultOf_none (parentFault_none h e he) p hp).1
  irrefl e he hp := (parentFaultOf_none (parentFault_none h e he) _ hp).2.1 rfl
  acyclic _ _ hc := Nat.lt_irrefl _ (ParentOf.length_lt (parentFault_none h) hc)
  strict e he p hp := (parentFaultOf_none (parentFault_none h e he) p hp).2.2

/-- **The check (V12.1)**: owner ids are unique; every parent link is sound (Z1, each failure with
its own message); and every two entries whose regions meet are delegated (`firstClash`). -/
def check (es : List Entry) : Except String Unit :=
  if (es.map (·.owner)).Nodup then
    match parentFault es with
    | some msg => .error msg
    | none =>
      match firstClash es with
      | none => .ok ()
      | some (_, _, c) => .error s!"two owners claim the site {c}"
  else .error "an owner id is used twice"

/-- **A1.** A table that passes the check has unique owners, sound parents (Z1's three
properties) and no two owners claiming one site undelegated. -/
theorem check_ok {es : List Entry} (h : check es = .ok ()) :
    (es.map (·.owner)).Nodup ∧ ParentsOK es ∧ firstClash es = none := by
  unfold check at h
  split at h
  · rename_i hn
    split at h
    · cases h
    · rename_i hp
      split at h
      · rename_i hc; exact ⟨hn, parentsOK_of_parentFault hp, hc⟩
      · cases h
  · cases h

/-! ### The allocation layout, checked -/

/-- A recursion at supply `s`, `d` levels deep: invocation `k` owns `deep k s` (the recursive
call's region, delegated by invocation `k - 1`) and its step owns `1 :: deep k s` (delegated by
invocation `k`). Owners: `2k` for invocation `k`, `2k + 1` for its step. -/
def layout (s : List Nat) : Nat → List Entry
  | 0 => []
  | k + 1 => layout s k ++
      [{ owner := 2 * k, suffix := deep k s, site := .branch,
         parent := if k = 0 then none else some (2 * (k - 1)) },
       { owner := 2 * k + 1, suffix := 1 :: deep k s, site := .branch, parent := some (2 * k) }]

/-! ## Delegation is a call (step V12.1, doc/TASK-V12.md Z2)

For a generated table, each parent edge corresponds to a call in the lifted term. `CallSites` is
what one level of a recursion with a supply hands out, read off the generated level by walking
its successor equation (the walker is a test, `V10Tests.callSitesOf`): the site digits of its
recursive calls (`G … (site j s) …`) and the digits its own choices draw (`idAt j s`). The
generator `layoutOf` emits each entry's parent edge from the call site that hands its region out;
`edgeCheck` compares a table's edges with the call sites. -/

/-- The sub-supplies one level hands out: recursive calls and its own allocations, by site digit. -/
structure CallSites where
  recs : List Nat
  allocs : List Nat
  deriving DecidableEq, Repr

/-- The entries of invocation `k`: the invocation's region, delegated by invocation `k - 1`
through its recursive call, and one region per allocation, delegated by invocation `k`. Owners:
`k * (1 + m)` for the invocation and `k * (1 + m) + 1 + i` for allocation `i`, `m` allocations. -/
def levelEntries (allocs : List Nat) (s : List Nat) (k : Nat) : List Entry :=
  let w := 1 + allocs.length
  { owner := k * w, suffix := deep k s, site := .branch,
    parent := if k = 0 then none else some ((k - 1) * w) } ::
    (allocs.zipIdx.map fun (j, i) =>
      { owner := k * w + 1 + i, suffix := j :: deep k s, site := .branch, parent := some (k * w) })

/-- The table of `d` invocations, one level after another. -/
def layoutOfAux (allocs : List Nat) (s : List Nat) : Nat → List Entry
  | 0 => []
  | k + 1 => layoutOfAux allocs s k ++ levelEntries allocs s k

/-- **The generator (Z2, Z5).** The table of a recursion with one syntactic recursive call at
digit `0` (the layout `recLS` models); any other shape is refused, naming the limit. -/
def layoutOf (cs : CallSites) (s : List Nat) (d : Nat) : Except String (List Entry) :=
  if cs.recs = [0] then .ok (layoutOfAux cs.allocs s d)
  else .error s!"a level with recursive calls at sites {cs.recs}: the table is generated for one \
    syntactic recursive call, at site 0 (step V12 Z5)"

/-- The generator's table for `addC`'s call sites is step V10's layout. -/
theorem layoutOfAux_eq_layout (s : List Nat) : ∀ d, layoutOfAux [1] s d = layout s d
  | 0 => rfl
  | d + 1 => by
    rw [layoutOfAux, layout, layoutOfAux_eq_layout s d]
    simp only [levelEntries, List.zipIdx, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, Nat.zero_add, Nat.add_zero, Nat.mul_comm _ 2]

/-- The call sites' edges, as (parent region, child region): at invocation `k` (`k < d`), one
edge per allocation and, below the last invocation, one per recursive call. -/
def callEdges (cs : CallSites) (s : List Nat) (d : Nat) : List (List Nat × List Nat) :=
  (List.range d).flatMap fun k =>
    cs.allocs.map (fun j => (deep k s, j :: deep k s)) ++
      if k + 1 < d then cs.recs.map fun j => (deep k s, j :: deep k s) else []

/-- A table's parent edges, as (parent region, child region). -/
def tableEdges (es : List Entry) : List (List Nat × List Nat) :=
  es.filterMap fun e => e.parent.bind fun p => (es.find? (·.owner == p)).map fun e' => (e'.suffix, e.suffix)

/-- **The edge check (Z2).** Every parent edge has a call site handing the region out, and every
call site has its edge. -/
def edgeCheck (cs : CallSites) (s : List Nat) (d : Nat) (es : List Entry) : Except String Unit :=
  match (tableEdges es).find? (fun ed => !(callEdges cs s d).contains ed) with
  | some (a, b) => .error s!"the parent edge from region {a} to region {b} has no call site"
  | none =>
    match (callEdges cs s d).find? (fun ed => !(tableEdges es).contains ed) with
    | some (a, b) => .error s!"the call site handing region {b} out of region {a} has no parent edge"
    | none => .ok ()

/-- **Z2, as a theorem.** A table that passes the edge check has exactly the call sites' edges. -/
theorem edgeCheck_ok {cs : CallSites} {s : List Nat} {d : Nat} {es : List Entry}
    (h : edgeCheck cs s d es = .ok ()) :
    (∀ ed ∈ tableEdges es, ed ∈ callEdges cs s d) ∧ ∀ ed ∈ callEdges cs s d, ed ∈ tableEdges es := by
  unfold edgeCheck at h
  split at h
  · cases h
  rename_i h₁
  split at h
  · cases h
  rename_i h₂
  rw [List.find?_eq_none] at h₁ h₂
  refine ⟨fun ed hed => ?_, fun ed hed => ?_⟩
  · have := h₁ ed hed; simpa using this
  · have := h₂ ed hed; simpa using this

/-- **L4, delegation accepted**: three levels of the generated layout below `[1]`, nested
regions all delegated (the outermost invocation's region holds every other one, through a
chain). -/
theorem layout_ok : firstClash (layout [1] 3) = none := by decide

/-! ## Exact roots (step V13.1, doc/TASK-V13.md G2, I1)

`edgeCheck` compares parent edges, and a parentless entry has none: an extra owner beside the
table (a fresh region, meeting no other) passes it (doc/TASK-V13.md, "What was checked before
this brief"). A generated table is **exact**: its parentless entries are the permitted roots,
the outermost invocation's region (`genRoots`). A hand table may declare more roots, by
`extra`; an undeclared one is refused. `edgeCheck` keeps step V12's statement; `exactCheck` is
the edge check with the roots. -/

/-- The regions of the table's parentless entries. -/
def rootsOf (es : List Entry) : List (List Nat) :=
  (es.filter fun e => e.parent.isNone).map (·.suffix)

/-- The roots of a generated table of `d` invocations at supply `s`: the outermost invocation's
region, when there is one. -/
def genRoots (s : List Nat) (d : Nat) : List (List Nat) := if d = 0 then [] else [s]

/-- **The root check (G2).** Every parentless entry is at a permitted root, and every permitted
root has a parentless entry. -/
def rootCheck (permitted : List (List Nat)) (es : List Entry) : Except String Unit :=
  match es.find? (fun e => e.parent.isNone && !permitted.contains e.suffix) with
  | some e => .error s!"owner {e.owner} at region {e.suffix} has no parent and is not a permitted root"
  | none =>
    match permitted.find? (fun r => !(rootsOf es).contains r) with
    | some r => .error s!"the permitted root {r} has no parentless entry"
    | none => .ok ()

theorem rootCheck_ok {permitted : List (List Nat)} {es : List Entry}
    (h : rootCheck permitted es = .ok ()) : ∀ r, r ∈ rootsOf es ↔ r ∈ permitted := by
  unfold rootCheck at h
  split at h
  · cases h
  rename_i h₁
  split at h
  · cases h
  rename_i h₂
  rw [List.find?_eq_none] at h₁ h₂
  intro r
  constructor
  · intro hr
    simp only [rootsOf, List.mem_map, List.mem_filter] at hr
    obtain ⟨e, ⟨he, hp⟩, rfl⟩ := hr
    have := h₁ e he
    simp only [hp, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem]
      at this
    exact this
  · intro hr
    have := h₂ r hr
    simpa using this

/-- **The exact check (G2)**: the edge check, then the root check with the generated roots and
the declared `extra` roots. -/
def exactCheck (cs : CallSites) (s : List Nat) (d : Nat) (extra : List (List Nat))
    (es : List Entry) : Except String Unit :=
  match edgeCheck cs s d es with
  | .error m => .error m
  | .ok () => rootCheck (genRoots s d ++ extra) es

/-- **I1.** A table that passes the exact check has exactly the call sites' edges, and its
parentless entries are exactly the permitted roots. -/
theorem exactCheck_ok {cs : CallSites} {s : List Nat} {d : Nat} {extra : List (List Nat)}
    {es : List Entry} (h : exactCheck cs s d extra es = .ok ()) :
    ((∀ ed ∈ tableEdges es, ed ∈ callEdges cs s d) ∧ ∀ ed ∈ callEdges cs s d, ed ∈ tableEdges es) ∧
      ∀ r, r ∈ rootsOf es ↔ r ∈ genRoots s d ++ extra := by
  unfold exactCheck at h
  split at h
  · cases h
  · rename_i he
    exact ⟨edgeCheck_ok he, rootCheck_ok h⟩

theorem rootsOf_append (a b : List Entry) : rootsOf (a ++ b) = rootsOf a ++ rootsOf b := by
  simp [rootsOf, List.filter_append]

/-- Entries that all name a parent contribute no root. -/
theorem filter_parent_map {α : Type} (l : List α) (f : α → Entry) (hf : ∀ a, (f a).parent.isNone = false) :
    (l.map f).filter (fun e => e.parent.isNone) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.filter_cons, hf a, ih]; rfl

theorem rootsOf_levelEntries (allocs : List Nat) (s : List Nat) (k : Nat) :
    rootsOf (levelEntries allocs s k) = if k = 0 then [s] else [] := by
  unfold rootsOf levelEntries
  rw [List.filter_cons, filter_parent_map _ _ (fun _ => rfl)]
  cases k with
  | zero => rfl
  | succ k => rfl

/-- The generated table's parentless entries are the outermost invocation's region. -/
theorem rootsOf_layoutOfAux (allocs : List Nat) (s : List Nat) :
    ∀ d, rootsOf (layoutOfAux allocs s d) = genRoots s d
  | 0 => rfl
  | d + 1 => by
    rw [layoutOfAux, rootsOf_append, rootsOf_layoutOfAux allocs s d, rootsOf_levelEntries]
    cases d <;> rfl

/-- A passing `Except` check of `Unit` is `.ok ()`. -/
theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => cases h
  | ok u => cases u; rfl

/-- Any table passes the root check with its own roots. -/
theorem rootCheck_self (es : List Entry) : rootCheck (rootsOf es) es = .ok () := by
  unfold rootCheck
  rw [List.find?_eq_none.mpr, List.find?_eq_none.mpr]
  · intro r hr; simpa using hr
  · intro e he
    simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false,
      List.contains_iff_mem]
    intro hp
    simp only [rootsOf, List.mem_map, List.mem_filter]
    exact ⟨e, ⟨he, hp⟩, rfl⟩

/-- **G2, the generator's tables are exact**: a table `layoutOf` emits passes the root check
with no extra root. -/
theorem layoutOf_exact {cs : CallSites} {s : List Nat} {d : Nat} {es : List Entry}
    (h : layoutOf cs s d = .ok es) : rootCheck (genRoots s d) es = .ok () := by
  unfold layoutOf at h
  split at h
  · cases h; rw [← rootsOf_layoutOfAux cs.allocs s d]; exact rootCheck_self _
  · cases h

/-! ## Summaries: identity, delegation, local allocation (steps V13.2, V13.3; G3–G5, I2)

A **summary** lists what a function does with its supply `s`, one entry per occurrence. Each
entry carries an **identity** fixed before inlining (G3): the walker numbers the occurrences of
sub-supply uses in the body Lean records before compiling the recursion (`f.G.eq_def`, where a
`let`/`have` still binds a shared call once; the equation lemmas inline it). Two occurrences with
one identity are one call and may share a supply; two identities may not, whatever the summary
looks like after duplicates are removed (`identCheck`, I2).

An entry is a **delegation** (G5: the subregion `path ++ s` is handed to a callee; the rest of
`s` stays with the caller) or a **local allocation** (the caller draws the ID at `path ++ s`).
Step V12's `CallSites` is derived (`Summary.callSites`). Identities are paths: a callee's entries,
once its summary is placed under a delegation, extend the delegation's identity (`instantiate`). -/

/-- Who receives a delegated subregion: the recursion's own level, a named function with a summary
of its own, or a higher-order argument, whose summary is supplied where it is instantiated (G7). -/
inductive Callee where
  | self
  | fn (name : String)
  | param (name : String)
  /-- A higher-order argument already instantiated: its supplied summary follows in the summary. -/
  | resolved (name : String)
  deriving DecidableEq, Repr

/-- Delegation or local allocation (G5). -/
inductive UseKind where
  | delegate (callee : Callee)
  | alloc
  deriving DecidableEq, Repr

/-- One occurrence of a sub-supply use: its identity (G3), its subregion `path ++ s`, its kind. -/
structure Use where
  ident : List Nat
  path : List Nat
  kind : UseKind
  deriving DecidableEq, Repr

/-- What a function does with its supply, one entry per occurrence. -/
abbrev Summary := List Use

/-- Two subregions `p ++ s`, `q ++ s` meet (`meet_iff`). -/
def meets (p q : List Nat) : Bool := decide (p <:+ q) || decide (q <:+ p)

/-- `u` is inside the callee of `v`: `v` delegates and its identity is a proper prefix of `u`'s. -/
def inside (u v : Use) : Bool :=
  v.kind != .alloc && decide (v.ident.length < u.ident.length) && v.ident.isPrefixOf u.ident

/-- The fault between two entries, with its own message: one identity at two supplies or kinds;
a callee's entry outside the region delegated to it; one supply under two identities; two
identities whose regions meet. -/
def pairFault (u v : Use) : Option String :=
  if u.ident = v.ident then
    if u.path = v.path ∧ u.kind = v.kind then none
    else some s!"identity {u.ident} occurs with two supplies or kinds, at {u.path} and {v.path}"
  else if inside u v then
    if decide (v.path <:+ u.path) then none
    else some s!"identity {u.ident} uses region {u.path}, outside the region {v.path} delegated to \
      identity {v.ident}"
  else if inside v u then
    if decide (u.path <:+ v.path) then none
    else some s!"identity {v.ident} uses region {v.path}, outside the region {u.path} delegated to \
      identity {u.ident}"
  else if meets u.path v.path then
    if u.path = v.path then
      some s!"the supply {u.path} is used under two identities, {u.ident} and {v.ident}"
    else some s!"the regions {u.path} and {v.path} of identities {u.ident} and {v.ident} meet"
  else none

/-- The first fault, each entry against every later one. -/
def identFault : Summary → Option String
  | [] => none
  | u :: rest =>
    match rest.findSome? (pairFault u) with
    | some m => some m
    | none => identFault rest

/-- **The identity check (G3, G4).** -/
def identCheck (sum : Summary) : Except String Unit :=
  match identFault sum with
  | some m => .error m
  | none => .ok ()

/-- Two entries are related, for I2: with distinct identities, neither inside the other's
callee, their regions don't meet. -/
def Apart (u v : Use) : Prop :=
  u.ident ≠ v.ident → inside u v = false → inside v u = false → meets u.path v.path = false

theorem apart_of_pairFault {u v : Use} (h : pairFault u v = none) : Apart u v := by
  intro hne hi hi'
  unfold pairFault at h
  rw [if_neg hne, hi, hi'] at h
  simp only [Bool.false_eq_true, if_false] at h
  split at h
  · split at h <;> cases h
  · rename_i hm; simpa using hm

theorem apart_symm {u v : Use} (h : Apart u v) : Apart v u := by
  intro hne hi hi'
  have := h (Ne.symm hne) hi' hi
  unfold meets at this ⊢
  rw [Bool.or_comm]; exact this

theorem identFault_pairwise : ∀ {sum : Summary}, identFault sum = none → sum.Pairwise Apart
  | [], _ => .nil
  | u :: rest, h => by
    unfold identFault at h
    split at h
    · cases h
    · rename_i hf
      refine .cons (fun v hv => ?_) (identFault_pairwise h)
      exact apart_of_pairFault (List.findSome?_eq_none_iff.mp hf v hv)

/-- **Subregions of distinct paths that don't meet allocate disjoint keys.** For one-digit paths
this is `KicsLean.Disj.sites`. -/
theorem disj_paths {p q : List Nat} (h : meets p q = false) (s : List Nat) :
    KicsLean.Disj (KicsLean.Region.under (p ++ s)) (KicsLean.Region.under (q ++ s)) := by
  refine ⟨fun g ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  rw [hx] at hy
  simp only [ID.prog.injEq, ← List.append_assoc] at hy
  have e := List.append_cancel_right hy
  have hm := meet_iff.mp ⟨x ++ p, List.suffix_append x p, e ▸ List.suffix_append y q⟩
  unfold meets at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  exact hm.elim h.1 h.2

/-- **I2.** In a summary that passes the identity check, two entries with distinct identities,
neither inside the other's callee, have disjoint supplies, at every supply `s`. -/
theorem identCheck_disj {sum : Summary} (h : identCheck sum = .ok ()) {u v : Use} (hu : u ∈ sum)
    (hv : v ∈ sum) (hne : u.ident ≠ v.ident) (hi : inside u v = false) (hi' : inside v u = false)
    (s : List Nat) :
    KicsLean.Disj (KicsLean.Region.under (u.path ++ s)) (KicsLean.Region.under (v.path ++ s)) := by
  have hn : identFault sum = none := by
    unfold identCheck at h; split at h
    · cases h
    · assumption
  have hp := identFault_pairwise hn
  have hall : ∀ a ∈ sum, ∀ b ∈ sum, Apart a b :=
    List.Pairwise.forall_of_forall_of_flip (fun a _ hne' => absurd rfl hne') hp
      (hp.imp fun h => apart_symm h)
  exact disj_paths (hall u hu v hv hne hi hi') s

/-- **I2, the converse.** A summary in which two identities, neither inside the other's callee,
use one supply is refused. -/
theorem identCheck_shared {sum : Summary} {u v : Use} (hu : u ∈ sum) (hv : v ∈ sum)
    (hne : u.ident ≠ v.ident) (hi : inside u v = false) (hi' : inside v u = false)
    (hp : u.path = v.path) : identCheck sum ≠ .ok () := by
  intro h
  have hd := identCheck_disj h hu hv hne hi hi' []
  rw [hp] at hd
  exact hd.run _ (KicsLean.Region.under_id _) (KicsLean.Region.under_id _)

/-- **G5: step V12's call sites, derived.** Delegations to the level itself are its recursive
calls, local allocations its allocations, one digit each, by identity (the identity check first).
A delegation to another callee, or a subregion deeper than one digit, has no place in one level's
call sites and is refused, naming it. -/
def Summary.callSites (sum : Summary) : Except String CallSites := do
  identCheck sum
  let mut recs : List Nat := []
  let mut allocs : List Nat := []
  for u in sum do
    match u.kind, u.path with
    | .delegate .self, [j] => recs := recs ++ [j]
    | .alloc, [j] => allocs := allocs ++ [j]
    | .delegate (.fn f), _ => throw s!"identity {u.ident} delegates {u.path} to `{f}`: a callee with a \
        summary of its own is composed by `instantiate`, not a call site of the level"
    | .delegate (.param k), _ => throw s!"identity {u.ident} delegates {u.path} to the higher-order \
        callee `{k}`: its summary is supplied at instantiation"
    | .delegate (.resolved k), _ => throw s!"identity {u.ident} delegates {u.path} to the instantiated \
        callee `{k}`: an instantiated summary is composed, not a call site of the level"
    | _, p => throw s!"identity {u.ident} uses the subregion {p}, deeper than one site"
  return { recs := recs.eraseDups, allocs := allocs.eraseDups }

/-! ### A summary against the program (G5, T4) -/

/-- **Conformance.** A summary supplied by hand names the same identities as the program's, at the
same supplies and of the same kind. A delegation recorded as a local allocation, or the reverse,
is refused with its own message. -/
def conform (walked claimed : Summary) : Except String Unit := do
  for c in claimed do
    match walked.find? (·.ident == c.ident) with
    | none => throw s!"identity {c.ident} of the summary is not in the program"
    | some w =>
      if w.path != c.path then
        throw s!"identity {c.ident} is at {w.path} in the program, recorded at {c.path}"
      match w.kind, c.kind with
      | .delegate _, .alloc => throw s!"identity {c.ident} at {c.path} is a delegation in the program, \
          recorded as a local allocation"
      | .alloc, .delegate _ => throw s!"identity {c.ident} at {c.path} is a local allocation in the \
          program, recorded as a delegation"
      | k, k' => if k != k' then throw s!"identity {c.ident} at {c.path} is delegated to another callee"
  for w in walked do
    unless claimed.any (·.ident == w.ident) do
      throw s!"identity {w.ident} of the program is missing from the summary"

/-! ### Higher-order callees, at instantiation (step V13.5, G7, I4) -/

/-- The summaries available where a summary is instantiated: named functions' (composed, in the
callee's coordinates) and higher-order arguments' (supplied here, in the caller's coordinates,
since a closure may capture the caller's supply). -/
abbrev SumEnv := List (Callee × Summary)

/-- A use's callee is accounted for in `env`: an allocation or a delegation to the level itself
needs nothing; a named function needs its summary in `env`; a higher-order argument inside a
supplied summary must already have been instantiated, so it is never known here. -/
def calleeKnown (env : SumEnv) : UseKind → Bool
  | .alloc | .delegate .self | .delegate (.resolved _) => true
  | .delegate (.fn g) => env.any (·.1 == .fn g)
  | .delegate (.param _) => false

/-- One entry, instantiated: a delegation to a named function or a higher-order argument is
followed by the callee's entries, their identities extending the delegation's (a named callee's
delegation to itself becomes a delegation to it by name: its summary covers every supply, so
composing does not unfold its recursion). An unknown callee
is refused by name; a higher-order callee with no summary here is refused by name; a supplied
summary that reaches outside the delegated region is refused; a named or supplied summary that
delegates to a callee with no summary here (`calleeKnown`) is refused. A supplied summary is checked one level deep: its named callees'
summaries cover every supply, so they are not expanded again. -/
def instUse (env : SumEnv) (u : Use) : Except String Summary :=
  match u.kind with
  | .alloc | .delegate .self | .delegate (.resolved _) => .ok [u]
  | .delegate (.fn f) =>
    match env.find? (·.1 == .fn f) with
    | none => .error s!"the callee `{f}` has no summary: an unknown callee is refused"
    | some (_, cs) =>
      match cs.find? (fun v => !calleeKnown env v.kind) with
      | some v => .error s!"the summary of `{f}` delegates {v.path} to a callee with no summary here \
          ({repr v.kind})"
      | none =>
        let rename (k : UseKind) : UseKind := if k = .delegate .self then .delegate (.fn f) else k
        .ok (u :: cs.map fun v =>
          { ident := u.ident ++ v.ident, path := v.path ++ u.path, kind := rename v.kind })
  | .delegate (.param k) =>
    match env.find? (·.1 == .param k) with
    | none => .error s!"no summary is supplied for the higher-order callee `{k}`"
    | some (_, cs) =>
      match cs.find? (fun v => !decide (u.path <:+ v.path)) with
      | some v => .error s!"the summary supplied for `{k}` reaches the region {v.path}, outside the \
          region {u.path} delegated to it"
      | none =>
        match cs.find? (fun v => !calleeKnown env v.kind) with
        | some v => .error s!"the summary supplied for `{k}` delegates {v.path} to a callee with no \
            summary here ({repr v.kind})"
        | none => .ok ({ u with kind := .delegate (.resolved k) } ::
            cs.map fun v => { v with ident := u.ident ++ v.ident })

/-- **G7. Instantiation**: each entry instantiated, then the identity check on the result. -/
def instantiate (env : SumEnv) (sum : Summary) : Except String Summary := do
  let parts ← sum.mapM (instUse env)
  let flat := parts.flatten
  identCheck flat
  return flat

/-- The owner of an entry's parent in `flatTable`: the innermost delegation whose callee holds it
(by identity), or the caller (owner `0`). -/
def parentOwner (sum : Summary) (u : Use) : Nat :=
  ((sum.zipIdx.filter fun (v, _) => inside u v).foldl
    (fun (acc : Option (Use × Nat)) (v, i) => match acc with
      | some (w, _) => if w.ident.length < v.ident.length then some (v, i) else acc
      | none => some (v, i)) none).elim 0 (·.2 + 1)

/-- The table of one call of a function with an instantiated summary, at supply `s`: the caller
owns `s`; each identity's subregion is owned by its own entry, delegated by the innermost
delegation holding it, or by the caller. -/
def flatTable (sum : Summary) (s : List Nat) : List Entry :=
  { owner := 0, suffix := s, site := .branch } ::
    sum.zipIdx.map fun (u, i) =>
      { owner := i + 1, suffix := u.path ++ s, site := .branch, parent := some (parentOwner sum u) }

theorem rootsOf_flatTable (sum : Summary) (s : List Nat) : rootsOf (flatTable sum s) = [s] := by
  unfold rootsOf flatTable
  rw [List.filter_cons, filter_parent_map _ _ (fun _ => rfl)]
  rfl

/-- A checked instantiation passes the identity check: in particular (I2) its entries of distinct
identities, neither inside the other's callee, have disjoint supplies, and each callee entry lies
in the region delegated to it. -/
theorem instantiate_identCheck {env : SumEnv} {sum flat : Summary}
    (h : instantiate env sum = .ok flat) : identCheck flat = .ok () := by
  unfold instantiate at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i parts _
    split at h
    · cases h
    · rename_i hc
      cases h
      cases hi : identCheck parts.flatten with
      | error _ => rw [hi] at hc; cases hc
      | ok u => cases u; rfl

/-- **I4.** A checked instantiation yields a table whose only parentless entry is the caller's:
it passes I1's root check with the caller's region as the one permitted root; and the summary it
is built from passes the identity check. -/
theorem instantiate_exact {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat)
    (s : List Nat) : rootCheck [s] (flatTable flat s) = .ok () ∧ identCheck flat = .ok () := by
  refine ⟨?_, instantiate_identCheck h⟩
  rw [← rootsOf_flatTable flat s]; exact rootCheck_self _

/-! ## The summary from the model (step V13.4, G6, I3)

For the one-recursive-call shape the summary is a theorem about `recLS`: every site the recursion
exposes at supply `s` is the input's, the base value's, one of the step's local allocations
`a :: s`, or in the region `0 :: s` delegated to the recursive call. No table and no walk. -/

/-- The roots an input mentions: holes and choices, through alternatives, successors and guards. -/
inductive Mentions : KicsLean.N.L → List Nat → Prop
  | hole {i : ID} : Mentions (.hole i) (rootOf i)
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} : Mentions (.choice i ars alts) (rootOf i)
  | alt {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} {k : Nat} {r : List Nat} :
      Mentions (alts k) r → Mentions (.choice i ars alts) r
  | succ {x : KicsLean.N.L} {r : List Nat} : Mentions x r → Mentions (.succ x) r
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} {r : List Nat} :
      Mentions x r → Mentions (.guard g c x) r

theorem Mentions.hole_inv {i : ID} {r : List Nat} (h : Mentions (.hole i) r) : r = rootOf i := by
  cases h; rfl

theorem mentions_of_exposes : ∀ {x : KicsLean.N.L} {j : ID} {bs : List Nat}, Exposes x j bs →
    Mentions x (rootOf j)
  | _, _, _, .here => .choice
  | _, _, _, .alt _ h => .alt (mentions_of_exposes h)
  | _, _, _, .succ h => .succ (mentions_of_exposes h)
  | _, _, _, .guard h => .guard (mentions_of_exposes h)

/-- **A step that allocates locally at `A`**: what it exposes is the recursive result's, the
predecessor's, or its own choice at `a :: s` for a digit `a ∈ A`. -/
def StepLocal (A : List Nat) (st : AllocRec.StepS) : Prop :=
  ∀ n s p q {j : ID} {bs : List Nat}, Exposes (st n s p q) j bs →
    Exposes q j bs ∨ Mentions p (rootOf j) ∨ ∃ a ∈ A, rootOf j = a :: s

/-- Where a site of the recursion at supply `s` over input `x` can come from (G6). -/
def FromSummary (A : List Nat) (Z : List Nat → Prop) (x : KicsLean.N.L) (s r : List Nat) : Prop :=
  Mentions x r ∨ Z r ∨ (∃ a ∈ A, r = a :: s) ∨ (0 :: s) <:+ r

theorem fromSummary_rec {A : List Nat} {Z : List Nat → Prop} {p : KicsLean.N.L} {s r : List Nat}
    (h : FromSummary A Z p (0 :: s) r) : FromSummary A Z (.succ p) s r := by
  rcases h with h | h | ⟨a, ha, rfl⟩ | h
  · exact .inl (.succ h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (List.suffix_cons a _)))
  · exact .inr (.inr (.inr ((List.suffix_cons 0 _).trans h)))

/-- **G6, generic.** Every site `recLS` exposes, at any fuel, supply and input, is mentioned by
the input, exposed by the base value, a local allocation of the step at this level, or in the
region delegated to the recursive call. -/
theorem recLS_summary {A : List Nat} {Z : List Nat → Prop} {tz : Nat → KicsLean.N.L}
    {st : AllocRec.StepS} (hst : StepLocal A st)
    (htz : ∀ n {j : ID} {bs : List Nat}, Exposes (tz n) j bs → Z (rootOf j)) :
    ∀ (n : Nat) (s : List Nat) (x : KicsLean.N.L) {j : ID} {bs : List Nat},
      Exposes (AllocRec.recLS tz st n s x) j bs → FromSummary A Z x s (rootOf j) := by
  intro n
  induction n with
  | zero =>
    intro s x
    induction x generalizing s with
    | zero => intro j bs h; rw [AllocRec.recLS_zero] at h; exact .inr (.inl (htz 0 h))
    | succ p ih =>
      intro j bs h
      rw [AllocRec.recLS_succ] at h
      rcases hst 0 s p _ h with h | h | h
      · exact fromSummary_rec (ih (0 :: s) h)
      · exact .inl (.succ h)
      · obtain ⟨a, ha, hr⟩ := h; exact .inr (.inr (.inl ⟨a, ha, hr⟩))
    | choice i ars alts ih =>
      intro j bs h
      rw [AllocRec.recLS_choice] at h
      rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
      · exact .inl .choice
      · rcases ih k s h with h | h
        · exact .inl (.alt h)
        · exact .inr h
    | fail => intro j bs h; exact absurd h Exposes.not_fail
    | hole i =>
      intro j bs h
      rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
      · exact .inl .hole
      · match k, h with
        | 0, h => exact absurd h Exposes.not_cut
        | 1, h => exact absurd h Exposes.not_cut
        | _ + 2, h => exact absurd h Exposes.not_fail
    | guard g c x ih =>
      intro j bs h
      rw [AllocRec.recLS_guard] at h
      cases h with
      | guard h =>
        rcases ih s h with h | h
        · exact .inl (.guard h)
        · exact .inr h
    | cut => intro j bs h; exact absurd h Exposes.not_cut
  | succ n ihn =>
    intro s x
    induction x generalizing s with
    | zero => intro j bs h; rw [AllocRec.recLS_zero] at h; exact .inr (.inl (htz _ h))
    | succ p ih =>
      intro j bs h
      rw [AllocRec.recLS_succ] at h
      rcases hst _ s p _ h with h | h | h
      · exact fromSummary_rec (ih (0 :: s) h)
      · exact .inl (.succ h)
      · obtain ⟨a, ha, hr⟩ := h; exact .inr (.inr (.inl ⟨a, ha, hr⟩))
    | choice i ars alts ih =>
      intro j bs h
      rw [AllocRec.recLS_choice] at h
      rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
      · exact .inl .choice
      · rcases ih k s h with h | h
        · exact .inl (.alt h)
        · exact .inr h
    | fail => intro j bs h; exact absurd h Exposes.not_fail
    | hole i =>
      intro j bs h
      rw [AllocRec.recLS_hole] at h
      rcases h.choice_inv with ⟨rfl, -⟩ | ⟨k, h⟩
      · exact .inl .hole
      · match k, h with
        | 0, h => rw [AllocRec.recLS_zero] at h; exact .inr (.inl (htz _ h))
        | 1, h =>
          simp only at h
          rcases ihn s _ h with h | h
          · cases h with
            | succ h => rw [Mentions.hole_inv h]; exact .inl .hole
          · exact .inr h
        | _ + 2, h => exact absurd h Exposes.not_fail
    | guard g c x ih =>
      intro j bs h
      rw [AllocRec.recLS_guard] at h
      cases h with
      | guard h =>
        rcases ih s h with h | h
        · exact .inl (.guard h)
        · exact .inr h
    | cut => intro j bs h; exact absurd h Exposes.not_cut

/-- The sites a summary accounts for at supply `s`: a local allocation's ID root, or anything in a
delegated subregion. -/
def Covers (sum : Summary) (s r : List Nat) : Prop :=
  ∃ u ∈ sum, (u.kind = .alloc ∧ r = u.path ++ s) ∨ (u.kind ≠ .alloc ∧ u.path ++ s <:+ r)

/-- **G6, as a summary.** For a step allocating locally at `A`, the recursion's sites outside its
inputs are covered by the summary with one delegation to itself at `[0]` and one allocation per
digit of `A`. -/
theorem recLS_covers {A : List Nat} {Z : List Nat → Prop} {tz : Nat → KicsLean.N.L}
    {st : AllocRec.StepS} (hst : StepLocal A st)
    (htz : ∀ n {j : ID} {bs : List Nat}, Exposes (tz n) j bs → Z (rootOf j))
    {sum : Summary} (hrec : ∃ u ∈ sum, u.kind = .delegate .self ∧ u.path = [0])
    (halloc : ∀ a ∈ A, ∃ u ∈ sum, u.kind = .alloc ∧ u.path = [a])
    (n : Nat) (s : List Nat) (x : KicsLean.N.L) {j : ID} {bs : List Nat}
    (h : Exposes (AllocRec.recLS tz st n s x) j bs) :
    Mentions x (rootOf j) ∨ Z (rootOf j) ∨ Covers sum s (rootOf j) := by
  rcases recLS_summary hst htz n s x h with h | h | ⟨a, ha, hr⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨u, hu, hk, hp⟩ := halloc a ha
    exact .inr (.inr ⟨u, hu, .inl ⟨hk, by rw [hp, hr]; rfl⟩⟩)
  · obtain ⟨u, hu, hk, hp⟩ := hrec
    exact .inr (.inr ⟨u, hu, .inr ⟨by rw [hk]; nofun, by rw [hp]; exact h⟩⟩)

/-! ## The sort obligation, named (G8)

`typed_every_fuel` gives each exposed site the sort of the innermost entry holding it. That this is
the sort the program needs at the site is an obligation per instance; `SortGoal` states it, so a
table comes with a named goal: every site the family exposes, at any fuel, is typed by the table
with a sort its arities fit (a branch site has arities `0`; a data root the arities of its type
code's constructors). -/

/-- The arities `bs` of a choice fit the sort `st`. -/
def Fits : Site → List Nat → Prop
  | .branch, bs => bs.all (· == 0) = true
  | .data c, bs => c.ctors.map List.length = bs

/-- **G8, the named goal**: the table gives every site that `T` exposes, at any fuel, a sort its
arities fit. -/
def SortGoal (T : Nat → KicsLean.N.L) (es : List Entry) : Prop :=
  ∀ m {j : ID} {bs : List Nat}, Exposes (T m) j bs → ∃ st, regionCtx es (rootOf j) = some st ∧ Fits st bs

end Regions

end Cleap.Bridge
