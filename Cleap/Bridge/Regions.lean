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

end Regions

end Cleap.Bridge
