import Cleap.Bridge.RecSupply
import Cleap.Bridge.StableIdentity
library_module bridge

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
    · rw [ite_eq_left h]
      constructor
      · intro _; exact ⟨e, List.mem_cons_self, h⟩
      · intro _
        rcases innermost es c with _ | e'
        · rfl
        · show (if _ then _ else _ : Option Entry).isSome
          split <;> rfl
    · rw [ite_eq_right h, ih]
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
    · rw [ite_eq_left h₀] at h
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
    · rw [ite_eq_right h₀] at h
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

/-- **The exact check (G2; step V15 W1)**: the table check (`check`: unique owners, sound
parents, no clash), then the edge check, then the root check with the generated roots and the
declared `extra` roots. Since step V15 the name is earned: a table that passes it is well formed
(`exactCheck_check`), not only exact in its edges and roots. -/
def exactCheck (cs : CallSites) (s : List Nat) (d : Nat) (extra : List (List Nat))
    (es : List Entry) : Except String Unit :=
  match check es with
  | .error m => .error m
  | .ok () =>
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
  · split at h
    · cases h
    · rename_i he
      exact ⟨edgeCheck_ok he, rootCheck_ok h⟩

/-- **W1.** A table that passes the exact check passes the table check. -/
theorem exactCheck_check {cs : CallSites} {s : List Nat} {d : Nat} {extra : List (List Nat)}
    {es : List Entry} (h : exactCheck cs s d extra es = .ok ()) : check es = .ok () := by
  unfold exactCheck at h
  split at h
  · cases h
  · assumption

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

/-- **What a function value with no name of its own is (step V19.2, doc/TASK-V19.md J2–J5)**,
found from the body alone: a lifted lambda of the unit (`lam i`, numbered in reading order, D27),
the function a lifted function returns past its lambda group (`ret callee`, J4), a function-valued
parameter (`param k`), a pattern-bound function value under a contract supplied at the use
(`contract x`, J5), or a choice between two of these at the choice's own identifier digit
(`choice n a b`, J3). Binary and directly recursive, so equality is decidable. -/
inductive FnBase where
  | lam (i : Nat)
  | ret (callee : String)
  | param (k : String)
  | contract (binder : String)
  | choice (site : Nat) (a b : FnBase)
  deriving DecidableEq, Repr

/-- **A function value applied at one of its arrows (Fable's ruling on V19, P2).** A lifted value
of `k` arrows takes one supply per arrow (D27); `arrow` says which of them a use is handed to
(`let g := f a; g b` hands `b`'s supply to arrow 1 of `f`). -/
structure FnRef where
  base : FnBase
  arrow : Nat
  deriving DecidableEq, Repr

/-- Who receives a delegated subregion: the recursion's own level, a named function with a summary
of its own, or a higher-order argument, whose summary is supplied where it is instantiated (G7);
from step V19.2 also a function value with no name of its own (`value`, a typed `FnRef`: distinct
by construction from every name and from every `rebasedName`, so no rendering is needed). -/
inductive Callee where
  | self
  | fn (name : String)
  | param (name : String)
  /-- A higher-order argument already instantiated: its supplied summary follows in the summary. -/
  | resolved (name : String)
  /-- A function value with no name of its own (step V19.2). -/
  | value (r : FnRef)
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
  rw [ite_eq_right hne, hi, hi'] at h
  simp only [Bool.false_eq_true, ite_false] at h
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
  | .delegate (.param _) | .delegate (.value _) => false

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
  | .delegate (.value r) =>
    .error s!"the function value {repr r} has no summary here: the record-guided validator \
      checks it in its own scope (step V19.2)"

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

/-! ## Step V15: an instantiated summary is checked as a table -/

/-! ### Facts the identity check gives, in either order -/

/-- Two uses pass the pair check in one order or the other. -/
def PairOK (u v : Use) : Prop := pairFault u v = none ∨ pairFault v u = none

theorem pairFault_self (u : Use) : pairFault u u = none := by
  unfold pairFault; simp

theorem inside_len {u v : Use} (h : inside u v = true) : v.ident.length < u.ident.length := by
  unfold inside at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem inside_prefix {u v : Use} (h : inside u v = true) : v.ident <+: u.ident := by
  unfold inside at h
  simp only [Bool.and_eq_true] at h
  exact List.isPrefixOf_iff_prefix.mp h.2

theorem inside_kind {u v : Use} (h : inside u v = true) : v.kind ≠ .alloc := by
  unfold inside at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1

theorem inside_iff {u v : Use} : inside u v = true ↔
    v.kind ≠ .alloc ∧ v.ident.length < u.ident.length ∧ v.ident <+: u.ident := by
  unfold inside
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem inside_irrefl (u : Use) : inside u u = false := by
  cases h : inside u u
  · rfl
  · exact absurd (inside_len h) (Nat.lt_irrefl _)

theorem inside_trans {u v w : Use} (h₁ : inside u v = true) (h₂ : inside v w = true) :
    inside u w = true :=
  inside_iff.mpr ⟨inside_kind h₂, Nat.lt_trans (inside_len h₂) (inside_len h₁),
    (inside_prefix h₂).trans (inside_prefix h₁)⟩

theorem pairOK_ident {u v : Use} (h : PairOK u v) (he : u.ident = v.ident) : u = v := by
  have key : ∀ {a b : Use}, pairFault a b = none → a.ident = b.ident → a = b := by
    intro a b hf hab
    unfold pairFault at hf
    rw [ite_eq_left hab] at hf
    split at hf
    · rename_i hpk
      cases a; cases b
      simp only [Use.mk.injEq] at hab hpk ⊢
      exact ⟨hab, hpk.1, hpk.2⟩
    · cases hf
  rcases h with h | h
  · exact key h he
  · exact (key h he.symm).symm

theorem pairOK_nest {u v : Use} (h : PairOK u v) (hi : inside u v = true) : v.path <:+ u.path := by
  have hne : u.ident ≠ v.ident := fun he => by
    have := inside_len hi; rw [he] at this; exact Nat.lt_irrefl _ this
  have hvu : inside v u = false := by
    cases h' : inside v u
    · rfl
    · exact absurd (Nat.lt_trans (inside_len hi) (inside_len h')) (Nat.lt_irrefl _)
  rcases h with h | h
  · unfold pairFault at h
    rw [ite_eq_right hne, ite_eq_left hi] at h
    split at h
    · rename_i hs; exact of_decide_eq_true hs
    · cases h
  · unfold pairFault at h
    rw [ite_eq_right (Ne.symm hne), hvu, ite_eq_left hi] at h
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · rename_i hs; exact of_decide_eq_true hs
    · cases h

theorem pairOK_apart {u v : Use} (h : PairOK u v) (hne : u.ident ≠ v.ident)
    (hi : inside u v = false) (hi' : inside v u = false) : meets u.path v.path = false := by
  rcases h with h | h
  · exact apart_of_pairFault h hne hi hi'
  · have := apart_of_pairFault h (Ne.symm hne) hi' hi
    unfold meets at this ⊢
    rw [Bool.or_comm]; exact this

/-- All pairs of a summary pass, in some order. -/
def AllOK (sum : Summary) : Prop := ∀ u ∈ sum, ∀ v ∈ sum, PairOK u v

theorem identFault_pairwise_none : ∀ {sum : Summary}, identFault sum = none →
    sum.Pairwise fun a b => pairFault a b = none
  | [], _ => .nil
  | u :: rest, hn => by
    unfold identFault at hn
    split at hn
    · cases hn
    · rename_i hf
      exact .cons (fun v hv => List.findSome?_eq_none_iff.mp hf v hv) (identFault_pairwise_none hn)

theorem allOK_of_identCheck {sum : Summary} (h : identCheck sum = .ok ()) : AllOK sum := by
  have hn : identFault sum = none := by
    unfold identCheck at h; split at h
    · cases h
    · assumption
  have hp' := identFault_pairwise_none hn
  intro u hu v hv
  exact List.Pairwise.forall_of_forall_of_flip (R := PairOK) (fun a _ => .inl (pairFault_self a))
    (hp'.imp .inl) (hp'.imp fun h => .inr h) hu hv

/-- Containers of one use are nested: two delegations holding `u` are one use, or one holds
the other. -/
theorem nested_containers {u v w : Use} (hok : PairOK v w) (hv : inside u v = true)
    (hw : inside u w = true) : v = w ∨ inside v w = true ∨ inside w v = true := by
  rcases List.prefix_or_prefix_of_prefix (inside_prefix hv) (inside_prefix hw) with h | h
  · by_cases hl : v.ident.length = w.ident.length
    · exact .inl (pairOK_ident hok (h.eq_of_length hl))
    · exact .inr (.inr (inside_iff.mpr ⟨inside_kind hv, Nat.lt_of_le_of_ne h.length_le hl, h⟩))
  · by_cases hl : w.ident.length = v.ident.length
    · exact .inl (pairOK_ident hok (h.eq_of_length hl).symm)
    · exact .inr (.inl (inside_iff.mpr ⟨inside_kind hw, Nat.lt_of_le_of_ne h.length_le hl, h⟩))

/-! ### Canonical uses (W5) -/

/-- Repeated identical uses merged: each use once. -/
def canon : Summary → Summary
  | [] => []
  | u :: r => if (canon r).contains u then canon r else u :: canon r

theorem mem_canon {v : Use} : ∀ {l : Summary}, v ∈ canon l ↔ v ∈ l
  | [] => by simp [canon]
  | u :: r => by
    unfold canon
    split
    · rename_i hc
      rw [mem_canon, List.mem_cons]
      constructor
      · exact .inr
      · rintro (rfl | h)
        · exact mem_canon.mp (List.contains_iff_mem.mp hc)
        · exact h
    · rw [List.mem_cons, List.mem_cons, mem_canon]

theorem nodup_canon : ∀ (l : Summary), (canon l).Nodup
  | [] => by simp [canon]
  | u :: r => by
    unfold canon
    split
    · exact nodup_canon r
    · rename_i hc
      refine List.nodup_cons.mpr ⟨fun h => hc (List.contains_iff_mem.mpr h), nodup_canon r⟩

theorem allOK_canon {l : Summary} (h : AllOK l) : AllOK (canon l) :=
  fun u hu v hv => h u (mem_canon.mp hu) v (mem_canon.mp hv)


/-! ### Who holds a use: the innermost delegation (W3) -/

/-- The use of greatest identity length in a list, the last such when there are several. -/
def innerOf : List Use → Option Use
  | [] => none
  | v :: r => match innerOf r with
    | none => some v
    | some w => if v.ident.length ≤ w.ident.length then some w else some v

theorem innerOf_none : ∀ {l : List Use}, innerOf l = none → l = []
  | [], _ => rfl
  | _ :: r, h => by
    unfold innerOf at h
    split at h
    · cases h
    · split at h <;> cases h

theorem innerOf_some : ∀ {l : List Use} {v : Use}, innerOf l = some v →
    v ∈ l ∧ ∀ w ∈ l, w.ident.length ≤ v.ident.length
  | [], _, h => by cases h
  | x :: r, v, h => by
    unfold innerOf at h
    split at h
    · rename_i hr
      cases h
      have : r = [] := innerOf_none hr
      subst this
      exact ⟨List.mem_singleton_self _, fun w hw => by rw [List.mem_singleton.mp hw]; exact Nat.le_refl _⟩
    · rename_i w hr
      obtain ⟨hw, hmax⟩ := innerOf_some hr
      split at h
      · rename_i hle
        cases h
        refine ⟨List.mem_cons_of_mem _ hw, fun w' hw' => ?_⟩
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact hle
        · exact hmax w' hw'
      · rename_i hle
        cases h
        refine ⟨List.mem_cons_self, fun w' hw' => ?_⟩
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax w' hw') (Nat.le_of_lt (Nat.lt_of_not_le hle))

/-- The innermost delegation of `sum` holding `u` (by identity), if any. -/
def anchor (sum : Summary) (u : Use) : Option Use := innerOf (sum.filter (inside u ·))

theorem anchor_some {sum : Summary} {u v : Use} (h : anchor sum u = some v) :
    v ∈ sum ∧ inside u v = true ∧ ∀ w ∈ sum, inside u w = true → w.ident.length ≤ v.ident.length := by
  obtain ⟨hv, hmax⟩ := innerOf_some h
  rw [List.mem_filter] at hv
  exact ⟨hv.1, hv.2, fun w hw hi => hmax w (List.mem_filter.mpr ⟨hw, hi⟩)⟩

theorem anchor_none {sum : Summary} {u : Use} (h : anchor sum u = none) :
    ∀ w ∈ sum, inside u w = false := by
  have := innerOf_none h
  intro w hw
  cases hi : inside u w
  · rfl
  · have : w ∈ sum.filter (inside u ·) := List.mem_filter.mpr ⟨hw, hi⟩
    rw [‹sum.filter _ = []›] at this; cases this

/-- The region a use's holder received: its innermost delegation's path, or the caller's root. -/
def anchorPath (sum : Summary) (u : Use) : List Nat :=
  match anchor sum u with
  | none => []
  | some v => v.path

/-- A use owns a region of its own unless it is at the very root its holder received (W3): then
it is recorded as a use of that root by the holder's owner, and no second owner is created. -/
def owns (sum : Summary) (u : Use) : Bool := u.path != anchorPath sum u

theorem anchorPath_suffix {sum : Summary} (hok : AllOK sum) {u : Use} (hu : u ∈ sum) :
    anchorPath sum u <:+ u.path := by
  unfold anchorPath
  split
  · exact List.nil_suffix
  · rename_i v hv
    obtain ⟨hvm, hi, -⟩ := anchor_some hv
    exact pairOK_nest (hok u hu v hvm) hi

theorem owns_ne_nil {sum : Summary} (hok : AllOK sum) {u : Use} (hu : u ∈ sum)
    (ho : owns sum u = true) : u.path ≠ [] := by
  intro hn
  have h := anchorPath_suffix hok hu
  rw [hn] at h
  have := List.eq_nil_of_suffix_nil h
  unfold owns at ho
  rw [hn, this] at ho
  simp at ho

/-- Position of a use in a list (its length when absent). -/
def pos : List Use → Use → Nat
  | [], _ => 0
  | x :: r, a => if x = a then 0 else pos r a + 1

theorem pos_inj : ∀ {l : List Use} {a b : Use}, a ∈ l → b ∈ l → pos l a = pos l b → a = b
  | [], _, _, ha, _, _ => by cases ha
  | x :: r, a, b, ha, hb, h => by
    unfold pos at h
    by_cases hxa : x = a
    · by_cases hxb : x = b
      · exact hxa.symm.trans hxb
      · rw [ite_eq_left hxa, ite_eq_right hxb] at h; cases h
    · by_cases hxb : x = b
      · rw [ite_eq_right hxa, ite_eq_left hxb] at h; cases h
      · rw [ite_eq_right hxa, ite_eq_right hxb] at h
        have ha' : a ∈ r := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hb' : b ∈ r := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        exact pos_inj ha' hb' (Nat.succ.inj h)

/-- `pOwner` with explicit fuel, structural so that the kernel evaluates it (`decide`). -/
def pOwnerAux (sum : Summary) : Nat → Use → Nat
  | 0, _ => 0
  | k + 1, u =>
    match anchor sum u with
    | none => 0
    | some v => if owns sum v then pos sum v + 1 else pOwnerAux sum k v

/-- The owner of the region a use's holder received: the innermost delegation that owns a region
of its own, or the caller (owner `0`). The holder's identity is strictly shorter, so the use's
identity length is enough fuel (`pOwner_eq`). -/
def pOwner (sum : Summary) (u : Use) : Nat := pOwnerAux sum u.ident.length u

theorem anchor_len_zero {sum : Summary} {u : Use} (h : u.ident.length = 0) : anchor sum u = none := by
  cases ha : anchor sum u with
  | none => rfl
  | some v => have := inside_len (anchor_some ha).2.1; omega

theorem pOwnerAux_zero_len {sum : Summary} {u : Use} (h : u.ident.length = 0) :
    ∀ k, pOwnerAux sum k u = 0
  | 0 => rfl
  | _ + 1 => by unfold pOwnerAux; rw [anchor_len_zero h]

theorem pOwnerAux_fuel {sum : Summary} : ∀ (k k' : Nat) (u : Use), u.ident.length ≤ k →
    u.ident.length ≤ k' → pOwnerAux sum k u = pOwnerAux sum k' u := by
  intro k
  induction k with
  | zero =>
    intro k' u hu _
    have h0 : u.ident.length = 0 := by omega
    rw [pOwnerAux_zero_len h0, pOwnerAux_zero_len h0]
  | succ k ih =>
    intro k' u hu hu'
    cases k' with
    | zero =>
      have h0 : u.ident.length = 0 := by omega
      rw [pOwnerAux_zero_len h0, pOwnerAux_zero_len h0]
    | succ m =>
      unfold pOwnerAux
      split
      · rfl
      · rename_i v hv
        have := inside_len (anchor_some hv).2.1
        split
        · rfl
        · exact ih m v (by omega) (by omega)

/-- **The unfolding of `pOwner`.** -/
theorem pOwner_eq (sum : Summary) (u : Use) : pOwner sum u =
    match anchor sum u with
    | none => 0
    | some v => if owns sum v then pos sum v + 1 else pOwner sum v := by
  unfold pOwner
  cases hL : u.ident.length with
  | zero => rw [pOwnerAux_zero_len hL, anchor_len_zero hL]
  | succ m =>
    rw [pOwnerAux.eq_2]
    split
    · rfl
    · rename_i v hv
      have := inside_len (anchor_some hv).2.1
      split
      · rfl
      · exact pOwnerAux_fuel m _ v (by omega) (Nat.le_refl _)

/-- **The holder of a use**: either the caller, with no owning delegation holding the use, or the
innermost owning delegation `v`, whose region is the one the holder received. -/
def HolderSpec (sum : Summary) (u : Use) : Prop :=
  (pOwner sum u = 0 ∧ anchorPath sum u = [] ∧ ∀ w ∈ sum, owns sum w = true → inside u w = false) ∨
  (∃ v ∈ sum, owns sum v = true ∧ inside u v = true ∧ pOwner sum u = pos sum v + 1 ∧
    v.path = anchorPath sum u ∧
    ∀ w ∈ sum, owns sum w = true → inside u w = true → w = v ∨ inside v w = true)

theorem holderSpec {sum : Summary} (hok : AllOK sum) : ∀ (n : Nat) (u : Use), u.ident.length ≤ n →
    HolderSpec sum u := by
  intro n
  induction n with
  | zero =>
    intro u hu
    left
    have hnone : anchor sum u = none := by
      cases h : anchor sum u with
      | none => rfl
      | some v => have := inside_len (anchor_some h).2.1; omega
    refine ⟨?_, ?_, fun w _ _ => anchor_none hnone w ‹_›⟩
    · rw [pOwner_eq, hnone]
    · unfold anchorPath; rw [hnone]
  | succ n ih =>
    intro u hu
    cases ha : anchor sum u with
    | none =>
      left
      refine ⟨?_, ?_, fun w hw _ => anchor_none ha w hw⟩
      · rw [pOwner_eq, ha]
      · unfold anchorPath; rw [ha]
    | some v =>
      obtain ⟨hvm, hiv, hmax⟩ := anchor_some ha
      have hpo : pOwner sum u = if owns sum v then pos sum v + 1 else pOwner sum v := by
        rw [pOwner_eq, ha]
      have hap : anchorPath sum u = v.path := by unfold anchorPath; rw [ha]
      -- a container of `u` other than `v` is outside `v` (by maximality)
      have notOut : ∀ w ∈ sum, inside w v = true → inside u w = true → False := by
        intro w hw hwv huw
        have := hmax w hw huw; have := inside_len hwv; omega
      by_cases hov : owns sum v = true
      · right
        refine ⟨v, hvm, hov, hiv, by rw [hpo, ite_eq_left hov], hap.symm, fun w hw _ huw => ?_⟩
        rcases nested_containers (hok v hvm w hw) hiv huw with h | h | h
        · exact .inl h.symm
        · exact .inr h
        · exact (notOut w hw h huw).elim
      · have hpo' : pOwner sum u = pOwner sum v := by rw [hpo, ite_eq_right hov]
        have hvp : v.path = anchorPath sum v := by
          unfold owns at hov; simpa using hov
        have hlen : v.ident.length ≤ n := by have := inside_len hiv; omega
        rcases ih v hlen with ⟨h0, hp0, hno⟩ | ⟨v', hv'm, hov', hiv', hpo'', hp', hinn⟩
        · left
          refine ⟨hpo'.trans h0, hap.trans (hvp.trans hp0), fun w hw how => ?_⟩
          cases huw : inside u w
          · rfl
          · exfalso
            rcases nested_containers (hok v hvm w hw) hiv huw with h | h | h
            · subst h; exact hov how
            · rw [hno w hw how] at h; cases h
            · exact notOut w hw h huw
        · right
          refine ⟨v', hv'm, hov', inside_trans hiv hiv', hpo'.trans hpo'',
            hp'.trans (hvp.symm.trans hap.symm), fun w hw how huw => ?_⟩
          rcases nested_containers (hok v hvm w hw) hiv huw with h | h | h
          · subst h; exact (hov how).elim
          · exact hinn w hw how h
          · exact (notOut w hw h huw).elim

theorem holderSpec' {sum : Summary} (hok : AllOK sum) (u : Use) : HolderSpec sum u :=
  holderSpec hok _ u (Nat.le_refl _)

/-! ### The table of an instantiated summary (W3) -/

/-- The caller's entry: it owns the whole supply `s`. -/
def callerEntry (s : List Nat) : Entry := { owner := 0, suffix := s, site := .branch }

/-- The entry of a use that owns a region of its own. -/
def ownEntry (sum : Summary) (s : List Nat) (v : Use) : Entry :=
  { owner := pos sum v + 1, suffix := v.path ++ s, site := .branch, parent := some (pOwner sum v) }

/-- **The table (W3)**: the caller, and one owner per use that owns a region of its own; a use at
the very root its holder received is not an owner (it is in `rootUses`). -/
def ownTable (sum : Summary) (s : List Nat) : List Entry :=
  callerEntry s :: (sum.filter (owns sum)).map (ownEntry sum s)

/-- **The uses of a received root (W3)**: each use at the very root its holder received, with
the owner of that root. -/
def rootUses (sum : Summary) : List (Nat × Use) :=
  (sum.filter fun v => !owns sum v).map fun v => (pOwner sum v, v)

theorem mem_ownTable {sum : Summary} {s : List Nat} {e : Entry} :
    e ∈ ownTable sum s ↔ e = callerEntry s ∨ ∃ v ∈ sum, owns sum v = true ∧ e = ownEntry sum s v := by
  unfold ownTable
  simp only [List.mem_cons, List.mem_map, List.mem_filter]
  constructor
  · rintro (h | ⟨v, ⟨hv, ho⟩, rfl⟩)
    · exact .inl h
    · exact .inr ⟨v, hv, ho, rfl⟩
  · rintro (h | ⟨v, hv, ho, rfl⟩)
    · exact .inl h
    · exact .inr ⟨v, ⟨hv, ho⟩, rfl⟩

theorem suffix_append_cancel {p q s : List Nat} : p ++ s <:+ q ++ s ↔ p <:+ q := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, List.append_cancel_right (by rw [List.append_assoc]; exact ht)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [List.append_assoc]⟩

theorem suffix_lt {a b : List Nat} (h : a <:+ b) (hne : a ≠ b) : a.length < b.length :=
  Nat.lt_of_le_of_ne h.length_le fun he => hne (h.eq_of_length he)

theorem owner_unique {sum : Summary} {s : List Nat} {e e' : Entry}
    (he : e ∈ ownTable sum s) (he' : e' ∈ ownTable sum s) (ho : e.owner = e'.owner) : e = e' := by
  rcases mem_ownTable.mp he with rfl | ⟨v, hv, -, rfl⟩ <;>
    rcases mem_ownTable.mp he' with rfl | ⟨w, hw, -, rfl⟩
  · rfl
  · change 0 = pos sum w + 1 at ho; omega
  · change pos sum v + 1 = 0 at ho; omega
  · change pos sum v + 1 = pos sum w + 1 at ho
    have : v = w := pos_inj hv hw (Nat.succ.inj ho)
    rw [this]

/-- The parent of an owning use's entry: present, distinct, and its region strictly contains the
entry's. -/
theorem parent_facts {sum : Summary} (hok : AllOK sum) {s : List Nat} {v : Use}
    (hv : v ∈ sum) (ho : owns sum v = true) :
    (∃ e' ∈ ownTable sum s, e'.owner = pOwner sum v) ∧ pOwner sum v ≠ pos sum v + 1 ∧
    ∀ e' ∈ ownTable sum s, e'.owner = pOwner sum v →
      e'.suffix <:+ v.path ++ s ∧ e'.suffix.length < (v.path ++ s).length := by
  have hne : v.path ≠ anchorPath sum v := by unfold owns at ho; simpa using ho
  rcases holderSpec' hok v with ⟨h0, hp0, -⟩ | ⟨v', hv'm, hov', hiv', hpo, hp', -⟩
  · refine ⟨⟨callerEntry s, mem_ownTable.mpr (.inl rfl), h0.symm⟩, by rw [h0]; omega, ?_⟩
    intro e' he' ho'
    rw [h0] at ho'
    have : e' = callerEntry s := owner_unique he' (mem_ownTable.mpr (.inl rfl)) ho'
    subst this
    have hnil : v.path ≠ [] := owns_ne_nil hok hv ho
    refine ⟨List.suffix_append _ _, ?_⟩
    simp only [callerEntry, List.length_append]
    have : v.path.length ≠ 0 := fun h => hnil (List.eq_nil_of_length_eq_zero h)
    omega
  · refine ⟨⟨ownEntry sum s v', mem_ownTable.mpr (.inr ⟨v', hv'm, hov', rfl⟩), hpo.symm⟩, ?_, ?_⟩
    · rw [hpo]; intro h
      have := pos_inj hv'm hv (Nat.succ.inj h)
      subst this; rw [inside_irrefl] at hiv'; cases hiv'
    · intro e' he' ho'
      rw [hpo] at ho'
      have : e' = ownEntry sum s v' :=
        owner_unique he' (mem_ownTable.mpr (.inr ⟨v', hv'm, hov', rfl⟩)) ho'
      subst this
      have hsuf : v'.path <:+ v.path := pairOK_nest (hok v hv v' hv'm) hiv'
      refine ⟨suffix_append_cancel.mpr hsuf, ?_⟩
      simp only [ownEntry, List.length_append]
      have := suffix_lt hsuf (by rw [hp']; exact Ne.symm hne)
      omega

/-- Following parent links strictly shrinks the region: a chain from `e` reaching owner `o`
reaches an entry of owner `o` with a strictly shorter region. -/
theorem chain_shrinks {es : List Entry}
    (hs : ∀ e ∈ es, ∀ p, e.parent = some p → (∃ e' ∈ es, e'.owner = p) ∧
      ∀ e' ∈ es, e'.owner = p → e'.suffix.length < e.suffix.length) {o : Nat} :
    ∀ (k : Nat) (e : Entry), e ∈ es → parentChainHits es o k e = true →
      ∃ e' ∈ es, e'.owner = o ∧ e'.suffix.length < e.suffix.length
  | 0, _, _, h => by cases h
  | k + 1, e, he, h => by
    unfold parentChainHits at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨⟨e₀, he₀, ho₀⟩, hlt⟩ := hs e he p hp
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · subst h; exact ⟨e₀, he₀, ho₀, hlt e₀ he₀ ho₀⟩
      · split at h
        · rename_i e' hf
          have he' := List.mem_of_find?_eq_some hf
          have ho' : e'.owner = p := by simpa using List.find?_some hf
          obtain ⟨e'', he'', ho'', hl''⟩ := chain_shrinks hs k e' he' h
          exact ⟨e'', he'', ho'', Nat.lt_trans hl'' (hlt e' he' ho')⟩
        · cases h

theorem nodup_map_of_inj {α β : Type} {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: r, hn, hi => by
    rw [List.map_cons, List.nodup_cons]
    have ⟨hx, hr⟩ := List.nodup_cons.mp hn
    refine ⟨fun hm => ?_, nodup_map_of_inj hr fun a ha b hb => hi a (.tail _ ha) b (.tail _ hb)⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact hx (hi y (.tail _ hy) x List.mem_cons_self he ▸ hy)

theorem owners_nodup {sum : Summary} (hn : sum.Nodup) (s : List Nat) :
    ((ownTable sum s).map (·.owner)).Nodup := by
  unfold ownTable
  rw [List.map_cons, List.nodup_cons, List.map_map]
  refine ⟨fun h => ?_, nodup_map_of_inj (hn.sublist List.filter_sublist) fun a ha b hb he => ?_⟩
  · obtain ⟨v, -, hv⟩ := List.mem_map.mp h
    change pos sum v + 1 = 0 at hv; omega
  · change pos sum a + 1 = pos sum b + 1 at he
    exact pos_inj (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 (Nat.succ.inj he)

theorem parentFault_ownTable {sum : Summary} (hok : AllOK sum) (s : List Nat) :
    parentFault (ownTable sum s) = none := by
  have hs : ∀ e ∈ ownTable sum s, ∀ p, e.parent = some p →
      (∃ e' ∈ ownTable sum s, e'.owner = p) ∧
      ∀ e' ∈ ownTable sum s, e'.owner = p → e'.suffix.length < e.suffix.length := by
    intro e he p hp
    rcases mem_ownTable.mp he with rfl | ⟨v, hv, ho, rfl⟩
    · cases hp
    · simp only [ownEntry, Option.some.injEq] at hp
      subst hp
      obtain ⟨h1, -, h3⟩ := parent_facts (s := s) hok hv ho
      exact ⟨h1, fun e' he' ho' => (h3 e' he' ho').2⟩
  unfold parentFault
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]
  intro e he
  rcases mem_ownTable.mp he with rfl | ⟨v, hv, ho, rfl⟩
  · rfl
  · obtain ⟨⟨e₀, he₀, ho₀⟩, hne, h3⟩ := parent_facts (s := s) hok hv ho
    have hany : (ownTable sum s).any (·.owner == pOwner sum v) = true :=
      List.any_eq_true.mpr ⟨e₀, he₀, by simpa using ho₀⟩
    have hchain : parentChainHits (ownTable sum s) (ownEntry sum s v).owner
        (ownTable sum s).length (ownEntry sum s v) = false := by
      cases hc : parentChainHits (ownTable sum s) (ownEntry sum s v).owner
          (ownTable sum s).length (ownEntry sum s v)
      · rfl
      · obtain ⟨e', he', ho', hl⟩ := chain_shrinks hs _ _ he hc
        have := owner_unique he' he ho'
        subst this; exact absurd hl (Nat.lt_irrefl _)
    have hstrict : strictlyContains (ownTable sum s) (pOwner sum v) (v.path ++ s) = true := by
      unfold strictlyContains
      rw [List.all_eq_true]
      intro e' he'
      by_cases ho' : e'.owner = pOwner sum v
      · obtain ⟨h1, h2⟩ := h3 e' he' ho'
        simp only [List.length_append] at h2
        simp [h1, h2]
      · simp [ho']
    unfold parentFaultOf
    simp only [ownEntry] at hchain ⊢
    rw [hany]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    refine (ite_eq_right ?_).trans ((ite_eq_right ?_).trans (ite_eq_right ?_))
    · simpa using hne
    · rw [hchain]; exact Bool.false_ne_true
    · rw [hstrict]; exact Bool.false_ne_true

theorem reaches_succ {es : List Entry} {o : Entry} : ∀ {k : Nat} {e : Entry},
    reaches es o k e = true → reaches es o (k + 1) e = true
  | 0, _, h => by cases h
  | k + 1, e, h => by
    unfold reaches at h ⊢
    split at h
    · cases h
    · simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      obtain ⟨e', he', ⟨ho, hs⟩, hr⟩ := h
      exact ⟨e', he', ⟨ho, hs⟩, hr.imp_right reaches_succ⟩

theorem reaches_mono {es : List Entry} {o e : Entry} {k : Nat} (h : reaches es o k e = true) :
    ∀ {k'}, k ≤ k' → reaches es o k' e = true
  | k', hk => by
    induction k' with
    | zero => have : k = 0 := by omega
              subst this; exact h
    | succ k' ih =>
      rcases Nat.lt_or_eq_of_le hk with hk | hk
      · exact reaches_succ (ih (by omega))
      · rw [← hk]; exact h

theorem filter_length_le {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: r, h => by
    have ih := filter_length_le (l := r) fun y hy => h y (.tail _ hy)
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · rw [ite_eq_left hp, ite_eq_left (h x List.mem_cons_self hp)]; simp only [List.length_cons]; omega
    · rw [ite_eq_right hp]
      split <;> (try simp only [List.length_cons]) <;> omega

theorem filter_length_lt {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = true → q x = true) → (∃ x ∈ l, q x = true ∧ p x = false) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, hx, _⟩ => by cases hx
  | x :: r, h, ⟨y, hy, hq, hp⟩ => by
    have hle := filter_length_le (l := r) fun z hz => h z (.tail _ hz)
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [ite_eq_right (by simp [hp]), ite_eq_left hq]; simp only [List.length_cons]; omega
    · have ih := filter_length_lt (l := r) (fun z hz => h z (.tail _ hz)) ⟨y, hy, hq, hp⟩
      by_cases hpx : p x = true
      · rw [ite_eq_left hpx, ite_eq_left (h x List.mem_cons_self hpx)]; simp only [List.length_cons]; omega
      · rw [ite_eq_right hpx]
        split <;> (try simp only [List.length_cons]) <;> omega

/-- The owning delegations holding `u`. -/
def holders (sum : Summary) (u : Use) : Nat := (sum.filter fun w => owns sum w && inside u w).length

/-- **The chain to the caller (W3).** From an owning use's entry, parent links reach the caller
and every owning delegation holding the use. -/
theorem reaches_holder {sum : Summary} (hok : AllOK sum) (s : List Nat) :
    ∀ (n : Nat) (u : Use), u ∈ sum → owns sum u = true → holders sum u ≤ n →
      ∀ outer, (outer = callerEntry s ∨
        ∃ w ∈ sum, owns sum w = true ∧ inside u w = true ∧ outer = ownEntry sum s w) →
      reaches (ownTable sum s) outer (n + 1) (ownEntry sum s u) = true := by
  intro n
  induction n with
  | zero =>
    intro u hu hou hn outer hout
    rcases holderSpec' hok u with ⟨h0, -, hno⟩ | ⟨v', hv'm, hov', hiv', -, -, -⟩
    · have hc : outer = callerEntry s := by
        rcases hout with h | ⟨w, hw, how, hiw, -⟩
        · exact h
        · rw [hno w hw how] at hiw; cases hiw
      subst hc
      unfold reaches
      simp only [ownEntry, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨callerEntry s, mem_ownTable.mpr (.inl rfl), ⟨h0.symm, decide_eq_true (List.suffix_append _ _)⟩,
        .inl rfl⟩
    · exfalso
      have : 0 < holders sum u := by
        unfold holders
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hv'm, by simp [hov', hiv']⟩)
      omega
  | succ n ih =>
    intro u hu hou hn outer hout
    unfold reaches
    simp only [ownEntry, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    rcases holderSpec' hok u with ⟨h0, -, hno⟩ | ⟨v', hv'm, hov', hiv', hpo, -, hinn⟩
    · have hc : outer = callerEntry s := by
        rcases hout with h | ⟨w, hw, how, hiw, -⟩
        · exact h
        · rw [hno w hw how] at hiw; cases hiw
      subst hc
      exact ⟨callerEntry s, mem_ownTable.mpr (.inl rfl), ⟨h0.symm, decide_eq_true (List.suffix_append _ _)⟩,
        .inl rfl⟩
    · refine ⟨ownEntry sum s v', mem_ownTable.mpr (.inr ⟨v', hv'm, hov', rfl⟩),
        ⟨hpo.symm, decide_eq_true (suffix_append_cancel.mpr (pairOK_nest (hok u hu v' hv'm) hiv'))⟩, ?_⟩
      by_cases heq : ownEntry sum s v' = outer
      · exact .inl heq
      · right
        have hlt : holders sum v' < holders sum u := by
          unfold holders
          refine filter_length_lt (fun x _ hx => ?_) ⟨v', hv'm, by simp [hov', hiv'], ?_⟩
          · simp only [Bool.and_eq_true] at hx ⊢
            exact ⟨hx.1, inside_trans hiv' hx.2⟩
          · simp [inside_irrefl]
        refine ih v' hv'm hov' (by omega) outer ?_
        rcases hout with h | ⟨w, hw, how, hiw, rfl⟩
        · exact .inl h
        · rcases hinn w hw how hiw with rfl | h
          · exact absurd rfl heq
          · exact .inr ⟨w, hw, how, h, rfl⟩

theorem holders_lt {sum : Summary} (s : List Nat) (u : Use) :
    holders sum u + 1 ≤ (ownTable sum s).length := by
  unfold holders ownTable
  simp only [List.length_cons, List.length_map]
  have := filter_length_le (l := sum) (p := fun w => owns sum w && inside u w) (q := owns sum)
    fun x _ hx => by simp only [Bool.and_eq_true] at hx; exact hx.1
  omega

/-- An owning delegation holding an owning use has a strictly shorter region. -/
theorem holder_strict {sum : Summary} (hok : AllOK sum) {u w : Use} (hu : u ∈ sum) (hw : w ∈ sum)
    (hou : owns sum u = true) (hiw : inside u w = true) : w.path <:+ u.path ∧ w.path ≠ u.path := by
  refine ⟨pairOK_nest (hok u hu w hw) hiw, fun heq => ?_⟩
  have hne : u.path ≠ anchorPath sum u := by unfold owns at hou; simpa using hou
  cases ha : anchor sum u with
  | none => rw [anchor_none ha w hw] at hiw; cases hiw
  | some v =>
    obtain ⟨hvm, hiv, hmax⟩ := anchor_some ha
    have hap : anchorPath sum u = v.path := by unfold anchorPath; rw [ha]
    rcases nested_containers (hok v hvm w hw) hiv hiw with h | h | h
    · subst h; exact hne (hap.trans heq).symm
    · -- w holds v holds u: w.path <:+ v.path <:+ u.path = w.path
      have h1 : w.path <:+ v.path := pairOK_nest (hok v hvm w hw) h
      have h2 : v.path <:+ u.path := pairOK_nest (hok u hu v hvm) hiv
      have : v.path = u.path := h2.eq_of_length (Nat.le_antisymm h2.length_le
        (by rw [← heq]; exact h1.length_le))
      exact hne (hap.trans this).symm
    · have := hmax w hw hiw; have := inside_len h; omega

theorem delegated_holder {sum : Summary} (hok : AllOK sum) (s : List Nat) {u : Use} (hu : u ∈ sum)
    (hou : owns sum u = true) {outer : Entry}
    (hout : outer = callerEntry s ∨
      ∃ w ∈ sum, owns sum w = true ∧ inside u w = true ∧ outer = ownEntry sum s w) :
    Delegated (ownTable sum s) outer (ownEntry sum s u) = true := by
  unfold Delegated
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, reaches_mono (reaches_holder hok s _ u hu hou (Nat.le_refl _) outer hout)
    (holders_lt s u)⟩
  rcases hout with rfl | ⟨w, hw, how, hiw, rfl⟩
  · have hnil := owns_ne_nil hok hu hou
    refine ⟨List.suffix_append _ _, ?_⟩
    simp only [callerEntry, ownEntry, List.length_append]
    have : u.path.length ≠ 0 := fun h => hnil (List.eq_nil_of_length_eq_zero h)
    omega
  · obtain ⟨h1, h2⟩ := holder_strict hok hu hw hou hiw
    refine ⟨suffix_append_cancel.mpr h1, ?_⟩
    simp only [ownEntry, List.length_append]
    have := suffix_lt h1 h2
    omega

theorem compatible_ownTable {sum : Summary} (hok : AllOK sum) (s : List Nat) {a b : Entry}
    (ha : a ∈ ownTable sum s) (hb : b ∈ ownTable sum s) (hab : a ≠ b) :
    compatible (ownTable sum s) a b = true := by
  unfold compatible
  simp only [Bool.or_eq_true]
  rcases mem_ownTable.mp ha with rfl | ⟨u, hu, hou, rfl⟩ <;>
    rcases mem_ownTable.mp hb with rfl | ⟨w, hw, how, rfl⟩
  · exact absurd rfl hab
  · exact .inl (.inr (delegated_holder hok s hw how (.inl rfl)))
  · exact .inr (delegated_holder hok s hu hou (.inl rfl))
  · have huw : u ≠ w := fun h => hab (h ▸ rfl)
    have hid : u.ident ≠ w.ident := fun h => huw (pairOK_ident (hok u hu w hw) h)
    cases hi : inside u w
    · cases hi' : inside w u
      · left; left
        have hm := pairOK_apart (hok u hu w hw) hid hi hi'
        unfold meets at hm
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
        simp only [ownEntry, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
          suffix_append_cancel]
        exact hm
      · exact .inl (.inr (delegated_holder hok s hw how (.inr ⟨u, hu, hou, hi', rfl⟩)))
    · exact .inr (delegated_holder hok s hu hou (.inr ⟨w, hw, how, hi, rfl⟩))

theorem firstClash_of_compatible {es : List Entry} (hn : es.Nodup)
    (hc : ∀ a ∈ es, ∀ b ∈ es, a ≠ b → compatible es a b = true) : firstClash es = none := by
  have : ∀ l : List Entry, l.Nodup → (∀ x ∈ l, x ∈ es) → firstClashAux es l = none := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e rest ih =>
      intro hnl hsub
      unfold firstClashAux
      have ⟨he, hr⟩ := List.nodup_cons.mp hnl
      rw [List.find?_eq_none.mpr fun x hx => by
        have hne : e ≠ x := fun h => he (h ▸ hx)
        simp [hc e (hsub e List.mem_cons_self) x (hsub x (.tail _ hx)) hne]]
      exact ih hr fun x hx => hsub x (.tail _ hx)
  exact this es hn fun _ h => h

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: r, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), nodup_of_map h.2⟩

/-- **The table of a canonical summary that passes the identity check is well formed (W3, W4).**
Unique owners, sound parent links, and no two owners claiming one site undelegated. -/
theorem ownTable_check {sum : Summary} (hok : AllOK sum) (hn : sum.Nodup) (s : List Nat) :
    check (ownTable sum s) = .ok () := by
  unfold check
  rw [ite_eq_left (owners_nodup hn s), parentFault_ownTable hok s]
  simp only
  rw [firstClash_of_compatible (nodup_of_map (owners_nodup hn s))
    fun a ha b hb hab => compatible_ownTable hok s ha hb hab]

/-- The canonical table of an instantiated summary. -/
def instTableOf (flat : Summary) (s : List Nat) : List Entry := ownTable (canon flat) s

/-- **E1 (W4).** A successful instantiation, with identities checked, yields a table that passes
`check`, at every supply: merged repeated uses (W5), one owner per region, a use at the very root
its holder received recorded as a use of that root (W3). -/
theorem instantiate_check {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat)
    (s : List Nat) : check (instTableOf flat s) = .ok () :=
  ownTable_check (allOK_canon (allOK_of_identCheck (instantiate_identCheck h))) (nodup_canon _) s

theorem rootsOf_ownTable (sum : Summary) (s : List Nat) : rootsOf (ownTable sum s) = [s] := by
  unfold rootsOf ownTable
  rw [List.filter_cons, filter_parent_map _ _ (fun _ => rfl)]
  rfl

/-- **I4, with the table check (W1).** -/
theorem instantiate_table {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat)
    (s : List Nat) : check (instTableOf flat s) = .ok () ∧ rootCheck [s] (instTableOf flat s) = .ok () ∧
      identCheck flat = .ok () :=
  ⟨instantiate_check h s, by unfold instTableOf; rw [← rootsOf_ownTable _ s]; exact rootCheck_self _,
    instantiate_identCheck h⟩


/-- **W1, the consumer of an instantiated table**: instantiate, merge repeated uses (W5), build
the table (W3), and run `check` on it before it is returned. By E1 the check never fails here;
it stays, so that no consumer ever takes a table on trust. -/
def instTable (env : SumEnv) (sum : Summary) (s : List Nat) : Except String (List Entry) := do
  let flat ← instantiate env sum
  let es := instTableOf flat s
  check es
  return es

/-- A table `instTable` returns passes the table check and the root check. -/
theorem instTable_ok {env : SumEnv} {sum : Summary} {s : List Nat} {es : List Entry}
    (h : instTable env sum s = .ok es) : check es = .ok () ∧ rootCheck [s] es = .ok () := by
  unfold instTable at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i flat hf
    split at h
    · cases h
    · cases h
      exact ⟨(instantiate_table hf s).1, (instantiate_table hf s).2.1⟩

/-- **E1 for the consumer**: whenever instantiation succeeds, `instTable` returns its table. -/
theorem instTable_of_instantiate {env : SumEnv} {sum flat : Summary}
    (h : instantiate env sum = .ok flat) (s : List Nat) :
    instTable env sum s = .ok (instTableOf flat s) := by
  unfold instTable
  simp only [bind, Except.bind, h, instantiate_check h s]
  rfl

/-- **W2, the shape by name**: the first use at the very root its holder received (a callee that
allocates, or delegates, at the root delegated to it; or the caller's whole supply). V13's
`flatTable` gives such a use a second owner of one region, and its table fails `check`; step V15
records it as a use of that root by the holder's owner (`rootUses`), so the table no longer
refuses it. The name stays, for a consumer that wants the stricter shape. -/
def descentFault (sum : Summary) : Option String :=
  match sum.find? (fun u => !owns sum u) with
  | none => none
  | some u =>
    match anchor sum u with
    | some v => some s!"identity {u.ident} uses the region {u.path} delegated to identity \
        {v.ident} at its very root"
    | none => some s!"identity {u.ident} uses the caller's whole supply, at its root"

/-! ### A summary tied to its closure (step V15.4, W6, E2) -/

/-- The `resolved` tag: only an instantiation produces it. -/
def isResolved (u : Use) : Bool :=
  match u.kind with
  | .delegate (.resolved _) => true
  | _ => false

/-- A summary as written: no `resolved` tag. -/
def isRaw (sum : Summary) : Bool := sum.all fun u => !isResolved u

/-- The plain environment a list of named summaries and closures gives `instantiate`. -/
def envOf (fns : List (String × Summary)) (params : List (String × (List Nat × Summary))) : SumEnv :=
  fns.map (fun (f, s) => (.fn f, s)) ++
    params.map fun (k, (cap, body)) => (.param k, body.map fun v => { v with path := v.path ++ cap })

/-- **Validated summaries (W6).** A summary as written, or the result of an instantiation of a
summary as written, under validated named summaries and closures whose bodies are validated. A
`resolved` tag enters a validated summary only through `instantiate`. -/
inductive Valid : Summary → Prop
  | raw {sum : Summary} : isRaw sum = true → Valid sum
  | inst {fns : List (String × Summary)} {params : List (String × (List Nat × Summary))}
      {raw out : Summary} : isRaw raw = true → (∀ e ∈ fns, Valid e.2) →
      (∀ e ∈ params, Valid e.2.2) → instantiate (envOf fns params) raw = .ok out → Valid out

/-- A validated summary: the proof travels with it, so a list cannot pass for one. -/
abbrev VSum := { sum : Summary // Valid sum }

/-- A closure handed to a higher-order parameter: the sub-supply it captures, in the caller's
coordinates, and its body's validated summary, relative to that capture. -/
structure Closure where
  capture : List Nat
  body : VSum

/-- What a closure contributes, in the caller's coordinates: its body under its capture. -/
def Closure.summary (c : Closure) : Summary :=
  c.body.val.map fun v => { v with path := v.path ++ c.capture }

/-- **Bindings (W6)**: each named callee to a validated summary, each higher-order parameter to
the closure it receives. -/
structure Bindings where
  fns : List (String × VSum)
  params : List (String × Closure)

def Bindings.env (b : Bindings) : SumEnv :=
  envOf (b.fns.map fun (f, s) => (f, s.val)) (b.params.map fun (k, c) => (k, (c.capture, c.body.val)))

/-- **The validated instantiation (W6)**: each callee bound once; the summary as written (a raw
`resolved` tag is refused, T3); closures' summaries computed from the closures, not looked up as
data; then V13's instantiation. -/
def instantiateV (b : Bindings) (sum : Summary) : Except String Summary := do
  unless (b.fns.map (·.1)).Nodup do throw "a named callee is bound twice"
  unless (b.params.map (·.1)).Nodup do throw "a higher-order parameter is bound twice"
  if let some u := sum.find? isResolved then
    throw s!"identity {u.ident} carries a `resolved` tag that no validated instantiation produced"
  instantiate b.env sum

theorem instantiateV_ok {b : Bindings} {sum out : Summary} (h : instantiateV b sum = .ok out) :
    (b.fns.map (·.1)).Nodup ∧ (b.params.map (·.1)).Nodup ∧ isRaw sum = true ∧
      instantiate b.env sum = .ok out := by
  unfold instantiateV at h
  simp only [bind, Except.bind] at h
  by_cases h1 : (b.fns.map (·.1)).Nodup
  · by_cases h2 : (b.params.map (·.1)).Nodup
    · simp only [h1, h2, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i hf
        refine ⟨h1, h2, ?_, h⟩
        unfold isRaw
        rw [List.all_eq_true]
        intro u hu
        have hfe : sum.find? isResolved = none := by
          cases hx : sum.find? isResolved with
          | none => rfl
          | some w => exact (hf w hx).elim
        have := List.find?_eq_none.mp hfe u hu
        simpa using this
    · simp [h1, h2] at h
  · simp [h1] at h

/-- **W6: the result is validated.** -/
theorem instantiateV_valid {b : Bindings} {sum out : Summary} (h : instantiateV b sum = .ok out) :
    Valid out := by
  obtain ⟨-, -, hraw, hi⟩ := instantiateV_ok h
  have hi' : instantiate (envOf (b.fns.map fun (f, s) => (f, s.val))
      (b.params.map fun (k, c) => (k, (c.capture, c.body.val)))) sum = .ok out := hi
  refine Valid.inst hraw ?_ ?_ hi'
  · intro e he
    obtain ⟨⟨f, s⟩, -, rfl⟩ := List.mem_map.mp he
    exact s.property
  · intro e he
    obtain ⟨⟨k, c⟩, -, rfl⟩ := List.mem_map.mp he
    exact c.body.property

theorem mapM_mem {α β : Type} {f : α → Except String β} : ∀ {l : List α} {out : List β},
    l.mapM f = .ok out → ∀ a ∈ l, ∃ b ∈ out, f a = .ok b
  | [], _, _, a, ha => by cases ha
  | x :: r, out, h, a, ha => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i bx hx
      split at h
      · cases h
      · rename_i br hr
        cases h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨bx, List.mem_cons_self, hx⟩
        · obtain ⟨b', hb', hf⟩ := mapM_mem hr a ha
          exact ⟨b', List.mem_cons_of_mem _ hb', hf⟩

/-- Every entry of the instantiated parts is in the instantiation. -/
theorem instantiate_parts {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat) :
    ∀ u ∈ sum, ∃ part, instUse env u = .ok part ∧ ∀ v ∈ part, v ∈ flat := by
  unfold instantiate at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i parts hp
    split at h
    · cases h
    · cases h
      intro u hu
      obtain ⟨part, hpart, hf⟩ := mapM_mem hp u hu
      exact ⟨part, hf, fun v hv => List.mem_flatten.mpr ⟨part, hpart, hv⟩⟩

theorem find_env_param {b : Bindings} {k : String} {c : Closure} (hn : (b.params.map (·.1)).Nodup)
    (hc : (k, c) ∈ b.params) :
    b.env.find? (·.1 == .param k) = some (.param k, c.summary) := by
  unfold Bindings.env envOf
  rw [List.find?_append]
  have hnone : List.find? (fun x => x.1 == Callee.param k)
      (List.map (fun x => (Callee.fn x.1, x.2)) (List.map (fun x => (x.1, x.2.val)) b.fns)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    simp
  rw [hnone, Option.none_or, List.map_map, List.find?_map]
  -- the first parameter named `k` is `c`, since names are unique
  have key : ∀ (l : List (String × Closure)), (l.map (·.1)).Nodup → (k, c) ∈ l →
      List.find? ((fun x => x.1 == Callee.param k) ∘
        ((fun x => (Callee.param x.1, x.2.2.map fun v => { v with path := v.path ++ x.2.1 })) ∘
          fun x => (x.1, (x.2.capture, x.2.body.val)))) l = some (k, c) := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons y r ih =>
      intro hn' hm
      rw [List.map_cons, List.nodup_cons] at hn'
      rw [List.find?_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · have hy : y.1 ≠ k := fun he => hn'.1 (he ▸ List.mem_map_of_mem (f := (·.1)) hm)
        have : ((fun x => x.1 == Callee.param k) ∘
            ((fun x => (Callee.param x.1, x.2.2.map fun v => { v with path := v.path ++ x.2.1 })) ∘
              fun x => (x.1, (x.2.capture, x.2.body.val)))) y = false := by
          simp [hy]
        rw [this]
        exact ih hn'.2 hm
  rw [key b.params hn hc]
  rfl

/-- Unique names: two bindings of one name are one binding. -/
theorem unique_binding {α : Type} {k : String} {a a' : α} : ∀ {l : List (String × α)},
    (l.map (·.1)).Nodup → (k, a) ∈ l → (k, a') ∈ l → a = a'
  | [], _, h, _ => by cases h
  | y :: r, hn, hm, hm' => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with h1 | h1 <;> rcases List.mem_cons.mp hm' with h2 | h2
    · rw [← h1] at h2; simp only [Prod.mk.injEq, true_and] at h2; exact h2.symm
    · exact (hn.1 (by rw [← h1]; exact List.mem_map.mpr ⟨_, h2, rfl⟩)).elim
    · exact (hn.1 (by rw [← h2]; exact List.mem_map.mpr ⟨_, h1, rfl⟩)).elim
    · exact unique_binding hn.2 h1 h2

/-- **E2: a validated instantiation is sound for the closure it names.** Each higher-order
parameter the summary delegates to has exactly one binding; the instantiation marks the delegation
`resolved` and contains every entry of that closure's summary, under the delegation's identity,
inside the region delegated to it. -/
theorem instantiateV_sound {b : Bindings} {sum out : Summary} (h : instantiateV b sum = .ok out)
    {u : Use} (hu : u ∈ sum) {k : String} (hk : u.kind = .delegate (.param k)) :
    ∃ c, (k, c) ∈ b.params ∧ (∀ c', (k, c') ∈ b.params → c' = c) ∧
      { u with kind := .delegate (.resolved k) } ∈ out ∧
      ∀ v ∈ c.summary, { v with ident := u.ident ++ v.ident } ∈ out ∧ u.path <:+ v.path := by
  obtain ⟨-, hn, -, hi⟩ := instantiateV_ok h
  obtain ⟨part, hpart, hsub⟩ := instantiate_parts hi u hu
  unfold instUse at hpart
  rw [hk] at hpart
  simp only at hpart
  split at hpart
  · cases hpart
  · rename_i bnd cs hf
    have hmem := List.mem_of_find?_eq_some hf
    have hkey : bnd = Callee.param k := by simpa using List.find?_some hf
    -- the binding found is one of the parameters
    unfold Bindings.env envOf at hmem
    rcases List.mem_append.mp hmem with hm | hm
    · obtain ⟨x, -, hx⟩ := List.mem_map.mp hm
      rw [← hx] at hmem
      have := List.find?_some hf
      rw [← hx] at this
      simp at this
    · obtain ⟨⟨k', cap, body⟩, hx, hbe⟩ := List.mem_map.mp hm
      obtain ⟨⟨k'', c⟩, hc, hce⟩ := List.mem_map.mp hx
      simp only [Prod.mk.injEq] at hce
      obtain ⟨rfl, rfl, rfl⟩ := hce
      simp only [Prod.mk.injEq] at hbe
      obtain ⟨hb1, hb2⟩ := hbe
      subst hb1 hb2
      simp only [Callee.param.injEq] at hkey
      subst hkey
      have huniq : ∀ c', (k'', c') ∈ b.params → c' = c := fun c' hc' =>
        (unique_binding hn hc hc').symm
      refine ⟨c, hc, huniq, ?_⟩
      split at hpart
      · cases hpart
      · rename_i hreach
        split at hpart
        · cases hpart
        · cases hpart
          refine ⟨hsub _ List.mem_cons_self, fun v hv => ⟨hsub _ (List.mem_cons_of_mem _
            (List.mem_map_of_mem hv)), ?_⟩⟩
          have := List.find?_eq_none.mp hreach v hv
          simpa using this

/-! ## Step V16: composition, coarse and precise -/

/-! ### V16.1: the coarse lemma (F1) -/

theorem mapM_mem' {α β : Type} {f : α → Except String β} : ∀ {l : List α} {out : List β},
    l.mapM f = .ok out → ∀ b ∈ out, ∃ a ∈ l, f a = .ok b
  | [], out, h, b, hb => by
    rw [List.mapM_nil] at h; cases h; cases hb
  | x :: r, out, h, b, hb => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i bx hx
      split at h
      · cases h
      · rename_i br hr
        cases h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨a, ha, hf⟩ := mapM_mem' hr b hb
          exact ⟨a, List.mem_cons_of_mem _ ha, hf⟩

/-- Every entry of an instantiation comes from the part of one entry of the summary. -/
theorem instantiate_from {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat) :
    ∀ w ∈ flat, ∃ u ∈ sum, ∃ part, instUse env u = .ok part ∧ w ∈ part := by
  unfold instantiate at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i parts hp
    split at h
    · cases h
    · cases h
      intro w hw
      obtain ⟨part, hpart, hw⟩ := List.mem_flatten.mp hw
      obtain ⟨u, hu, hf⟩ := mapM_mem' hp part hpart
      exact ⟨u, hu, part, hf, hw⟩

/-- What one entry's part holds: the entry itself at its own region (a higher-order delegation
marked `resolved`, still a delegation), and entries inside the region of a delegation. -/
theorem instUse_spec {env : SumEnv} {u : Use} {part : Summary} (h : instUse env u = .ok part) :
    (∃ u' ∈ part, u'.path = u.path ∧ (u'.kind = .alloc ↔ u.kind = .alloc)) ∧
      ∀ w ∈ part, (w.path = u.path ∧ (w.kind = .alloc ↔ u.kind = .alloc)) ∨
        (u.kind ≠ .alloc ∧ u.path <:+ w.path) := by
  unfold instUse at h
  split at h
  · cases h
    exact ⟨⟨u, List.mem_singleton_self _, rfl, Iff.rfl⟩, fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact .inl ⟨rfl, Iff.rfl⟩⟩
  · cases h
    exact ⟨⟨u, List.mem_singleton_self _, rfl, Iff.rfl⟩, fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact .inl ⟨rfl, Iff.rfl⟩⟩
  · cases h
    exact ⟨⟨u, List.mem_singleton_self _, rfl, Iff.rfl⟩, fun w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact .inl ⟨rfl, Iff.rfl⟩⟩
  · rename_i f hk
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        refine ⟨⟨u, List.mem_cons_self, rfl, Iff.rfl⟩, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl ⟨rfl, Iff.rfl⟩
        · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
          exact .inr ⟨by rw [hk]; nofun, List.suffix_append _ _⟩
  · rename_i k hk
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hreach
        split at h
        · cases h
        · cases h
          refine ⟨⟨_, List.mem_cons_self, rfl, by simp [hk]⟩, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw
          · exact .inl ⟨rfl, by simp [hk]⟩
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            have := List.find?_eq_none.mp hreach v hv
            exact .inr ⟨by rw [hk]; nofun, by simpa using this⟩
  · cases h

/-- **F1, the coarse lemma (V16.1).** What an instantiation covers at a supply is exactly what the
summary it instantiates covers: a delegation covers its whole region, and every entry a callee
contributes lies inside it. So `Covers` composes (right to left: a caller's covering theorem
holds of the instantiated summary), and it is **coarse**: it cannot see a callee's structure, and
deleting a callee's entry under its delegation changes nothing it states (`covers_drop_child`).
The precise statement is the trace (`traceCheck`, `instantiateV_trace`). -/
theorem covers_instantiate {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat)
    (s r : List Nat) : Covers flat s r ↔ Covers sum s r := by
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨u, hu, part, hpart, hwp⟩ := instantiate_from h w hw
    refine ⟨u, hu, ?_⟩
    rcases (instUse_spec hpart).2 w hwp with ⟨hp, hk⟩ | ⟨hk, hs⟩
    · rcases hc with ⟨ha, rfl⟩ | ⟨ha, hr⟩
      · exact .inl ⟨hk.mp ha, by rw [hp]⟩
      · exact .inr ⟨fun hu' => ha (hk.mpr hu'), by rw [← hp]; exact hr⟩
    · refine .inr ⟨hk, ?_⟩
      rcases hc with ⟨-, rfl⟩ | ⟨-, hr⟩
      · exact suffix_append_cancel.mpr hs
      · exact (suffix_append_cancel.mpr hs).trans hr
  · rintro ⟨u, hu, hc⟩
    obtain ⟨part, hpart, hsub⟩ := instantiate_parts h u hu
    obtain ⟨u', hu', hp, hk⟩ := (instUse_spec hpart).1
    refine ⟨u', hsub u' hu', ?_⟩
    rcases hc with ⟨ha, rfl⟩ | ⟨ha, hr⟩
    · exact .inl ⟨hk.mpr ha, by rw [hp]⟩
    · exact .inr ⟨fun h' => ha (hk.mp h'), by rw [hp]; exact hr⟩

/-- F1 for a named callee's part: whatever the callee's summary covers at the delegated
subregion, the instantiation covers. -/
theorem covers_callee {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat)
    {u : Use} (hu : u ∈ sum) (hk : u.kind ≠ .alloc) {cs : Summary} {s r : List Nat}
    (hc : Covers cs (u.path ++ s) r) : Covers flat s r := by
  refine (covers_instantiate h s r).mpr ⟨u, hu, .inr ⟨hk, ?_⟩⟩
  obtain ⟨v, -, ⟨-, rfl⟩ | ⟨-, hs⟩⟩ := hc
  · exact List.suffix_append _ _
  · exact (List.suffix_append _ _).trans hs

/-- The brief's check: a delegation covers its whole region, so deleting the child allocation
changes nothing `Covers` can state. -/
theorem covers_drop_child (s r : List Nat) :
    Covers [{ ident := [1], path := [0], kind := .delegate (.param "k") },
            { ident := [1, 0], path := [0, 0], kind := .alloc }] s r ↔
    Covers [{ ident := [1], path := [0], kind := .delegate (.param "k") }] s r := by
  constructor
  · rintro ⟨w, hw, hc⟩
    refine ⟨_, List.mem_singleton_self _, .inr ⟨nofun, ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rcases hc with ⟨h, -⟩ | ⟨-, h⟩
      · cases h
      · exact h
    · rcases hc with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact List.suffix_append [0] ([0] ++ s) |>.trans (by simp)
      · exact absurd rfl h
  · rintro ⟨w, hw, hc⟩
    simp only [List.mem_singleton] at hw; subst hw
    exact ⟨_, List.mem_cons_self, hc⟩


/-! ### V16.2: an allocation traced through instantiation (F2) -/

/-- Where an image's path comes from (brief T2): a named callee's paths are **rebased** by the
call (`v.path ++ u.path`); a closure's paths are **captured**, already in the caller's coordinates. -/
inductive PathKind where
  | rebased
  | captured
  deriving DecidableEq, Repr

/-- A named callee's delegation to itself, renamed to the callee (as `instUse` does). -/
def renameSelf (f : String) (k : UseKind) : UseKind := if k = .delegate .self then .delegate (.fn f) else k

/-- A named callee's entry `v`, rebased by the delegation `u` to `f` (as `instUse` places it). -/
def rebase (f : String) (u v : Use) : Use :=
  { ident := u.ident ++ v.ident, path := v.path ++ u.path, kind := renameSelf f v.kind }

/-- One traced image: the delegation `via`, the callee's entry `src` (in the callee's
coordinates, or the closure's in the caller's), its image in the instantiation, and which path
kind applies. -/
structure Image where
  via : Use
  src : Use
  image : Use
  pathKind : PathKind
  deriving DecidableEq, Repr

/-- The images an entry's callee must leave in an instantiation: every entry of a named callee's
summary, rebased, its delegation to itself renamed; every entry of a closure's summary, under the
delegation's identity, at its captured path. An allocation or a delegation to the level itself
has none. -/
def images (env : SumEnv) (u : Use) : List Image :=
  match u.kind with
  | .delegate (.fn f) =>
    match env.find? (·.1 == .fn f) with
    | some (_, cs) => cs.map fun v => ⟨u, v, rebase f u v, .rebased⟩
    | none => []
  | .delegate (.param k) =>
    match env.find? (·.1 == .param k) with
    | some (_, cs) => cs.map fun v => ⟨u, v, { v with ident := u.ident ++ v.ident }, .captured⟩
    | none => []
  | _ => []

/-- The owner record of a use of an instantiated summary in its canonical table: the use's own
entry (owner, region `path ++ s`) when it owns its region; otherwise the owner of the root it uses,
listed in `rootUses` (a use folded onto its anchor's root, brief T1). -/
def ownerOK (flat : Summary) (s : List Nat) (w : Use) : Bool :=
  let c := canon flat
  if owns c w then (instTableOf flat s).contains (ownEntry c s w)
  else (rootUses c).contains (pOwner c w, w)

/-- **The precise check (T1)**: every image of every entry of the summary is in the claimed
instantiation, with its owner record in the table. -/
def traceCheck (env : SumEnv) (sum flat : Summary) (s : List Nat) : Bool :=
  sum.all fun u => (images env u).all fun im => flat.contains im.image && ownerOK flat s im.image

/-- Every use of an instantiated summary has its owner record. -/
theorem ownerOK_of_mem {flat : Summary} {w : Use} (hw : w ∈ flat) (s : List Nat) :
    ownerOK flat s w = true := by
  have hc : w ∈ canon flat := mem_canon.mpr hw
  unfold ownerOK
  simp only
  split
  · rename_i ho
    unfold instTableOf ownTable
    simp only [List.contains_iff_mem, List.mem_cons, List.mem_map, List.mem_filter]
    exact .inr ⟨w, ⟨hc, ho⟩, rfl⟩
  · rename_i ho
    unfold rootUses
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter]
    exact ⟨w, ⟨hc, by simpa using ho⟩, rfl⟩

/-- Every image of an entry is in a successful instantiation. -/
theorem images_mem {env : SumEnv} {sum flat : Summary} (h : instantiate env sum = .ok flat)
    {u : Use} (hu : u ∈ sum) {im : Image} (him : im ∈ images env u) : im.image ∈ flat := by
  obtain ⟨part, hpart, hsub⟩ := instantiate_parts h u hu
  apply hsub
  unfold images at him
  unfold instUse at hpart
  split at him
  · rename_i f hk
    rw [hk] at hpart
    simp only at hpart
    split at him
    · rename_i cs hf
      rw [hf] at hpart
      simp only at hpart
      split at hpart
      · cases hpart
      · cases hpart
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp him
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
    · cases him
  · rename_i k hk
    rw [hk] at hpart
    simp only at hpart
    split at him
    · rename_i cs hf
      rw [hf] at hpart
      simp only at hpart
      split at hpart
      · cases hpart
      · split at hpart
        · cases hpart
        · cases hpart
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp him
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
    · cases him
  · cases him

/-- **The precise check holds of every successful instantiation**, at every supply. -/
theorem traceCheck_of_instantiate {env : SumEnv} {sum flat : Summary}
    (h : instantiate env sum = .ok flat) (s : List Nat) : traceCheck env sum flat s = true := by
  unfold traceCheck
  rw [List.all_eq_true]
  intro u hu
  rw [List.all_eq_true]
  intro im him
  have hm := images_mem h hu him
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨hm, ownerOK_of_mem hm s⟩

theorem find_env_fn {b : Bindings} {f : String} {cs : VSum} (hn : (b.fns.map (·.1)).Nodup)
    (hc : (f, cs) ∈ b.fns) :
    b.env.find? (·.1 == .fn f) = some (.fn f, cs.val) := by
  unfold Bindings.env envOf
  rw [List.find?_append]
  suffices hk : ∀ (l : List (String × VSum)), (l.map (·.1)).Nodup → (f, cs) ∈ l →
      List.find? (fun x => x.1 == Callee.fn f)
        (List.map (fun x => (Callee.fn x.1, x.2)) (List.map (fun x => (x.1, x.2.val)) l)) =
        some (.fn f, cs.val) by
    rw [hk b.fns hn hc]; rfl
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons y r ih =>
    intro hn' hm
    rw [List.map_cons, List.nodup_cons] at hn'
    simp only [List.map_cons, List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have hy : y.1 ≠ f := fun he => hn'.1 (he ▸ List.mem_map_of_mem (f := (·.1)) hm)
      have : (Callee.fn y.1 == Callee.fn f) = false := by simp [hy]
      simp only [this]
      exact ih hn'.2 hm

/-- **F2 (V16.2): the precise trace, for `instantiateV`.** For every entry `u` of the summary and
every supply `s`:

* a delegation to a named callee `f` has one binding, and every entry `v` of its validated summary
  has its **rebased** image in the result (identity `u.ident ++ v.ident`, path `v.path ++ u.path`,
  kind with the callee's delegation to itself renamed to `f`);
* a delegation to a higher-order parameter `k` has one closure, and every entry `v` of the
  closure's summary (in the caller's coordinates: its **captured** paths) has its image under the
  delegation's identity;

and every image has its owner in the canonical table: its own entry when it owns its region, else
its anchor's owner in `rootUses` (a folded root use, `ownerOK`). Unlike `covers_instantiate`, this
fails when one child is deleted under an intact delegation (test T1). -/
theorem instantiateV_trace {b : Bindings} {sum out : Summary} (h : instantiateV b sum = .ok out)
    {u : Use} (hu : u ∈ sum) (s : List Nat) :
    (∀ f, u.kind = .delegate (.fn f) → ∃ cs, (f, cs) ∈ b.fns ∧ (∀ cs', (f, cs') ∈ b.fns → cs' = cs) ∧
      ∀ v ∈ cs.val,
        rebase f u v ∈ out ∧ ownerOK out s (rebase f u v) = true) ∧
    (∀ k, u.kind = .delegate (.param k) → ∃ c, (k, c) ∈ b.params ∧ (∀ c', (k, c') ∈ b.params → c' = c) ∧
      ∀ v ∈ c.summary,
        let w : Use := { v with ident := u.ident ++ v.ident }
        w ∈ out ∧ ownerOK out s w = true) := by
  obtain ⟨hnf, hnp, -, hi⟩ := instantiateV_ok h
  refine ⟨fun f hk => ?_, fun k hk => ?_⟩
  · -- the binding exists: otherwise `instUse` refuses
    obtain ⟨part, hpart, -⟩ := instantiate_parts hi u hu
    have hfind : ∃ cs, (f, cs) ∈ b.fns := by
      unfold instUse at hpart
      rw [hk] at hpart
      simp only at hpart
      split at hpart
      · cases hpart
      · rename_i bnd cs' hf
        have hmem := List.mem_of_find?_eq_some hf
        have hkey : bnd = Callee.fn f := by simpa using List.find?_some hf
        unfold Bindings.env envOf at hmem
        rcases List.mem_append.mp hmem with hm | hm
        · obtain ⟨⟨f', c⟩, hx, hbe⟩ := List.mem_map.mp hm
          obtain ⟨⟨f'', c'⟩, hc, hce⟩ := List.mem_map.mp hx
          simp only [Prod.mk.injEq] at hce hbe
          obtain ⟨rfl, rfl⟩ := hce
          rw [← hbe.1] at hkey
          simp only [Callee.fn.injEq] at hkey
          subst hkey
          exact ⟨c', hc⟩
        · obtain ⟨x, -, hx⟩ := List.mem_map.mp hm
          simp only [Prod.mk.injEq] at hx
          rw [← hx.1] at hkey
          cases hkey
    obtain ⟨cs, hc⟩ := hfind
    refine ⟨cs, hc, fun cs' hc' => (unique_binding hnf hc hc').symm, fun v hv => ?_⟩
    have him : (⟨u, v, rebase f u v, .rebased⟩ : Image) ∈ images b.env u := by
      unfold images
      rw [hk]
      simp only
      rw [find_env_fn hnf hc]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    have hm := images_mem hi hu him
    exact ⟨hm, ownerOK_of_mem hm s⟩
  · obtain ⟨c, hc, huniq, -, -⟩ := instantiateV_sound h hu hk
    refine ⟨c, hc, huniq, fun v hv => ?_⟩
    have him : (⟨u, v, { v with ident := u.ident ++ v.ident }, .captured⟩ : Image) ∈ images b.env u := by
      unfold images
      rw [hk]
      simp only
      rw [find_env_param hnp hc]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    have hm := images_mem hi hu him
    exact ⟨hm, ownerOK_of_mem hm s⟩

/-! ### A rebased closure is a named callee (Fable's ruling on V16, Q1)

The lifter's closures take one supply per application (D27): applying one at `site n s` hands it a
fresh region `[n]`, as a call of a named function does. So a closure the lifter builds is bound
like a named callee: `bindRebased` turns each delegation to a rebased parameter `k` into a
delegation to the function `"λ" ++ k`, bound to the closure's body summary, and `instantiateR` is
V15's `instantiateV` of the result. `Closure`, `Bindings`, `instUse` and `instantiateV` are
unchanged; `Closure.capture` stays for a closure that captures a sub-supply of the caller (a
hand-written level such as `hoLevel`). -/

/-- The function name a rebased parameter is bound under. -/
def rebasedName (k : String) : String := "λ" ++ k

/-- The pre-pass on one use. -/
def rebaseUse (rb : List (String × VSum)) (u : Use) : Use :=
  match u.kind with
  | .delegate (.param k) => if rb.any (·.1 == k) then { u with kind := .delegate (.fn (rebasedName k)) } else u
  | _ => u

/-- **The pre-pass**: delegations to the parameters of `rb` become delegations to their rebased
names, bound to the closures' body summaries beside the named callees. -/
def bindRebased (rb : List (String × VSum)) (b : Bindings) (sum : Summary) : Bindings × Summary :=
  ({ b with fns := b.fns ++ rb.map fun (k, c) => (rebasedName k, c) }, sum.map (rebaseUse rb))

/-- **Instantiation with rebased closures**: the pre-pass, then `instantiateV`. -/
def instantiateR (rb : List (String × VSum)) (b : Bindings) (sum : Summary) : Except String Summary :=
  let (b', sum') := bindRebased rb b sum
  instantiateV b' sum'

theorem bindRebased_snd (rb : List (String × VSum)) (b : Bindings) (sum : Summary) :
    (bindRebased rb b sum).2 = sum.map (rebaseUse rb) := rfl

theorem rebaseUse_path (rb : List (String × VSum)) (u : Use) :
    (rebaseUse rb u).path = u.path ∧ ((rebaseUse rb u).kind = .alloc ↔ u.kind = .alloc) := by
  unfold rebaseUse
  split
  · rename_i k hk
    split
    · exact ⟨rfl, by simp [hk]⟩
    · exact ⟨rfl, Iff.rfl⟩
  · exact ⟨rfl, Iff.rfl⟩

/-- A summary and its image under a map that keeps each use's subregion and whether it allocates
cover the same sites. -/
theorem covers_map {g : Use → Use} (hg : ∀ u, (g u).path = u.path ∧ ((g u).kind = .alloc ↔ u.kind = .alloc))
    (sum : Summary) (s r : List Nat) : Covers (sum.map g) s r ↔ Covers sum s r := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hp, hk⟩ := hg u
    refine ⟨u, hu, ?_⟩
    rcases h with ⟨ha, hr⟩ | ⟨ha, hr⟩
    · exact .inl ⟨hk.mp ha, by rw [hr, hp]⟩
    · exact .inr ⟨fun h' => ha (hk.mpr h'), by rw [← hp]; exact hr⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨hp, hk⟩ := hg u
    refine ⟨g u, List.mem_map_of_mem hu, ?_⟩
    rcases h with ⟨ha, hr⟩ | ⟨ha, hr⟩
    · exact .inl ⟨hk.mpr ha, by rw [hr, hp]⟩
    · exact .inr ⟨fun h' => ha (hk.mp h'), by rw [hp]; exact hr⟩

theorem covers_bindRebased (rb : List (String × VSum)) (b : Bindings) (sum : Summary) (s r : List Nat) :
    Covers (bindRebased rb b sum).2 s r ↔ Covers sum s r := by
  rw [bindRebased_snd]; exact covers_map (rebaseUse_path rb) sum s r

/-- **F1 for `instantiateR`** (Fable's ruling, Q4): coarse, as for `instantiate`. -/
theorem covers_instantiateR {rb : List (String × VSum)} {b : Bindings} {sum out : Summary}
    (h : instantiateR rb b sum = .ok out) (s r : List Nat) : Covers out s r ↔ Covers sum s r := by
  unfold instantiateR at h
  obtain ⟨-, -, -, hi⟩ := instantiateV_ok h
  rw [covers_instantiate hi s r]; exact covers_map (rebaseUse_path rb) sum s r

/-! ### Comparison up to identities (T4a) and ownership up to renaming (F4) -/

/-- Two summaries list the same uses (subregion and kind), whatever their identities and order:
the emission (`#logic_summary`) and the walker number occurrences differently. **Multiset-only**
(step V17.1): identities are erased, so the prefix relation between identities, repeated references
and origins are not compared; `SameHistory` compares those (`sameUses_of_sameHistory`, and the
converse on flat records, `sameHistory_of_sameUses`; `V10Tests.v17_t1` is a pair this accepts and that
refuses). -/
def sameUses (a b : Summary) : Bool :=
  (a.map fun u => (u.path, u.kind)).isPerm (b.map fun u => (u.path, u.kind))

/-- The ownership relation of a table, without owner numbers: each entry's region with its
parent's region (`none` for a root). -/
def ownRel (es : List Entry) : List (List Nat × Option (List Nat)) :=
  es.map fun e => (e.suffix, e.parent.bind fun p => (es.find? (·.owner == p)).map (·.suffix))

/-! ### A closure description against the closure (T4b, Fable's ruling Q2) -/

/-- **Semantic conformance** of a closure (on reference terms) to a body description, at the
closure's own supply: every site it exposes, at every supply and argument, is mentioned by the
argument or accounted for by the description at that supply. One direction only: a description
that covers more also conforms (so a swap is a test only between descriptions that each fail to
cover the other's site). -/
def ConformsRef (c : List Nat → KicsLean.N.L → KicsLean.N.L) (desc : Summary) : Prop :=
  ∀ (t : List Nat) (x : KicsLean.N.L) {j : ID} {bs : List Nat},
    Exposes (c t x) j bs → Mentions x (rootOf j) ∨ Covers desc t (rootOf j)


/-! ## Step V17: what identifies a use (doc/TASK-V17.md)

Three claims about a summary are kept apart (R1), each with its own check and name; none is used
as evidence for another:

* **equal outputs**: two constructions compute the same terms (`mutConst_eq_addTwo` in
  `V10Tests` holds of two constructions with different histories);
* **inclusion of exposed sites**: every site a construction exposes is covered by the summary
  (`Covers`, `ConformsRef`, both allowing overcoverage);
* **exact construction history**: two summaries list the same uses with the same identity
  structure, up to a consistent renaming of identities (`SameHistory`, this section).

`sameUses` is the coarse comparison: a multiset of subregions and kinds, identities erased. -/

/-- `List.perm_cons_erase` without `Classical.choice` (the core lemma depends on it). -/
theorem perm_cons_erase_nc {α : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {l : List α}, a ∈ l → l.Perm (a :: l.erase a)
  | [], h => by cases h
  | b :: t, h => by
    unfold List.erase
    cases hb : b == a with
    | true => rw [eq_of_beq hb]
    | false =>
      have hne : b ≠ a := fun e => by rw [e, beq_self_eq_true] at hb; cases hb
      have ht : a ∈ t := (List.mem_cons.mp h).resolve_left (Ne.symm hne)
      exact ((perm_cons_erase_nc ht).cons b).trans (.swap a b _)
/-- `List.isPerm_iff`, one direction, without `Classical.choice`. -/
theorem isPerm_sound {α : Type} [BEq α] [LawfulBEq α] : ∀ {l₁ l₂ : List α}, l₁.isPerm l₂ = true → l₁.Perm l₂
  | [], l₂, h => by
    cases l₂ with
    | nil => exact .nil
    | cons _ _ => simp [List.isPerm] at h
  | a :: l₁, l₂, h => by
    simp only [List.isPerm, Bool.and_eq_true] at h
    have ha : a ∈ l₂ := List.contains_iff_mem.mp h.1
    exact ((isPerm_sound h.2).cons a).trans (perm_cons_erase_nc ha).symm
theorem isPerm_complete {α : Type} [BEq α] [LawfulBEq α] : ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.isPerm l₂ = true
  | [], l₂, h => by rw [← List.Perm.nil_eq h]; rfl
  | a :: l₁, l₂, h => by
    have ha : a ∈ l₂ := h.mem_iff.mp List.mem_cons_self
    simp only [List.isPerm, Bool.and_eq_true]
    exact ⟨List.contains_iff_mem.mpr ha, isPerm_complete ((h.trans (perm_cons_erase_nc ha)).cons_inv)⟩
theorem isPerm_iff_nc {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} : l₁.isPerm l₂ = true ↔ l₁.Perm l₂ :=
  ⟨isPerm_sound, isPerm_complete⟩

/-! ### V17.1: comparison up to a consistent renaming (R2, R3, L1) -/

/-- The originating binding of each identity (`u.origins`, step V16.5). -/
abbrev Origins := List (List Nat × String)

/-- A use with its identity renamed. -/
def renameUse (ρ : List Nat → List Nat) (u : Use) : Use := { u with ident := ρ u.ident }

/-- An origin with its identity renamed. -/
def renameOrigin (ρ : List Nat → List Nat) (o : List Nat × String) : List Nat × String := (ρ o.1, o.2)

/-- **A consistent renaming (R2).** `ρ` maps the record `(a, oa)` onto `(b, ob)`: it is injective
on `a`'s identities (so repeated references to one identity, and only those, stay repeated); it
preserves and reflects the prefix relation between identities (a callee's entries stay under
their delegation); every origin names an identity of `a`; and renaming gives `b` and `ob` up to
order, with subregions and kinds unchanged. -/
structure Renames (ρ : List Nat → List Nat) (a : Summary) (oa : Origins) (b : Summary) (ob : Origins) :
    Prop where
  inj : ∀ u ∈ a, ∀ v ∈ a, ρ u.ident = ρ v.ident → u.ident = v.ident
  prefixes : ∀ u ∈ a, ∀ v ∈ a, (u.ident <+: v.ident ↔ ρ u.ident <+: ρ v.ident)
  originsIn : ∀ o ∈ oa, ∃ u ∈ a, u.ident = o.1
  uses : (a.map (renameUse ρ)).Perm b
  origins : (oa.map (renameOrigin ρ)).Perm ob

/-- **Same construction history (R2)**: some consistent renaming maps one record onto the other. -/
def SameHistory (a : Summary) (oa : Origins) (b : Summary) (ob : Origins) : Prop :=
  ∃ ρ, Renames ρ a oa b ob

/-- A record whose origins name identities of its summary. -/
def OriginsIn (a : Summary) (oa : Origins) : Prop := ∀ o ∈ oa, ∃ u ∈ a, u.ident = o.1

theorem renameUse_id (u : Use) : renameUse id u = u := rfl

theorem renameUse_comp (ρ σ : List Nat → List Nat) (u : Use) :
    renameUse σ (renameUse ρ u) = renameUse (σ ∘ ρ) u := rfl

theorem renameOrigin_comp (ρ σ : List Nat → List Nat) (o : List Nat × String) :
    renameOrigin σ (renameOrigin ρ o) = renameOrigin (σ ∘ ρ) o := rfl

/-- Repeated references are preserved and reflected: two uses share an identity exactly when
their images do. -/
theorem Renames.ident_eq_iff {ρ : List Nat → List Nat} {a b : Summary} {oa ob : Origins}
    (h : Renames ρ a oa b ob) {u v : Use} (hu : u ∈ a) (hv : v ∈ a) :
    u.ident = v.ident ↔ ρ u.ident = ρ v.ident :=
  ⟨fun e => by rw [e], h.inj u hu v hv⟩

/-- Every use of the target is the image of a use of the source. -/
theorem Renames.mem_target {ρ : List Nat → List Nat} {a b : Summary} {oa ob : Origins}
    (h : Renames ρ a oa b ob) {w : Use} (hw : w ∈ b) : ∃ u ∈ a, w = renameUse ρ u := by
  obtain ⟨u, hu, e⟩ := List.mem_map.mp (h.uses.mem_iff.mpr hw)
  exact ⟨u, hu, e.symm⟩

theorem sameHistory_refl {a : Summary} {oa : Origins} (h : OriginsIn a oa) : SameHistory a oa a oa :=
  ⟨id, { inj := fun _ _ _ _ e => e, prefixes := fun _ _ _ _ => Iff.rfl, originsIn := h,
         uses := by
           have : a.map (renameUse id) = a := by
             conv => rhs; rw [← List.map_id a]
             rfl
           rw [this],
         origins := by
           have : oa.map (renameOrigin id) = oa := by
             conv => rhs; rw [← List.map_id oa]
             rfl
           rw [this] }⟩

/-- The inverse of a renaming on the identities of `a`: the identity of the first use of `a` that
`ρ` sends to `y`. -/
def invOn (a : Summary) (ρ : List Nat → List Nat) (y : List Nat) : List Nat :=
  match a.find? (fun u => ρ u.ident == y) with
  | some u => u.ident
  | none => y

theorem invOn_left {ρ : List Nat → List Nat} {a : Summary}
    (hinj : ∀ u ∈ a, ∀ v ∈ a, ρ u.ident = ρ v.ident → u.ident = v.ident) {u : Use} (hu : u ∈ a) :
    invOn a ρ (ρ u.ident) = u.ident := by
  unfold invOn
  split
  · rename_i w hw
    have hwm := List.mem_of_find?_eq_some hw
    have hwp := List.find?_some hw
    exact hinj w hwm u hu (eq_of_beq hwp)
  · rename_i hn
    exact absurd (beq_iff_eq.mpr rfl) (List.find?_eq_none.mp hn u hu)

theorem sameHistory_symm {a b : Summary} {oa ob : Origins} :
    SameHistory a oa b ob → SameHistory b ob a oa := by
  rintro ⟨ρ, h⟩
  have hl := fun {u} (hu : u ∈ a) => invOn_left h.inj hu
  refine ⟨invOn a ρ, { inj := ?_, prefixes := ?_, originsIn := ?_, uses := ?_, origins := ?_ }⟩
  · intro u' hu' v' hv' e
    obtain ⟨u, hu, rfl⟩ := h.mem_target hu'
    obtain ⟨v, hv, rfl⟩ := h.mem_target hv'
    simp only [renameUse] at e ⊢
    rw [hl hu, hl hv] at e
    rw [e]
  · intro u' hu' v' hv'
    obtain ⟨u, hu, rfl⟩ := h.mem_target hu'
    obtain ⟨v, hv, rfl⟩ := h.mem_target hv'
    simp only [renameUse]
    rw [hl hu, hl hv]
    exact (h.prefixes u hu v hv).symm
  · intro o' ho'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (h.origins.mem_iff.mpr ho')
    obtain ⟨u, hu, e⟩ := h.originsIn o ho
    exact ⟨renameUse ρ u, h.uses.mem_iff.mp (List.mem_map_of_mem hu), by simp [renameUse, renameOrigin, e]⟩
  · have hm := h.uses.map (renameUse (invOn a ρ))
    rw [List.map_map] at hm
    have : a.map (renameUse (invOn a ρ) ∘ renameUse ρ) = a := by
      conv => rhs; rw [← List.map_id a]
      refine List.map_congr_left fun u hu => ?_
      show renameUse (invOn a ρ) (renameUse ρ u) = u
      simp only [renameUse, hl hu]
    rw [this] at hm
    exact hm.symm
  · have hm := h.origins.map (renameOrigin (invOn a ρ))
    rw [List.map_map] at hm
    have : oa.map (renameOrigin (invOn a ρ) ∘ renameOrigin ρ) = oa := by
      conv => rhs; rw [← List.map_id oa]
      refine List.map_congr_left fun o ho => ?_
      obtain ⟨u, hu, e⟩ := h.originsIn o ho
      show renameOrigin (invOn a ρ) (renameOrigin ρ o) = o
      show (invOn a ρ (ρ o.1), o.2) = o
      rw [← e, hl hu, e]
    rw [this] at hm
    exact hm.symm

theorem sameHistory_trans {a b c : Summary} {oa ob oc : Origins} :
    SameHistory a oa b ob → SameHistory b ob c oc → SameHistory a oa c oc := by
  rintro ⟨ρ, h₁⟩ ⟨σ, h₂⟩
  have hb : ∀ {u}, u ∈ a → renameUse ρ u ∈ b := fun hu => h₁.uses.mem_iff.mp (List.mem_map_of_mem hu)
  refine ⟨σ ∘ ρ, { inj := ?_, prefixes := ?_, originsIn := h₁.originsIn, uses := ?_, origins := ?_ }⟩
  · intro u hu v hv e
    exact h₁.inj u hu v hv (h₂.inj _ (hb hu) _ (hb hv) e)
  · intro u hu v hv
    exact (h₁.prefixes u hu v hv).trans (h₂.prefixes _ (hb hu) _ (hb hv))
  · have := (h₁.uses.map (renameUse σ)).trans h₂.uses
    rwa [List.map_map] at this
  · have := (h₁.origins.map (renameOrigin σ)).trans h₂.origins
    rwa [List.map_map] at this

/-- The subregion and kind of a use: what `sameUses` compares. -/
def pathKind (u : Use) : List Nat × UseKind := (u.path, u.kind)

theorem sameUses_iff {a b : Summary} : sameUses a b = true ↔ (a.map pathKind).Perm (b.map pathKind) :=
  isPerm_iff_nc

/-- **L1: same history implies the coarse comparison.** -/
theorem sameUses_of_sameHistory {a b : Summary} {oa ob : Origins} (h : SameHistory a oa b ob) :
    sameUses a b = true := by
  obtain ⟨ρ, h⟩ := h
  rw [sameUses_iff]
  have := h.uses.map pathKind
  rwa [List.map_map] at this

/-! #### The converse for flat records of fresh identities (R3) -/

/-- **Flat (R3's premise)**: every use has an identity of its own, and no identity extends
another: a flat list of fresh, independent identities. -/
def Flat (a : Summary) : Prop :=
  (a.map Use.ident).Nodup ∧ ∀ u ∈ a, ∀ v ∈ a, u.ident <+: v.ident → u.ident = v.ident

/-- `Flat`, decided. -/
def flatB (a : Summary) : Bool :=
  decide (a.map Use.ident).Nodup && a.all fun u => a.all fun v => !u.ident.isPrefixOf v.ident || u.ident == v.ident

theorem flat_of_flatB {a : Summary} (h : flatB a = true) : Flat a := by
  simp only [flatB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨h.1, fun u hu v hv hp => ?_⟩
  rcases h.2 u hu v hv with h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr hp] at h'; cases h'
  · exact h'

/-- `OriginsIn`, decided. -/
def originsInB (a : Summary) (oa : Origins) : Bool := oa.all fun o => a.any (·.ident == o.1)

theorem originsIn_of_originsInB {a : Summary} {oa : Origins} (h : originsInB a oa = true) : OriginsIn a oa := by
  intro o ho
  obtain ⟨u, hu, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h o ho)
  exact ⟨u, hu, by simpa using e⟩

theorem exists_perm_of_map_perm {α β : Type} {f : α → β} :
    ∀ {m n : List β}, m.Perm n → ∀ {l : List α}, l.map f = m → ∃ l' : List α, l'.Perm l ∧ l'.map f = n := by
  intro m n h
  induction h with
  | nil => intro l hl; exact ⟨l, .refl _, hl⟩
  | cons x _ ih =>
    intro l hl
    match l, hl with
    | a :: l₀, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨l', hp, he⟩ := ih hl.2
      exact ⟨a :: l', hp.cons a, by simp [he, hl.1]⟩
  | swap x y l₁ =>
    intro l hl
    match l, hl with
    | a :: b :: l₀, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      exact ⟨b :: a :: l₀, .swap a b l₀, by simp [hl.1, hl.2.1, hl.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    intro l hl
    obtain ⟨l₁, hp₁, he₁⟩ := ih₁ hl
    obtain ⟨l₂, hp₂, he₂⟩ := ih₂ he₁
    exact ⟨l₂, hp₂.trans hp₁, he₂⟩

theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hn, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hy') hn.1
    · exact absurd (e.symm ▸ List.mem_map_of_mem hx') hn.1
    · exact inj_of_nodup_map hn.2 hx' hy' e

/-- The renaming that reads identities off two aligned lists. -/
def zipRen (a b : Summary) (x : List Nat) : List Nat :=
  (((a.map Use.ident).zip (b.map Use.ident)).lookup x).getD x

theorem zipRen_aligned : ∀ {a b : Summary}, (a.map Use.ident).Nodup → a.map pathKind = b.map pathKind →
    a.map (renameUse (zipRen a b)) = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | u :: as, v :: bs, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.cons.injEq] at h
    have hpk : u.path = v.path ∧ u.kind = v.kind := by
      have := h.1; simp only [pathKind, Prod.mk.injEq] at this; exact this
    have hrest : as.map (renameUse (zipRen (u :: as) (v :: bs))) = as.map (renameUse (zipRen as bs)) := by
      refine List.map_congr_left fun w hw => ?_
      have hne : (w.ident == u.ident) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; exact hn.1 (e ▸ List.mem_map_of_mem hw)
      simp only [renameUse, zipRen, List.map_cons, List.zip_cons_cons, List.lookup, hne]
    rw [List.map_cons, hrest, zipRen_aligned hn.2 h.2]
    have : renameUse (zipRen (u :: as) (v :: bs)) u = v := by
      cases u; cases v
      simp only [renameUse, zipRen, List.map_cons, List.zip_cons_cons, List.lookup, beq_iff_eq.mpr rfl,
        Option.getD_some, Use.mk.injEq]
      exact ⟨trivial, hpk.1, hpk.2⟩
    rw [this]

/-- **L1, R3's converse**: on flat records with no origins, the multiset comparison is enough. -/
theorem sameHistory_of_sameUses {a b : Summary} (ha : Flat a) (hb : Flat b) (h : sameUses a b = true) :
    SameHistory a [] b [] := by
  rw [sameUses_iff] at h
  obtain ⟨a', hp, he⟩ := exists_perm_of_map_perm h rfl
  have hn' : (a'.map Use.ident).Nodup := ((hp.map Use.ident).nodup_iff).mpr ha.1
  have hal := zipRen_aligned hn' he
  let ρ := zipRen a' b
  have huses : (a.map (renameUse ρ)).Perm b := hal ▸ (hp.symm.map _)
  have hbm : ∀ {u}, u ∈ a → renameUse ρ u ∈ b := fun hu => huses.mem_iff.mp (List.mem_map_of_mem hu)
  have hinj : ∀ u ∈ a, ∀ v ∈ a, ρ u.ident = ρ v.ident → u.ident = v.ident := by
    intro u hu v hv e
    have hbn : ((a'.map (renameUse ρ)).map Use.ident).Nodup := by rw [hal]; exact hb.1
    rw [List.map_map] at hbn
    have := inj_of_nodup_map hbn (hp.mem_iff.mpr hu) (hp.mem_iff.mpr hv) e
    rw [this]
  refine ⟨ρ, { inj := hinj, prefixes := ?_, originsIn := by simp, uses := huses, origins := by simp }⟩
  intro u hu v hv
  constructor
  · intro hpre
    rw [ha.2 u hu v hv hpre]; exact List.prefix_refl _
  · intro hpre
    have := hb.2 _ (hbm hu) _ (hbm hv) hpre
    rw [hinj u hu v hv this]; exact List.prefix_refl _

/-! #### A checker: candidate renamings, each verified -/

/-- A finite renaming, applied: identities not listed are kept. -/
def applyRen (P : List (List Nat × List Nat)) (x : List Nat) : List Nat := (P.lookup x).getD x

/-- **The verifier**: the finite renaming `P` is a consistent renaming of `(a, oa)` onto `(b, ob)`. -/
def renamesB (P : List (List Nat × List Nat)) (a : Summary) (oa : Origins) (b : Summary) (ob : Origins) :
    Bool :=
  a.all (fun u => a.all fun v => !(applyRen P u.ident == applyRen P v.ident) || u.ident == v.ident) &&
  a.all (fun u => a.all fun v =>
    u.ident.isPrefixOf v.ident == (applyRen P u.ident).isPrefixOf (applyRen P v.ident)) &&
  oa.all (fun o => a.any (·.ident == o.1)) &&
  (a.map (renameUse (applyRen P))).isPerm b &&
  (oa.map (renameOrigin (applyRen P))).isPerm ob

theorem renamesB_sound {P : List (List Nat × List Nat)} {a b : Summary} {oa ob : Origins}
    (h : renamesB P a oa b ob = true) : Renames (applyRen P) a oa b ob := by
  simp only [renamesB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, isPerm_iff_nc] at h
  obtain ⟨⟨⟨⟨hi, hp⟩, ho⟩, hu⟩, hor⟩ := h
  refine { inj := fun u hu v hv e => ?_, prefixes := fun u hu v hv => ?_, originsIn := ho,
           uses := hu, origins := hor }
  · rcases hi u hu v hv with h | h
    · exact absurd e h
    · exact h
  · have := hp u hu v hv
    rw [← List.isPrefixOf_iff_prefix, ← List.isPrefixOf_iff_prefix, this]

/-- Whether `x ↦ y` can be added to `P` and keep it one to one. -/
def consistentRen (P : List (List Nat × List Nat)) (x y : List Nat) : Bool :=
  match P.lookup x with
  | some y' => y' == y
  | none => !(P.any (·.2 == y))

/-- **Candidates**: every way of matching the uses of the first list one to one with uses of the
second of the same subregion and kind, keeping the identity map one to one. -/
def renCandidates (P : List (List Nat × List Nat)) : Summary → Summary → List (List (List Nat × List Nat))
  | [], [] => [P]
  | [], _ :: _ => []
  | u :: as, bs =>
    (bs.filter fun v => v.path == u.path && v.kind == u.kind && consistentRen P u.ident v.ident).flatMap
      fun v => renCandidates (if (P.lookup u.ident).isSome then P else (u.ident, v.ident) :: P) as (bs.erase v)

/-- **R2's check**: some candidate renaming passes the verifier. Sound (`historyCheck_sound`); a
refusal is a refusal of the search, and where it matters the absence of any renaming is a
theorem (`not_sameHistory_of_nested`, `V10Tests.v17_t1`). -/
def historyCheck (a : Summary) (oa : Origins) (b : Summary) (ob : Origins) : Bool :=
  (renCandidates [] a b).any fun P => renamesB P a oa b ob

theorem historyCheck_sound {a b : Summary} {oa ob : Origins} (h : historyCheck a oa b ob = true) :
    SameHistory a oa b ob := by
  obtain ⟨P, -, hP⟩ := List.any_eq_true.mp h
  exact ⟨applyRen P, renamesB_sound hP⟩

/-- **A nested pair against a flat record.** If one identity of `a` properly extends another and
`b` is flat, no consistent renaming maps `a` onto `b`, whatever `sameUses` says (T1, T5). -/
theorem not_sameHistory_of_nested {a b : Summary} {oa ob : Origins} {u v : Use} (hu : u ∈ a) (hv : v ∈ a)
    (hp : u.ident <+: v.ident) (hne : u.ident ≠ v.ident) (hb : Flat b) : ¬ SameHistory a oa b ob := by
  rintro ⟨ρ, h⟩
  have mu := h.uses.mem_iff.mp (List.mem_map_of_mem (f := renameUse ρ) hu)
  have mv := h.uses.mem_iff.mp (List.mem_map_of_mem (f := renameUse ρ) hv)
  exact hne (h.inj u hu v hv (hb.2 _ mu _ mv ((h.prefixes u hu v hv).mp hp)))

/-! ### V17.2: reordering as a permutation (R4, L2) -/

/-- An owner renumbering of an entry: its owner and its parent renamed. -/
def renum (σ : Nat → Nat) (e : Entry) : Entry := { e with owner := σ e.owner, parent := e.parent.map σ }

/-- `find?` agrees on two permutations of a list in which at most one element satisfies the test. -/
theorem find?_perm_unique {α : Type} {p : α → Bool} {l l' : List α} (hp : l.Perm l')
    (hu : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y) : l.find? p = l'.find? p := by
  cases h : l.find? p with
  | none =>
    have hn := List.find?_eq_none.mp h
    exact (List.find?_eq_none.mpr fun x hx => hn x (hp.mem_iff.mpr hx)).symm
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    have hpx := List.find?_some h
    cases h' : l'.find? p with
    | none => exact absurd hpx (by simpa using List.find?_eq_none.mp h' x (hp.mem_iff.mp hx))
    | some y =>
      have hy := hp.mem_iff.mpr (List.mem_of_find?_eq_some h')
      rw [hu x hx y hy hpx (List.find?_some h')]

/-- Valid parent references (R4's premise): every parent an entry names is an owner of the table.
`ownRel` maps a failed lookup and a missing parent both to `none`, so without it a projected edge
can hide a dangling parent (test T4). -/
def ValidParents (es : List Entry) : Prop := ∀ e ∈ es, ∀ p, e.parent = some p → ∃ e' ∈ es, e'.owner = p

/-- With valid parents, the projection keeps whether an entry has a parent. -/
theorem ownRel_faithful {es : List Entry} (hv : ValidParents es) {e : Entry} (he : e ∈ es) :
    (e.suffix, e.parent.bind fun p => (es.find? (·.owner == p)).map (·.suffix)) ∈ ownRel es ∧
    ((e.parent.bind fun p => (es.find? (·.owner == p)).map (·.suffix)).isSome = e.parent.isSome) := by
  refine ⟨List.mem_map_of_mem he, ?_⟩
  cases hp : e.parent with
  | none => rfl
  | some p =>
    obtain ⟨e', he', ho⟩ := hv e he p hp
    cases hf : es.find? (·.owner == p) with
    | none => exact absurd (List.find?_eq_none.mp hf e' he') (by simp [ho])
    | some _ => simp [hf]

/-- **L2, for any table (R4)**: renumbering the owners of a table with distinct owners and valid
parents, injectively on its owners, and reordering the result leaves the ownership relation the
same up to order. -/
theorem ownRel_renumber {es es' : List Entry} {σ : Nat → Nat} (hn : (es.map (·.owner)).Nodup)
    (hv : ValidParents es) (hσ : ∀ e ∈ es, ∀ e' ∈ es, σ e.owner = σ e'.owner → e.owner = e'.owner)
    (hp : es'.Perm (es.map (renum σ))) : (ownRel es').Perm (ownRel es) := by
  have huniq : ∀ x ∈ es, ∀ y ∈ es, x.owner = y.owner → x = y := fun x hx y hy e =>
    inj_of_nodup_map hn hx hy e
  let L := es.map (renum σ)
  have hfind : ∀ q, es'.find? (·.owner == q) = L.find? (·.owner == q) := by
    intro q
    refine find?_perm_unique hp fun x hx y hy hpx hpy => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hx)
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hy)
    simp only [renum, beq_iff_eq] at hpx hpy
    rw [huniq x₀ hx₀ y₀ hy₀ (hσ x₀ hx₀ y₀ hy₀ (hpx.trans hpy.symm))]
  have h1 : ownRel es' = es'.map fun e => (e.suffix, e.parent.bind fun p => (L.find? (·.owner == p)).map (·.suffix)) := by
    unfold ownRel
    refine List.map_congr_left fun e _ => ?_
    simp only [hfind]
  have h2 : (L.map fun e => (e.suffix, e.parent.bind fun p => (L.find? (·.owner == p)).map (·.suffix))) = ownRel es := by
    unfold ownRel
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp, renum]
    congr 1
    cases hpe : e.parent with
    | none => rfl
    | some p =>
      obtain ⟨e', he', ho⟩ := hv e he p hpe
      have hf : es.find? (·.owner == p) = some e' := by
        cases hf : es.find? (·.owner == p) with
        | none => exact absurd (List.find?_eq_none.mp hf e' he') (by simp [ho])
        | some x =>
          rw [huniq x (List.mem_of_find?_eq_some hf) e' he' ((by simpa using List.find?_some hf : x.owner = p).trans ho.symm)]
      have hL : L.find? (·.owner == σ p) = some (renum σ e') := by
        cases hL : L.find? (·.owner == σ p) with
        | none =>
          exact absurd (List.find?_eq_none.mp hL (renum σ e') (List.mem_map_of_mem he')) (by simp [renum, ho])
        | some x =>
          obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hL)
          have hq : σ x₀.owner = σ e'.owner := by
            have := List.find?_some hL; simp only [renum, beq_iff_eq] at this; rw [this, ho]
          rw [huniq x₀ hx₀ e' he' (hσ x₀ hx₀ e' he' hq)]
      simp [hf, hL, renum]
  rw [h1, ← h2]
  exact hp.map _

/-! #### The table of a summary: a closed form, then reordering -/

/-- `pOwnerAux`, returning the owning delegation itself (`none`: the caller). -/
def pHolderAux (sum : Summary) : Nat → Use → Option Use
  | 0, _ => none
  | k + 1, u =>
    match anchor sum u with
    | none => none
    | some v => if owns sum v then some v else pHolderAux sum k v

theorem pOwnerAux_holder (sum : Summary) : ∀ (k : Nat) (u : Use),
    pOwnerAux sum k u = match pHolderAux sum k u with
      | none => 0
      | some w => pos sum w + 1
  | 0, _ => rfl
  | k + 1, u => by
    simp only [pOwnerAux, pHolderAux]
    cases anchor sum u with
    | none => rfl
    | some v =>
      simp only
      split
      · rfl
      · exact pOwnerAux_holder sum k _

theorem pHolderAux_mem (sum : Summary) : ∀ (k : Nat) (u : Use) {w : Use}, pHolderAux sum k u = some w →
    w ∈ sum ∧ owns sum w = true
  | 0, _, _, h => by cases h
  | k + 1, u, w, h => by
    simp only [pHolderAux] at h
    split at h
    · cases h
    · rename_i v hv
      split at h
      · cases h; exact ⟨(anchor_some hv).1, ‹_›⟩
      · exact pHolderAux_mem sum k v h

/-- The region the holder of a use received: the owning delegation's, or the caller's `s`. -/
def holderSuffix (sum : Summary) (s : List Nat) (u : Use) : List Nat :=
  match pHolderAux sum u.ident.length u with
  | none => s
  | some w => w.path ++ s

/-- The table's lookup of a holder's owner number finds the holder's region. -/
theorem find_pOwner (sum : Summary) (s : List Nat) (u : Use) :
    ((ownTable sum s).find? (·.owner == pOwner sum u)).map (·.suffix) = some (holderSuffix sum s u) := by
  unfold pOwner holderSuffix
  rw [pOwnerAux_holder]
  split
  · simp [ownTable, callerEntry]
  · rename_i w hw
    obtain ⟨hwm, hwo⟩ := pHolderAux_mem sum _ u hw
    simp only [ownTable, List.find?_cons, callerEntry]
    have hne : ((0 : Nat) == pos sum w + 1) = false := by simp
    rw [hne]
    simp only
    cases hf : ((sum.filter (owns sum)).map (ownEntry sum s)).find? (·.owner == pos sum w + 1) with
    | none =>
      have := List.find?_eq_none.mp hf (ownEntry sum s w)
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hwm, hwo⟩))
      simp [ownEntry] at this
    | some e =>
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      have hpos : pos sum w' = pos sum w := by
        have := List.find?_some hf; simpa [ownEntry] using this
      rw [pos_inj (List.mem_filter.mp hw').1 hwm hpos]
      rfl

/-- **The ownership relation of a summary's table, in closed form**: the caller's root, and for
each use that owns a region, that region with the region its holder received. No owner number
occurs. -/
theorem ownRel_ownTable (sum : Summary) (s : List Nat) :
    ownRel (ownTable sum s) =
      (s, none) :: (sum.filter (owns sum)).map fun v => (v.path ++ s, some (holderSuffix sum s v)) := by
  unfold ownRel
  conv => lhs; arg 2; unfold ownTable
  rw [List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp, ownEntry, Option.bind_some]
  rw [find_pOwner]

/-- **Folded root uses by region and identity**: each use at the very root its holder received,
with the region of the owner that records it (looked up in the table) and its identity. -/
def rootRel (es : List Entry) (ru : List (Nat × Use)) : List (Option (List Nat) × List Nat) :=
  ru.map fun (o, v) => ((es.find? (·.owner == o)).map (·.suffix), v.ident)

theorem rootRel_ownTable (sum : Summary) (s : List Nat) :
    rootRel (ownTable sum s) (rootUses sum) =
      (sum.filter fun v => !owns sum v).map fun v => (some (holderSuffix sum s v), v.ident) := by
  unfold rootRel rootUses
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp]
  rw [find_pOwner]

/-- Two containers of one use with identities of one length are one use. -/
theorem inside_unique {sum : Summary} (hok : AllOK sum) {u v w : Use} (hv : v ∈ sum) (hw : w ∈ sum)
    (hiv : inside u v = true) (hiw : inside u w = true) (hl : v.ident.length = w.ident.length) : v = w := by
  have pv := inside_prefix hiv
  have pw := inside_prefix hiw
  have : v.ident = w.ident := by
    rcases List.prefix_of_prefix_length_le pv pw (Nat.le_of_eq hl) with h
    exact h.eq_of_length hl
  exact pairOK_ident (hok v hv w hw) this

theorem innerOf_perm {l l' : List Use} (hp : l.Perm l')
    (hu : ∀ v ∈ l, ∀ w ∈ l, v.ident.length = w.ident.length → v = w) : innerOf l = innerOf l' := by
  cases h : innerOf l with
  | none =>
    have := innerOf_none h; subst this
    rw [← List.Perm.nil_eq hp]; rfl
  | some v =>
    obtain ⟨hv, hmax⟩ := innerOf_some h
    cases h' : innerOf l' with
    | none => have := innerOf_none h'; subst this; exact absurd (hp.mem_iff.mp hv) (by simp)
    | some w =>
      obtain ⟨hw, hmax'⟩ := innerOf_some h'
      have hw' := hp.mem_iff.mpr hw
      have := hu v hv w hw' (Nat.le_antisymm (hmax' v (hp.mem_iff.mp hv)) (hmax w hw'))
      rw [this]

theorem anchor_perm {sum sum' : Summary} (hok : AllOK sum) (hp : sum.Perm sum') (u : Use) :
    anchor sum u = anchor sum' u := by
  unfold anchor
  refine innerOf_perm (hp.filter _) fun v hv w hw hl => ?_
  rw [List.mem_filter] at hv hw
  exact inside_unique hok hv.1 hw.1 hv.2 hw.2 hl

theorem owns_perm {sum sum' : Summary} (hok : AllOK sum) (hp : sum.Perm sum') : owns sum = owns sum' := by
  funext u
  simp only [owns, anchorPath, anchor_perm hok hp u]

theorem pHolderAux_perm {sum sum' : Summary} (hok : AllOK sum) (hp : sum.Perm sum') :
    ∀ k u, pHolderAux sum k u = pHolderAux sum' k u
  | 0, _ => rfl
  | k + 1, u => by
    simp only [pHolderAux, anchor_perm hok hp u, owns_perm hok hp, pHolderAux_perm hok hp k]

theorem holderSuffix_perm {sum sum' : Summary} (hok : AllOK sum) (hp : sum.Perm sum') :
    holderSuffix sum = holderSuffix sum' := by
  funext s u
  simp only [holderSuffix, pHolderAux_perm hok hp]

/-- **L2 for a summary's table (R4)**: reordering the uses of a summary whose identities pass the
identity check renumbers the owners but leaves the ownership relation the same up to order, and the
folded root uses the same by region and identity. The table's parents are valid
(`parentFault_ownTable`), so R4's premise holds here by construction. -/
theorem ownTable_perm {sum sum' : Summary} (hok : AllOK sum) (hp : sum.Perm sum') (s : List Nat) :
    (ownRel (ownTable sum s)).Perm (ownRel (ownTable sum' s)) ∧
    (rootRel (ownTable sum s) (rootUses sum)).Perm (rootRel (ownTable sum' s) (rootUses sum')) := by
  rw [ownRel_ownTable, ownRel_ownTable, rootRel_ownTable, rootRel_ownTable, ← owns_perm hok hp,
    ← holderSuffix_perm hok hp]
  exact ⟨((hp.filter _).map _).cons _, (hp.filter _).map _⟩

/-! #### Ownership under a consistent renaming (Fable's ruling on V17, Q4) -/

section RenameOwn

variable {ρ : List Nat → List Nat} {a : Summary}

/-- A renaming that is consistent on `a`: injective on its identities, preserving and reflecting
their prefix relation (the first two fields of `Renames`). -/
structure ConsistentOn (ρ : List Nat → List Nat) (a : Summary) : Prop where
  inj : ∀ u ∈ a, ∀ v ∈ a, ρ u.ident = ρ v.ident → u.ident = v.ident
  prefixes : ∀ u ∈ a, ∀ v ∈ a, (u.ident <+: v.ident ↔ ρ u.ident <+: ρ v.ident)

theorem Renames.consistentOn {b : Summary} {oa ob : Origins} (h : Renames ρ a oa b ob) :
    ConsistentOn ρ a := ⟨h.inj, h.prefixes⟩

theorem prefix_lt_iff {x y : List Nat} : (x <+: y ∧ x.length < y.length) ↔ (x <+: y ∧ x ≠ y) := by
  constructor
  · rintro ⟨h, hl⟩; exact ⟨h, fun e => by rw [e] at hl; exact Nat.lt_irrefl _ hl⟩
  · rintro ⟨h, hne⟩
    refine ⟨h, Nat.lt_of_le_of_ne h.length_le fun hl => hne (h.eq_of_length hl)⟩

theorem ConsistentOn.inside_eq (hc : ConsistentOn ρ a) {u v : Use} (hu : u ∈ a) (hv : v ∈ a) :
    inside (renameUse ρ u) (renameUse ρ v) = inside u v := by
  have key : inside (renameUse ρ u) (renameUse ρ v) = true ↔ inside u v = true := by
    rw [inside_iff, inside_iff]
    simp only [renameUse]
    have h1 := @prefix_lt_iff (ρ v.ident) (ρ u.ident)
    have h2 := @prefix_lt_iff v.ident u.ident
    constructor
    · rintro ⟨hk, hl, hp⟩
      obtain ⟨-, hne⟩ := h1.mp ⟨hp, hl⟩
      obtain ⟨hp', hl'⟩ := h2.mpr ⟨(hc.prefixes v hv u hu).mpr hp, fun e => hne (by rw [e])⟩
      exact ⟨hk, hl', hp'⟩
    · rintro ⟨hk, hl, hp⟩
      obtain ⟨-, hne⟩ := h2.mp ⟨hp, hl⟩
      obtain ⟨hp', hl'⟩ := h1.mpr ⟨(hc.prefixes v hv u hu).mp hp, fun e => hne (hc.inj v hv u hu e)⟩
      exact ⟨hk, hl', hp'⟩
  cases h : inside u v
  · cases h' : inside (renameUse ρ u) (renameUse ρ v)
    · rfl
    · exact absurd (key.mp h') (by simp [h])
  · exact key.mpr h

theorem ConsistentOn.pairFault_none (hc : ConsistentOn ρ a) {u v : Use} (hu : u ∈ a) (hv : v ∈ a) :
    pairFault (renameUse ρ u) (renameUse ρ v) = none ↔ pairFault u v = none := by
  have hi : ((renameUse ρ u).ident = (renameUse ρ v).ident) = (u.ident = v.ident) :=
    propext ⟨hc.inj u hu v hv, fun e => by simp [renameUse, e]⟩
  have h1 := hc.inside_eq hu hv
  have h2 := hc.inside_eq hv hu
  unfold pairFault
  simp only [hi, h1, h2]
  simp only [renameUse]
  by_cases c₁ : u.ident = v.ident <;> by_cases c₂ : inside u v = true <;>
    by_cases c₃ : inside v u = true <;> by_cases c₄ : meets u.path v.path = true <;>
    by_cases c₅ : u.path = v.path <;> simp [c₁, c₂, c₃, c₄, c₅] <;> exact decide_eq_true_iff

theorem ConsistentOn.allOK (hc : ConsistentOn ρ a) (hok : AllOK a) : AllOK (a.map (renameUse ρ)) := by
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hu'
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
  rcases hok u hu v hv with h | h
  · exact .inl ((hc.pairFault_none hu hv).mpr h)
  · exact .inr ((hc.pairFault_none hv hu).mpr h)

/-- The innermost of a set of containers that pairwise nest is the one every other is a prefix of. -/
theorem innerOf_top {l : List Use} {v : Use} (hv : v ∈ l) (htop : ∀ w ∈ l, w.ident <+: v.ident)
    (hu : ∀ x ∈ l, ∀ y ∈ l, x.ident.length = y.ident.length → x = y) : innerOf l = some v := by
  cases h : innerOf l with
  | none => have := innerOf_none h; subst this; cases hv
  | some x =>
    obtain ⟨hx, hmax⟩ := innerOf_some h
    rw [hu x hx v hv (Nat.le_antisymm (htop x hx).length_le (hmax v hv))]

theorem ConsistentOn.anchor_map (hc : ConsistentOn ρ a) (hok : AllOK a) {u : Use} (hu : u ∈ a) :
    anchor (a.map (renameUse ρ)) (renameUse ρ u) = (anchor a u).map (renameUse ρ) := by
  have hfil : (a.map (renameUse ρ)).filter (inside (renameUse ρ u) ·) =
      (a.filter (inside u ·)).map (renameUse ρ) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun v hv => by simp only [Function.comp]; exact hc.inside_eq hu hv
  unfold anchor
  rw [hfil]
  cases h : innerOf (a.filter (inside u ·)) with
  | none => have := innerOf_none h; rw [this]; rfl
  | some v =>
    obtain ⟨hvf, hmax⟩ := innerOf_some h
    have hokr := hc.allOK hok
    have hvf' := hvf
    rw [List.mem_filter] at hvf
    refine innerOf_top (List.mem_map_of_mem hvf') ?_ ?_
    · intro w' hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
      rw [List.mem_filter] at hw
      -- `w` and `v` both contain `u`: their identities are prefixes of `u`'s, so they nest
      have pw := inside_prefix hw.2
      have pv := inside_prefix hvf.2
      have hwv : w.ident <+: v.ident := by
        rcases Nat.le_total w.ident.length v.ident.length with hl | hl
        · exact List.prefix_of_prefix_length_le pw pv hl
        · have := List.prefix_of_prefix_length_le pv pw hl
          have hl' := hmax w (List.mem_filter.mpr hw)
          rw [this.eq_of_length (Nat.le_antisymm hl hl')]
          exact List.prefix_refl _
      exact (hc.prefixes w hw.1 v hvf.1).mp hwv
    · intro x hx y hy hl
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      rw [List.mem_filter] at hx₀ hy₀
      exact inside_unique hokr (List.mem_map_of_mem hx₀.1) (List.mem_map_of_mem hy₀.1)
        (by rw [hc.inside_eq hu hx₀.1]; exact hx₀.2) (by rw [hc.inside_eq hu hy₀.1]; exact hy₀.2) hl

theorem ConsistentOn.owns_map (hc : ConsistentOn ρ a) (hok : AllOK a) {u : Use} (hu : u ∈ a) :
    owns (a.map (renameUse ρ)) (renameUse ρ u) = owns a u := by
  simp only [owns, anchorPath, hc.anchor_map hok hu]
  cases anchor a u <;> rfl

theorem pHolderAux_fuel {sum : Summary} (k k' : Nat) (u : Use) (hk : u.ident.length ≤ k)
    (hk' : u.ident.length ≤ k') : pHolderAux sum k u = pHolderAux sum k' u := by
  have h := pOwnerAux_fuel (sum := sum) k k' u hk hk'
  rw [pOwnerAux_holder, pOwnerAux_holder] at h
  cases h₁ : pHolderAux sum k u <;> cases h₂ : pHolderAux sum k' u <;> rw [h₁, h₂] at h <;>
    simp only [Nat.add_right_cancel_iff, reduceCtorEq] at h ⊢
  · rw [pos_inj (pHolderAux_mem sum k u h₁).1 (pHolderAux_mem sum k' u h₂).1 h]

theorem ConsistentOn.pHolderAux_map (hc : ConsistentOn ρ a) (hok : AllOK a) :
    ∀ (k : Nat) {u : Use}, u ∈ a →
      pHolderAux (a.map (renameUse ρ)) k (renameUse ρ u) = (pHolderAux a k u).map (renameUse ρ)
  | 0, _, _ => rfl
  | k + 1, u, hu => by
    simp only [pHolderAux, hc.anchor_map hok hu]
    cases h : anchor a u with
    | none => rfl
    | some v =>
      have hv := (anchor_some h).1
      simp only [Option.map_some, hc.owns_map hok hv]
      split
      · rfl
      · exact hc.pHolderAux_map hok k hv

theorem ConsistentOn.holderSuffix_map (hc : ConsistentOn ρ a) (hok : AllOK a) (s : List Nat)
    {u : Use} (hu : u ∈ a) : holderSuffix (a.map (renameUse ρ)) s (renameUse ρ u) = holderSuffix a s u := by
  -- the fuel differs (identity lengths change); any fuel at least the length gives the same holder
  have hokr := hc.allOK hok
  unfold holderSuffix
  have hm : ∀ k, pHolderAux (a.map (renameUse ρ)) k (renameUse ρ u) = (pHolderAux a k u).map (renameUse ρ) :=
    fun k => hc.pHolderAux_map hok k hu
  let K := u.ident.length + (renameUse ρ u).ident.length
  rw [pHolderAux_fuel (renameUse ρ u).ident.length K _ (Nat.le_refl _) (Nat.le_add_left _ _),
    pHolderAux_fuel u.ident.length K _ (Nat.le_refl _) (Nat.le_add_right _ _), hm]
  cases pHolderAux a K u <;> rfl

/-- **L2 under a consistent renaming (R4, "under the same renaming")**: a summary that is a
renamed reordering of `a` has the same ownership relation up to order, and the same folded root
uses by region, with identities mapped by the renaming. -/
theorem ownTable_renames {b : Summary} {oa ob : Origins} (h : Renames ρ a oa b ob) (hok : AllOK a)
    (s : List Nat) :
    (ownRel (ownTable a s)).Perm (ownRel (ownTable b s)) ∧
    ((rootRel (ownTable a s) (rootUses a)).map fun (r, i) => (r, ρ i)).Perm
      (rootRel (ownTable b s) (rootUses b)) := by
  have hc := h.consistentOn
  have hokr := hc.allOK hok
  obtain ⟨hp1, hp2⟩ := ownTable_perm hokr h.uses s
  refine ⟨(List.Perm.of_eq ?_).trans hp1, (List.Perm.of_eq ?_).trans hp2⟩
  · rw [ownRel_ownTable, ownRel_ownTable, List.filter_map, List.map_map]
    congr 1
    have hf : (a.filter (owns (a.map (renameUse ρ)) ∘ renameUse ρ)) = a.filter (owns a) :=
      List.filter_congr fun u hu => hc.owns_map hok hu
    rw [hf]
    refine List.map_congr_left fun u hu => ?_
    have hu' := (List.mem_filter.mp hu).1
    simp only [Function.comp, renameUse] at *
    rw [← hc.holderSuffix_map hok s hu']
    rfl
  · rw [rootRel_ownTable, rootRel_ownTable, List.filter_map, List.map_map, List.map_map]
    have hf : (a.filter ((fun v => !owns (a.map (renameUse ρ)) v) ∘ renameUse ρ)) = a.filter fun v => !owns a v :=
      List.filter_congr fun u hu => by simp only [Function.comp, hc.owns_map hok hu]
    rw [hf]
    refine List.map_congr_left fun u hu => ?_
    have hu' := (List.mem_filter.mp hu).1
    simp only [Function.comp]
    rw [hc.holderSuffix_map hok s hu']
    rfl

end RenameOwn


/-! ### V17.3: a fresh supply per application against a fixed captured supply (R5) -/

/-- Where a function value bound to a higher-order parameter takes its supply from. `fresh`: it is
a function of a supply, and each application hands it a fresh region, as a call of a named function
does (a lifted lambda or under-applied call, D27; bound by `bindRebased`). `captured c`: it closes
over the caller's sub-supply `c`, fixed where it is built, and every application uses it (a
hand-written level; bound as V15's `Closure`). The emitted record of a lifted lambda says which
(`u.lam<i>.supply`, recorded by the lifter where it builds the value). Ordinary captured data is
not described by a mode: a captured value can carry a shared choice (`V10Tests.v17_t3_record`). -/
inductive SupplyMode where
  | fresh
  | captured (path : List Nat)
  deriving DecidableEq, Repr

/-- **Binding by mode**: the `fresh` values are bound as rebased callees (`bindRebased`), the
`captured` ones as closures with their capture. -/
def bindByMode (ms : List (String × SupplyMode × VSum)) (b : Bindings) (sum : Summary) : Bindings × Summary :=
  let rb := ms.filterMap fun (k, m, c) => match m with
    | .fresh => some (k, c)
    | .captured _ => none
  let caps := ms.filterMap fun (k, m, c) => match m with
    | .fresh => none
    | .captured p => some (k, ({ capture := p, body := c } : Closure))
  bindRebased rb { b with params := b.params ++ caps } sum

/-- Instantiation with the values bound by mode. -/
def instantiateByMode (ms : List (String × SupplyMode × VSum)) (b : Bindings) (sum : Summary) :
    Except String Summary :=
  let (b', sum') := bindByMode ms b sum
  instantiateV b' sum'

/-- A `fresh` value is bound by `bindRebased`. -/
theorem bindByMode_fresh (k : String) (c : VSum) (b : Bindings) (sum : Summary) :
    bindByMode [(k, .fresh, c)] b sum = bindRebased [(k, c)] b sum := by
  simp [bindByMode]

/-- A `captured` value is bound as V15's `Closure`, with its capture. -/
theorem bindByMode_captured (k : String) (p : List Nat) (c : VSum) (b : Bindings) (sum : Summary) :
    bindByMode [(k, .captured p, c)] b sum =
      ({ b with params := b.params ++ [(k, { capture := p, body := c })] }, sum) := by
  simp only [bindByMode, List.filterMap_cons, List.filterMap_nil, bindRebased, List.map_nil,
    List.append_nil]
  congr 1
  conv => rhs; rw [← List.map_id sum]
  refine List.map_congr_left fun u _ => ?_
  unfold rebaseUse
  split <;> simp


/-! ## Step V18: a validator guided by the emitted record (doc/TASK-V18.md)

The lifter records each sub-supply use of a lifted body (step V16.3) and `#logic_summary` emits it.
The **validator** reads the body before inlining (`G.eq_def`) and matches each occurrence once
against that record (R1): its literal digit at its base (the unit's supply or a lifted lambda's),
its receiver, the enclosing unit or lambda, and whether the context that consumes it can run it
more than once. This section is the pure half: the occurrences are data (`Occ`), read from the
body by `Cleap.Meta.PairGen.readOccs`, and `validate` compares them with the record per scope.
E1 (`validate_sound`): an accepted body's uses are the record's up to V17's renaming, scope by
scope, and no two of its identities share a supply. The reader is the trusted half: it is a
metaprogram, like the walker, and its scope is stated where it is defined. -/

section V18

/-- Where an occurrence is: the unit's own body (`none`, sites at the unit's supply) or lifted
lambda `i` (`some i`, sites at the lambda's own supply). -/
abbrev Scope := Option Nat

/-- **One occurrence (R1)**, as the reader finds it in the body before inlining: its scope, its
subregion below the scope's supply (`[d]` for `site d`, `d :: p` for an allocation `idAt d` at
path `p`, `[]` for the whole supply), its receiver, and `fault`, the reason the context consuming
it may run it more than once (a function value crossed between the scope's supply and the
occurrence: a closure bound by `let`, or handed to a callee whose calls of it are not modelled),
`none` when it runs at most once per path. -/
structure Occ where
  scope : Scope
  path : List Nat
  kind : UseKind
  fault : Option String
  deriving DecidableEq, Repr

/-- **The record of a unit (R1)**: its own body's summary and each lifted lambda's, by index. -/
structure Record where
  unit : Summary
  lams : List (Nat × Summary)
  deriving DecidableEq, Repr

/-- The scopes the record describes. -/
def Record.scopes (r : Record) : List Scope := none :: r.lams.map fun l => some l.1

/-- The record's summary of one scope (`[]` for a scope it does not describe). -/
def Record.at (r : Record) : Scope → Summary
  | none => r.unit
  | some i => (r.lams.lookup i).getD []

/-- The occurrences of one scope as a summary, numbered in reading order: identity `[k]` for the
`k`-th occurrence. -/
def occsAt (occs : List Occ) (sc : Scope) : Summary :=
  (occs.filter (·.scope == sc)).mapIdx fun i o => { ident := [i], path := o.path, kind := o.kind }

/-- A use's receiver, for messages. -/
def kindText : UseKind → String
  | .alloc => "allocation"
  | .delegate .self => "the level"
  | .delegate (.fn n) => s!"`{n}`"
  | .delegate (.param n) => s!"parameter `{n}`"
  | .delegate (.resolved n) => s!"resolved `{n}`"
  | .delegate (.value r) => s!"function value {repr r}"

/-- A summary's uses, for messages: subregion and receiver, identities left out. -/
def usesText (s : Summary) : String :=
  "[" ++ ", ".intercalate (s.map fun u => s!"{u.path} {kindText u.kind}") ++ "]"

/-- A scope, for messages. -/
def scopeText : Scope → String
  | none => "the unit's body"
  | some i => s!"lambda {i}"

/-- The checks of one scope, each with its message: both sides flat, the same uses (one to one,
`sameUses`), and the identity check on both. -/
def scopeChecks (r : Record) (occs : List Occ) (sc : Scope) : List (Bool × String) :=
  let rec_ := r.at sc
  let body := occsAt occs sc
  let name := scopeText sc
  [(flatB rec_, s!"the record of {name} is not flat"),
   (flatB body, s!"the occurrences of {name} are not numbered apart"),
   (sameUses rec_ body, s!"the occurrences of {name} do not match its record one to one: \
      record {usesText rec_}, body {usesText body}"),
   ((identCheck rec_).toBool, s!"the record of {name} fails the identity check"),
   ((identCheck body).toBool, s!"the occurrences of {name} fail the identity check: {
      match identCheck body with | .error m => m | .ok () => ""}")]

/-- Every check of the validator, in order, each with its message (R1, R3). -/
def validateChecks (r : Record) (occs : List Occ) : List (Bool × String) :=
  [(decide (r.lams.map (·.1)).Nodup, "the record names a lambda twice")] ++
  occs.map (fun o => (o.fault.isNone, s!"the use at {o.path} in {scopeText o.scope} {o.fault.getD ""}")) ++
  occs.map (fun o => (decide (o.scope ∈ r.scopes),
    s!"the body has a use in {scopeText o.scope}, which the record does not describe")) ++
  r.scopes.flatMap (scopeChecks r occs)

/-- **The validator (V18.1)**: `none` when the body's occurrences match the record, else the first
failed check's message. -/
def validate (r : Record) (occs : List Occ) : Option String :=
  ((validateChecks r occs).find? (!·.1)).map (·.2)

theorem validate_all {r : Record} {occs : List Occ} (h : validate r occs = none) :
    ∀ c ∈ validateChecks r occs, c.1 = true := by
  intro c hc
  unfold validate at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  simpa using h c hc

/-- **E1, soundness of the validator.** An accepted body: every occurrence is consumed at most once
per path, lies in a scope the record describes, and for every scope the occurrences have the
record's history up to a consistent renaming (V17's `SameHistory`), and pass the identity check
(no supply under two identities, no regions that meet). -/
theorem validate_sound {r : Record} {occs : List Occ} (h : validate r occs = none) :
    (∀ o ∈ occs, o.fault = none) ∧ (∀ o ∈ occs, o.scope ∈ r.scopes) ∧
    ∀ sc ∈ r.scopes, SameHistory (r.at sc) [] (occsAt occs sc) [] ∧
      identCheck (r.at sc) = .ok () ∧ identCheck (occsAt occs sc) = .ok () := by
  have hall := validate_all h
  have mem : ∀ c, c ∈ validateChecks r occs → c.1 = true := hall
  refine ⟨fun o ho => ?_, fun o ho => ?_, fun sc hsc => ?_⟩
  · have := mem _ (by unfold validateChecks; simp only [List.mem_append, List.mem_map]
                      exact .inl (.inl (.inr ⟨o, ho, rfl⟩)))
    simpa using this
  · have := mem _ (by unfold validateChecks; simp only [List.mem_append, List.mem_map]
                      exact .inl (.inr ⟨o, ho, rfl⟩))
    simpa using this
  · have hs : ∀ c ∈ scopeChecks r occs sc, c.1 = true := fun c hc =>
      mem c (by unfold validateChecks; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨sc, hsc, hc⟩))
    simp only [scopeChecks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    exact ⟨sameHistory_of_sameUses (flat_of_flatB h1) (flat_of_flatB h2) h3, ok_of_toBool h4,
      ok_of_toBool h5⟩

end V18

/-! ## Step V19: function values with no name of their own (doc/TASK-V19.md)

**J3, a choice between functions.** A use handed to a choice `choice n a b` is a use of exactly
one alternative. The validator validates the body once per assignment of alternatives to the
choices it names and accepts only if every assignment passes (Fable's ruling on V19, P5): the
union is never bound, since both alternatives sit at the same path and would refuse each other. -/

section V19

/-- **A function value's reference renders injectively** (Fable's ruling on V19, P2). The
reference is a constructor of its own, not a name in `Callee.fn`: two references are one callee
exactly when they are equal, and no reference is a named callee, a parameter, a resolved argument
or the recursion itself. -/
theorem FnRef.render_injective :
    Function.Injective Callee.value ∧ ∀ r : FnRef, ∀ n : String,
      Callee.value r ≠ .fn n ∧ Callee.value r ≠ .param n ∧ Callee.value r ≠ .resolved n ∧
      Callee.value r ≠ .self :=
  ⟨fun _ _ h => Callee.value.inj h, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩

/-- An assignment of alternatives to choices, by identifier digit: `true` the first. -/
abbrev Assignment := List (Nat × Bool)

/-- The choices a reference names, by digit. -/
def FnBase.choices : FnBase → List Nat
  | .choice n a b => n :: (a.choices ++ b.choices)
  | _ => []

/-- A reference under an assignment: each assigned choice replaced by its alternative. -/
def FnBase.assign (σ : Assignment) : FnBase → FnBase
  | .choice n a b => match σ.lookup n with
    | some true => a.assign σ
    | some false => b.assign σ
    | none => .choice n (a.assign σ) (b.assign σ)
  | x => x

/-- A use's kind under an assignment. -/
def UseKind.assign (σ : Assignment) : UseKind → UseKind
  | .delegate (.value r) => .delegate (.value { r with base := r.base.assign σ })
  | k => k

/-- The choices a use's receiver names. -/
def UseKind.choices : UseKind → List Nat
  | .delegate (.value r) => r.base.choices
  | _ => []

def Use.assign (σ : Assignment) (u : Use) : Use := { u with kind := u.kind.assign σ }
def Occ.assign (σ : Assignment) (o : Occ) : Occ := { o with kind := o.kind.assign σ }
def Record.assign (σ : Assignment) (r : Record) : Record :=
  { unit := r.unit.map (·.assign σ), lams := r.lams.map fun (i, s) => (i, s.map (·.assign σ)) }

/-- An occurrence as a use (its identity is irrelevant to the choices it names). -/
def occUse (o : Occ) : Use := { ident := [], path := o.path, kind := o.kind }

/-- Every assignment of the digits `ns`. -/
def assignments : List Nat → List Assignment
  | [] => [[]]
  | n :: ns => (assignments ns).flatMap fun σ => [(n, true) :: σ, (n, false) :: σ]

/-- The distinct choices named by `us`. -/
def choiceSitesOf (us : List Use) : List Nat := (us.flatMap (·.kind.choices)).eraseDups

/-- How many assignments the validator would enumerate. -/
def choiceCount (us : List Use) : Nat := 2 ^ (choiceSitesOf us).length

/-- The assignments to enumerate, or `none` past 16 (then: no record, J3). -/
def choiceAssignments (us : List Use) : Option (List Assignment) :=
  if choiceCount us ≤ 16 then some (assignments (choiceSitesOf us)) else none

theorem sum_map_two {α : Type} : ∀ l : List α, (l.map fun _ => 2).sum = 2 * l.length
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_map_two l, List.length_cons]; omega

theorem length_assignments : ∀ ns : List Nat, (assignments ns).length = 2 ^ ns.length
  | [] => rfl
  | n :: ns => by
    simp only [assignments, List.length_flatMap, List.length_cons, List.length_nil]
    rw [sum_map_two, length_assignments ns, Nat.pow_succ, Nat.mul_comm]

/-- Under an assignment that decides every choice a reference names, no choice is left. -/
theorem choices_assign_nil {σ : Assignment} : ∀ {b : FnBase},
    (∀ n ∈ b.choices, (σ.lookup n).isSome) → (b.assign σ).choices = []
  | .lam _, _ | .ret _, _ | .param _, _ | .contract _, _ => rfl
  | .choice n a b, h => by
    have hn := h n (List.mem_cons_self ..)
    have ha : ∀ m ∈ a.choices, (σ.lookup m).isSome := fun m hm =>
      h m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
    have hb : ∀ m ∈ b.choices, (σ.lookup m).isSome := fun m hm =>
      h m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
    simp only [FnBase.assign]
    match hσ : σ.lookup n, hn with
    | some true, _ => exact choices_assign_nil ha
    | some false, _ => exact choices_assign_nil hb

end V19

/-! ## Step V19.4: the two properties a refusal's retirement would need (J7, J8)

doc/TASK-V19.md J7, J8, D1, D2, after Fable's ruling (P8). Both are stated in general (`J7`,
`J8`) and proved for one shape each; neither retires the production check G3 (J9).

* **D1** (`recLS_J7`): the invocations of the one-recursive-call recursion are an inductive relation
  `Invoked` indexed by constructor depth, one rule per equation of `recLS` (`Invoked.reaches` and `Invoked.nest`
  tie it to `recLS`). The step at depth `k` receives exactly `deep k s` (`Invoked.supply`); re-entries
  at the same supply are the same invocation continued (guard) or exclusive alternatives (choice,
  hole), so a path has at most one invocation per depth (`Invoked.unique`); distinct depths get fresh
  regions disjoint after rebasing, by `disj_paths` (`recLS_fresh_disj`).
* **D2** (`caseL_j8`, `caseL_j8_regions`): any matcher with `IsCaseL` over `IsCaseG` (the generated
  `q.M1.L`/`q.M1.G`, whose instances hold by `rfl`) is one match tree filled with its continuations,
  by induction on the scrutinee with the fuel levels' equations eliminating a narrowed hole's lower
  level; and, the continuations taking no supply, everything it exposes is the scrutinee's or one
  leaf call's. This is a theorem about the matcher's definition, not a declaration that a consumer
  is a matcher (`Cleap.Meta.LiftSummary.consumers`).
-/

open AllocRec (recLS StepS)
open Cleap.Std (N)
open AtomPairedGen (IsCaseG IsCaseL)

section V19D1

/-- **The output reached along a path** of decisions: the alternative index at each choice,
through guards. -/
inductive Reaches : KicsLean.N.L → List Nat → KicsLean.N.L → Prop
  | refl (t : KicsLean.N.L) : Reaches t [] t
  | alt {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} {j : Nat} {π : List Nat}
      {t : KicsLean.N.L} : Reaches (alts j) π t → Reaches (.choice i ars alts) (j :: π) t
  | guard {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L} {π : List Nat} {t : KicsLean.N.L} :
      Reaches x π t → Reaches (.guard g c x) π t

/-- **Invocations of the one-recursive-call recursion** (`recLS`, step V19.4 D1). `Invoked n s x π k m s' p`:
`recLS _ _ n s x`, on the decision path `π`, invokes its step at constructor depth `k`, at fuel `m`,
supply `s'` and predecessor `p`. One rule per equation of `recLS`: a successor invokes the step
(`here`) and recurs at `0 :: s` (`deeper`); a choice continues in the alternative the path picks
(`alt`); a guard continues the same invocation (`guard`); a narrowed hole is a choice of `zero`
(no invocation) and a successor at the same supply, one fuel level down (`hole`). -/
inductive Invoked : Nat → List Nat → KicsLean.N.L → List Nat → Nat → Nat → List Nat → KicsLean.N.L → Prop
  | here {n : Nat} {s : List Nat} {p : KicsLean.N.L} : Invoked n s (.succ p) [] 0 n s p
  | deeper {n : Nat} {s : List Nat} {p : KicsLean.N.L} {π : List Nat} {k m : Nat} {s' : List Nat}
      {p' : KicsLean.N.L} : Invoked n (0 :: s) p π k m s' p' → Invoked n s (.succ p) π (k + 1) m s' p'
  | alt {n : Nat} {s : List Nat} {i : ID} {ars : List Nat} {alts : Nat → KicsLean.N.L} {j : Nat}
      {π : List Nat} {k m : Nat} {s' : List Nat} {p : KicsLean.N.L} :
      Invoked n s (alts j) π k m s' p → Invoked n s (.choice i ars alts) (j :: π) k m s' p
  | guard {n : Nat} {s : List Nat} {g : ID} {c : KicsLean.Constraint} {x : KicsLean.N.L}
      {π : List Nat} {k m : Nat} {s' : List Nat} {p : KicsLean.N.L} :
      Invoked n s x π k m s' p → Invoked n s (.guard g c x) π k m s' p
  | hole {n : Nat} {s : List Nat} {i : ID} {π : List Nat} {k m : Nat} {s' : List Nat}
      {p : KicsLean.N.L} :
      Invoked n s (.succ (.hole (.arg 0 i))) π k m s' p → Invoked (n + 1) s (.hole i) (1 :: π) k m s' p

/-- **The step at depth `k` receives exactly `deep k s`.** -/
theorem Invoked.supply {n : Nat} {s : List Nat} {x : KicsLean.N.L} {π : List Nat} {k m : Nat}
    {s' : List Nat} {p : KicsLean.N.L} (h : Invoked n s x π k m s' p) : s' = deep k s := by
  induction h with
  | here => rfl
  | deeper _ ih => exact ih
  | alt _ ih => exact ih
  | guard _ ih => exact ih
  | hole _ ih => exact ih

/-- The relation is `recLS`'s: an invocation at depth `0` is the step applied, reached along the
path, to the predecessor and the recursive call at `0 :: s'`. -/
theorem Invoked.reaches (tz : Nat → KicsLean.N.L) (st : StepS) {n : Nat} {s : List Nat}
    {x : KicsLean.N.L} {π : List Nat} {k m : Nat} {s' : List Nat} {p : KicsLean.N.L}
    (h : Invoked n s x π k m s' p) (hk : k = 0) :
    Reaches (recLS tz st n s x) π (st m s' p (recLS tz st m (0 :: s') p)) := by
  induction h with
  | here => rw [AllocRec.recLS_succ]; exact .refl _
  | deeper _ _ => cases hk
  | alt _ ih => rw [AllocRec.recLS_choice]; exact .alt (ih hk)
  | guard _ ih => rw [AllocRec.recLS_guard]; exact .guard (ih hk)
  | hole _ ih => rw [AllocRec.recLS_hole]; exact .alt (j := 1) (ih hk)

/-- An invocation at depth `k + 1` is an invocation at depth `k` of the recursive call that an
invocation at depth `0` (on a prefix of the path) passes to its step. -/
theorem Invoked.nest {n : Nat} {s : List Nat} {x : KicsLean.N.L} {π : List Nat} {k m : Nat}
    {s' : List Nat} {p : KicsLean.N.L} (h : Invoked n s x π (k + 1) m s' p) :
    ∃ π₀ π₁ m₀ s₀ p₀, π = π₀ ++ π₁ ∧ Invoked n s x π₀ 0 m₀ s₀ p₀ ∧ Invoked m₀ (0 :: s₀) p₀ π₁ k m s' p := by
  generalize hk : k + 1 = k' at h
  induction h generalizing k with
  | here => cases hk
  | deeper h' _ =>
    cases hk; exact ⟨[], _, _, _, _, rfl, .here, h'⟩
  | alt _ ih =>
    obtain ⟨π₀, π₁, m₀, s₀, p₀, rfl, h₀, h₁⟩ := ih hk
    exact ⟨_ :: π₀, π₁, m₀, s₀, p₀, rfl, .alt h₀, h₁⟩
  | guard _ ih =>
    obtain ⟨π₀, π₁, m₀, s₀, p₀, rfl, h₀, h₁⟩ := ih hk
    exact ⟨π₀, π₁, m₀, s₀, p₀, rfl, .guard h₀, h₁⟩
  | hole _ ih =>
    obtain ⟨π₀, π₁, m₀, s₀, p₀, rfl, h₀, h₁⟩ := ih hk
    exact ⟨1 :: π₀, π₁, m₀, s₀, p₀, rfl, .hole h₀, h₁⟩

/-- **At most one invocation per depth on a path.** Two invocations at the same depth whose paths
lie on one path (one a prefix of the other) are the same invocation: re-entries at the same
supply (`guard`) continue it, and the others (`choice`, `hole`) are exclusive alternatives. -/
theorem Invoked.unique {n : Nat} {s : List Nat} {x : KicsLean.N.L} {π₁ π₂ : List Nat} {k m₁ m₂ : Nat}
    {s₁ s₂ : List Nat} {p₁ p₂ : KicsLean.N.L} (h₁ : Invoked n s x π₁ k m₁ s₁ p₁)
    (h₂ : Invoked n s x π₂ k m₂ s₂ p₂) (hπ : π₁ <+: π₂) :
    π₁ = π₂ ∧ m₁ = m₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  induction h₁ generalizing π₂ m₂ s₂ p₂ with
  | here => cases h₂ with
    | here => exact ⟨rfl, rfl, rfl, rfl⟩
  | deeper _ ih => cases h₂ with
    | deeper h₂ => exact ih h₂ hπ
  | alt _ ih => cases h₂ with
    | alt h₂ =>
      obtain ⟨t, ht⟩ := hπ
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      obtain ⟨e, h⟩ := ih h₂ ⟨t, ht⟩
      exact ⟨e ▸ rfl, h⟩
  | guard _ ih => cases h₂ with
    | guard h₂ => exact ih h₂ hπ
  | hole _ ih => cases h₂ with
    | hole h₂ =>
      obtain ⟨t, ht⟩ := hπ
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨e, h⟩ := ih h₂ ⟨t, ht.2⟩
      exact ⟨e ▸ rfl, h⟩


theorem deep_eq_replicate : ∀ (k : Nat) (s : List Nat), deep k s = List.replicate k 0 ++ s
  | 0, _ => rfl
  | k + 1, s => by
    show deep k (0 :: s) = _
    rw [deep_eq_replicate k, List.replicate_succ', List.append_assoc]; rfl

/-- Fresh digits at two depths don't meet: below depth `k` the path is all zeros. -/
theorem meets_fresh {a₁ a₂ k₁ k₂ : Nat} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hk : k₁ ≠ k₂) :
    meets (a₁ :: List.replicate k₁ 0) (a₂ :: List.replicate k₂ 0) = false := by
  have key : ∀ {a b k l : Nat}, a ≠ 0 → k ≠ l →
      ¬ (a :: List.replicate k 0) <:+ (b :: List.replicate l 0) := by
    intro a b k l ha hkl h
    rcases List.suffix_cons_iff.mp h with e | h
    · exact hkl (by simpa using congrArg List.length e)
    · exact ha (List.eq_of_mem_replicate (h.subset List.mem_cons_self))
  unfold meets
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨key ha₁ hk, key ha₂ (Ne.symm hk)⟩

/-- **J7, stated in general** (doc/TASK-V19.md). `I s π k s'`: a recursion called at supply `s`
invokes, on the decision path `π`, invocation `k` at supply `s'`; `A` are the digits under which
an invocation allocates locally (its fresh region is `a :: s'`, `a ∈ A`). Two invocations on one
path (one path a prefix of the other) are the same invocation, or receive fresh regions that are
disjoint **after rebasing**: their supplies are `r₁ ++ s` and `r₂ ++ s`, and the relative regions
are disjoint under every base `b`, not only the caller's `s`. -/
def J7 (A : List Nat) (I : List Nat → List Nat → Nat → List Nat → Prop) : Prop :=
  ∀ {s π₁ π₂ : List Nat} {k₁ k₂ : Nat} {s₁ s₂ : List Nat}, I s π₁ k₁ s₁ → I s π₂ k₂ s₂ →
    π₁ <+: π₂ →
    (π₁ = π₂ ∧ k₁ = k₂ ∧ s₁ = s₂) ∨
    ∃ r₁ r₂ : List Nat, s₁ = r₁ ++ s ∧ s₂ = r₂ ++ s ∧ ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b : List Nat,
      KicsLean.Disj (KicsLean.Region.under (a₁ :: r₁ ++ b)) (KicsLean.Region.under (a₂ :: r₂ ++ b))

/-- The invocations of `recLS _ _ n _ x`, as `J7` reads them: the depth is the index. -/
def recInv (n : Nat) (x : KicsLean.N.L) (s π : List Nat) (k : Nat) (s' : List Nat) : Prop :=
  ∃ m p, Invoked n s x π k m s' p

/-- **D1 (J7 for the one-recursive-call shape).** For every fuel and input, the invocations of
`recLS` satisfy J7 for any step whose local digits exclude `0`, the recursive call's digit. -/
theorem recLS_J7 {A : List Nat} (hA : 0 ∉ A) (n : Nat) (x : KicsLean.N.L) : J7 A (recInv n x) := by
  intro s π₁ π₂ k₁ k₂ s₁ s₂ ⟨m₁, p₁, h₁⟩ ⟨m₂, p₂, h₂⟩ hπ
  by_cases hk : k₁ = k₂
  · subst hk
    obtain ⟨e, -, e', -⟩ := Invoked.unique h₁ h₂ hπ
    exact .inl ⟨e, rfl, e'⟩
  · refine .inr ⟨List.replicate k₁ 0, List.replicate k₂ 0, ?_, ?_, ?_⟩
    · rw [h₁.supply, deep_eq_replicate]
    · rw [h₂.supply, deep_eq_replicate]
    · intro a₁ ha₁ a₂ ha₂ b
      exact disj_paths (meets_fresh (fun e => hA (e ▸ ha₁)) (fun e => hA (e ▸ ha₂)) hk) b

/-- **D1, the step's allocations.** Under `StepLocal A st` (the step exposes only its result's,
its predecessor's or `a :: s`, `a ∈ A`), two distinct invocations on one path allocate in
disjoint regions, at every caller supply. -/
theorem recLS_fresh_disj {A : List Nat} (hA : 0 ∉ A) {n : Nat} {s : List Nat} {x : KicsLean.N.L}
    {π₁ π₂ : List Nat} {k₁ k₂ m₁ m₂ : Nat} {s₁ s₂ : List Nat} {p₁ p₂ : KicsLean.N.L}
    (h₁ : Invoked n s x π₁ k₁ m₁ s₁ p₁) (h₂ : Invoked n s x π₂ k₂ m₂ s₂ p₂) (hπ : π₁ <+: π₂)
    (hne : ¬ (π₁ = π₂ ∧ k₁ = k₂ ∧ m₁ = m₂ ∧ s₁ = s₂ ∧ p₁ = p₂)) {a₁ a₂ : Nat} (ha₁ : a₁ ∈ A)
    (ha₂ : a₂ ∈ A) :
    KicsLean.Disj (KicsLean.Region.under (a₁ :: s₁)) (KicsLean.Region.under (a₂ :: s₂)) := by
  have hk : k₁ ≠ k₂ := by
    rintro rfl
    obtain ⟨e₁, e₂, e₃, e₄⟩ := Invoked.unique h₁ h₂ hπ
    exact hne ⟨e₁, rfl, e₂, e₃, e₄⟩
  rw [h₁.supply, h₂.supply, deep_eq_replicate, deep_eq_replicate]
  exact disj_paths (meets_fresh (fun e => hA (e ▸ ha₁)) (fun e => hA (e ▸ ha₂)) hk) s

end V19D1

section V19D2

/-- **A match tree** (step V19.4 D2): choices and guards over leaves; a leaf calls the nullary
continuation (`call0`), the unary one on an argument fixed by the tree (`call1 y`), or none. -/
inductive MatchTree where
  | call0
  | call1 (y : N.L)
  | fail
  | cut
  | choice (i : ID) (ars : List Nat) (alts : Nat → MatchTree)
  | guard (g : ID) (cn : KicsLean.Constraint) (t : MatchTree)

/-- The tree with its leaves filled by the continuations. -/
def MatchTree.fill (c : Unit → N.L) (c₁ : N.L → N.L) : MatchTree → N.L
  | .call0 => c ()
  | .call1 y => c₁ y
  | .fail => .fail
  | .cut => .cut
  | .choice i ars alts => .choice i ars fun j => (alts j).fill c c₁
  | .guard g cn t => .guard g cn (t.fill c c₁)

/-- **J8, stated in general** (doc/TASK-V19.md). A matcher `M` (nullary and unary continuation,
scrutinee) invokes at most one continuation on each path at `x`: its result is one match tree, the
same for every pair of continuations, with the continuations at its leaves. A continuation's result
is never inspected, and no continuation's argument depends on a continuation. -/
def J8 (M : (Unit → N.L) → (N.L → N.L) → N.L → N.L) (x : N.L) : Prop :=
  ∃ T : MatchTree, ∀ c c₁, M c c₁ x = T.fill c c₁

/-- The match tree of a generated matcher at fuel `n` on `x`: the scrutinee's choices and guards,
and a narrowed hole's two alternatives (`cut` at fuel `0`, the lower level's leaves above). -/
def matchTree : Nat → N.L → MatchTree
  | _, .zero => .call0
  | _, .succ x => .call1 x
  | n, .choice i ars alts => .choice i ars fun j => matchTree n (alts j)
  | _, .fail => .fail
  | 0, .hole i => .choice i [0, 1] fun | 0 => .cut | 1 => .cut | _ => .fail
  | _ + 1, .hole i => .choice i [0, 1] fun
      | 0 => .call0 | 1 => .call1 (.hole (.child 0 i)) | _ => .fail
  | n, .guard g cn x => .guard g cn (matchTree n x)
  | _, .cut => .cut


/-- The lower level a matcher's fuel `n` hands to a narrowed hole. -/
def lowerL (L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L) (c : Unit → N.L) (c₁ : N.L → N.L) :
    Nat → N.L → N.L
  | 0 => fun _ => KicsLean.NonDet.cut
  | n + 1 => L n c c₁

variable {L : Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}
  {G : (N.L → N.L) → Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L}

theorem caseL_eq_lower (hL : IsCaseL L G) (n : Nat) (c : Unit → N.L) (c₁ : N.L → N.L) (x : N.L) :
    L n c c₁ x = G (lowerL L c c₁ n) n c c₁ x := by
  cases n
  · exact hL.zero c c₁ x
  · exact hL.succ _ c c₁ x

theorem caseL_zero (hL : IsCaseL L G) (hG : IsCaseG G) (n : Nat) (c : Unit → N.L)
    (c₁ : N.L → N.L) : L n c c₁ .zero = c () := by
  rw [caseL_eq_lower hL]; exact hG.zero ..

theorem caseL_succ (hL : IsCaseL L G) (hG : IsCaseG G) (n : Nat) (c : Unit → N.L)
    (c₁ : N.L → N.L) (y : N.L) : L n c c₁ (.succ y) = c₁ y := by
  rw [caseL_eq_lower hL]; exact hG.succ ..

theorem matchTree_fill (hL : IsCaseL L G) (hG : IsCaseG G) (n : Nat) (c : Unit → N.L)
    (c₁ : N.L → N.L) : ∀ x : N.L, G (lowerL L c c₁ n) n c c₁ x = (matchTree n x).fill c c₁
  | .zero => by rw [hG.zero]; cases n <;> rfl
  | .succ x => by rw [hG.succ]; cases n <;> rfl
  | .choice i ars alts => by
    rw [hG.choice]
    have e : matchTree n (.choice i ars alts) = .choice i ars fun j => matchTree n (alts j) := by
      cases n <;> rfl
    rw [e]; show N.L.choice i ars _ = N.L.choice i ars _
    congr 1; funext j; exact matchTree_fill hL hG n c c₁ (alts j)
  | .fail => by rw [hG.fail]; cases n <;> rfl
  | .hole i => by
    rw [hG.hole]
    cases n with
    | zero =>
      show N.L.choice i [0, 1] _ = N.L.choice i [0, 1] _
      congr 1; funext j; rcases j with _ | _ | j <;> rfl
    | succ n =>
      show N.L.choice i [0, 1] _ = N.L.choice i [0, 1] _
      congr 1; funext j
      rcases j with _ | _ | j
      · exact caseL_zero hL hG n c c₁
      · exact caseL_succ hL hG n c c₁ _
      · rfl
  | .guard g cn x => by
    rw [hG.guard]
    have e : matchTree n (.guard g cn x) = .guard g cn (matchTree n x) := by cases n <;> rfl
    rw [e]; show N.L.guard g cn _ = N.L.guard g cn _
    rw [matchTree_fill hL hG n c c₁ x]
  | .cut => by rw [hG.cut]; cases n <;> rfl

/-- **D2 (J8 for the case-tree matcher on numbers).** Any matcher whose levels satisfy `IsCaseL`
over a one-level matcher satisfying `IsCaseG` (the generated `q.M1.L`, `q.M1.G`, by `rfl`) invokes
at most one continuation on each path, at every fuel and scrutinee: a narrowed hole's lower level
is eliminated by the levels' equations, not left as an opaque leaf. -/
theorem caseL_j8 (hL : IsCaseL L G) (hG : IsCaseG G) (n : Nat) (x : N.L) : J8 (L n) x :=
  ⟨matchTree n x, fun c c₁ => by rw [caseL_eq_lower hL]; exact matchTree_fill hL hG n c c₁ x⟩

/-! ### The region half of J8: the matcher allocates nothing -/

/-- A choice of the tree's skeleton. -/
inductive MatchTree.Node : MatchTree → ID → List Nat → Prop
  | here {i : ID} {ars : List Nat} {alts : Nat → MatchTree} : Node (.choice i ars alts) i ars
  | alt {i j : ID} {ars bs : List Nat} {alts : Nat → MatchTree} (k : Nat) :
      Node (alts k) j bs → Node (.choice i ars alts) j bs
  | guard {g j : ID} {cn : KicsLean.Constraint} {t : MatchTree} {bs : List Nat} :
      Node t j bs → Node (.guard g cn t) j bs

/-- A call at a leaf of the tree: `none` for the nullary continuation, `some y` for `c₁ y`. -/
inductive MatchTree.Calls : MatchTree → Option N.L → Prop
  | call0 : Calls .call0 none
  | call1 {y : N.L} : Calls (.call1 y) (some y)
  | alt {i : ID} {ars : List Nat} {alts : Nat → MatchTree} {o : Option N.L} (k : Nat) :
      Calls (alts k) o → Calls (.choice i ars alts) o
  | guard {g : ID} {cn : KicsLean.Constraint} {t : MatchTree} {o : Option N.L} :
      Calls t o → Calls (.guard g cn t) o

/-- The result of the call a leaf makes. -/
def callOut (c : Unit → N.L) (c₁ : N.L → N.L) : Option N.L → N.L
  | none => c ()
  | some y => c₁ y

/-- Everything a filled tree exposes is a choice of its skeleton or exposed by one leaf's call. -/
theorem MatchTree.exposes (c : Unit → N.L) (c₁ : N.L → N.L) :
    ∀ (T : MatchTree) {j : ID} {bs : List Nat}, Exposes (T.fill c c₁).toRef j bs →
      T.Node j bs ∨ ∃ o, T.Calls o ∧ Exposes (callOut c c₁ o).toRef j bs
  | .call0, _, _, h => .inr ⟨none, .call0, h⟩
  | .call1 _, _, _, h => .inr ⟨some _, .call1, h⟩
  | .fail, _, _, h => nomatch h
  | .cut, _, _, h => nomatch h
  | .choice i ars alts, j, bs, h => by
    rcases Exposes.choice_inv h with ⟨rfl, rfl⟩ | ⟨k, hk⟩
    · exact .inl .here
    · rcases MatchTree.exposes c c₁ (alts k) hk with h' | ⟨o, ho, h'⟩
      · exact .inl (.alt k h')
      · exact .inr ⟨o, .alt k ho, h'⟩
  | .guard g cn t, j, bs, h => by
    cases h with
    | guard h =>
      rcases MatchTree.exposes c c₁ t h with h' | ⟨o, ho, h'⟩
      · exact .inl (.guard h')
      · exact .inr ⟨o, .guard ho, h'⟩

/-- The skeleton of a matcher's match tree is the scrutinee's: its choices, guards and holes. -/
theorem matchTree_node : ∀ (n : Nat) (x : N.L) {j : ID} {bs : List Nat},
    (matchTree n x).Node j bs → Mentions x.toRef (rootOf j)
  | n, .choice i ars alts, j, bs, h => by
    have e : matchTree n (.choice i ars alts) = .choice i ars fun j => matchTree n (alts j) := by
      cases n <;> rfl
    rw [e] at h
    cases h with
    | here => exact .choice
    | alt k h => exact .alt (k := k) (matchTree_node n (alts k) h)
  | n, .guard g cn x, j, bs, h => by
    have e : matchTree n (.guard g cn x) = .guard g cn (matchTree n x) := by cases n <;> rfl
    rw [e] at h
    cases h with
    | guard h => exact .guard (matchTree_node n x h)
  | 0, .hole i, j, bs, h => by
    cases h with
    | here => exact .hole
    | alt k h => rcases k with _ | _ | k <;> cases h
  | _ + 1, .hole i, j, bs, h => by
    cases h with
    | here => exact .hole
    | alt k h => rcases k with _ | _ | k <;> cases h
  | 0, .zero, _, _, h | _ + 1, .zero, _, _, h => nomatch h
  | 0, .succ _, _, _, h | _ + 1, .succ _, _, _, h => nomatch h
  | 0, .fail, _, _, h | _ + 1, .fail, _, _, h => nomatch h
  | 0, .cut, _, _, h | _ + 1, .cut, _, _, h => nomatch h

/-- **D2, the region half (second half of J8).** The continuations take no supply, so a generated
matcher allocates nothing: every site it exposes is the scrutinee's (a choice, guard or hole of
`x`) or exposed by the one continuation call at a leaf of its match tree. -/
theorem caseL_j8_regions (hL : IsCaseL L G) (hG : IsCaseG G) (n : Nat) (c : Unit → N.L)
    (c₁ : N.L → N.L) (x : N.L) {j : ID} {bs : List Nat} (h : Exposes (L n c c₁ x).toRef j bs) :
    Mentions x.toRef (rootOf j) ∨
      ∃ o, (matchTree n x).Calls o ∧ Exposes (callOut c c₁ o).toRef j bs := by
  rw [caseL_eq_lower hL, matchTree_fill hL hG] at h
  rcases MatchTree.exposes c c₁ _ h with h | h
  · exact .inl (matchTree_node n x h)
  · exact .inr h


end V19D2

end Regions

end Cleap.Bridge
