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

/-- **L3, in general.** The region context is a function of the path alone, so it is the same
context at every fuel (by construction). A site that a family `T` exposes at **any** fuel `m`
inside a region is typed by it, in particular a site first exposed at a larger fuel. The evidence
that the site gets the **right** sort is per instance (`V10Tests.allocT_region_typed`). -/
theorem typed_every_fuel {es : List Entry} (T : Nat → KicsLean.N.L)
    (hreg : ∀ m j bs, Exposes (T m) j bs → ∃ e ∈ es, e.suffix <:+ rootOf j)
    {m : Nat} {j : ID} {bs : List Nat} (h : Exposes (T m) j bs) :
    (regionCtx es (rootOf j)).isSome :=
  regionCtx_isSome.mpr (hreg m j bs h)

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

/-- The check with owner uniqueness: `none` when owners are unique and every pair is compatible.
A duplicated owner id is reported as such (`.error`), since `reaches` resolves a parent by id. -/
def check (es : List Entry) : Except String Unit :=
  if (es.map (·.owner)).Nodup then
    match firstClash es with
    | none => .ok ()
    | some (_, _, c) => .error s!"two owners claim the site {c}"
  else .error "an owner id is used twice"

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

/-- **L4, delegation accepted**: three levels of the generated layout below `[1]`, nested
regions all delegated (the outermost invocation's region holds every other one, through a
chain). -/
theorem layout_ok : firstClash (layout [1] 3) = none := by decide

end Regions

end Cleap.Bridge
