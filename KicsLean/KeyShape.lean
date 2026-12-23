import KicsLean.Derive
import KicsLean.Rigid
theorem CleapLibraryModule.KicsLean.KeyShape.runtime : True := trivial

/-!
# KicsLean.KeyShape: pathwise key consistency, compositionally (step S5.2, A5)

doc/TASK-S5.md, A5/A6, with Fable's design (REPORT-S5). The derivation needs **key consistency
on the σ-path** (`KeyCons σ t`: a key is posted with one payload). The global check `KeysOK` over
all guards is sufficient but fails on generated code where a choice is lifted out of an atom's
operand (C4: two payloads under one key, in different alternatives). This module states key
consistency so that it composes along the generated code:

* a **frame** `K : ID → Option LinAtom`, universally quantified: the payloads of posts of shared
  values (an argument read twice posts its guards twice, with equal payloads);
* a **region** `U : ID → Prop` per term: the keys of the term's own posts. Regions of independent
  computations are disjoint (`Disj`), since every call site has its own supply (`under`).

`KeyS σ K U t`: when the frame leaves the region free, every post of `t` on the σ-path is in the
frame or in the region, and keys in the region carry one payload. With the empty frame this is
`KeyCons` (`KeyS.keyCons`).

The per-construct lemmas are stated by membership of posts, never by list equality:
`KeyS.sub`, `KeyS.choice` (each alternative under its selecting decision: the pathwise step),
`KeyS.seq` (sequential composition with disjoint regions), `KeyS.bind` (sharing; `KeyS.share` at a
binding, step P14), the guard
rules (`guard_fresh`, `guard_known`, inversion), and the `&>` and `atom!` lemmas.
-/

namespace KicsLean

/-! ## Regions -/

/-- A set of keys. -/
abbrev Region := ID → Prop

namespace Region

/-- No key. -/
def bot : Region := fun _ => False

/-- One key. -/
def only (g : ID) : Region := fun h => h = g

/-- Both. -/
def union (U V : Region) : Region := fun g => U g ∨ V g

/-- The keys of the IDs allocated below a supply. -/
def under (s : Supply) : Region := fun g => ∃ p, g = .prog (p ++ s)

/-- `U` is contained in `V` (a structure: the walker treats a hypothesis by its conclusion). -/
structure Sub (U V : Region) : Prop where
  run : ∀ g, U g → V g

theorem Sub.refl (U : Region) : Sub U U := ⟨fun _ h => h⟩

theorem Sub.trans {U V W : Region} (h : Sub U V) (h' : Sub V W) : Sub U W :=
  ⟨fun g hg => h'.run g (h.run g hg)⟩

theorem Sub.bot (U : Region) : Sub bot U := ⟨fun _ h => h.elim⟩

theorem Sub.union_left {U V W : Region} (h : Sub U W) (h' : Sub V W) : Sub (union U V) W :=
  ⟨fun _ hg => hg.elim (h.run _) (h'.run _)⟩

theorem Sub.inl {U V W : Region} (h : Sub U V) : Sub U (union V W) := ⟨fun _ hg => .inl (h.run _ hg)⟩

theorem Sub.inr {U V W : Region} (h : Sub U W) : Sub U (union V W) := ⟨fun _ hg => .inr (h.run _ hg)⟩

/-- A site's supply is below its parent. -/
theorem under_site (n : Nat) (s : Supply) : Sub (under (n :: s)) (under s) := by
  refine ⟨fun g ⟨p, hp⟩ => ?_⟩
  exact ⟨p ++ [n], by simp [hp]⟩

/-- Below a site of a supply below `s` (the walker's form). -/
theorem Sub.under_cons {n : Nat} {s' s : Supply} (h : Sub (under s') (under s)) :
    Sub (under (n :: s')) (under s) := (under_site n s').trans h

theorem under_id (s : Supply) : under s s.id := ⟨[], rfl⟩

end Region

/-- Two regions share no key (a structure: the walker treats a hypothesis by its conclusion). -/
structure Disj (U V : Region) : Prop where
  run : ∀ g, U g → V g → False

namespace Disj

theorem symm {U V : Region} (h : Disj U V) : Disj V U := ⟨fun g hv hu => h.run g hu hv⟩

theorem bot_left (V : Region) : Disj Region.bot V := ⟨fun _ h _ => h⟩

theorem bot_right (U : Region) : Disj U Region.bot := ⟨fun _ _ h => h⟩

theorem sub {U U' V V' : Region} (h : Disj U' V') (hU : Region.Sub U U') (hV : Region.Sub V V') :
    Disj U V := ⟨fun g hu hv => h.run g (hU.run g hu) (hV.run g hv)⟩

theorem union_left {U V W : Region} (h : Disj U W) (h' : Disj V W) : Disj (Region.union U V) W :=
  ⟨fun g hg hw => hg.elim (fun hu => h.run g hu hw) (fun hv => h'.run g hv hw)⟩

theorem union_right {U V W : Region} (h : Disj U V) (h' : Disj U W) : Disj U (Region.union V W) :=
  ⟨fun g hu hg => hg.elim (fun hv => h.run g hu hv) (fun hw => h'.run g hu hw)⟩

/-- Peeling a site off the left region (the walker's form). -/
theorem under_left {n : Nat} {s : Supply} {V : Region} (h : Disj (Region.under s) V) :
    Disj (Region.under (n :: s)) V := h.sub (Region.under_site n s) (Region.Sub.refl V)

/-- Peeling a site off the right region (the walker's form). -/
theorem under_right {U : Region} {n : Nat} {s : Supply} (h : Disj U (Region.under s)) :
    Disj U (Region.under (n :: s)) := h.sub (Region.Sub.refl U) (Region.under_site n s)

/-- **Two sites of one supply** allocate disjoint keys: `n ≠ m` is a fact about the generated
site literals. -/
theorem sites {n m : Nat} (hnm : n ≠ m) (s : Supply) :
    Disj (Region.under (n :: s)) (Region.under (m :: s)) := by
  refine ⟨fun g ⟨p, hp⟩ ⟨q, hq⟩ => ?_⟩
  rw [hp] at hq
  simp only [ID.prog.injEq] at hq
  have hl : p.length = q.length := by
    have := congrArg List.length hq
    simp at this
    omega
  have := (List.append_inj hq hl).2
  simp at this
  exact hnm this

/-- **Two distinct keys** (the walker's form: the comparison closes by computation). -/
theorem only_only {g g' : ID} (h : decide (g = g') = false) :
    Disj (Region.only g) (Region.only g') :=
  ⟨fun _ h1 h2 => by subst h1; subst h2; simp at h⟩

/-- **Two sites**, in the walker's form: the literal comparison closes by computation. -/
theorem sites' {n m : Nat} (hnm : (n == m) = false) (s : Supply) :
    Disj (Region.under (n :: s)) (Region.under (m :: s)) :=
  sites (by intro h; subst h; simp at hnm) s

end Disj

/-! ## The class -/

/-- The posts of a term on the σ-path, with the laws the composition lemmas need. -/
class KeyShape (L : Type) [NonDet L] where
  posts : Valuation → L → List (ID × LinAtom)
  posts_choice : ∀ (σ : Valuation) (i : ID) (ars : List Nat) (alts : Nat → L),
    posts σ (NonDet.choice i ars alts) = match choose σ i ars with
      | some k => posts σ (alts k)
      | none => []
  posts_atom : ∀ (σ : Valuation) (g : ID) (a : LinAtom) (x : L),
    posts σ (NonDet.guard g (.atom a) x) = (g, a) :: (if a.truth σ then posts σ x else [])
  posts_bind : ∀ (σ : Valuation) (g : ID) (bs : Binds) (x : L),
    posts σ (NonDet.guard g (.bind bs) x) = posts σ x
  posts_fail : ∀ (σ : Valuation), posts σ (NonDet.fail : L) = []
  posts_cut : ∀ (σ : Valuation), posts σ (NonDet.cut : L) = []
  posts_hole : ∀ (σ : Valuation) (i : ID), posts σ (NonDet.hole i : L) = []

instance : KeyShape N.L where
  posts := N.L.posts
  posts_choice σ i ars alts := by
    show N.L.posts σ (.choice i ars alts) = _
    cases h : choose σ i ars <;> simp [N.L.posts, h]
  posts_atom _ _ _ _ := rfl
  posts_bind _ _ _ _ := rfl
  posts_fail _ := rfl
  posts_cut _ := rfl
  posts_hole _ _ := rfl

instance : KeyShape Bool.L where
  posts := Bool.L.posts
  posts_choice σ i ars alts := by
    show Bool.L.posts σ (.choice i ars alts) = _
    cases h : choose σ i ars <;> simp [Bool.L.posts, h]
  posts_atom _ _ _ _ := rfl
  posts_bind _ _ _ _ := rfl
  posts_fail _ := rfl
  posts_cut _ := rfl
  posts_hole _ _ := rfl

/-- **Transport** to a lifted type whose constructors `toRef` maps to the reference's. -/
@[instance_reducible] def KeyShape.ofRef {α ρ : Type} [NonDet α] [NonDet ρ] [KeyShape ρ] (toRef : α → ρ)
    (hc : ∀ i ars alts, toRef (NonDet.choice i ars alts) = NonDet.choice i ars (fun k => toRef (alts k)))
    (hg : ∀ g c x, toRef (NonDet.guard g c x) = NonDet.guard g c (toRef x))
    (hf : toRef NonDet.fail = NonDet.fail) (hu : toRef NonDet.cut = NonDet.cut)
    (hh : ∀ i, toRef (NonDet.hole i) = NonDet.hole i) : KeyShape α where
  posts σ t := KeyShape.posts σ (toRef t)
  posts_choice σ i ars alts := by
    rw [hc, KeyShape.posts_choice]
  posts_atom σ g a x := by rw [hg, KeyShape.posts_atom]
  posts_bind σ g bs x := by rw [hg, KeyShape.posts_bind]
  posts_fail σ := by rw [hf, KeyShape.posts_fail]
  posts_cut σ := by rw [hu, KeyShape.posts_cut]
  posts_hole σ i := by rw [hh, KeyShape.posts_hole]

/-! ## Key consistency in a frame and a region -/

section KeyS

variable {L : Type} [NonDet L] [KeyShape L]

/-- **`KeyS σ K U t`**: if the frame `K` leaves the region `U` free, every post of `t` on the
σ-path is in the frame (with the frame's payload) or in the region, and keys in the region carry
one payload. -/
structure KeyS (σ : Valuation) (K : ID → Option LinAtom) (U : Region) (t : L) : Prop where
  /-- A structure, not a definition: the walker treats a hypothesis by its conclusion. -/
  run : (∀ g, U g → K g = none) →
    (∀ e ∈ KeyShape.posts σ t, K e.1 = some e.2 ∨ U e.1) ∧
    (∀ g a a', (g, a) ∈ KeyShape.posts σ t → (g, a') ∈ KeyShape.posts σ t → U g → a = a')

variable {σ : Valuation} {K : ID → Option LinAtom}

/-- Payloads of one key in posts are equal, in a key-consistent term (frame or region). -/
theorem KeyS.eq {U : Region} {t : L} (h : KeyS σ K U t) (hK : ∀ g, U g → K g = none) {g : ID}
    {a a' : LinAtom} (ha : (g, a) ∈ KeyShape.posts σ t) (ha' : (g, a') ∈ KeyShape.posts σ t) :
    a = a' := by
  obtain ⟨h1, h2⟩ := h.run hK
  rcases h1 _ ha with ka | ua
  · rcases h1 _ ha' with ka' | ua'
    · simp only at ka ka'; rw [ka] at ka'; exact Option.some.inj ka'
    · exact h2 g a a' ha ha' ua'
  · exact h2 g a a' ha ha' ua

/-- **Transport by posts**: key consistency depends only on the posts (between any two shapes,
e.g. a lifted value and its reference image). -/
theorem KeyS.ofPosts {L' : Type} [NonDet L'] [KeyShape L'] {U : Region} {t : L} {r : L'}
    (hp : KeyShape.posts σ t = KeyShape.posts σ r) (h : KeyS σ K U r) : KeyS σ K U t :=
  ⟨fun hK => by rw [hp]; exact h.run hK⟩

/-- **Weakening the region.** -/
theorem KeyS.sub {U V : Region} {t : L} (hs : Region.Sub U V) (h : KeyS σ K U t) : KeyS σ K V t := by
  refine ⟨fun hK => ?_⟩
  have hK' : ∀ g, U g → K g = none := fun g hu => hK g (hs.run g hu)
  refine ⟨fun e he => ((h.run hK').1 e he).imp id (hs.run _), fun g a a' ha ha' _ => KeyS.eq h hK' ha ha'⟩

/-- **The bridge**: with the empty frame, key consistency in a region is `KeyCons` on the
σ-path of the posts. -/
theorem KeyS.cons {U : Region} {t : L} (h : KeyS σ (fun _ => none) U t) :
    ∀ g a a', (g, a) ∈ KeyShape.posts σ t → (g, a') ∈ KeyShape.posts σ t → a = a' :=
  fun _ _ _ ha ha' => KeyS.eq h (fun _ _ => rfl) ha ha'

/-- **A choice**: each alternative under its selecting decision (the pathwise step). -/
theorem KeyS.choice {U : Region} {i : ID} {ars : List Nat} {alts : Nat → L}
    (h : ∀ k, choose σ i ars = some k → KeyS σ K U (alts k)) :
    KeyS σ K U (NonDet.choice i ars alts) := by
  refine ⟨fun hK => ?_⟩
  rw [KeyShape.posts_choice]
  cases hc : choose σ i ars with
  | none => exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  | some k => exact (h k hc).run hK

/-- A term with no posts. -/
theorem KeyS.nil {U : Region} {t : L} (h : KeyShape.posts σ t = []) : KeyS σ K U t := by
  refine ⟨fun _ => ?_⟩
  rw [h]
  exact ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩

theorem KeyS.fail {U : Region} : KeyS σ K U (NonDet.fail : L) := KeyS.nil (KeyShape.posts_fail σ)

theorem KeyS.cut {U : Region} : KeyS σ K U (NonDet.cut : L) := KeyS.nil (KeyShape.posts_cut σ)

theorem KeyS.hole {U : Region} {i : ID} : KeyS σ K U (NonDet.hole i : L) :=
  KeyS.nil (KeyShape.posts_hole σ i)

/-- **A binding guard** posts nothing itself. -/
theorem KeyS.guard_bind {U : Region} {g : ID} {bs : Binds} {x : L} (h : KeyS σ K U x) :
    KeyS σ K U (NonDet.guard g (.bind bs) x) := by
  refine ⟨fun hK => ?_⟩; rw [KeyShape.posts_bind]; exact h.run hK

/-- **A known atom guard**: its key is in the frame with its payload; the body is needed only
where the atom holds (its posts are on the σ-path only then). -/
theorem KeyS.guard_known' {U : Region} {g : ID} {a : LinAtom} {x : L} (hg : K g = some a)
    (h : a.truth σ = true → KeyS σ K U x) : KeyS σ K U (NonDet.guard g (.atom a) x) := by
  refine ⟨fun hK => ?_⟩
  rw [KeyShape.posts_atom]
  have hU : ¬ U g := fun hu => by rw [hK g hu] at hg; cases hg
  cases ht : a.truth σ with
  | false =>
    refine ⟨fun e he => ?_, fun g' b b' hb hb' hu => ?_⟩
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; exact .inl hg
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hb hb'
      cases hb; cases hb'; rfl
  | true =>
  have hx := (h ht).run hK
  have mem : ∀ e, e ∈ (if true = true then KeyShape.posts σ x else []) → e ∈ KeyShape.posts σ x :=
    fun _ he => he
  refine ⟨fun e he => ?_, fun g' b b' hb hb' hu => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact .inl hg
    · exact hx.1 e (mem e he)
  · rcases List.mem_cons.mp hb with hb | hb <;> rcases List.mem_cons.mp hb' with hb' | hb'
    · cases hb; cases hb'; rfl
    · cases hb; exact absurd hu hU
    · cases hb'; exact absurd hu hU
    · exact hx.2 g' b b' (mem _ hb) (mem _ hb') hu

/-- **A known atom guard** (body unconditionally). -/
theorem KeyS.guard_known {U : Region} {g : ID} {a : LinAtom} {x : L} (hg : K g = some a)
    (h : KeyS σ K U x) : KeyS σ K U (NonDet.guard g (.atom a) x) :=
  KeyS.guard_known' hg fun _ => h

/-- The frame `K` with key `g` set to `a`. -/
def frameSet (K : ID → Option LinAtom) (g : ID) (a : LinAtom) : ID → Option LinAtom :=
  fun h => if h = g then some a else K h

/-- **A fresh atom guard**: its key is the term's own, disjoint from the rest of its region; the
body is key-consistent in the frame extended by the guard's payload. -/
theorem KeyS.guard_fresh {U : Region} {g : ID} {a : LinAtom} {x : L}
    (hd : Disj (Region.only g) U) (h : KeyS σ (frameSet K g a) U x) :
    KeyS σ K (Region.union (Region.only g) U) (NonDet.guard g (.atom a) x) := by
  refine ⟨fun hK => ?_⟩
  rw [KeyShape.posts_atom]
  have hK' : ∀ h, U h → frameSet K g a h = none := by
    intro h hu
    have hne : h ≠ g := fun he => hd.run g rfl (he ▸ hu)
    simp only [frameSet, ite_eq_right hne]
    exact hK h (.inr hu)
  have hx := h.run hK'
  have mem : ∀ e, e ∈ (if a.truth σ then KeyShape.posts σ x else []) → e ∈ KeyShape.posts σ x := by
    intro e he; split at he
    · exact he
    · nomatch he
  -- A post of the body: in the extended frame or the region.
  have body : ∀ e ∈ KeyShape.posts σ x, (e.1 = g ∧ e.2 = a) ∨ K e.1 = some e.2 ∨ U e.1 := by
    intro e he
    rcases hx.1 e he with hf | hu
    · simp only [frameSet] at hf
      split at hf
      · rename_i heq; exact .inl ⟨heq, (Option.some.inj hf).symm⟩
      · exact .inr (.inl hf)
    · exact .inr (.inr hu)
  refine ⟨fun e he => ?_, fun g' b b' hb hb' hu => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact .inr (.inl rfl)
    · rcases body e (mem e he) with ⟨h1, _⟩ | hk | hu
      · exact .inr (.inl h1)
      · exact .inl hk
      · exact .inr (.inr hu)
  · -- The payloads at `g` are all `a`; in `U`, the body's region rule.
    have atG : ∀ c, (g', c) ∈ (g, a) :: (if a.truth σ then KeyShape.posts σ x else []) → g' = g →
        c = a := by
      intro c hc hg
      rcases List.mem_cons.mp hc with hc | hc
      · cases hc; rfl
      · rcases body _ (mem _ hc) with ⟨_, h2⟩ | hk | hu'
        · exact h2
        · simp only at hk; rw [hK g' (.inl hg)] at hk; cases hk
        · exact absurd (hg ▸ hu') (fun hu => hd.run g rfl hu)
    rcases hu with hg | hu
    · rw [atG b hb hg, atG b' hb' hg]
    · have hne : g' ≠ g := fun he => hd.run g rfl (he ▸ hu)
      rcases List.mem_cons.mp hb with hb | hb
      · cases hb; exact absurd rfl hne
      rcases List.mem_cons.mp hb' with hb' | hb'
      · cases hb'; exact absurd rfl hne
      exact hx.2 g' b b' (mem _ hb) (mem _ hb') hu

/-- **Sequential composition**: the posts of `t` are among those of `a` and `b`, which are
key-consistent in one frame with disjoint regions. -/
theorem KeyS.seq {L₁ L₂ : Type} [NonDet L₁] [KeyShape L₁] [NonDet L₂] [KeyShape L₂]
    {Ua Ub : Region} {a : L₁} {b : L₂} {t : L}
    (hm : ∀ e ∈ KeyShape.posts σ t, e ∈ KeyShape.posts σ a ∨ e ∈ KeyShape.posts σ b)
    (hd : Disj Ua Ub) (ha : KeyS σ K Ua a) (hb : KeyS σ K Ub b) :
    KeyS σ K (Region.union Ua Ub) t := by
  refine ⟨fun hK => ?_⟩
  have ha' := ha.run fun g hu => hK g (.inl hu)
  have hb' := hb.run fun g hu => hK g (.inr hu)
  refine ⟨fun e he => ?_, fun g c c' hc hc' hu => ?_⟩
  · rcases hm e he with he | he
    · exact (ha'.1 e he).imp id .inl
    · exact (hb'.1 e he).imp id .inr
  · -- A key of `Ua` is not in the frame, so its posts are `a`'s; likewise for `Ub`.
    rcases hu with hu | hu
    · have inA : ∀ d, (g, d) ∈ KeyShape.posts σ t → (g, d) ∈ KeyShape.posts σ a := by
        intro d hd'
        rcases hm _ hd' with h | h
        · exact h
        · rcases hb'.1 _ h with hk | hv
          · simp only at hk; rw [hK g (.inl hu)] at hk; cases hk
          · exact absurd hv (hd.run g hu)
      exact ha'.2 g c c' (inA c hc) (inA c' hc') hu
    · have inB : ∀ d, (g, d) ∈ KeyShape.posts σ t → (g, d) ∈ KeyShape.posts σ b := by
        intro d hd'
        rcases hm _ hd' with h | h
        · rcases ha'.1 _ h with hk | hv
          · simp only at hk; rw [hK g (.inr hu)] at hk; cases hk
          · exact absurd hu (hd.run g hv)
        · exact h
      exact hb'.2 g c c' (inB c hc) (inB c' hc') hu

end KeyS

/-! ## Sharing -/

/-- The first payload of key `g` in a list of posts. -/
def postLookup : List (ID × LinAtom) → ID → Option LinAtom
  | [], _ => none
  | e :: l, g => if e.1 = g then some e.2 else postLookup l g

theorem postLookup_mem : ∀ {l : List (ID × LinAtom)} {g : ID} {a : LinAtom},
    postLookup l g = some a → (g, a) ∈ l
  | [], _, _, h => nomatch h
  | e :: l, g, a, h => by
    simp only [postLookup] at h
    split at h
    · rename_i he; cases h; exact List.mem_cons.mpr (.inl (by rw [← he]))
    · exact List.mem_cons_of_mem _ (postLookup_mem h)

theorem postLookup_none : ∀ {l : List (ID × LinAtom)} {g : ID}, postLookup l g = none →
    ∀ a, (g, a) ∉ l
  | [], _, _, _, h => nomatch h
  | e :: l, g, h, a, hm => by
    simp only [postLookup] at h
    split at h
    · cases h
    · rename_i hne
      rcases List.mem_cons.mp hm with he | hm
      · exact hne (by rw [← he])
      · exact postLookup_none h a hm

section Bind

variable {L₁ L₂ : Type} [NonDet L₁] [KeyShape L₁] [NonDet L₂] [KeyShape L₂]
variable {σ : Valuation} {K : ID → Option LinAtom}

/-- **Sharing** (A5): a value `a` with its own posts, used by `f` any number of times. `f` is
key-consistent for every frame in which `a` is (`a`'s posts are then in the frame, with equal
payloads); the frame is `K` overridden by `a`'s posts. -/
theorem KeyS.bind {Ua U : Region} {a : L₁} {t : L₂} (ha : KeyS σ K Ua a)
    (hf : ∀ K', KeyS σ K' Region.bot a → KeyS σ K' U t) (hd : Disj Ua U) :
    KeyS σ K (Region.union Ua U) t := by
  refine ⟨fun hK => ?_⟩
  have ha' := ha.run fun g hu => hK g (.inl hu)
  let K' : ID → Option LinAtom := fun g => match postLookup (KeyShape.posts σ a) g with
    | some p => some p
    | none => K g
  -- `a` is in the frame `K'`.
  have haK' : KeyS σ K' Region.bot a := by
    refine ⟨fun _ => ?_⟩
    refine ⟨fun e he => .inl ?_, fun _ _ _ _ _ h => h.elim⟩
    show (match postLookup (KeyShape.posts σ a) e.1 with | some p => some p | none => K e.1) = _
    cases hl : postLookup (KeyShape.posts σ a) e.1 with
    | none => exact absurd he (postLookup_none hl e.2)
    | some p =>
      have hp := postLookup_mem hl
      exact congrArg some (KeyS.eq ha (fun g hu => hK g (.inl hu)) hp he)
  -- `U` is free in `K'`: its keys are neither in the frame nor `a`'s.
  have hU : ∀ g, U g → K' g = none := by
    intro g hu
    show (match postLookup (KeyShape.posts σ a) g with | some p => some p | none => K g) = none
    cases hl : postLookup (KeyShape.posts σ a) g with
    | none => exact hK g (.inr hu)
    | some p =>
      rcases ha'.1 _ (postLookup_mem hl) with hk | hu'
      · simp only at hk; rw [hK g (.inr hu)] at hk; cases hk
      · exact absurd hu (hd.run g hu')
  have ht := (hf K' haK').run hU
  refine ⟨fun e he => ?_, fun g c c' hc hc' hu => ?_⟩
  · rcases ht.1 e he with hk | hu
    · simp only [K'] at hk
      split at hk
      · rename_i p hl
        cases hk
        exact (ha'.1 _ (postLookup_mem hl)).imp id .inl
      · exact .inl hk
    · exact .inr (.inr hu)
  · rcases hu with hu | hu
    · -- A key of `a`'s region: not in `U`, so both payloads are `K'`'s.
      have hnu : ¬ U g := fun h => hd.run g hu h
      rcases ht.1 _ hc with hk | h
      · rcases ht.1 _ hc' with hk' | h'
        · simp only at hk hk'
          rw [hk] at hk'
          exact Option.some.inj hk'
        · exact absurd h' hnu
      · exact absurd h hnu
    · exact ht.2 g c c' hc hc' hu

end Bind

/-! ## Sharing at a binding (step P14) -/

section Share

variable {σ : Valuation}

/-- **The frame grows**: a value in the frame `K` is in every frame that extends `K`. The region
`⊥` case of `KeyS.ext_mono` (step P16, below), kept in this form for the walk (`shareGoal`). -/
theorem KeyS.frame_mono {L : Type} [NonDet L] [KeyShape L] {K K' : ID → Option LinAtom}
    (hext : ∀ g p, K g = some p → K' g = some p) {x : L} (h : KeyS σ K Region.bot x) :
    KeyS σ K' Region.bot x :=
  ⟨fun _ => ⟨fun e he => .inl (hext _ _ (((h.run fun _ h => h.elim).1 e he).resolve_right id)),
    fun _ _ _ _ _ h => h.elim⟩⟩

variable {L₁ L₂ : Type} [NonDet L₁] [KeyShape L₁] [NonDet L₂] [KeyShape L₂]
  {K : ID → Option LinAtom}

/-- **Sharing, with the frame's growth** (step P14, Y1): `KeyS.bind`, where the consumer also
learns that its frame `K'` extends `K`, so the values already in `K`'s frame (a function's
arguments) stay in the frame after the producer's posts are added. -/
theorem KeyS.bind_ext {Ua U : Region} {a : L₁} {t : L₂} (ha : KeyS σ K Ua a)
    (hf : ∀ K', (∀ g p, K g = some p → K' g = some p) → KeyS σ K' Region.bot a → KeyS σ K' U t)
    (hd : Disj Ua U) : KeyS σ K (Region.union Ua U) t := by
  refine ⟨fun hK => ?_⟩
  have ha' := ha.run fun g hu => hK g (.inl hu)
  let K' : ID → Option LinAtom := fun g => match postLookup (KeyShape.posts σ a) g with
    | some p => some p
    | none => K g
  -- `K'` extends `K`: a post of `a` at a key of `K` carries `K`'s payload (`a`'s region is free).
  have hext : ∀ g p, K g = some p → K' g = some p := by
    intro g p hg
    show (match postLookup (KeyShape.posts σ a) g with | some p => some p | none => K g) = _
    cases hl : postLookup (KeyShape.posts σ a) g with
    | none => exact hg
    | some q =>
      rcases ha'.1 _ (postLookup_mem hl) with hk | hu
      · simp only at hk; rw [hk] at hg; exact hg
      · rw [hK g (.inl hu)] at hg; cases hg
  have haK' : KeyS σ K' Region.bot a := by
    refine ⟨fun _ => ?_⟩
    refine ⟨fun e he => .inl ?_, fun _ _ _ _ _ h => h.elim⟩
    show (match postLookup (KeyShape.posts σ a) e.1 with | some p => some p | none => K e.1) = _
    cases hl : postLookup (KeyShape.posts σ a) e.1 with
    | none => exact absurd he (postLookup_none hl e.2)
    | some p =>
      have hp := postLookup_mem hl
      exact congrArg some (KeyS.eq ha (fun g hu => hK g (.inl hu)) hp he)
  have hU : ∀ g, U g → K' g = none := by
    intro g hu
    show (match postLookup (KeyShape.posts σ a) g with | some p => some p | none => K g) = none
    cases hl : postLookup (KeyShape.posts σ a) g with
    | none => exact hK g (.inr hu)
    | some p =>
      rcases ha'.1 _ (postLookup_mem hl) with hk | hu'
      · simp only at hk; rw [hK g (.inr hu)] at hk; cases hk
      · exact absurd hu (hd.run g hu')
  have ht := (hf K' hext haK').run hU
  refine ⟨fun e he => ?_, fun g c c' hc hc' hu => ?_⟩
  · rcases ht.1 e he with hk | hu
    · simp only [K'] at hk
      split at hk
      · rename_i p hl
        cases hk
        exact (ha'.1 _ (postLookup_mem hl)).imp id .inl
      · exact .inl hk
    · exact .inr (.inr hu)
  · rcases hu with hu | hu
    · have hnu : ¬ U g := fun h => hd.run g hu h
      rcases ht.1 _ hc with hk | h
      · rcases ht.1 _ hc' with hk' | h'
        · simp only at hk hk'
          rw [hk] at hk'
          exact Option.some.inj hk'
        · exact absurd h' hnu
      · exact absurd h hnu
    · exact ht.2 g c c' hc hc' hu

/-- **Y1's rule, at the binding** (step P14, F2): a producer `a`, bound once and read by `t` any
number of times, is proved key-consistent once in its own allocation region `Ua`; its posts
extend the frame (`K'` ⊇ `K`, `a` in `K'`), and the consumer `t` is checked under that frame in a
region `U` for its own new work. Disjointness (Y2) is between the producer's region and the
consumer's **new** region only, not between whole footprints: the consumer's reads of `a` are
the frame's. The argument `a` is explicit: it is the origin the walk names (`Cleap.Meta.Keys`). -/
theorem KeyS.share {R Ua U : Region} {t : L₂} (a : L₁)
    (hf : ∀ K', (∀ g p, K g = some p → K' g = some p) → KeyS σ K' Region.bot a → KeyS σ K' U t)
    (ha : KeyS σ K Ua a) (hd : Disj Ua U) (hs : Region.Sub (Region.union Ua U) R) :
    KeyS σ K R t :=
  KeyS.sub hs (KeyS.bind_ext ha hf hd)

end Share

/-! ## Frames that grow (step P16)

doc/TASK-P16.md Q1. A continuation's key hypothesis in a group's induction is quantified over
every frame that extends the starting one: `∀ K', FrameExt K₀ K' → ∀ as, … → KeyS σ K' R' (k as)`.
`FrameExt` is a structure so the walker matches a hypothesis `FrameExt K₀ K` by its conclusion
(its subject is the frame `K`), as for `Region.Sub` and `Disj`.

**What compatibility has to say** (the brief's `Compat K' …`): nothing beyond the extension.
`KeyS σ K' R t` already assumes that `K'` leaves `R` free (its `run` premise), so a frame that
claims a key of the continuation's own region makes the conclusion vacuous rather than false; no
separate condition on `K'` is needed (`KeyS.ext_mono` shows the conclusion side is monotone). The
difference between the fixed-frame hypothesis and the general one is only in the premise: at an
extension the argument's posts may be the extension's (`KeyS σ K' ⊥ a`), which the fixed-frame
hypothesis says nothing about (Q3; `Cleap.Bridge.P16Tests` shows a continuation with the fixed-frame
property and not the general one). -/

section Frames

/-- `K'` extends `K`: every entry of `K` is kept. -/
structure FrameExt (K K' : ID → Option LinAtom) : Prop where
  run : ∀ g p, K g = some p → K' g = some p

namespace FrameExt

theorem refl (K : ID → Option LinAtom) : FrameExt K K := ⟨fun _ _ h => h⟩

theorem trans {K K' K'' : ID → Option LinAtom} (h : FrameExt K K') (h' : FrameExt K' K'') :
    FrameExt K K'' := ⟨fun g p hg => h'.run g p (h.run g p hg)⟩

/-- `trans` with the later growth first (step P17.2): the walk keys a `FrameExt` goal by its
second frame, so the first premise of `comp` is keyed by the goal's own and fixes the middle frame
from a hypothesis before the second premise is tried (with `trans` the first premise's subject
would be the open middle frame). -/
theorem comp {K M K'' : ID → Option LinAtom} (h2 : FrameExt M K'') (h1 : FrameExt K M) :
    FrameExt K K'' := h1.trans h2

/-- Composed with the growth `KeyS.share` gives its consumer (the unfolded form). -/
theorem of_ext {K K' K'' : ID → Option LinAtom} (h : FrameExt K K')
    (hext : ∀ g p, K' g = some p → K'' g = some p) : FrameExt K K'' :=
  ⟨fun g p hg => hext g p (h.run g p hg)⟩

end FrameExt

variable {σ : Valuation} {L : Type} [NonDet L] [KeyShape L]

/-- **The conclusion side is monotone in the frame**, in any region: a frame that extends `K`
and still leaves `U` free sees every post of `t` in itself or in `U`. (A frame that doesn't leave
`U` free makes `KeyS` vacuous.) -/
theorem KeyS.ext_mono {K K' : ID → Option LinAtom} (hext : FrameExt K K') {U : Region} {t : L}
    (h : KeyS σ K U t) : KeyS σ K' U t := by
  refine ⟨fun hK' => ?_⟩
  have hK : ∀ g, U g → K g = none := fun g hu => by
    cases hk : K g with
    | none => rfl
    | some p => exact absurd ((hext.run g p hk).symm.trans (hK' g hu)) (fun h => nomatch h)
  obtain ⟨h1, h2⟩ := h.run hK
  exact ⟨fun e he => (h1 e he).imp (hext.run _ _) id, h2⟩

/-- **Vacuous at an occupied region** (step P17.1, S1): a frame that already claims a key of the
region `U` makes `KeyS σ K U t` hold for every term, so a future-frame obligation at such a frame
asks nothing. The obligation is substantive only at frames that leave `U` free (the free-region
fixture of `Cleap.Bridge.P17Tests`). -/
theorem KeyS.of_occupied {K : ID → Option LinAtom} {U : Region} {g : ID} (hu : U g)
    (hk : K g ≠ none) (t : L) : KeyS σ K U t :=
  ⟨fun hfree => absurd (hfree g hu) hk⟩

/-- **Vacuous over every future frame** (step P18.3, Fable's ruling D5): a frame that occupies a
key of the region keeps it in every extension (`FrameExt.run`), so the whole future-frame
obligation holds of any term. A fact of a call site at a frame, not of a lift's record. -/
theorem KeyS.of_occupied_ext {K₀ : ID → Option LinAtom} {U : Region} {g : ID} (hu : U g)
    (hk : K₀ g ≠ none) (t : L) : ∀ K', FrameExt K₀ K' → KeyS σ K' U t := by
  intro K' hK
  apply KeyS.of_occupied hu _ t
  intro h
  cases hp : K₀ g with
  | none => exact hk hp
  | some p => rw [hK.run g p hp] at h; cases h

end Frames

/-! ## `&>` -/

section Ensure

variable {L : Type} [NonDet L] [KeyShape L] {σ : Valuation}

theorem ensure.G_posts {x : L} {k : Bool.L → L}
    (hk : ∀ c ∈ [Bool.L.false, Bool.L.true], ∀ e ∈ KeyShape.posts σ (k c), e ∈ KeyShape.posts σ x) :
    ∀ (b : Bool.L), ∀ e ∈ KeyShape.posts σ (ensure.G x k b),
      e ∈ Bool.L.posts σ b ∨ e ∈ KeyShape.posts σ x := by
  intro b
  induction b with
  | false => intro e he; simp [ensure.G, KeyShape.posts_fail] at he
  | true => intro e he; exact .inr he
  | choice i ars alts ih =>
    intro e he
    simp only [ensure.G, KeyShape.posts_choice] at he
    simp only [Bool.L.posts]
    cases hc : choose σ i ars with
    | none => rw [hc] at he; nomatch he
    | some q => rw [hc] at he; exact ih q e he
  | fail => intro e he; simp [ensure.G, KeyShape.posts_fail] at he
  | hole i =>
    intro e he
    simp only [ensure.G, Bool.L.narrow, KeyShape.posts_choice] at he
    split at he
    · rename_i q _
      match q, he with
      | 0, he => exact .inr (hk _ (by simp) e he)
      | 1, he => exact .inr (hk _ (by simp) e he)
      | _ + 2, he => simp [KeyShape.posts_fail] at he
    · nomatch he
  | guard g c b ih =>
    intro e he
    cases c with
    | bind bs =>
      simp only [ensure.G, KeyShape.posts_bind] at he
      simp only [Bool.L.posts]; exact ih e he
    | atom a =>
      simp only [ensure.G, KeyShape.posts_atom] at he
      simp only [Bool.L.posts]
      rcases List.mem_cons.mp he with rfl | he
      · exact .inl List.mem_cons_self
      · split at he
        · rename_i ht
          rcases ih e he with h | h
          · exact .inl (List.mem_cons_of_mem _ (by simp [ht, h]))
          · exact .inr h
        · nomatch he
  | cut => intro e he; simp [ensure.G, KeyShape.posts_cut] at he

theorem ensure.L_posts : ∀ (n : Nat) (b : Bool.L) (x : L), ∀ e ∈ KeyShape.posts σ (ensure.L n b x),
    e ∈ Bool.L.posts σ b ∨ e ∈ KeyShape.posts σ x
  | 0, b, x => ensure.G_posts (fun _ _ e he => by
      simp [cutK, KeyShape.posts_cut] at he) b
  | n + 1, b, x => ensure.G_posts (fun c hc e he => by
      have := ensure.L_posts n c x e he
      rcases this with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp [Bool.L.posts] at h
      · exact h) b

/-- **`&>`**: the condition and the body, with disjoint regions. -/
theorem ensure.L_keys (n : Nat) {K : ID → Option LinAtom} {Ub Ux : Region} {b : Bool.L} {x : L}
    (hb : KeyS σ K Ub b) (hx : KeyS σ K Ux x) (hd : Disj Ub Ux) :
    KeyS σ K (Region.union Ub Ux) (ensure.L n b x) :=
  KeyS.seq (ensure.L_posts n b x) hd hb hx

end Ensure

/-! ## `atom!` -/

section Atom

variable {σ : Valuation}

/-- At most one entry, satisfying `P`. -/
def OneOf (P : ID × LinAtom → Prop) (p : Option (ID × LinAtom)) : Prop := ∀ q, p = some q → P q

/-- Reading an operand: every post is the operand's, or the continuation's, which posts at most
one entry outside `Q`, and that entry satisfies `P`. -/
theorem linK_posts (c : Int) (Q P : ID × LinAtom → Prop) :
    ∀ (a : N.L) (ts : List (ID × Int)) (k0 : Int) (k : LinK),
      (∀ ts k0, ∃ p, OneOf P p ∧ ∀ e ∈ Bool.L.posts σ (k ts k0), Q e ∨ p = some e) →
      ∃ p, OneOf P p ∧ ∀ e ∈ Bool.L.posts σ (N.L.linK c a ts k0 k),
        (e ∈ N.L.posts σ a ∨ Q e) ∨ p = some e := by
  intro a
  induction a with
  | zero =>
    intro ts k0 k hk; obtain ⟨p, hP, hp⟩ := hk ts k0
    exact ⟨p, hP, fun e he => (hp e he).imp .inr id⟩
  | succ x ih => intro ts k0 k hk; exact ih ts (k0 + c) k hk
  | hole i =>
    intro ts k0 k hk; obtain ⟨p, hP, hp⟩ := hk (ts ++ [(i, c)]) k0
    exact ⟨p, hP, fun e he => (hp e he).imp .inr id⟩
  | choice j ars alts ih =>
    intro ts k0 k hk
    simp only [N.L.linK, Bool.L.posts, N.L.posts]
    cases hq : choose σ j ars with
    | none => exact ⟨none, fun _ h => (nomatch h), fun e he => nomatch he⟩
    | some q =>
      obtain ⟨p, hP, hp⟩ := ih q ts k0 k hk
      exact ⟨p, hP, fun e he => hp e he⟩
  | fail => intro _ _ _ _; exact ⟨none, fun _ h => (nomatch h), fun e he => by simp [N.L.linK, Bool.L.posts] at he⟩
  | cut => intro _ _ _ _; exact ⟨none, fun _ h => (nomatch h), fun e he => by simp [N.L.linK, Bool.L.posts] at he⟩
  | guard g cn x ih =>
    intro ts k0 k hk
    obtain ⟨p, hP, hp⟩ := ih ts k0 k hk
    refine ⟨p, hP, fun e he => ?_⟩
    cases cn with
    | bind bs =>
      simp only [N.L.linK, Bool.L.posts] at he
      simpa only [N.L.posts] using hp e he
    | atom a =>
      simp only [N.L.linK, Bool.L.posts] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact .inl (.inl (by simp [N.L.posts]))
      · split at he
        · rename_i ht
          rcases hp e he with (h | h) | h
          · exact .inl (.inl (by simp [N.L.posts, ht, h]))
          · exact .inl (.inr h)
          · exact .inr h
        · nomatch he

/-- Reading the operands in order. -/
theorem linOps_posts (Q P : ID × LinAtom → Prop) :
    ∀ (ops : List (Int × N.L)) (ts : List (ID × Int)) (k0 : Int) (k : LinK),
      (∀ ts k0, ∃ p, OneOf P p ∧ ∀ e ∈ Bool.L.posts σ (k ts k0), Q e ∨ p = some e) →
      ∃ p, OneOf P p ∧ ∀ e ∈ Bool.L.posts σ (linOps ops ts k0 k),
        ((∃ o ∈ ops, e ∈ N.L.posts σ o.2) ∨ Q e) ∨ p = some e
  | [], ts, k0, k, hk => by
    obtain ⟨p, hP, hp⟩ := hk ts k0
    exact ⟨p, hP, fun e he => (hp e he).imp .inr id⟩
  | (c, a) :: ops, ts, k0, k, hk => by
    simp only [linOps]
    have hrest : ∀ ts' k0', ∃ p, OneOf P p ∧ ∀ e ∈ Bool.L.posts σ (linOps ops ts' k0' k),
        ((∃ o ∈ ops, e ∈ N.L.posts σ o.2) ∨ Q e) ∨ p = some e :=
      fun ts' k0' => linOps_posts Q P ops ts' k0' k hk
    obtain ⟨p, hP, hp⟩ := linK_posts c _ P a ts k0 _ hrest
    refine ⟨p, hP, fun e he => ?_⟩
    rcases hp e he with (h | (h | h)) | h
    · exact .inl (.inl ⟨(c, a), List.mem_cons_self, h⟩)
    · obtain ⟨o, ho, h⟩ := h; exact .inl (.inl ⟨o, List.mem_cons_of_mem _ ho, h⟩)
    · exact .inl (.inr h)
    · exact .inr h

/-- Each operand of an `atom!` is key-consistent, with pairwise disjoint regions (the walker's
form, as `OpsLegal`). -/
inductive OpsKeys (σ : Valuation) (K : ID → Option LinAtom) : Region → List (Int × N.L) → Prop
  | nil : OpsKeys σ K Region.bot []
  | cons {c : Int} {a : N.L} {Ua U : Region} {ops : List (Int × N.L)} :
      KeyS σ K Ua a → OpsKeys σ K U ops → Disj Ua U →
        OpsKeys σ K (Region.union Ua U) ((c, a) :: ops)

theorem OpsKeys.posts {K : ID → Option LinAtom} : ∀ {U : Region} {ops : List (Int × N.L)},
    OpsKeys σ K U ops → (∀ g, U g → K g = none) →
      (∀ o ∈ ops, ∀ e ∈ N.L.posts σ o.2, K e.1 = some e.2 ∨ U e.1) ∧
      (∀ g a a', (∃ o ∈ ops, (g, a) ∈ N.L.posts σ o.2) → (∃ o ∈ ops, (g, a') ∈ N.L.posts σ o.2) →
        U g → a = a')
  | _, _, .nil, _ => ⟨fun _ h => (nomatch h), fun _ _ _ ⟨_, h, _⟩ => (nomatch h)⟩
  | _, (c, a) :: ops, .cons ha hops hd, hK => by
    have ha' := ha.run fun g hu => hK g (.inl hu)
    have hr := hops.posts fun g hu => hK g (.inr hu)
    -- A post of one operand, with a key of the region: in that operand's own part.
    have where1 : ∀ g d, (∃ o ∈ (c, a) :: ops, (g, d) ∈ N.L.posts σ o.2) →
        (g, d) ∈ N.L.posts σ a ∨ ∃ o ∈ ops, (g, d) ∈ N.L.posts σ o.2 := by
      intro g d ⟨o, ho, h⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact .inl h
      · exact .inr ⟨o, ho, h⟩
    refine ⟨fun o ho e he => ?_, fun g d d' hd1 hd2 hu => ?_⟩
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact (ha'.1 e he).imp id .inl
      · exact (hr.1 o ho e he).imp id .inr
    · rcases hu with hu | hu
      · have inA : ∀ d, (∃ o ∈ (c, a) :: ops, (g, d) ∈ N.L.posts σ o.2) → (g, d) ∈ N.L.posts σ a := by
          intro d h
          rcases where1 g d h with h | ⟨o, ho, h⟩
          · exact h
          · rcases hr.1 o ho _ h with hk | hv
            · simp only at hk; rw [hK g (.inl hu)] at hk; cases hk
            · exact absurd hv (hd.run g hu)
        exact ha'.2 g d d' (inA d hd1) (inA d' hd2) hu
      · have inR : ∀ d, (∃ o ∈ (c, a) :: ops, (g, d) ∈ N.L.posts σ o.2) →
            ∃ o ∈ ops, (g, d) ∈ N.L.posts σ o.2 := by
          intro d h
          rcases where1 g d h with h | h
          · rcases ha'.1 _ h with hk | hv
            · simp only at hk; rw [hK g (.inr hu)] at hk; cases hk
            · exact absurd hu (hd.run g hv)
          · exact h
        exact hr.2 g d d' (inR d hd1) (inR d' hd2) hu

/-- **`atom!`**: the operands' posts, and one atom keyed by the call site's supply, whose region is
disjoint from the operands'. On one σ-path the atom is posted once. -/
theorem linAtom_keys (s : Supply) (rel : LinRel) {K : ID → Option LinAtom} {U : Region}
    {ops : List (Int × N.L)} (hops : OpsKeys σ K U ops) (hd : Disj U (Region.under s)) (k : Int) :
    KeyS σ K (Region.union U (Region.under s)) (linAtom s rel ops k) := by
  refine ⟨fun hK => ?_⟩
  have hr := hops.posts fun g hu => hK g (.inl hu)
  have hs : K s.id = none := hK _ (.inr (Region.under_id s))
  obtain ⟨p, hP, hp⟩ := linOps_posts (σ := σ) (fun _ => False) (fun e => e.1 = s.id) ops [] k
    (linAtom.done s.id rel)
    (fun ts k0 => ⟨some (s.id, ⟨ts, k0, rel⟩), fun q hq => by cases hq; rfl, fun e he => by
      simp only [linAtom.done, Bool.L.posts, List.mem_cons] at he
      rcases he with he | he
      · exact .inr (by rw [he])
      · split at he <;> simp at he⟩)
  have hmem : ∀ e ∈ KeyShape.posts σ (linAtom s rel ops k),
      (∃ o ∈ ops, e ∈ N.L.posts σ o.2) ∨ p = some e := fun e he => by
    rcases hp e he with (h | h) | h
    · exact .inl h
    · exact h.elim
    · exact .inr h
  -- An operand's post is in the frame or the operands' region; the atom is at the site's key.
  have opNotS : ∀ o ∈ ops, ∀ e ∈ N.L.posts σ o.2, e.1 ≠ s.id := by
    intro o ho e h hs'
    rcases hr.1 o ho e h with hk | hu
    · rw [hs', hs] at hk; cases hk
    · exact hd.run _ hu (hs' ▸ Region.under_id s)
  refine ⟨fun e he => ?_, fun g a a' ha ha' hu => ?_⟩
  · rcases hmem e he with ⟨o, ho, h⟩ | h
    · exact (hr.1 o ho e h).imp id .inl
    · exact .inr (.inr (by rw [hP e h]; exact Region.under_id s))
  · rcases hmem _ ha with ⟨o, ho, h⟩ | h <;> rcases hmem _ ha' with ⟨o', ho', h'⟩ | h'
    · rcases hu with hu | hu
      · exact hr.2 g a a' ⟨o, ho, h⟩ ⟨o', ho', h'⟩ hu
      · exfalso
        rcases hr.1 o ho _ h with hk | hv
        · simp only at hk; rw [hK g (.inr hu)] at hk; cases hk
        · exact hd.run g hv hu
    · exact absurd (hP _ h') (opNotS o ho (g, a) h)
    · exact absurd (hP _ h) (opNotS o' ho' (g, a') h')
    · rw [h] at h'; cases h'; rfl

end Atom

/-! ## Narrowing, `<|>`, and the bridge -/

section More

variable {R : Type} [NonDet R] [KeyShape R] {σ : Valuation} {K : ID → Option LinAtom}

/-- **Narrowing a number hole**: the continuation, on values with no posts. -/
theorem N.L.narrow_keys {U : Region} {i : ID} {k : N.L → R}
    (hk : ∀ x, KeyS σ K Region.bot x → KeyS σ K U (k x)) : KeyS σ K U (N.L.narrow i k) := by
  refine KeyS.choice fun q _ => ?_
  match q with
  | 0 => exact hk _ (KeyS.nil (σ := σ) (L := N.L) rfl)
  | 1 => exact hk _ (KeyS.nil (σ := σ) (L := N.L) rfl)
  | _ + 2 => exact KeyS.fail

/-- **Narrowing a Boolean hole.** -/
theorem Bool.L.narrow_keys {U : Region} {i : ID} {k : Bool.L → R}
    (hk : ∀ x, KeyS σ K Region.bot x → KeyS σ K U (k x)) : KeyS σ K U (Bool.L.narrow i k) := by
  refine KeyS.choice fun q _ => ?_
  match q with
  | 0 => exact hk _ (KeyS.nil (σ := σ) (L := Bool.L) rfl)
  | 1 => exact hk _ (KeyS.nil (σ := σ) (L := Bool.L) rfl)
  | _ + 2 => exact KeyS.fail

/-- **Inversion of a choice in the frame**: each selected alternative is in the frame. -/
theorem KeyS.choice_inv {i : ID} {ars : List Nat} {alts : Nat → R}
    (h : KeyS σ K Region.bot (NonDet.choice i ars alts)) :
    ∀ k, choose σ i ars = some k → KeyS σ K Region.bot (alts k) := by
  intro k hk
  refine ⟨fun hK => ?_⟩
  have h' := h.run hK
  rw [KeyShape.posts_choice, hk] at h'
  exact h'

/-- **Inversion of an atom guard in the frame**: its payload is the frame's, and its body is in
the frame where the atom is true. -/
theorem KeyS.guard_inv {g : ID} {a : LinAtom} {x : R}
    (h : KeyS σ K Region.bot (NonDet.guard g (.atom a) x)) :
    K g = some a ∧ (a.truth σ = true → KeyS σ K Region.bot x) := by
  have h' := h.run fun _ h => h.elim
  rw [KeyShape.posts_atom] at h'
  refine ⟨(h'.1 _ List.mem_cons_self).resolve_right id, fun ht => ⟨fun _ => ?_⟩⟩
  refine ⟨fun e he => h'.1 e (List.mem_cons_of_mem _ (by simp [ht, he])),
    fun _ _ _ _ _ hu => hu.elim⟩

/-- **Inversion of a binding guard in the frame.** -/
theorem KeyS.guard_bind_inv {g : ID} {bs : Binds} {x : R}
    (h : KeyS σ K Region.bot (NonDet.guard g (.bind bs) x)) : KeyS σ K Region.bot x := by
  refine ⟨fun hK => ?_⟩; have h' := h.run hK; rw [KeyShape.posts_bind] at h'; exact h'

end More

/-! ## The walker's forms (step S5.2)

The match-site forms take the scrutinee's type and instances as plain implicits: they are fixed
by the scrutinee's hypothesis, not by the goal (no instance problem with an unknown type). -/

section Walker

variable {R : Type} [NonDet R] [KeyShape R] {σ : Valuation} {K : ID → Option LinAtom}

/-- **Weakening the region**, the term first: the walker proves the term's consistency in the
region its lemma gives, then the inclusion. -/
theorem KeyS.weak {U V : Region} {t : R} (h : KeyS σ K U t) (hs : Region.Sub U V) : KeyS σ K V t :=
  KeyS.sub hs h

/-- **A match site's choice**: the site copies the scrutinee's choice, and each selected
alternative of the scrutinee is in the frame. -/
theorem KeyS.choice_cong {L : Type} {_ : NonDet L} {_ : KeyShape L} {U : Region} {i : ID}
    {ars : List Nat} {alts : Nat → L} {f : Nat → R}
    (hx : KeyS σ K Region.bot (NonDet.choice i ars alts))
    (h : ∀ k, KeyS σ K Region.bot (alts k) → KeyS σ K U (f k)) :
    KeyS σ K U (NonDet.choice i ars f) :=
  KeyS.choice fun k hk => h k (KeyS.choice_inv hx k hk)

/-- **A match site's guard**: the site copies the scrutinee's guard; its body is in the frame
where it is on the σ-path (a binding guard always, an atom where it holds), and only there is
the site's body on the path. -/
theorem KeyS.guard_cong {L : Type} {_ : NonDet L} {_ : KeyShape L} {U : Region} {g : ID}
    {c : Constraint} {x : L} {y : R}
    (hx : KeyS σ K Region.bot (NonDet.guard g c x))
    (h : KeyS σ K Region.bot x → KeyS σ K U y) : KeyS σ K U (NonDet.guard g c y) := by
  cases c with
  | bind bs => exact KeyS.guard_bind (h (KeyS.guard_bind_inv hx))
  | atom a =>
    obtain ⟨hg, hb⟩ := KeyS.guard_inv hx
    exact KeyS.guard_known' hg fun ht => h (hb ht)

end Walker

/-! ## The rule on reference terms (`keycons`, V2)

The walker indexes a lemma by its subject's head; the generic forms are stated over
`NonDet.guard`, which a hand-written reference term spells as its constructor. -/

section Ref

variable {σ : Valuation} {K : ID → Option LinAtom} {U : Region}

theorem N.L.guard_known_keys {g : ID} {a : LinAtom} {x : N.L} (hg : K g = some a)
    (h : a.truth σ = true → KeyS σ K U x) : KeyS σ K U (N.L.guard g (.atom a) x) :=
  KeyS.guard_known' hg h

theorem N.L.guard_fresh_keys {g : ID} {a : LinAtom} {x : N.L} (hd : Disj (Region.only g) U)
    (h : KeyS σ (frameSet K g a) U x) :
    KeyS σ K (Region.union (Region.only g) U) (N.L.guard g (.atom a) x) :=
  KeyS.guard_fresh hd h

theorem N.L.guard_bind_keys {g : ID} {bs : Binds} {x : N.L} (h : KeyS σ K U x) :
    KeyS σ K U (N.L.guard g (.bind bs) x) := KeyS.guard_bind h

theorem N.L.choice_keys {i : ID} {ars : List Nat} {alts : Nat → N.L}
    (h : ∀ k, choose σ i ars = some k → KeyS σ K U (alts k)) :
    KeyS σ K U (N.L.choice i ars alts) := KeyS.choice h

theorem N.L.succ_keys {x : N.L} (h : KeyS σ K U x) : KeyS σ K U (N.L.succ x) :=
  KeyS.ofPosts (r := x) rfl h

theorem N.L.zero_keys : KeyS σ K U N.L.zero := KeyS.nil rfl

end Ref

/-! ## `=:=`: the unifier posts only what its operands post -/

section Unify

variable {σ : Valuation}

/-- Every post of every output of a unification continuation satisfies `Q`. -/
def KPosts (σ : Valuation) (Q : ID × LinAtom → Prop) (k : UnifyK) : Prop :=
  ∀ bs, ∀ e ∈ Bool.L.posts σ (k bs), Q e

/-- Membership in the posts past a guard (the walker's case split, once). -/
private theorem mem_guard_posts {Q : ID × LinAtom → Prop} {g : ID} {c : Constraint}
    {x : Bool.L} (hc : ∀ a, c = .atom a → Q (g, a))
    (hx : (∀ a, c = .atom a → a.truth σ = true) → ∀ e ∈ Bool.L.posts σ x, Q e) :
    ∀ e ∈ Bool.L.posts σ (.guard g c x), Q e := by
  intro e he
  cases c with
  | bind _ => exact hx (fun _ h => nomatch h) e he
  | atom a =>
    simp only [Bool.L.posts] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact hc a rfl
    · split at he
      · rename_i ht; exact hx (fun _ h => by cases h; exact ht) e he
      · nomatch he

/-- The body of a guard on the σ-path: its posts are the guarded term's. -/
private theorem guard_body' {T : Type} [NonDet T] [KeyShape T] {g : ID} {c : Constraint} {x : T}
    (hon : ∀ a, c = .atom a → a.truth σ = true) {e : ID × LinAtom}
    (he : e ∈ KeyShape.posts σ x) : e ∈ KeyShape.posts σ (NonDet.guard g c x) := by
  cases c with
  | bind _ => rw [KeyShape.posts_bind]; exact he
  | atom a => rw [KeyShape.posts_atom, hon a rfl]; exact List.mem_cons_of_mem _ he

/-- The atom of a guard is a post of the guarded term (any shape). -/
private theorem guard_head {T : Type} [NonDet T] [KeyShape T] {g : ID} {a : LinAtom} {x : T} :
    (g, a) ∈ KeyShape.posts σ (NonDet.guard g (.atom a) x) := by
  rw [KeyShape.posts_atom]; exact List.mem_cons_self

namespace N.L

theorem bindK_posts (Q : ID × LinAtom → Prop) :
    ∀ (b : N.L) {i : ID} {bs : Binds} {k : UnifyK}, (∀ e ∈ N.L.posts σ b, Q e) → KPosts σ Q k →
      ∀ e ∈ Bool.L.posts σ (N.L.bindK i b bs k), Q e
  | .zero, _, _, _, _, hk => hk _
  | .succ b, _, _, _, hb, hk => bindK_posts Q b hb hk
  | .hole j, i, _, _, _, hk => by
    simp only [N.L.bindK]; split <;> exact hk _
  | .choice j ars alts, _, _, _, hb, hk => by
    intro e he
    simp only [N.L.bindK, Bool.L.posts] at he
    cases hc : choose σ j ars with
    | none => rw [hc] at he; nomatch he
    | some q =>
      rw [hc] at he
      exact bindK_posts Q (alts q) (fun e' he' => hb e' (by simp only [N.L.posts, hc]; exact he'))
        hk e he
  | .fail, _, _, _, _, _ => fun _ h => nomatch h
  | .guard g c x, _, _, _, hb, hk => by
    simp only [N.L.bindK]
    exact mem_guard_posts (fun a hc => hb _ (by subst hc; exact guard_head (T := N.L)))
      fun hon => bindK_posts Q x (fun e he => hb e (guard_body' (T := N.L) hon he)) hk
  | .cut, _, _, _, _, _ => fun _ h => nomatch h

theorem unifyZero_posts (Q : ID × LinAtom → Prop) :
    ∀ (b : N.L) {bs : Binds} {k : UnifyK}, (∀ e ∈ N.L.posts σ b, Q e) → KPosts σ Q k →
      ∀ e ∈ Bool.L.posts σ (N.L.unifyZero b bs k), Q e
  | .zero, _, _, _, hk => hk _
  | .succ _, _, _, _, _ => fun _ h => nomatch h
  | .hole _, _, _, _, hk => hk _
  | .choice j ars alts, _, _, hb, hk => by
    intro e he
    simp only [N.L.unifyZero, Bool.L.posts] at he
    cases hc : choose σ j ars with
    | none => rw [hc] at he; nomatch he
    | some q =>
      rw [hc] at he
      exact unifyZero_posts Q (alts q) (fun e' he' => hb e' (by simp only [N.L.posts, hc]; exact he'))
        hk e he
  | .fail, _, _, _, _ => fun _ h => nomatch h
  | .guard g c x, _, _, hb, hk => by
    simp only [N.L.unifyZero]
    exact mem_guard_posts (fun a hc => hb _ (by subst hc; exact guard_head (T := N.L)))
      fun hon => unifyZero_posts Q x (fun e he => hb e (guard_body' (T := N.L) hon he)) hk
  | .cut, _, _, _, _ => fun _ h => nomatch h

theorem unifySucc_posts (Q : ID × LinAtom → Prop) {rec : N.L → Binds → UnifyK → Bool.L}
    (hrec : ∀ b bs k, (∀ e ∈ N.L.posts σ b, Q e) → KPosts σ Q k →
      ∀ e ∈ Bool.L.posts σ (rec b bs k), Q e) {a : N.L} (ha : ∀ e ∈ N.L.posts σ a, Q e) :
    ∀ (b : N.L) {bs : Binds} {k : UnifyK}, (∀ e ∈ N.L.posts σ b, Q e) → KPosts σ Q k →
      ∀ e ∈ Bool.L.posts σ (N.L.unifySucc rec a b bs k), Q e
  | .zero, _, _, _, _ => fun _ h => nomatch h
  | .succ b, _, _, hb, hk => hrec b _ _ hb hk
  | .hole _, _, _, _, hk => bindK_posts Q (.succ a) ha hk
  | .choice j ars alts, _, _, hb, hk => by
    intro e he
    simp only [N.L.unifySucc, Bool.L.posts] at he
    cases hc : choose σ j ars with
    | none => rw [hc] at he; nomatch he
    | some q =>
      rw [hc] at he
      exact unifySucc_posts Q hrec ha (alts q) (fun e' he' => hb e' (by simp only [N.L.posts, hc]; exact he'))
        hk e he
  | .fail, _, _, _, _ => fun _ h => nomatch h
  | .guard g c x, _, _, hb, hk => by
    simp only [N.L.unifySucc]
    exact mem_guard_posts (fun a hc => hb _ (by subst hc; exact guard_head (T := N.L)))
      fun hon => unifySucc_posts Q hrec ha x (fun e he => hb e (guard_body' (T := N.L) hon he)) hk
  | .cut, _, _, _, _ => fun _ h => nomatch h

theorem unifyK_posts (Q : ID × LinAtom → Prop) :
    ∀ (a b : N.L) {bs : Binds} {k : UnifyK}, (∀ e ∈ N.L.posts σ a, Q e) →
      (∀ e ∈ N.L.posts σ b, Q e) → KPosts σ Q k →
      ∀ e ∈ Bool.L.posts σ (N.L.unifyK a b bs k), Q e
  | .zero, b, _, _, _, hb, hk => unifyZero_posts Q b hb hk
  | .succ a, b, _, _, ha, hb, hk =>
    unifySucc_posts Q (rec := N.L.unifyK a) (a := a)
      (fun b' bs' k' hb' hk' => unifyK_posts Q a b' (bs := bs') (k := k') ha hb' hk') ha b hb hk
  | .hole _, b, _, _, _, hb, hk => bindK_posts Q b hb hk
  | .choice j ars alts, b, _, _, ha, hb, hk => by
    intro e he
    simp only [N.L.unifyK, Bool.L.posts] at he
    cases hc : choose σ j ars with
    | none => rw [hc] at he; nomatch he
    | some q =>
      rw [hc] at he
      exact unifyK_posts Q (alts q) b (fun e' he' => ha e' (by simp only [N.L.posts, hc]; exact he'))
        hb hk e he
  | .fail, _, _, _, _, _, _ => fun _ h => nomatch h
  | .guard g c x, b, _, _, ha, hb, hk => by
    simp only [N.L.unifyK]
    exact mem_guard_posts (fun a hc => ha _ (by subst hc; exact guard_head (T := N.L)))
      fun hon => unifyK_posts Q x b (fun e he => ha e (guard_body' (T := N.L) hon he)) hb hk
  | .cut, _, _, _, _, _, _ => fun _ h => nomatch h

end N.L

namespace Bool.L

theorem bindK_posts (Q : ID × LinAtom → Prop) :
    ∀ (b : Bool.L) {i : ID} {bs : Binds} {k : UnifyK}, (∀ e ∈ Bool.L.posts σ b, Q e) →
      KPosts σ Q k → ∀ e ∈ Bool.L.posts σ (Bool.L.bindK i b bs k), Q e
  | .false, _, _, _, _, hk => hk _
  | .true, _, _, _, _, hk => hk _
  | .hole j, i, _, _, _, hk => by
    simp only [Bool.L.bindK]; split <;> exact hk _
  | .choice j ars alts, _, _, _, hb, hk => by
    intro e he
    simp only [Bool.L.bindK, Bool.L.posts] at he
    cases hc : choose σ j ars with
    | none => rw [hc] at he; nomatch he
    | some q =>
      rw [hc] at he
      exact bindK_posts Q (alts q) (fun e' he' => hb e' (by simp only [Bool.L.posts, hc]; exact he')) hk e he
  | .fail, _, _, _, _, _ => fun _ h => nomatch h
  | .guard g c x, _, _, _, hb, hk => by
    simp only [Bool.L.bindK]
    exact mem_guard_posts (fun a hc => hb _ (by subst hc; exact guard_head (T := Bool.L)))
      fun hon => bindK_posts Q x (fun e he => hb e (guard_body' (T := Bool.L) hon he)) hk
  | .cut, _, _, _, _, _ => fun _ h => nomatch h

theorem unifyConst_posts (Q : ID × LinAtom → Prop) (n : Nat) :
    ∀ (b : Bool.L) {bs : Binds} {k : UnifyK}, (∀ e ∈ Bool.L.posts σ b, Q e) → KPosts σ Q k →
      ∀ e ∈ Bool.L.posts σ (Bool.L.unifyConst n b bs k), Q e
  | .false, _, _, _, hk => by
    simp only [Bool.L.unifyConst]; split
    · exact hk _
    · exact fun _ h => nomatch h
  | .true, _, _, _, hk => by
    simp only [Bool.L.unifyConst]; split
    · exact hk _
    · exact fun _ h => nomatch h
  | .hole _, _, _, _, hk => hk _
  | .choice j ars alts, _, _, hb, hk => by
    intro e he
    simp only [Bool.L.unifyConst, Bool.L.posts] at he
    cases hc : choose σ j ars with
    | none => rw [hc] at he; nomatch he
    | some q =>
      rw [hc] at he
      exact unifyConst_posts Q n (alts q) (fun e' he' => hb e' (by simp only [Bool.L.posts, hc]; exact he')) hk e he
  | .fail, _, _, _, _ => fun _ h => nomatch h
  | .guard g c x, _, _, hb, hk => by
    simp only [Bool.L.unifyConst]
    exact mem_guard_posts (fun a hc => hb _ (by subst hc; exact guard_head (T := Bool.L)))
      fun hon => unifyConst_posts Q n x (fun e he => hb e (guard_body' (T := Bool.L) hon he)) hk
  | .cut, _, _, _, _ => fun _ h => nomatch h

theorem unifyK_posts (Q : ID × LinAtom → Prop) :
    ∀ (a b : Bool.L) {bs : Binds} {k : UnifyK}, (∀ e ∈ Bool.L.posts σ a, Q e) →
      (∀ e ∈ Bool.L.posts σ b, Q e) → KPosts σ Q k →
      ∀ e ∈ Bool.L.posts σ (Bool.L.unifyK a b bs k), Q e
  | .false, b, _, _, _, hb, hk => unifyConst_posts Q 0 b hb hk
  | .true, b, _, _, _, hb, hk => unifyConst_posts Q 1 b hb hk
  | .hole _, b, _, _, _, hb, hk => bindK_posts Q b hb hk
  | .choice j ars alts, b, _, _, ha, hb, hk => by
    intro e he
    simp only [Bool.L.unifyK, Bool.L.posts] at he
    cases hc : choose σ j ars with
    | none => rw [hc] at he; nomatch he
    | some q =>
      rw [hc] at he
      exact unifyK_posts Q (alts q) b (fun e' he' => ha e' (by simp only [Bool.L.posts, hc]; exact he')) hb hk e he
  | .fail, _, _, _, _, _, _ => fun _ h => nomatch h
  | .guard g c x, b, _, _, ha, hb, hk => by
    simp only [Bool.L.unifyK]
    exact mem_guard_posts (fun a hc => ha _ (by subst hc; exact guard_head (T := Bool.L)))
      fun hon => unifyK_posts Q x b (fun e he => ha e (guard_body' (T := Bool.L) hon he)) hb hk
  | .cut, _, _, _, _, _, _ => fun _ h => nomatch h

end Bool.L

/-- The unifier's final continuation posts nothing. -/
theorem unify.done_kposts (Q : ID × LinAtom → Prop) (g : ID) : KPosts σ Q (unify.done g) := by
  intro bs e he
  cases bs <;> simp [unify.done, Bool.L.posts] at he

/-- **`=:=` on numbers**: the operands' regions, kept apart. -/
theorem N.L.unify_keys (s : Supply) {K : ID → Option LinAtom} {Ua Ub : Region} {a b : N.L}
    (ha : KeyS σ K Ua a) (hb : KeyS σ K Ub b) (hd : Disj Ua Ub) :
    KeyS σ K (Region.union Ua Ub) (unify s a b) :=
  KeyS.seq (fun e he => N.L.unifyK_posts
      (fun e => e ∈ KeyShape.posts σ a ∨ e ∈ KeyShape.posts σ b) a b
      (fun _ h => .inl h) (fun _ h => .inr h) (unify.done_kposts _ _) e he) hd ha hb

/-- **`=:=` on Booleans**: the operands' regions, kept apart. -/
theorem Bool.L.unify_keys (s : Supply) {K : ID → Option LinAtom} {Ua Ub : Region} {a b : Bool.L}
    (ha : KeyS σ K Ua a) (hb : KeyS σ K Ub b) (hd : Disj Ua Ub) :
    KeyS σ K (Region.union Ua Ub) (unify s a b) :=
  KeyS.seq (fun e he => Bool.L.unifyK_posts
      (fun e => e ∈ KeyShape.posts σ a ∨ e ∈ KeyShape.posts σ b) a b
      (fun _ h => .inl h) (fun _ h => .inr h) (unify.done_kposts _ _) e he) hd ha hb

end Unify

/-- **The bridge** to the derivation's premise: a term whose posts are those of its
`DemandBound`, key-consistent in the empty frame, is key-consistent on the σ-path. -/
theorem KeyS.keyCons {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] [DemandBound α (β := β)] [KeyShape α]
    (hp : ∀ σ (t : α), DemandBound.posts (β := β) σ t = KeyShape.posts σ t)
    {σ : Valuation} {U : Region} {t : α} (h : KeyS σ (fun _ => none) U t) :
    KeyCons (β := β) σ t := by
  intro g a a' ha ha'
  rw [hp] at ha ha'
  exact KeyS.cons h g a a' ha ha'

/-- info: 'KicsLean.KeyS.keyCons' does not depend on any axioms -/
#guard_msgs in #print axioms KeyS.keyCons

/-- info: 'KicsLean.linAtom_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linAtom_keys

/-- info: 'KicsLean.KeyS.bind' depends on axioms: [propext] -/
#guard_msgs in #print axioms KeyS.bind

/-- info: 'KicsLean.KeyS.share' depends on axioms: [propext] -/
#guard_msgs in #print axioms KeyS.share

/-- info: 'KicsLean.N.L.unify_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.unify_keys

/-- info: 'KicsLean.Bool.L.unify_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bool.L.unify_keys

/-- info: 'KicsLean.KeyS.choice_cong' does not depend on any axioms -/
#guard_msgs in #print axioms KeyS.choice_cong

/-- info: 'KicsLean.KeyS.guard_cong' depends on axioms: [propext] -/
#guard_msgs in #print axioms KeyS.guard_cong


/-! ## Tier 2 rigid lifts (step P15.3)

The tier-2 combinators (`rigid1`, `rigid2`, `rigidDec`, `rigidDec2`, `rigidCond2a`,
`rigidCond2b`, `rigid3`) make arguments known (`Known.known`) and embed a plain result. Making
`x` known re-posts `x`'s guards on the σ-path, then runs one continuation: the posts of
`known n x κ` are a part of `x`'s posts (`pre`), possibly followed by the posts of one `κ a`
(`KnownPosts`). An embedded value posts nothing (`EmbedPosts`). So an argument key-consistent in
its region and continuations key-consistent in theirs, the regions disjoint, give the
combinator key-consistent in the union (`KeyS.known`); the same argument made known twice (a
square, `x - x`) needs no disjointness, since the second time it posts only `x`'s posts again
(`KeyS.known_self`). Instances for the references `N.L` and `Bool.L` here; a connected type gets
its own by transport (`Cleap.Meta.connectKeys`). -/

section TierTwo

variable {σ : Valuation} {K : ID → Option LinAtom}

/-- The posts `r` are a part of `px` (`pre`), possibly followed by `ks a` for one `a`. -/
def PostsVia {P : Type} (px r : List (ID × LinAtom)) (ks : P → List (ID × LinAtom)) : Prop :=
  ∃ pre : List (ID × LinAtom), (∀ e ∈ pre, e ∈ px) ∧ (r = pre ∨ ∃ a, r = pre ++ ks a)

/-- **Making a value known re-posts a part of its posts, then one continuation's.** -/
class KnownPosts (L : Type) (P : outParam Type) [NonDet L] [KeyShape L] [Known L P] : Prop where
  known_posts : ∀ (σ : Valuation) {R : Type} [NonDet R] [KeyShape R] (n : Nat) (x : L)
    (κ : P → R), PostsVia (KeyShape.posts σ x) (KeyShape.posts σ (Known.known n x κ))
      (fun a => KeyShape.posts σ (κ a))

/-- **An embedded plain value posts nothing.** -/
class EmbedPosts (P L : Type) [NonDet L] [KeyShape L] [Embed P L] : Prop where
  embed_posts : ∀ (σ : Valuation) (b : P), KeyShape.posts σ (embed b : L) = []

namespace PostsVia

variable {P : Type} {px : List (ID × LinAtom)} {ks : P → List (ID × LinAtom)}

theorem nil : PostsVia px [] ks := ⟨[], fun _ h => by simp at h, Or.inl rfl⟩

theorem cont (a : P) : PostsVia px (ks a) ks := ⟨[], fun _ h => by simp at h, Or.inr ⟨a, rfl⟩⟩

theorem mono {px' r : List (ID × LinAtom)} (hs : ∀ e ∈ px, e ∈ px') (h : PostsVia px r ks) :
    PostsVia px' r ks :=
  let ⟨pre, hp, hr⟩ := h
  ⟨pre, fun e he => hs e (hp e he), hr⟩

theorem cons (e : ID × LinAtom) {r : List (ID × LinAtom)} (h : PostsVia px r ks) :
    PostsVia (e :: px) (e :: r) ks :=
  let ⟨pre, hp, hr⟩ := h
  ⟨e :: pre, fun e' he' => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hp e' he'),
    hr.elim (fun h => .inl (by rw [h])) (fun ⟨a, h⟩ => .inr ⟨a, by rw [h]; rfl⟩)⟩

theorem single (e : ID × LinAtom) : PostsVia (e :: px) [e] ks :=
  ⟨[e], fun e' he' => by rw [List.mem_singleton.mp he']; exact List.mem_cons_self, .inl rfl⟩

/-- Through a continuation transformer: the continuation's posts are another's at another value. -/
theorem map {Q : Type} {kt : Q → List (ID × LinAtom)} {r : List (ID × LinAtom)} (f : P → Q)
    (hf : ∀ a, ks a = kt (f a)) (h : PostsVia px r ks) : PostsVia px r kt :=
  let ⟨pre, hp, hr⟩ := h
  ⟨pre, hp, hr.imp id fun ⟨a, ha⟩ => ⟨f a, by rw [ha, hf]⟩⟩

end PostsVia

/-- **The combinator's rule**: the argument in its region, every continuation in its own, the
two disjoint. -/
theorem KeyS.known {L P R : Type} [NonDet L] [KeyShape L] [Known L P] [KnownPosts L P] [NonDet R]
    [KeyShape R] {Ux Uk : Region} {n : Nat} {x : L} {κ : P → R}
    (hx : KeyS σ K Ux x) (hk : ∀ a, KeyS σ K Uk (κ a)) (hd : Disj Ux Uk) :
    KeyS σ K (Region.union Ux Uk) (Known.known n x κ) := by
  obtain ⟨pre, hp, hr⟩ := KnownPosts.known_posts σ n x κ
  rcases hr with hr | ⟨a, hr⟩
  · exact KeyS.sub (Region.Sub.inl (Region.Sub.refl Ux)) ⟨fun hK => by
      rw [hr]
      obtain ⟨h1, _⟩ := hx.run hK
      exact ⟨fun e he => h1 e (hp e he), fun g b b' hb hb' _ => KeyS.eq hx hK (hp _ hb) (hp _ hb')⟩⟩
  · exact KeyS.seq (a := x) (b := κ a) (fun e he => by
      rw [hr] at he
      rcases List.mem_append.mp he with he | he
      · exact .inl (hp e he)
      · exact .inr he) hd hx (hk a)

/-- **The combinator's rule for one argument made known twice**: the continuation posts no more
than `x`'s posts and an embedded value. -/
theorem KeyS.known_self {L P R : Type} [NonDet L] [KeyShape L] [Known L P] [KnownPosts L P]
    [NonDet R] [KeyShape R] {U : Region} {n : Nat} {x : L} {κ : P → R}
    (hx : KeyS σ K U x) (hk : ∀ a e, e ∈ KeyShape.posts σ (κ a) → e ∈ KeyShape.posts σ x) :
    KeyS σ K U (Known.known n x κ) := by
  obtain ⟨pre, hp, hr⟩ := KnownPosts.known_posts σ n x κ
  have hm : ∀ e ∈ KeyShape.posts σ (Known.known n x κ), e ∈ KeyShape.posts σ x := by
    intro e he
    rcases hr with hr | ⟨a, hr⟩
    · rw [hr] at he; exact hp e he
    · rw [hr] at he
      rcases List.mem_append.mp he with he | he
      · exact hp e he
      · exact hk a e he
  exact ⟨fun hK => ⟨fun e he => (hx.run hK).1 e (hm e he),
    fun _ _ _ hb hb' _ => KeyS.eq hx hK (hm _ hb) (hm _ hb')⟩⟩

/-- **The re-post law** (step P16.4, doc/TASK-P16.md Q5, K3): making a value `x` known copies a
part of its posts along the chosen valuation path (`KnownPosts`: a prefix of `x`'s σ-path posts)
and then uses one continuation. So when `x` is a frame value (shared: `KeyS σ K ⊥ x`), the copied
guards are the frame's and the combinator is key-consistent wherever its continuations are.

Scope. It justifies this composition **without a fresh producer per copied guard**: the copies
carry the producer's keys and payloads, which the frame already holds. It says **nothing about
the cost of replay** (how many guards are copied, or how often). It **does not permit merging two
producers that were allocated independently and look alike**: `x` here is one term, and two
separately allocated producers are two terms with disjoint regions (`twinTwo` in
`Cleap.Bridge.P15Tests`), each to be shared on its own. -/
theorem KeyS.repost {L P R : Type} [NonDet L] [KeyShape L] [Known L P] [KnownPosts L P] [NonDet R]
    [KeyShape R] {U : Region} {n : Nat} {x : L} {κ : P → R}
    (hx : KeyS σ K Region.bot x) (hk : ∀ a, KeyS σ K U (κ a)) :
    KeyS σ K U (Known.known n x κ) :=
  KeyS.sub (Region.Sub.union_left (Region.Sub.bot U) (Region.Sub.refl U))
    (KeyS.known hx hk (Disj.bot_left U))

/-- The posts of `known n x κ` are `x`'s, when every continuation's are. -/
theorem known_posts_sub {L P R : Type} [NonDet L] [KeyShape L] [Known L P] [KnownPosts L P]
    [NonDet R] [KeyShape R] {n : Nat} {x : L} {κ : P → R} {px : List (ID × LinAtom)}
    (hx : ∀ e ∈ KeyShape.posts σ x, e ∈ px) (hk : ∀ a e, e ∈ KeyShape.posts σ (κ a) → e ∈ px) :
    ∀ e ∈ KeyShape.posts σ (Known.known n x κ), e ∈ px := by
  obtain ⟨pre, hp, hr⟩ := KnownPosts.known_posts σ n x κ
  intro e he
  rcases hr with hr | ⟨a, hr⟩
  · rw [hr] at he; exact hx e (hp e he)
  · rw [hr] at he
    rcases List.mem_append.mp he with he | he
    · exact hx e (hp e he)
    · exact hk a e he

/-- An embedded value is key-consistent in every region. -/
theorem KeyS.embedded {P L : Type} [NonDet L] [KeyShape L] [Embed P L] [EmbedPosts P L] {U : Region}
    {b : P} : KeyS σ K U (Embed.embed b : L) := KeyS.nil (EmbedPosts.embed_posts σ b)

section RefInstances

variable {R : Type} [NonDet R] [KeyShape R]

/-- `known` at one level, for `N.L`, given the next level `k`. -/
theorem N.L.knownG_posts (σ : Valuation) {k : N.L → (Nat → R) → R}
    (hk : ∀ t κ, PostsVia (KeyShape.posts σ t) (KeyShape.posts σ (k t κ))
      (fun a => KeyShape.posts σ (κ a))) :
    ∀ (x : N.L) (κ : Nat → R), PostsVia (KeyShape.posts σ x)
      (KeyShape.posts σ (N.L.knownG k x κ)) (fun a => KeyShape.posts σ (κ a)) := by
  intro x
  induction x with
  | zero => intro κ; exact PostsVia.cont (ks := fun a => KeyShape.posts σ (κ a)) 0
  | succ x ih => intro κ; exact (ih _).map (· + 1) (fun _ => rfl)
  | choice i ars alts ih =>
    intro κ
    show PostsVia (N.L.posts σ (.choice i ars alts)) (KeyShape.posts σ (NonDet.choice i ars _)) _
    rw [KeyShape.posts_choice]
    simp only [N.L.posts]
    cases choose σ i ars with
    | none => exact PostsVia.nil
    | some j => exact ih j κ
  | fail => intro κ; show PostsVia _ (KeyShape.posts σ (NonDet.fail : R)) _
            rw [KeyShape.posts_fail]; exact PostsVia.nil
  | cut => intro κ; show PostsVia _ (KeyShape.posts σ (NonDet.cut : R)) _
           rw [KeyShape.posts_cut]; exact PostsVia.nil
  | hole i =>
    intro κ
    show PostsVia [] (KeyShape.posts σ (NonDet.choice i [0, 1] _)) _
    rw [KeyShape.posts_choice]
    match choose σ i [0, 1] with
    | none => exact PostsVia.nil
    | some 0 => exact (hk .zero κ)
    | some 1 => exact (hk (.succ (.hole (i.child 0))) κ)
    | some (_ + 2) => show PostsVia _ (KeyShape.posts σ (NonDet.fail : R)) _
                      rw [KeyShape.posts_fail]; exact PostsVia.nil
  | guard g c x ih =>
    intro κ
    show PostsVia (N.L.posts σ (.guard g c x)) (KeyShape.posts σ (NonDet.guard g c _)) _
    cases c with
    | bind bs => rw [KeyShape.posts_bind]; exact ih κ
    | atom a =>
      rw [KeyShape.posts_atom]
      simp only [N.L.posts]
      cases a.truth σ with
      | false => exact PostsVia.single _
      | true => exact (ih κ).cons _

theorem N.L.known_posts (σ : Valuation) : ∀ (n : Nat) (x : N.L) (κ : Nat → R),
    PostsVia (KeyShape.posts σ x) (KeyShape.posts σ (N.L.known n x κ))
      (fun a => KeyShape.posts σ (κ a))
  | 0, x, κ => N.L.knownG_posts σ (fun _ _ => by
      show PostsVia _ (KeyShape.posts σ (NonDet.cut : R)) _
      rw [KeyShape.posts_cut]; exact PostsVia.nil) x κ
  | n + 1, x, κ => N.L.knownG_posts σ (fun t κ => N.L.known_posts σ n t κ) x κ

instance : KnownPosts N.L Nat := ⟨fun σ _ _ _ n x κ => N.L.known_posts σ n x κ⟩

/-- The reference's embedding posts nothing (named for `Cleap.Meta.connectKeys`). -/
theorem N.L.ofNat_posts (σ : Valuation) (b : Nat) : KeyShape.posts σ (N.L.ofNat b) = [] := by
  show N.L.posts σ (N.L.ofNat b) = []
  induction b with
  | zero => rfl
  | succ b ih => exact ih

instance : EmbedPosts Nat N.L := ⟨N.L.ofNat_posts⟩

/-- `known` at one level, for `Bool.L`, given the next level `k`. -/
theorem Bool.L.knownG_posts (σ : Valuation) {k : Bool.L → (Bool → R) → R}
    (hk : ∀ t κ, PostsVia (KeyShape.posts σ t) (KeyShape.posts σ (k t κ))
      (fun a => KeyShape.posts σ (κ a))) :
    ∀ (x : Bool.L) (κ : Bool → R), PostsVia (KeyShape.posts σ x)
      (KeyShape.posts σ (Bool.L.knownG k x κ)) (fun a => KeyShape.posts σ (κ a)) := by
  intro x
  induction x with
  | false => intro κ; exact PostsVia.cont (ks := fun a => KeyShape.posts σ (κ a)) Bool.false
  | true => intro κ; exact PostsVia.cont (ks := fun a => KeyShape.posts σ (κ a)) Bool.true
  | choice i ars alts ih =>
    intro κ
    show PostsVia (Bool.L.posts σ (.choice i ars alts)) (KeyShape.posts σ (NonDet.choice i ars _)) _
    rw [KeyShape.posts_choice]
    simp only [Bool.L.posts]
    cases choose σ i ars with
    | none => exact PostsVia.nil
    | some j => exact ih j κ
  | fail => intro κ; show PostsVia _ (KeyShape.posts σ (NonDet.fail : R)) _
            rw [KeyShape.posts_fail]; exact PostsVia.nil
  | cut => intro κ; show PostsVia _ (KeyShape.posts σ (NonDet.cut : R)) _
           rw [KeyShape.posts_cut]; exact PostsVia.nil
  | hole i =>
    intro κ
    show PostsVia [] (KeyShape.posts σ (NonDet.choice i [0, 0] _)) _
    rw [KeyShape.posts_choice]
    match choose σ i [0, 0] with
    | none => exact PostsVia.nil
    | some 0 => exact (hk .false κ)
    | some 1 => exact (hk .true κ)
    | some (_ + 2) => show PostsVia _ (KeyShape.posts σ (NonDet.fail : R)) _
                      rw [KeyShape.posts_fail]; exact PostsVia.nil
  | guard g c x ih =>
    intro κ
    show PostsVia (Bool.L.posts σ (.guard g c x)) (KeyShape.posts σ (NonDet.guard g c _)) _
    cases c with
    | bind bs => rw [KeyShape.posts_bind]; exact ih κ
    | atom a =>
      rw [KeyShape.posts_atom]
      simp only [Bool.L.posts]
      cases a.truth σ with
      | false => exact PostsVia.single _
      | true => exact (ih κ).cons _

theorem Bool.L.known_posts (σ : Valuation) : ∀ (n : Nat) (x : Bool.L) (κ : Bool → R),
    PostsVia (KeyShape.posts σ x) (KeyShape.posts σ (Bool.L.known n x κ))
      (fun a => KeyShape.posts σ (κ a))
  | 0, x, κ => Bool.L.knownG_posts σ (fun _ _ => by
      show PostsVia _ (KeyShape.posts σ (NonDet.cut : R)) _
      rw [KeyShape.posts_cut]; exact PostsVia.nil) x κ
  | n + 1, x, κ => Bool.L.knownG_posts σ (fun t κ => Bool.L.known_posts σ n t κ) x κ

instance : KnownPosts Bool.L Bool := ⟨fun σ _ _ _ n x κ => Bool.L.known_posts σ n x κ⟩

/-- The reference's embedding posts nothing (named for `Cleap.Meta.connectKeys`). -/
theorem Bool.L.ofBool_posts (σ : Valuation) (b : Bool) : KeyShape.posts σ (Bool.L.ofBool b) = [] := by
  cases b <;> rfl

instance : EmbedPosts Bool Bool.L := ⟨Bool.L.ofBool_posts⟩

end RefInstances

section RigidKeys

variable {A B C D AL BL CL DL : Type} [NonDet AL] [NonDet BL] [NonDet CL] [NonDet DL]
  [KeyShape AL] [KeyShape BL] [KeyShape CL] [KeyShape DL]

/-- A guarded embedding (a precondition's `if`): an embedded value or `fail`. -/
theorem KeyS.dite_embed {P : Type} [Embed P DL] [EmbedPosts P DL] {U : Region} {p : Prop}
    [Decidable p] {f : p → P} : KeyS σ K U (if h : p then (Embed.embed (f h) : DL) else NonDet.fail) := by
  split
  · exact KeyS.embedded
  · exact KeyS.fail

theorem rigid1_keys [Known AL A] [KnownPosts AL A]
    [Embed B BL] [EmbedPosts B BL] {f : A → B} {n : Nat} {Ux : Region} {x : AL}
    (hx : KeyS σ K Ux x) : KeyS σ K Ux (rigid1 f n x : BL) :=
  KeyS.weak (KeyS.known hx (fun _ => KeyS.embedded (U := Region.bot)) (Disj.bot_right _))
    (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _))

theorem rigidDec_keys [Known AL A] [KnownPosts AL A]
    [Embed B BL] [EmbedPosts B BL] {p : A → Prop} [DecidablePred p]
    {f : (a : A) → p a → B} {n : Nat} {Ux : Region} {x : AL}
    (hx : KeyS σ K Ux x) : KeyS σ K Ux (rigidDec f n x : BL) :=
  KeyS.weak (KeyS.known hx (fun _ => KeyS.dite_embed (U := Region.bot)) (Disj.bot_right _))
    (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _))

theorem rigid2_keys [Known AL A] [KnownPosts AL A] [Known BL B] [KnownPosts BL B]
    [Embed C CL] [EmbedPosts C CL] {f : A → B → C} {n : Nat} {Ux Uy : Region}
    {x : AL} {y : BL} (hx : KeyS σ K Ux x) (hy : KeyS σ K Uy y) (hd : Disj Ux Uy) :
    KeyS σ K (Region.union Ux Uy) (rigid2 f n x y : CL) :=
  KeyS.known hx (fun _ => KeyS.weak (KeyS.known hy (fun _ => KeyS.embedded (U := Region.bot))
    (Disj.bot_right _)) (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _))) hd

theorem rigidDec2_keys [Known AL A] [KnownPosts AL A] [Known BL B] [KnownPosts BL B]
    [Embed C CL] [EmbedPosts C CL] {p : A → B → Prop}
    [∀ a b, Decidable (p a b)] {f : (a : A) → (b : B) → p a b → C} {n : Nat} {Ux Uy : Region}
    {x : AL} {y : BL} (hx : KeyS σ K Ux x) (hy : KeyS σ K Uy y) (hd : Disj Ux Uy) :
    KeyS σ K (Region.union Ux Uy) (rigidDec2 f n x y : CL) :=
  KeyS.known hx (fun _ => KeyS.weak (KeyS.known hy (fun _ => KeyS.dite_embed (U := Region.bot))
    (Disj.bot_right _)) (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _))) hd

theorem rigidCond2a_keys [Known AL A] [KnownPosts AL A] [Known BL B] [KnownPosts BL B]
    [Embed C CL] [EmbedPosts C CL] {p : A → Prop} [DecidablePred p]
    {f : (a : A) → (b : B) → p a → C} {n : Nat} {Ux Uy : Region}
    {x : AL} {y : BL} (hx : KeyS σ K Ux x) (hy : KeyS σ K Uy y) (hd : Disj Ux Uy) :
    KeyS σ K (Region.union Ux Uy) (rigidCond2a f n x y : CL) := by
  refine KeyS.known hx (fun a => ?_) hd
  split
  · exact KeyS.weak (KeyS.known hy (fun _ => KeyS.embedded (U := Region.bot)) (Disj.bot_right _))
      (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _))
  · exact KeyS.fail

theorem rigidCond2b_keys [Known AL A] [KnownPosts AL A] [Known BL B] [KnownPosts BL B]
    [Embed C CL] [EmbedPosts C CL] {p : B → Prop} [DecidablePred p]
    {f : (a : A) → (b : B) → p b → C} {n : Nat} {Ux Uy : Region}
    {x : AL} {y : BL} (hx : KeyS σ K Ux x) (hy : KeyS σ K Uy y) (hd : Disj Ux Uy) :
    KeyS σ K (Region.union Ux Uy) (rigidCond2b f n x y : CL) := by
  refine KeyS.weak (KeyS.known hy (fun b => ?_) hd.symm)
    (Region.Sub.union_left (Region.Sub.inr (Region.Sub.refl _)) (Region.Sub.inl (Region.Sub.refl _)))
  split
  · exact KeyS.weak (KeyS.known hx (fun _ => KeyS.embedded (U := Region.bot)) (Disj.bot_right _))
      (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _))
  · exact KeyS.fail

theorem rigid3_keys [Known AL A] [KnownPosts AL A] [Known BL B] [KnownPosts BL B] [Known CL C] [KnownPosts CL C]
    [Embed D DL] [EmbedPosts D DL] {f : A → B → C → D} {n : Nat}
    {Ux Uy Uz : Region} {x : AL} {y : BL} {z : CL} (hx : KeyS σ K Ux x) (hy : KeyS σ K Uy y)
    (hz : KeyS σ K Uz z) (hxy : Disj Ux Uy) (hxz : Disj Ux Uz) (hyz : Disj Uy Uz) :
    KeyS σ K (Region.union Ux (Region.union Uy Uz)) (rigid3 f n x y z : DL) :=
  KeyS.known hx (fun _ => KeyS.known hy (fun _ => KeyS.weak (KeyS.known hz
    (fun _ => KeyS.embedded (U := Region.bot)) (Disj.bot_right _))
    (Region.Sub.union_left (Region.Sub.refl _) (Region.Sub.bot _))) hyz) (hxy.union_right hxz)

/-! ### One argument made known twice (a square, `x - x`) -/

theorem rigid2_keys_self [Known AL A] [KnownPosts AL A]
    [Embed C CL] [EmbedPosts C CL] {f : A → A → C} {n : Nat} {U : Region}
    {x : AL} (hx : KeyS σ K U x) : KeyS σ K U (rigid2 f n x x : CL) :=
  KeyS.known_self hx fun _ => known_posts_sub (fun _ h => h) fun _ e he => by
    rw [EmbedPosts.embed_posts] at he; exact nomatch he

theorem rigidDec2_keys_self [Known AL A] [KnownPosts AL A]
    [Embed C CL] [EmbedPosts C CL] {p : A → A → Prop}
    [∀ a b, Decidable (p a b)] {f : (a : A) → (b : A) → p a b → C} {n : Nat} {U : Region}
    {x : AL} (hx : KeyS σ K U x) : KeyS σ K U (rigidDec2 f n x x : CL) :=
  KeyS.known_self hx fun _ => known_posts_sub (fun _ h => h) fun _ e he => by
    revert he; split
    · rw [EmbedPosts.embed_posts]; exact fun he => nomatch he
    · rw [KeyShape.posts_fail]; exact fun he => nomatch he

theorem rigidCond2b_keys_self [Known AL A] [KnownPosts AL A]
    [Embed C CL] [EmbedPosts C CL] {p : A → Prop} [DecidablePred p]
    {f : (a : A) → (b : A) → p b → C} {n : Nat} {U : Region} {x : AL} (hx : KeyS σ K U x) :
    KeyS σ K U (rigidCond2b f n x x : CL) :=
  KeyS.known_self hx fun _ => by
    split
    · exact known_posts_sub (fun _ h => h) fun _ e he => by
        rw [EmbedPosts.embed_posts] at he; exact nomatch he
    · intro e he; rw [KeyShape.posts_fail] at he; exact nomatch he

end RigidKeys

end TierTwo

end KicsLean
