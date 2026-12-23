import Cleap.Std.ProdBranch
import KicsLean.Derive
library_module generator

/-!
# Cleap.Std.ProdDemand: the product owner's demand bound (step P10.1)

doc/TASK-P10.md P10.1, J1–J3, J5, G1, I3; Fable's ruling 1 on P10. The derivation from a joint
meaning (`derivation_of_semA`, `KicsLean.Derive`) asks of a result type a `DemandBound`: which
roots a term can name in a choice or a binding (`roots`), and which atoms a branch can post on the
path a valuation takes (`posts`). This module gives the product both, **by hand in the owner's
package and generic in the field types** (D42), from the fields' `DemandBound`, whose `posts_mem`
holds at every scope (step P12.2: the former mixin `DemandBound.Scoped` is folded into the class),
so that pairs nest.

* **`roots` (J1)**: a conservative universe of possible map keys. The union of the fields' roots,
  the pair's own choices' roots over every alternative, and the roots its binding guards name; for a
  pair hole, its fields' holes' roots.
* **`posts` (J2)**: follows selection at the valuation, as the scalar instance does. At a choice
  above the pair, the alternative `σ` takes and no other; past an atom only if it is true; for
  `.mk x y`, both fields' σ-paths: `posts σ x ++ posts σ y`.
* **The order (J3)** is the probe's (`Cleap.Std.ProdBranch.bprobe`): a guard above the pair first,
  then the left field, the right field only when the left is a value. `posts` doesn't read a
  branch, so it can't see that the left still demands a decision: **the one overestimate** is that
  the right field's σ-path posts are listed even when the left's σ-path fails or still asks. That is
  the same path, not a union over exclusive alternatives, so J2 holds. `posts_mem` follows the probe
  in that order: a post of the pair's is the left field's, or the right field's once the left is a
  value (I3: `bprobe_mk_post`).

**The contract on the direction of `posts` (step P12.1, N1, N2).** A pair's posts are its fields'
selected posts, concatenated: **a superset** of what the probe reaches, never a subset. Two
consequences, both intended:

* *Agreement (N2, R1)*: every post or clash the probe reaches at a valid, holding branch is in the
  list (`posts_mem`, at every scope; for the key walk's list, `Cleap.Std.ProdGen.probe_mem_kposts`).
  The converse is **not** promised.
* *Key consistency over the list is the stronger check* and can reject a term on which the search
  never clashes. `t1` at the end of this module: the left field posts `x ≤ 0` under key `k` and
  fails; the right field posts `-x ≤ -1` under the same `k`. The list holds both, so `KeysOK` is
  `false`; the probe posts the left atom on the root branch and, with it logged, fails: it never
  reaches the right field. This rejection is accepted as conservative (DESIGN Q24, settled after
  P10). The example is a raw term. No probe simulation is added to the static bound.

**When key consistency over the list holds (step P13.1, K1–K4).** The condition is stated, not
assumed of the generator: at a fixed valuation, every key in both fields' selected post lists
carries the same atom in both (`PostsAgree`). With each field's own key consistency this is the
pair's, and conversely (`keyCons_mk_iff`, L1). Its two known sources: fields that are independent
calls under distinct supply sites share no key (`Cleap.Std.ProdGen.noCommonKey_sites`, L2), and a
guarded computation bound once and used in both fields shares its keys with one payload
(`keyCons_mk_self`, `Cleap.Std.ProdGen.mk_keys_self`, L3). "A generated program is never rejected
by key consistency" would be an invariant of the lifter, quantified over its output; it is **not**
claimed (open, DESIGN L19). Where the generator can't prove key consistency, that is reported as
unproved, never as "cannot be lifted".
-/

namespace Cleap.Std.ProdDemand

open KicsLean DecisionMap Cleap.Std.ProdInst Cleap.Std.ProdBranch

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [NonDet β] [Normalize β]
  [Semantics β β'] [Simulates β β'] [TermTyping β β'] [BranchTerm β β']

/-! ## The probe of a pair of fields (J3, I3) -/

/-- **I3.** A pair's post or clash is its left field's, or its right field's when the left is a
value: a post of the right field is not reached while the left demands a decision. -/
theorem bprobe_mk_post (b : Branch) (x : α) (y : β) {g : ID} {a : LinAtom}
    (h : bprobe b (.mk x y : Prod.L α β) = .post g a ∨ bprobe b (.mk x y : Prod.L α β) = .clash g a) :
    (BranchProbe.bprobe b x = .post g a ∨ BranchProbe.bprobe b x = .clash g a) ∨
      (∃ v, BranchProbe.bprobe b x = .value v) ∧
        (BranchProbe.bprobe b y = .post g a ∨ BranchProbe.bprobe b y = .clash g a) := by
  simp only [bprobe] at h
  cases hx : BranchProbe.bprobe b x with
  | value v =>
    rw [hx] at h
    exact .inr ⟨⟨v, rfl⟩, N.L.map_eq_post' h⟩
  | post g' a' => rw [hx] at h; simp [bseq2] at h; exact .inl (.inl (by rcases h with h | h <;> simp_all))
  | clash g' a' => rw [hx] at h; simp [bseq2] at h; exact .inl (.inr (by rcases h with h | h <;> simp_all))
  | _ => rw [hx] at h; simp [bseq2] at h

/-- The pair's demand of a pair of fields: the left field's, or the right field's when the left is
a value. -/
theorem bprobe_mk_need (b : Branch) (x : α) (y : β) {c : ID} {ars : List Nat}
    (h : bprobe b (.mk x y : Prod.L α β) = .need c ars) :
    BranchProbe.bprobe b x = .need c ars ∨ BranchProbe.bprobe b y = .need c ars := by
  simp only [bprobe] at h
  cases hx : BranchProbe.bprobe b x with
  | value v => rw [hx] at h; exact .inr (BProbe.map_eq_need h)
  | need c' ars' => rw [hx] at h; simp [bseq2] at h; obtain ⟨rfl, rfl⟩ := h; exact .inl rfl
  | _ => rw [hx] at h; simp [bseq2] at h

theorem bprobe_mk_assume (b : Branch) (x : α) (y : β) {j : ID} {D' : DecisionMap}
    (h : bprobe b (.mk x y : Prod.L α β) = .assume j D') :
    BranchProbe.bprobe b x = .assume j D' ∨ BranchProbe.bprobe b y = .assume j D' := by
  simp only [bprobe] at h
  cases hx : BranchProbe.bprobe b x with
  | value v => rw [hx] at h; exact .inr (map_eq_assume h)
  | assume j' D₁ => rw [hx] at h; simp [bseq2] at h; obtain ⟨rfl, rfl⟩ := h; exact .inl rfl
  | _ => rw [hx] at h; simp [bseq2] at h

/-- A pair hole's demand is one of its fields' holes' (through their branch probes). -/
theorem hole_need (b : Branch) {i c : ID} {ars : List Nat}
    (h : Prod.L.probe b.map (.hole i : Prod.L α β) = .need c ars) :
    BranchProbe.bprobe b (NonDet.hole (ID.child 0 i) : α) = .need c ars ∨
      BranchProbe.bprobe b (NonDet.hole (ID.child 1 i) : β) = .need c ars := by
  change Prod.L.resolve b.map (b.map.length + 1) i = _ at h
  rw [Prod.L.resolve.eq_2] at h
  rw [field_hole_bprobe, field_hole_bprobe]
  split at h
  · cases h0 : Normalize.probe b.map (NonDet.hole (ID.child 0 i) : α) with
    | value a =>
      rw [h0] at h
      cases h1 : Normalize.probe b.map (NonDet.hole (ID.child 1 i) : β) <;>
        rw [h1] at h <;> simp [Probe.seq2, Probe.map] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr rfl
    | need c' ars' =>
      rw [h0] at h
      simp [Probe.seq2, Probe.map] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl rfl
    | _ => rw [h0] at h; simp [Probe.seq2, Probe.map] at h
  · cases h
  · cases h

theorem hole_assume (b : Branch) {i j : ID} {D' : DecisionMap}
    (h : Prod.L.probe b.map (.hole i : Prod.L α β) = .assume j D') :
    BranchProbe.bprobe b (NonDet.hole (ID.child 0 i) : α) = .assume j D' ∨
      BranchProbe.bprobe b (NonDet.hole (ID.child 1 i) : β) = .assume j D' := by
  change Prod.L.resolve b.map (b.map.length + 1) i = _ at h
  rw [Prod.L.resolve.eq_2] at h
  rw [field_hole_bprobe, field_hole_bprobe]
  split at h
  · cases h0 : Normalize.probe b.map (NonDet.hole (ID.child 0 i) : α) with
    | value a =>
      rw [h0] at h
      cases h1 : Normalize.probe b.map (NonDet.hole (ID.child 1 i) : β) <;>
        rw [h1] at h <;> simp [Probe.seq2, Probe.map] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr rfl
    | assume j' D₁ =>
      rw [h0] at h
      simp [Probe.seq2, Probe.map] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl rfl
    | _ => rw [h0] at h; simp [Probe.seq2, Probe.map] at h
  · cases h
  · cases h

theorem hole_not_post (b : Branch) (i : ID) {g : ID} {a : LinAtom} :
    ¬ (bprobe b (.hole i : Prod.L α β) = .post g a ∨ bprobe b (.hole i : Prod.L α β) = .clash g a) := by
  simp only [bprobe]
  cases Prod.L.probe b.map (.hole i : Prod.L α β) <;> simp [BProbe.lift]

/-! ## Roots and posts (J1, J2) -/

variable [DemandBound α (β := α')] [DemandBound β (β := β')]

/-- **J1.** The roots a pair can name in a choice or a binding, over every alternative. -/
def roots : Prod.L α β → List Path
  | .mk x y => DemandBound.roots (β := α') x ++ DemandBound.roots (β := β') y
  | .choice i ars alts => i.root :: (List.range ars.length).flatMap fun k => roots (alts k)
  | .fail => []
  | .hole i => DemandBound.roots (β := α') (NonDet.hole (ID.child 0 i) : α) ++
      DemandBound.roots (β := β') (NonDet.hole (ID.child 1 i) : β)
  | .guard _ (.bind bs) x => bindsRoots bs ++ roots x
  | .guard _ (.atom _) x => roots x
  | .cut => []

/-- **J2.** The atoms posted along the σ-path: at a choice the alternative `σ` takes, past an atom
only if it is true, and both fields' σ-paths. -/
def posts (σ : Valuation) : Prod.L α β → List (ID × LinAtom)
  | .mk x y => DemandBound.posts (β := α') σ x ++ DemandBound.posts (β := β') σ y
  | .choice i ars alts => match choose σ i ars with
    | some k => posts σ (alts k)
    | none => []
  | .guard _ (.bind _) x => posts σ x
  | .guard g (.atom a) x => (g, a) :: (if a.truth σ then posts σ x else [])
  | _ => []

/-! ## The three facts (G1) -/

/-- **G1, `posts_mem` at every scope.** A post or a clash of a pair at a holding branch names an
atom of `posts`, by the probe's cases in J3's order.

The premises actually used (step P13.2, K5): a branch valid in `S` (`hV`), a valuation under which
it holds (`hH`: its map is modelled, its logged atoms true), goodness at a scope `Γ` (`ht`) that the
valuation satisfies (`ScopeSat σ Γ`). The conclusion is one direction only: a post the probe reaches
is in the list. That every post in the list is reached by the probe (inclusion of the actual posts'
converse) is **not** claimed and is false in general (`Contract.t1`). -/
theorem posts_mem {S : TypingCtx} {σ : Valuation} {b : Branch} (hV : b.Valid S) (hH : b.Holds S σ)
    {Γ : Scope} {t : Prod.L α β} (ht : Good Γ t) : ScopeSat σ Γ → ∀ {g : ID} {a : LinAtom},
    (bprobe b t = .post g a ∨ bprobe b t = .clash g a) → (g, a) ∈ posts σ t := by
  have hm := hV.ws.models hH.coherent hH.sat
  induction ht with
  | @mk Γ x y hx hy =>
    intro hΓ g a h
    simp only [posts]
    rcases bprobe_mk_post b x y h with hl | ⟨_, hr⟩
    · exact List.mem_append_left _ (DemandBound.posts_mem hx hΓ hV hH hl)
    · exact List.mem_append_right _ (DemandBound.posts_mem hy hΓ hV hH hr)
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ g a h
    have hdi := hi.defined hΓ
    simp only [bprobe] at h
    split at h
    · simp at h
    · rename_i d hl
      split at h
      · rename_i k hp
        obtain ⟨hch, a', hars, har⟩ := choose_of_pick hm hdi hl hp
        simp only [posts, hch]
        refine ih k a' hars ?_ h
        intro j c hjc
        rcases List.mem_cons.mp hjc with he | hjc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact har
        · exact hΓ _ _ hjc
      · simp at h
  | fail => intro _ _ _ h; simp [bprobe] at h
  | hole _ => intro _ g a h; exact absurd h (hole_not_post b _)
  | @guard Γ g' c x _ _ ih =>
    intro hΓ g a h
    cases c with
    | bind bs =>
      simp only [bprobe] at h
      split at h
      · exact ih hΓ h
      all_goals simp at h
    | atom a₀ =>
      simp only [bprobe] at h
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self
      · rename_i a' hl
        split at h
        · rename_i he
          subst he
          have htr : a'.truth σ = true := hH.atoms (g', a') (AtomLog.mem_of_lookup hl)
          simp only [posts, htr, ite_true]
          exact List.mem_cons_of_mem _ (ih hΓ h)
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self
  | cut => intro _ _ _ h; simp [bprobe] at h

/-- **G1, `need_root`.** A demand names a choice whose canonical ID has its root among the pair's. -/
theorem need_root {b : Branch} {R : List Path} (hR : RootsIn R b.map) :
    ∀ {t : Prod.L α β}, (∀ p ∈ roots t, p ∈ R) → ∀ {c : ID} {ars : List Nat},
      bprobe b t = .need c ars → c.root ∈ R := by
  intro t
  induction t with
  | mk x y =>
    intro hs c ars h
    rcases bprobe_mk_need b x y h with h | h
    · exact DemandBound.need_root (β := α') hR (fun p hp => hs p (List.mem_append_left _ hp)) h
    · exact DemandBound.need_root (β := β') hR (fun p hp => hs p (List.mem_append_right _ hp)) h
  | choice i ars alts ih =>
    intro hs c ars' h
    simp only [bprobe] at h
    split at h
    · cases h; exact canon_root hR (hs _ List.mem_cons_self)
    · split at h
      · rename_i d hl k hp
        exact ih k (fun p hp' => hs p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨k, mem_range_of_lt (Decision.pick_lt hp), hp'⟩))) h
      · cases h
  | fail => intro _ _ _ h; simp [bprobe] at h
  | hole i =>
    intro hs c ars h
    simp only [bprobe] at h
    rcases hole_need b (BProbe.lift_eq_need h) with h | h
    · exact DemandBound.need_root (β := α') hR (fun p hp => hs p (List.mem_append_left _ hp)) h
    · exact DemandBound.need_root (β := β') hR (fun p hp => hs p (List.mem_append_right _ hp)) h
  | guard g c x ih =>
    intro hs c' ars h
    cases c with
    | bind bs =>
      simp only [bprobe] at h
      split at h
      · exact ih (fun p hp => hs p (List.mem_append_right _ hp)) h
      all_goals cases h
    | atom a =>
      simp only [bprobe] at h
      split at h
      · cases h
      · split at h
        · exact ih hs h
        · cases h
  | cut => intro _ _ _ h; simp [bprobe] at h

/-- **G1, `assume_spec`.** An assumption extends the map strictly, by bindings rooted among the
pair's. -/
theorem assume_spec {b : Branch} {R : List Path} (hR : RootsIn R b.map) :
    ∀ {t : Prod.L α β}, (∀ p ∈ roots t, p ∈ R) → ∀ {j : ID} {D' : DecisionMap},
      bprobe b t = .assume j D' → RootsIn R D' ∧ b.map.length < D'.length := by
  intro t
  induction t with
  | mk x y =>
    intro hs j D' h
    rcases bprobe_mk_assume b x y h with h | h
    · exact DemandBound.assume_spec (β := α') hR (fun p hp => hs p (List.mem_append_left _ hp)) h
    · exact DemandBound.assume_spec (β := β') hR (fun p hp => hs p (List.mem_append_right _ hp)) h
  | choice i ars alts ih =>
    intro hs j D' h
    simp only [bprobe] at h
    split at h
    · cases h
    · split at h
      · rename_i d hl k hp
        exact ih k (fun p hp' => hs p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨k, mem_range_of_lt (Decision.pick_lt hp), hp'⟩))) h
      · cases h
  | fail => intro _ _ _ h; simp [bprobe] at h
  | hole i =>
    intro hs j D' h
    simp only [bprobe] at h
    cases hr : Prod.L.probe b.map (.hole i : Prod.L α β) <;> rw [hr] at h <;> simp [BProbe.lift] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases hole_assume b hr with h | h
    · exact DemandBound.assume_spec (β := α') hR (fun p hp => hs p (List.mem_append_left _ hp)) h
    · exact DemandBound.assume_spec (β := β') hR (fun p hp => hs p (List.mem_append_right _ hp)) h
  | guard g c x ih =>
    intro hs j D' h
    cases c with
    | bind bs =>
      have hbs : BindsRootsIn R bs :=
        bindsRoots_in fun p hp => hs p (List.mem_append_left _ hp)
      cases hc : checkConstraint b.map (.bind bs) with
      | ok =>
        simp only [bprobe, hc] at h
        exact ih (fun p hp => hs p (List.mem_append_right _ hp)) h
      | bad => simp [bprobe, hc] at h
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j' D₁ =>
        simp only [bprobe, hc] at h
        cases h
        obtain ⟨hadd, hne⟩ := checkConstraint_missing_spec hc
        obtain ⟨hr, l, hl⟩ := addBinds_grows hR hbs hadd
        refine ⟨hr, ?_⟩
        have hlen : D'.length = l.length + b.map.length := by rw [hl, List.length_append]
        omega
    | atom a =>
      simp only [bprobe] at h
      split at h
      · cases h
      · split at h
        · exact ih hs h
        · cases h
  | cut => intro _ _ _ h; simp [bprobe] at h

/-- **G1. The product's demand bound**, from its fields'. -/
instance instDemandBound : DemandBound (Prod.L α β) (β := α' × β') where
  posts := posts
  roots := roots
  posts_mem hG hΓ hV hH h := posts_mem hV hH hG hΓ h
  need_root hR hs h := need_root hR hs h
  assume_spec hR hs h := assume_spec hR hs h

/-! ## Key consistency of a pair by its sufficient condition (step P13.1, K1, L1) -/

/-- **K1's condition** on two post lists: a key in both carries one atom. -/
def PostsAgree (l l' : List (ID × LinAtom)) : Prop :=
  ∀ g a a', (g, a) ∈ l → (g, a') ∈ l' → a = a'

/-- A list agrees with itself exactly when it is key-consistent. -/
theorem PostsAgree.self {l : List (ID × LinAtom)} (h : ∀ g a a', (g, a) ∈ l → (g, a') ∈ l → a = a') :
    PostsAgree l l := h

theorem PostsAgree.symm {l l' : List (ID × LinAtom)} (h : PostsAgree l l') : PostsAgree l' l :=
  fun g a a' ha ha' => (h g a' a ha' ha).symm

/-- **L1 (K1).** At a fixed valuation, a pair of fields is key-consistent exactly when each field
is and their selected post lists agree on common keys. -/
theorem keyCons_mk_iff {σ : Valuation} {x : α} {y : β} :
    KeyCons (β := α' × β') σ (Prod.L.mk x y : Prod.L α β) ↔
      KeyCons (β := α') σ x ∧ KeyCons (β := β') σ y ∧
        PostsAgree (DemandBound.posts (β := α') σ x) (DemandBound.posts (β := β') σ y) := by
  have hp : DemandBound.posts (β := α' × β') σ (Prod.L.mk x y : Prod.L α β) =
      DemandBound.posts (β := α') σ x ++ DemandBound.posts (β := β') σ y := rfl
  constructor
  · intro h
    refine ⟨fun g a a' ha ha' => h g a a' ?_ ?_, fun g a a' ha ha' => h g a a' ?_ ?_,
      fun g a a' ha ha' => h g a a' ?_ ?_⟩ <;> rw [hp] <;> simp_all
  · rintro ⟨hx, hy, hxy⟩ g a a' ha ha'
    rw [hp, List.mem_append] at ha ha'
    rcases ha with ha | ha <;> rcases ha' with ha' | ha'
    · exact hx g a a' ha ha'
    · exact hxy g a a' ha ha'
    · exact (hxy g a' a ha' ha).symm
    · exact hy g a a' ha ha'

/-- **L1, the direction a proof uses.** -/
theorem keyCons_mk {σ : Valuation} {x : α} {y : β} (hx : KeyCons (β := α') σ x)
    (hy : KeyCons (β := β') σ y)
    (hxy : PostsAgree (DemandBound.posts (β := α') σ x) (DemandBound.posts (β := β') σ y)) :
    KeyCons (β := α' × β') σ (Prod.L.mk x y : Prod.L α β) :=
  keyCons_mk_iff.mpr ⟨hx, hy, hxy⟩

end Cleap.Std.ProdDemand

namespace Cleap.Std.ProdDemand

open KicsLean

variable {α α' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [DemandBound α (β := α')]

/-- **L3 at the term (K3).** One computation in both fields: its keys are common, with one payload,
so the pair is key-consistent when the field is (whatever the probe reaches first). -/
theorem keyCons_mk_self {σ : Valuation} {x : α} (hx : KeyCons (β := α') σ x) :
    KeyCons (β := α' × α') σ (Prod.L.mk x x : Prod.L α α) :=
  keyCons_mk hx hx (PostsAgree.self hx)

end Cleap.Std.ProdDemand

/-! ## The contract's test (step P12.1, N1, T1) -/

namespace Cleap.Std.ProdDemand.Contract

open KicsLean

/-- A guard key shared by the two fields. -/
def k : ID := .prog [5]
/-- The number root both atoms read. -/
def x : ID := .prog [0]
/-- `x ≤ 0`: the left field's atom. -/
def aL : LinAtom := ⟨[(x, 1)], 0, .le⟩
/-- `-x + 1 ≤ 0`: the right field's atom, under the same key. -/
def aR : LinAtom := ⟨[(x, -1)], 1, .le⟩
/-- **N1's term**: a left field that posts and fails, a right field that posts another atom under
the same key. -/
def t1 : Prod.L N.L N.L := .mk (.guard k (.atom aL) .fail) (.guard k (.atom aR) .zero)
/-- Any valuation: the list doesn't depend on it here (both atoms head their fields). -/
def σ0 : Valuation := fun _ => .app 0 []

/-- The probe's outcome, as a Boolean (`BProbe` has no decidable equality). -/
def isPost {α : Type} (g : ID) (a : LinAtom) : BProbe α → Bool
  | .post g' a' => g' == g && a' == a
  | _ => false

/-- A failed probe, as a Boolean. -/
def isFail {α : Type} : BProbe α → Bool
  | .fail => true
  | _ => false

-- The list holds both atoms under one key, so the check over it rejects the term.
#guard DemandBound.posts (β := Nat × Nat) σ0 t1 = [(k, aL), (k, aR)]
#guard KeysOK (DemandBound.posts (β := Nat × Nat) σ0 t1) = false
-- The probe: the left atom on the root branch, then, with it logged, a failure. No clash.
#guard isPost k aL (BranchProbe.bprobe Branch.root t1)
#guard isFail (BranchProbe.bprobe ⟨[], [(k, aL)]⟩ t1)

theorem t1_root : BranchProbe.bprobe Branch.root t1 = .post k aL := rfl
theorem t1_logged : BranchProbe.bprobe ⟨[], [(k, aL)]⟩ t1 = .fail := rfl

end Cleap.Std.ProdDemand.Contract

/-! ## Axioms -/

/-- info: 'Cleap.Std.ProdDemand.instDemandBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdDemand.instDemandBound

/-- info: 'Cleap.Std.ProdDemand.keyCons_mk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdDemand.keyCons_mk_iff

/-- info: 'Cleap.Std.ProdDemand.keyCons_mk_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdDemand.keyCons_mk_self
