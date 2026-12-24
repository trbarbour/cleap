import Cleap.Std.ProdDemand
import KicsLean.KeyShape
import KicsLean.SortedGeneric
import Cleap.Std.ProdProj
library_module generator

/-!
# Cleap.Std.ProdGen: what the generator's walks need of the owner for a pair result (step P10.3)

doc/TASK-P10.md P10.3, P10.4, J5, J6. For a `@[logic]` declaration whose result is a pair, the
generator proves typing, goodness, the bound, the order and key consistency by the same walks as for
a scalar result. Facts of the product it can't get from the table of step P2
(`Cleap.Std.ProdCore`):

* **`TypedShape (Prod.L α β)`**: the `NonDet` constructors keep the owner's typing, so the generic
  `ensure.L_typed` types `b &> p` for a pair `p` (an atom guard above the pair). The instance is
  `Cleap.Std.ProdInst.instTypedShape`, beside `TermTyping`; this module declared an identical second
  one until step E7 (doc/TASK-E7.md M1), which removed it.
* **`good_of_sw`**: the walk proves the scope predicate `Prod.L.SW GuardOK Γ t`; claims are stated at
  the owner's goodness (`Simulates.Good`, B7 Y4). Field by field: the generator passes each field
  type's `GoodS → Simulates.Good` (its `toRef_sw` and its reference type's `good_iff`).
* **`KeyShape (Prod.L α β)` and `mk_keys`** (P10.4): the posts on the σ-path from the fields' key
  shapes, and the constructor's composition with the two fields' regions kept apart (as `&>`'s,
  `ensure.L_keys`). The walk `cleap_keys` proves `KeyS` of a pair-valued query with them.
* **`posts_eq`**: the pair's `DemandBound.posts` (`Cleap.Std.ProdDemand`, J2) is its key shape's
  posts when the fields' are, so `KeyS.keyCons` gives the derivation's `KeyCons` (G3).
-/

namespace Cleap.Std.ProdGen

open KicsLean Cleap.Std.ProdInst

section Goodness

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [ScopeShape α] [NonDet β] [Normalize β] [Semantics β β'] [Simulates β β'] [ScopeShape β]

/-- **The walk's scope predicate gives the owner's goodness** (P10.3), from the field types'. -/
theorem good_of_sw (ha : ∀ {Γ : Scope} {a : α}, GoodS Γ a → Simulates.Good Γ a)
    (hb : ∀ {Γ : Scope} {b : β}, GoodS Γ b → Simulates.Good Γ b) {Γ : Scope} {t : Prod.L α β}
    (h : GoodS Γ t) : Simulates.Good Γ t := by
  show Good Γ t
  change Prod.L.SW GuardOK Γ t at h
  induction h with
  | mk hx hy => exact .mk (ha hx) (hb hy)
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | guard hc _ ih => exact .guard hc ih
  | cut => exact .cut

end Goodness

section Keys

variable {α β : Type} [NonDet α] [NonDet β] [KeyShape α] [KeyShape β]

/-- The posts of a pair on the σ-path, from the fields' `KeyShape.posts`. -/
def kposts (σ : Valuation) : Prod.L α β → List (ID × LinAtom)
  | .mk x y => KeyShape.posts σ x ++ KeyShape.posts σ y
  | .choice i ars alts => match choose σ i ars with
    | some k => kposts σ (alts k)
    | none => []
  | .guard _ (.bind _) x => kposts σ x
  | .guard g (.atom a) x => (g, a) :: (if a.truth σ then kposts σ x else [])
  | _ => []

/-- **The key shape of a pair** (P10.4). -/
instance instKeyShape : KeyShape (Prod.L α β) where
  posts := kposts
  posts_choice σ i ars alts := by
    show kposts σ (.choice i ars alts) = _
    cases h : choose σ i ars <;> simp [kposts, h]
  posts_atom _ _ _ _ := rfl
  posts_bind _ _ _ _ := rfl
  posts_fail _ := rfl
  posts_cut _ := rfl
  posts_hole _ _ := rfl

/-- **The constructor** (P10.4): the posts of `mk x y` are `x`'s then `y`'s, in disjoint regions. -/
theorem mk_keys {σ : Valuation} {K : ID → Option LinAtom} {Ux Uy : Region} {x : α} {y : β}
    (hx : KeyS σ K Ux x) (hy : KeyS σ K Uy y) (hd : Disj Ux Uy) :
    KeyS σ K (Region.union Ux Uy) (Prod.L.mk x y : Prod.L α β) :=
  KeyS.seq (fun _ he => List.mem_append.mp he) hd hx hy

/-- **A pair whose fields agree on common keys** (step P13.1, K1, in the frame): the constructor
without disjoint regions. `mk_keys` is the case where the regions are disjoint; `mk_keys_self`
the case of one computation in both fields. -/
theorem mk_keys_agree {σ : Valuation} {K : ID → Option LinAtom} {Ux Uy : Region} {x : α} {y : β}
    (hx : KeyS σ K Ux x) (hy : KeyS σ K Uy y)
    (hxy : ∀ g a a', (g, a) ∈ KeyShape.posts σ x → (g, a') ∈ KeyShape.posts σ y → a = a') :
    KeyS σ K (Region.union Ux Uy) (Prod.L.mk x y : Prod.L α β) := by
  refine ⟨fun hK => ?_⟩
  have hKx : ∀ g, Ux g → K g = none := fun g hu => hK g (.inl hu)
  have hKy : ∀ g, Uy g → K g = none := fun g hu => hK g (.inr hu)
  have hpx := (hx.run hKx).1
  have hpy := (hy.run hKy).1
  show (∀ e ∈ KeyShape.posts σ x ++ KeyShape.posts σ y, _) ∧
    (∀ g a a', (g, a) ∈ KeyShape.posts σ x ++ KeyShape.posts σ y →
      (g, a') ∈ KeyShape.posts σ x ++ KeyShape.posts σ y → _ → a = a')
  refine ⟨fun e he => ?_, fun g a a' ha ha' _ => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact (hpx e he).imp id .inl
    · exact (hpy e he).imp id .inr
  · rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp ha' with ha' | ha'
    · exact KeyS.eq hx hKx ha ha'
    · exact hxy g a a' ha ha'
    · exact (hxy g a' a ha' ha).symm
    · exact KeyS.eq hy hKy ha ha'

/-- **No common key between two sites** (step P13.1, K2, L2): fields that are independent calls
under distinct supply sites of one supply, each key-consistent in the empty frame in its call's
region, post under no common key. So `PostsAgree` holds vacuously. -/
theorem noCommonKey_sites {σ : Valuation} {n m : Nat} {s : Supply} {x : α} {y : β} (hnm : n ≠ m)
    (hx : KeyS σ (fun _ => none) (Region.under (n :: s)) x)
    (hy : KeyS σ (fun _ => none) (Region.under (m :: s)) y) :
    ∀ g a a', (g, a) ∈ KeyShape.posts σ x → (g, a') ∈ KeyShape.posts σ y → False := by
  intro g a a' ha ha'
  have ux := ((hx.run fun _ _ => rfl).1 _ ha).resolve_left (by simp)
  have uy := ((hy.run fun _ _ => rfl).1 _ ha').resolve_left (by simp)
  exact (Disj.sites hnm s).run g ux uy

end Keys

section Shared

variable {α : Type} [NonDet α] [KeyShape α]

/-- **One computation in both fields** (step P13.1, K3, L3): a guarded value bound once by `let`
and used as both fields of a pair. Its keys are common to the two fields, with one payload. This is
the case `mk_keys` (disjoint regions) doesn't cover; the key walk applies it when the two fields
are the same term. -/
theorem mk_keys_self {σ : Valuation} {K : ID → Option LinAtom} {U : Region} {x : α}
    (hx : KeyS σ K U x) : KeyS σ K U (Prod.L.mk x x : Prod.L α α) := by
  refine ⟨fun hK => ?_⟩
  have hp := (hx.run hK).1
  show (∀ e ∈ KeyShape.posts σ x ++ KeyShape.posts σ x, _) ∧
    (∀ g a a', (g, a) ∈ KeyShape.posts σ x ++ KeyShape.posts σ x →
      (g, a') ∈ KeyShape.posts σ x ++ KeyShape.posts σ x → _ → a = a')
  refine ⟨fun e he => ?_, fun g a a' ha ha' _ => ?_⟩
  · rcases List.mem_append.mp he with he | he <;> exact hp e he
  · have ha := (List.mem_append.mp ha).elim id id
    have ha' := (List.mem_append.mp ha').elim id id
    exact KeyS.eq hx hK ha ha'

end Shared

section Keys

variable {α β : Type} [NonDet α] [NonDet β] [KeyShape α] [KeyShape β]

/-- **A pair hole** posts nothing (step P11.0: the query's result is the free pair itself). -/
theorem hole_keys {σ : Valuation} {K : ID → Option LinAtom} {U : Region} {i : ID} :
    KeyS σ K U (NonDet.hole i : Prod.L α β) :=
  KeyS.hole

omit [NonDet β] [KeyShape β] in
/-- **An open projection of a pair hole** (step G8.1) posts nothing: the sole constructor's choice
around a field hole. -/
theorem fstO_hole_keys {σ : Valuation} {K : ID → Option LinAtom} {U : Region} {i : ID} :
    KeyS σ K U (Prod.L.fstO (NonDet.hole i : Prod.L α β)) :=
  KeyS.choice fun _ _ => KeyS.hole

omit [NonDet α] [KeyShape α] in
/-- The second open projection of a pair hole posts nothing. -/
theorem sndO_hole_keys {σ : Valuation} {K : ID → Option LinAtom} {U : Region} {i : ID} :
    KeyS σ K U (Prod.L.sndO (NonDet.hole i : Prod.L α β)) :=
  KeyS.choice fun _ _ => KeyS.hole

/-! ### An open projection of any pair (step G17.1)

On the path a valuation takes, a projection posts some of what its pair posts, so it is key-consistent where the pair
is; and several projections of **one** pair are together, since they post nothing that the pair doesn't. -/

theorem posts_fstO (σ : Valuation) : ∀ p : Prod.L α β, ∀ e ∈ KeyShape.posts σ (Prod.L.fstO p), e ∈ kposts σ p
  | .mk _ _, _, h => List.mem_append.mpr (.inl h)
  | .choice i ars alts, e, h => by
    rw [Prod.L.fstO, KeyShape.posts_choice] at h
    cases hc : choose σ i ars with
    | none => simp [hc] at h
    | some k => simp only [hc] at h; simp only [kposts, hc]; exact posts_fstO σ (alts k) e h
  | .guard _ (.bind _) x, e, h => by
    rw [Prod.L.fstO, KeyShape.posts_bind] at h; exact posts_fstO σ x e h
  | .guard g (.atom a) x, e, h => by
    rw [Prod.L.fstO, KeyShape.posts_atom] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      by_cases ha : a.truth σ = true
      · rw [ite_eq_left ha] at h ⊢; exact posts_fstO σ x e h
      · rw [ite_eq_right ha] at h; cases h
  | .fail, _, h => by rw [Prod.L.fstO, KeyShape.posts_fail] at h; cases h
  | .cut, _, h => by rw [Prod.L.fstO, KeyShape.posts_cut] at h; cases h
  | .hole i, _, h => by
    rw [Prod.L.fstO, KeyShape.posts_choice] at h
    split at h
    · rw [KeyShape.posts_hole] at h; cases h
    · cases h

theorem posts_sndO (σ : Valuation) : ∀ p : Prod.L α β, ∀ e ∈ KeyShape.posts σ (Prod.L.sndO p), e ∈ kposts σ p
  | .mk _ _, _, h => List.mem_append.mpr (.inr h)
  | .choice i ars alts, e, h => by
    rw [Prod.L.sndO, KeyShape.posts_choice] at h
    cases hc : choose σ i ars with
    | none => simp [hc] at h
    | some k => simp only [hc] at h; simp only [kposts, hc]; exact posts_sndO σ (alts k) e h
  | .guard _ (.bind _) x, e, h => by
    rw [Prod.L.sndO, KeyShape.posts_bind] at h; exact posts_sndO σ x e h
  | .guard g (.atom a) x, e, h => by
    rw [Prod.L.sndO, KeyShape.posts_atom] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      by_cases ha : a.truth σ = true
      · rw [ite_eq_left ha] at h ⊢; exact posts_sndO σ x e h
      · rw [ite_eq_right ha] at h; cases h
  | .fail, _, h => by rw [Prod.L.sndO, KeyShape.posts_fail] at h; cases h
  | .cut, _, h => by rw [Prod.L.sndO, KeyShape.posts_cut] at h; cases h
  | .hole i, _, h => by
    rw [Prod.L.sndO, KeyShape.posts_choice] at h
    split at h
    · rw [KeyShape.posts_hole] at h; cases h
    · cases h

/-- What posts only what a key-consistent term posts is key-consistent. -/
theorem keys_of_posts {L L' : Type} [NonDet L] [KeyShape L] [NonDet L'] [KeyShape L'] {σ : Valuation}
    {K : ID → Option LinAtom} {U : Region} {t : L} {p : L'} (hs : ∀ e ∈ KeyShape.posts σ t, e ∈ KeyShape.posts σ p)
    (h : KeyS σ K U p) : KeyS σ K U t :=
  ⟨fun hK => ⟨fun e he => (h.run hK).1 e (hs e he), fun g a a' ha ha' hu => (h.run hK).2 g a a' (hs _ ha) (hs _ ha') hu⟩⟩

variable {σ : Valuation} {K : ID → Option LinAtom} {U : Region} {p : Prod.L α β}

/-- **The open projection of a key-consistent pair.** -/
theorem fstO_keys (h : KeyS σ K U p) : KeyS σ K U (Prod.L.fstO p) := keys_of_posts (posts_fstO σ p) h

theorem sndO_keys (h : KeyS σ K U p) : KeyS σ K U (Prod.L.sndO p) := keys_of_posts (posts_sndO σ p) h

/-- **The pair with its fields exchanged**: both fields post what the one pair posts, under the same keys. -/
theorem mk_swap_keys (h : KeyS σ K U p) : KeyS σ K U (Prod.L.mk (Prod.L.sndO p) (Prod.L.fstO p) : Prod.L β α) :=
  keys_of_posts (fun e he => (List.mem_append.mp he).elim (posts_sndO σ p e) (posts_fstO σ p e)) h

/-- The pair built again from its two projections. -/
theorem mk_again_keys (h : KeyS σ K U p) : KeyS σ K U (Prod.L.mk (Prod.L.fstO p) (Prod.L.sndO p) : Prod.L α β) :=
  keys_of_posts (fun e he => (List.mem_append.mp he).elim (posts_fstO σ p e) (posts_sndO σ p e)) h

/-! ### A matched pair (step P12.3, N5, R3)

`match p with | (a, b) => …` over a pair lifts to a match-site unit whose cases are the pair's
constructors. The generator proves its key consistency by induction on the scrutinee, in the frame
(`Cleap.Meta.Keys`, `keysGroup`), with these lemmas and without unfolding the owner's lift:

* **an unopened pair** (a hole): `narrow_keys`, the narrowing to the pair of two field holes, which
  post nothing;
* **an opened pair** (`.mk a b`): the constructor's inversions `mk_fst_keys_inv`, `mk_snd_keys_inv`:
  a field of a pair in the frame is in the frame. -/

/-- **Narrowing a pair hole** (N5, the unopened pair): the continuation receives the pair of two
field holes, which is in the frame. -/
theorem narrow_keys {R : Type} [NonDet R] [KeyShape R] {σ : Valuation} {K : ID → Option LinAtom}
    {U : Region} {i : ID} {k : Prod.L α β → R}
    (hk : ∀ x, KeyS σ K Region.bot x → KeyS σ K U (k x)) : KeyS σ K U (Prod.L.narrow i k) := by
  refine KeyS.choice fun q _ => ?_
  match q with
  | 0 =>
    refine hk _ (KeyS.nil ?_)
    show KeyShape.posts σ _ ++ KeyShape.posts σ _ = []
    rw [KeyShape.posts_hole, KeyShape.posts_hole]; rfl
  | _ + 1 => exact KeyS.fail

/-- **The left field of a pair in the frame is in the frame** (N5, the opened pair). -/
theorem mk_fst_keys_inv {σ : Valuation} {K : ID → Option LinAtom} {x : α} {y : β}
    (h : KeyS σ K Region.bot (Prod.L.mk x y : Prod.L α β)) : KeyS σ K Region.bot x :=
  ⟨fun hK => ⟨fun e he => (h.run hK).1 e (List.mem_append_left _ he), fun _ _ _ _ _ hu => hu.elim⟩⟩

/-- **The right field of a pair in the frame is in the frame** (N5, the opened pair). -/
theorem mk_snd_keys_inv {σ : Valuation} {K : ID → Option LinAtom} {x : α} {y : β}
    (h : KeyS σ K Region.bot (Prod.L.mk x y : Prod.L α β)) : KeyS σ K Region.bot y :=
  ⟨fun hK => ⟨fun e he => (h.run hK).1 e (List.mem_append_right _ he), fun _ _ _ _ _ hu => hu.elim⟩⟩

end Keys

section Eq
variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [NonDet β] [Normalize β]
  [Semantics β β'] [Simulates β β'] [TermTyping β β'] [BranchTerm β β']
  [DemandBound α (β := α')] [DemandBound β (β := β')] [KeyShape α] [KeyShape β]

/-- **The demand bound's posts are the key shape's** (P10.4), when the fields' are. -/
theorem posts_eq (ha : ∀ σ (t : α), DemandBound.posts (β := α') σ t = KeyShape.posts σ t)
    (hb : ∀ σ (t : β), DemandBound.posts (β := β') σ t = KeyShape.posts σ t) :
    ∀ σ (t : Prod.L α β), DemandBound.posts (β := α' × β') σ t = KeyShape.posts σ t := by
  intro σ t
  show Cleap.Std.ProdDemand.posts σ t = kposts σ t
  induction t with
  | mk x y => simp only [Cleap.Std.ProdDemand.posts, kposts, ha, hb]
  | choice i ars alts ih =>
    simp only [Cleap.Std.ProdDemand.posts, kposts]
    cases choose σ i ars <;> simp [ih]
  | guard g c x ih =>
    cases c <;> simp [Cleap.Std.ProdDemand.posts, kposts, ih]
  | _ => rfl

/-- **Agreement (step P12.1, N2, R1)**: every post or clash the probe reaches on a valid, holding
branch is in the key walk's list, for a pair good at a scope the valuation satisfies. Not the
converse: the list is a superset (`Cleap.Std.ProdDemand`, the contract on its direction).

The premises actually used (step P13.2, K5): goodness at a scope `Γ` (`hG`) with `ScopeSat σ Γ`
(`hΓ`), a branch valid in `S` (`hV`), the valuation holding it (`hH`), and the fields' agreement of
their demand bounds' posts with their key shapes' (`ha`, `hb`). Inclusion of the probe's actual
posts in the list is what is proved; it is not the converse, and the converse isn't claimed. -/
theorem probe_mem_kposts (ha : ∀ σ (t : α), DemandBound.posts (β := α') σ t = KeyShape.posts σ t)
    (hb : ∀ σ (t : β), DemandBound.posts (β := β') σ t = KeyShape.posts σ t) {S : TypingCtx}
    {Γ : Scope} {σ : Valuation} {b : Branch} {t : Prod.L α β} {g : ID} {a : LinAtom}
    (hG : Simulates.Good Γ t) (hΓ : ScopeSat σ Γ) (hV : b.Valid S) (hH : b.Holds S σ)
    (h : BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) :
    (g, a) ∈ KeyShape.posts σ t := by
  rw [← posts_eq ha hb]
  exact DemandBound.posts_mem hG hΓ hV hH h
end Eq

end Cleap.Std.ProdGen

/-- info: 'Cleap.Std.ProdGen.good_of_sw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.good_of_sw

/-- info: 'Cleap.Std.ProdGen.mk_keys' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.mk_keys

/-- info: 'Cleap.Std.ProdGen.posts_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.posts_eq

/-- info: 'Cleap.Std.ProdGen.probe_mem_kposts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.probe_mem_kposts

/-- info: 'Cleap.Std.ProdGen.mk_keys_agree' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.mk_keys_agree

/-- info: 'Cleap.Std.ProdGen.mk_keys_self' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.mk_keys_self

/-- info: 'Cleap.Std.ProdGen.noCommonKey_sites' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdGen.noCommonKey_sites
