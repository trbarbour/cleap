import Cleap.Bridge.P11Query

namespace Cleap.Bridge.P11Alias

open KicsLean Cleap.Bridge
open Cleap.Source (Obs Val Ty Tm Total Derives Env Le Var Rel linVal)
open Cleap.Tests (N)
open Cleap.Tests.N
open Cleap.Bridge.P11Query (decode_gn nhole_semA enc_N)
open Cleap.Tests.AtomSurface (gn)

/-! ## The programs (Fable's ruling 2) -/

/-- **M6**: the fields aliased by `=:=` after `p.0 ≥ 1`, the pair opened by `match`. -/
@[logic] def m6 : N × N :=
  let p : N × N := free
  match p with
  | (a, b) => atom!(1 ≤ a) &> (a =:= b) &> (a, b)

/-- **M7**: M6, then `p.1 ≥ 2` posted through the alias. -/
@[logic] def m7 : N × N :=
  let p : N × N := free
  match p with
  | (a, b) => atom!(1 ≤ a) &> (a =:= b) &> atom!(2 ≤ b) &> (a, b)

/-- **M8**: M6, then `p.1 ≤ 0`: no witness. -/
@[logic] def m8 : N × N :=
  let p : N × N := free
  match p with
  | (a, b) => atom!(1 ≤ a) &> (a =:= b) &> atom!(b ≤ 0) &> (a, b)

/-! ## The source side -/

theorem fst_total {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {x : Var Γ (.pair .nat .nat)} {t : Val .nat}
    (ht : Total t) (h : Derives ρ (.fst (.var x)) t) : ∃ w, ρ.get x = .pair t w := by
  rcases Derives.fst_iff.mp h with h | h
  · exact absurd h ht.ne_bot
  · have hle := Derives.var_iff.mp h
    generalize ρ.get x = u at hle
    cases hle with
    | pair h₁ _ => exact ⟨_, by rw [ht.le_eq h₁]⟩

theorem snd_total {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {x : Var Γ (.pair .nat .nat)} {t : Val .nat}
    (ht : Total t) (h : Derives ρ (.snd (.var x)) t) : ∃ w, ρ.get x = .pair w t := by
  rcases Derives.snd_iff.mp h with h | h
  · exact absurd h ht.ne_bot
  · have hle := Derives.var_iff.mp h
    generalize ρ.get x = u at hle
    cases hle with
    | pair _ h₂ => exact ⟨_, by rw [ht.le_eq h₂]⟩

/-- The common prefix of M6–M8 in the source: `p` free, opened, `p.0 ≥ 1`, `p.0 =:= p.1`. -/
def aliasS (body : Tm [.pair .nat .nat, .pair .nat .nat] (.pair .nat .nat)) :
    Tm [] (.pair .nat .nat) :=
  .let_ .free (.let_ (.var .here) (.guard (.let_ (.fst (.var .here)) (.atom .le [(-1, .here)] 1))
    (.guard (.eq (.fst (.var .here)) (.snd (.var .here))) body)))

/-- The opened pair. -/
def pairS : Tm [.pair .nat .nat, .pair .nat .nat] (.pair .nat .nat) :=
  .pair (.fst (.var .here)) (.snd (.var .here))

theorem m6_reads : source% m6 = aliasS pairS := rfl

theorem m7_reads : source% m7 =
    aliasS (.guard (.let_ (.snd (.var .here)) (.atom .le [(-1, .here)] 2)) pairS) := rfl

theorem m8_reads : source% m8 =
    aliasS (.guard (.let_ (.snd (.var .here)) (.atom .le [(1, .here)] 0)) pairS) := rfl

/-- The environment of the opened pair `(n, n)`. -/
def envN (n : Nat) : Env [.pair .nat .nat, .pair .nat .nat] :=
  .cons (.pair (Val.ofNat n) (Val.ofNat n)) (.cons (.pair (Val.ofNat n) (Val.ofNat n)) .nil)

/-- **The common prefix**: a total observation of `aliasS body` is an observation of `body` with
the pair opened at `(n, n)`, `n ≥ 1`. -/
theorem aliasS_iff {body : Tm [.pair .nat .nat, .pair .nat .nat] (.pair .nat .nat)}
    {v : Val (.pair .nat .nat)} (ht : Total v) :
    Derives .nil (aliasS body) v ↔ ∃ n, 1 ≤ n ∧ Derives (envN n) body v := by
  constructor
  · intro h
    obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
    obtain ⟨w, hw, h⟩ := Derives.let_iff.mp h
    rcases Derives.guard_iff.mp h with h | ⟨hc, h⟩
    · exact absurd h ht.ne_bot
    rcases Derives.guard_iff.mp h with h | ⟨he, hb⟩
    · exact absurd h ht.ne_bot
    obtain ⟨x, hx, ha⟩ := Derives.let_iff.mp hc
    obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
    simp only [linVal, Env.get] at hs
    cases hn : x.num? with
    | none => rw [hn] at hs; cases hs
    | some n =>
      rw [hn] at hs
      simp only [Option.some.injEq] at hs
      subst hs
      have hk : 1 ≤ n := by simp only [Rel.test, decide_eq_true_eq] at hr; omega
      have hx' := PairSound.eq_ofNat_of_num? hn
      subst hx'
      obtain ⟨w₂, hw₂⟩ := fst_total (Total.ofNat n) hx
      obtain ⟨t, tt, h₁, h₂⟩ := Derives.eq_one_iff.mp he
      obtain ⟨w₂', hw₁⟩ := fst_total tt h₁
      obtain ⟨w₁, hw₃⟩ := snd_total tt h₂
      simp only [Env.get] at hw₂ hw₁ hw₃
      rw [hw₂] at hw₁ hw₃
      simp only [Val.pair.injEq] at hw₁ hw₃
      obtain ⟨rfl, -⟩ := hw₁
      obtain ⟨-, rfl⟩ := hw₃
      subst hw₂
      have hu : Val.pair (Val.ofNat n) (Val.ofNat n) = u :=
        (Total.pair (Total.ofNat n) (Total.ofNat n)).le_eq (Derives.var_iff.mp hw)
      subst hu
      exact ⟨n, hk, hb⟩
  · rintro ⟨n, hk, hb⟩
    refine .let_ (u := .pair (Val.ofNat n) (Val.ofNat n)) .free
      (.let_ (u := .pair (Val.ofNat n) (Val.ofNat n)) (.var (Le.refl _)) (.guard ?_ (.guard ?_ hb)))
    · refine .let_ (u := Val.ofNat n) (.fst (.var (.pair (Le.refl _) .bot))) ?_
      refine .atom (s := -1 * n + 0) ?_ ?_
      · simp only [linVal, Env.get, PairSound.num?_ofNat]
      · simp only [Rel.test, decide_eq_true_eq]; omega
    · exact .eq (w := Val.ofNat n) (Total.ofNat n) (.fst (.var (.pair (Le.refl _) .bot)))
        (.snd (.var (.pair .bot (Le.refl _))))

/-- The opened pair derives exactly `(n, n)` (as a total value). -/
theorem pairS_iff (n : Nat) {v : Val (.pair .nat .nat)} (ht : Total v) :
    Derives (envN n) pairS v ↔ v = .pair (Val.ofNat n) (Val.ofNat n) := by
  constructor
  · intro h
    rcases Derives.pair_iff.mp h with h | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · exact absurd h ht.ne_bot
    cases ht with
    | pair t₁ t₂ =>
      obtain ⟨w, hw⟩ := fst_total t₁ h₁
      obtain ⟨w', hw'⟩ := snd_total t₂ h₂
      simp only [envN, Env.get, Val.pair.injEq] at hw hw'
      rw [← hw.1, ← hw'.2]
  · rintro rfl
    exact .pair (.fst (.var (.pair (Le.refl _) .bot))) (.snd (.var (.pair .bot (Le.refl _))))

/-- **M6, the source**: exactly the diagonal `(n, n)`, `n ≥ 1`. -/
theorem m6_obs (v : Val (.pair .nat .nat)) :
    Obs (source% m6) v ↔ ∃ n, 1 ≤ n ∧ v = .pair (Val.ofNat n) (Val.ofNat n) := by
  rw [m6_reads]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨n, hk, hb⟩ := (aliasS_iff ht).mp h
    exact ⟨n, hk, (pairS_iff n ht).mp hb⟩
  · rintro ⟨n, hk, rfl⟩
    have ht : Total (Val.pair (Val.ofNat n) (Val.ofNat n)) := .pair (Total.ofNat n) (Total.ofNat n)
    exact ⟨ht, (aliasS_iff ht).mpr ⟨n, hk, (pairS_iff n ht).mpr rfl⟩⟩

/-- The guard on the second field of the opened pair `(n, n)`. -/
theorem snd_atom_iff (n : Nat) (c k : Int) :
    Derives (envN n) (.let_ (.snd (.var .here)) (.atom .le [(c, .here)] k)) .one ↔
      c * n + k ≤ 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, ha⟩ := Derives.let_iff.mp h
    obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
    simp only [linVal, Env.get] at hs
    cases hn : x.num? with
    | none => rw [hn] at hs; cases hs
    | some m =>
      rw [hn] at hs
      simp only [Option.some.injEq] at hs
      subst hs
      have hx' := PairSound.eq_ofNat_of_num? hn
      subst hx'
      obtain ⟨w, hw⟩ := snd_total (Total.ofNat m) hx
      simp only [envN, Env.get, Val.pair.injEq] at hw
      have := Cleap.Source.Val.ofNat_injective hw.2
      subst this
      simp only [Rel.test, decide_eq_true_eq] at hr; omega
  · intro h
    refine .let_ (u := Val.ofNat n) (.snd (.var (.pair .bot (Le.refl _)))) ?_
    refine .atom (s := c * n + 0) ?_ ?_
    · simp only [linVal, Env.get, PairSound.num?_ofNat]
    · simp only [Rel.test, decide_eq_true_eq]; omega

/-- **M8, the source observes nothing** (G7, the first statement). -/
theorem m8_empty (v : Val (.pair .nat .nat)) : ¬ Obs (source% m8) v := by
  rw [m8_reads]
  rintro ⟨ht, h⟩
  obtain ⟨n, hk, hb⟩ := (aliasS_iff ht).mp h
  rcases Derives.guard_iff.mp hb with h | ⟨ha, -⟩
  · exact ht.ne_bot h
  · have := (snd_atom_iff n 1 0).mp ha
    omega

/-! ## M6, the program -/

open Cleap.Bridge.P11Query (qaAtom qaAtom_truth σkj)

/-- The pair root. -/
abbrev p0 : ID := .prog [0]

/-- The alias of the two fields. -/
def bind6 : Binds := [(.arg 0 p0, .alias (.arg 1 p0))]

/-- M6's continuation on the opened pair. -/
def k6 : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L → Prod.L Cleap.Tests.N.L Cleap.Tests.N.L
  | .mk x y => .guard (.prog [1]) (.atom qaAtom) (.guard (.prog [2]) (.bind bind6) (.mk x y))
  | _ => .fail

/-- M6 at every fuel above zero: the pair narrowed, then the continuation. -/
theorem m6_L (n : Nat) : m6.L (n + 1) Supply.root = Prod.L.narrow p0 k6 := by
  cases n <;> rfl

theorem m6_L0 : m6.L 0 Supply.root =
    @Prod.L.narrow Cleap.Tests.N.L Cleap.Tests.N.L _ _ (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) _ p0
      (fun _ => NonDet.cut) := rfl

/-- The joint meaning of narrowing a pair hole. -/
theorem narrow_semA (σ : Valuation) (k : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L →
    Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) (b : N × N) :
    BranchTerm.semA σ (Prod.L.narrow p0 k) = .value b ↔
      choose σ p0 [2] = some 0 ∧
        BranchTerm.semA σ (k (.mk (NonDet.hole (.arg 0 p0)) (NonDet.hole (.arg 1 p0)))) = .value b := by
  show Cleap.Std.ProdBranch.semA σ (Prod.L.choice p0 [2] _) = _ ↔ _
  simp only [Cleap.Std.ProdBranch.semA]
  rcases hc : choose σ p0 [2] with _ | _ | j
  · exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩
  · exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩

theorem nhole_value {σ : Valuation} {i : ID} {x : N} :
    BranchTerm.semA σ (NonDet.hole i : Cleap.Tests.N.L) = .value x ↔
      KicsLean.N.L.decode (σ i) = some (Cleap.Tests.N.L.toVal x) := by
  rw [nhole_semA]
  cases hd : KicsLean.N.L.decode (σ i) with
  | none => simp [Sem.ofOption]
  | some k =>
    simp only [Option.map_some, Sem.ofOption, Sem.value.injEq, Option.some.injEq]
    constructor
    · rintro rfl; rw [Cleap.Tests.N.L.toVal_ofVal]
    · rintro rfl; rw [Cleap.Tests.N.L.ofVal_toVal]

/-- The pair of two number holes means the pair of their decodings. -/
theorem mk2_semA (σ : Valuation) (i j : ID) (x y : N) :
    BranchTerm.semA σ (Prod.L.mk (NonDet.hole i : Cleap.Tests.N.L) (NonDet.hole j : Cleap.Tests.N.L)) =
      .value (x, y) ↔ KicsLean.N.L.decode (σ i) = some (Cleap.Tests.N.L.toVal x) ∧
        KicsLean.N.L.decode (σ j) = some (Cleap.Tests.N.L.toVal y) := by
  rw [← nhole_value, ← nhole_value]
  show Sem.seq2 Prod.mk (BranchTerm.semA σ (NonDet.hole i : Cleap.Tests.N.L))
    (BranchTerm.semA σ (NonDet.hole j : Cleap.Tests.N.L)) = _ ↔ _
  cases BranchTerm.semA σ (NonDet.hole i : Cleap.Tests.N.L) <;>
    cases BranchTerm.semA σ (NonDet.hole j : Cleap.Tests.N.L) <;>
    simp [Sem.seq2, Sem.map]

theorem toVal_inj {x y : N} (h : Cleap.Tests.N.L.toVal x = Cleap.Tests.N.L.toVal y) : x = y := by
  rw [← Cleap.Tests.N.L.ofVal_toVal x, h, Cleap.Tests.N.L.ofVal_toVal]

/-- The alias holds exactly when the two fields' terms are equal. -/
theorem bind6_holds (σ : Valuation) :
    (Constraint.bind bind6).holds σ = true ↔ σ (.arg 0 p0) = σ (.arg 1 p0) := by
  simp [Constraint.holds, bind6, Decision.holds, satB]

/-- **M6's joint meaning**: the pairs `(k, k)` with the pair decided, `p.0 ≥ 1`, and the two
fields equal. -/
theorem m6_semA (σ : Valuation) (n : Nat) (b : N × N) :
    BranchTerm.semA σ (m6.L n Supply.root) = .value b ↔
      n ≠ 0 ∧ choose σ p0 [2] = some 0 ∧ qaAtom.truth σ = true ∧ σ (.arg 0 p0) = σ (.arg 1 p0) ∧
        KicsLean.N.L.decode (σ (.arg 0 p0)) = some (Cleap.Tests.N.L.toVal b.1) ∧ b.1 = b.2 := by
  cases n with
  | zero =>
    rw [m6_L0, narrow_semA]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and]
    intro _ h
    cases h
  | succ n =>
    rw [m6_L, narrow_semA]
    have e : BranchTerm.semA σ (k6 (.mk (NonDet.hole (.arg 0 p0)) (NonDet.hole (.arg 1 p0)))) =
        if qaAtom.truth σ = true then (if (Constraint.bind bind6).holds σ = true then
          BranchTerm.semA σ (Prod.L.mk (NonDet.hole (.arg 0 p0) : Cleap.Tests.N.L)
            (NonDet.hole (.arg 1 p0) : Cleap.Tests.N.L)) else .fail) else .fail := rfl
    rw [e]
    obtain ⟨b₁, b₂⟩ := b
    by_cases ht : qaAtom.truth σ = true
    · by_cases ha : (Constraint.bind bind6).holds σ = true
      · rw [if_pos ht, if_pos ha, mk2_semA]
        have he := (bind6_holds σ).mp ha
        constructor
        · rintro ⟨hc, h₁, h₂⟩
          rw [← he, h₁] at h₂
          exact ⟨Nat.add_one_ne_zero n, hc, ht, he, h₁, toVal_inj (Option.some.inj h₂)⟩
        · rintro ⟨-, hc, -, -, h₁, h₂⟩
          exact ⟨hc, h₁, by rw [← he, h₁]; exact congrArg _ (congrArg _ h₂)⟩
      · rw [if_pos ht, if_neg ha]
        constructor
        · rintro ⟨-, h⟩; cases h
        · rintro ⟨-, -, -, he, -⟩; exact absurd ((bind6_holds σ).mpr he) ha
    · rw [if_neg ht]
      constructor
      · rintro ⟨-, h⟩; cases h
      · rintro ⟨-, -, h, -⟩; exact absurd h ht

/-! ## M6, the pairing -/

theorem choose_σkj (k j : Nat) : choose (σkj k j) p0 [2] = some 0 := rfl

theorem σkj_field0 (k j : Nat) : σkj k j (.arg 0 p0) = gn k := rfl
theorem σkj_field1 (k j : Nat) : σkj k j (.arg 1 p0) = gn j := rfl

/-- The only data root of M6's context is the pair. -/
theorem m6_ctx_data {p : List Nat} {s : TypeCode} (h : m6.ctx p = some (.data s)) :
    p = [0] ∧ s = .prod .nat .nat := by
  have hp : p = p.reverse.reverse := (List.reverse_reverse p).symm
  simp only [m6.ctx] at h
  generalize p.reverse = q at h hp
  subst hp
  match q, h with
  | [0], h => cases h; exact ⟨rfl, rfl⟩
  | [], h => cases h
  | 0 :: _ :: _, h => cases h
  | (_ + 1) :: _, h => cases h

/-- A valuation that gives the pair root a pair of numbers is well-typed in a context whose only
data root is the pair. -/
theorem σkj_wellTyped {S : TypingCtx}
    (hS : ∀ {p : List Nat} {s : TypeCode}, S p = some (.data s) → p = [0] ∧ s = .prod .nat .nat)
    (k j : Nat) : WellTypedValuation S (σkj k j) :=
  wellTyped_ofRootsT fun p s h => by
    obtain ⟨rfl, rfl⟩ := hS h
    simp only [if_pos, matchesTypeCode, Bool.and_eq_true]
    exact ⟨AtomPaired.matchesTypeCode_gn k, AtomPaired.matchesTypeCode_gn j⟩

/-- **M6's joint answers**: the diagonal `(k, k)`, `k ≥ 1`. -/
theorem m6_answersA (b : N × N) : answersA m6.ctx m6.L b ↔
    1 ≤ Cleap.Tests.N.L.toVal b.1 ∧ b.1 = b.2 := by
  constructor
  · rintro ⟨n, σ, -, -, h⟩
    obtain ⟨-, -, ht, -, hd, he⟩ := (m6_semA σ n b).mp h
    obtain ⟨k, hk, h1⟩ := (qaAtom_truth σ).mp ht
    rw [hk, Option.some.injEq] at hd
    exact ⟨hd ▸ h1, he⟩
  · rintro ⟨h1, he⟩
    obtain ⟨b₁, b₂⟩ := b
    simp only at h1 he
    subst he
    refine ⟨1, σkj (Cleap.Tests.N.L.toVal b₁) (Cleap.Tests.N.L.toVal b₁),
      Valuation.ofRoots_coherent _, σkj_wellTyped m6_ctx_data _ _, ?_⟩
    refine (m6_semA _ 1 _).mpr ⟨Nat.add_one_ne_zero 0, choose_σkj _ _,
      (qaAtom_truth _).mpr ⟨_, decode_gn _, h1⟩, rfl, decode_gn _, rfl⟩

/-- **M6's joint source theorem** (by hand, as `qa`'s until P11.6; listed as a gap). -/
theorem m6_sourceA : SourceLevelA m6.ctx (source% m6) Faithful.enc m6.L := by
  intro b
  rw [m6_obs, m6_answersA, enc_N]
  constructor
  · rintro ⟨n, hn, h⟩
    simp only [Val.pair.injEq] at h
    have e₁ := Cleap.Source.Val.ofNat_injective h.1
    have e₂ := Cleap.Source.Val.ofNat_injective h.2
    exact ⟨e₁ ▸ hn, toVal_inj (e₁.trans e₂.symm)⟩
  · rintro ⟨h1, he⟩
    exact ⟨_, h1, by rw [he]⟩

/-! ## M6, key consistency and legality (by hand: the generator's match-site walks for keys and
legality have no pair scrutinee; listed as a gap) -/

/-- Every atom M6 posts on any σ-path is `p.0 ≥ 1`. -/
theorem m6_posts (σ : Valuation) (n : Nat) :
    ∀ e ∈ DemandBound.posts (β := N × N) σ (m6.L n Supply.root), e.2 = qaAtom := by
  intro e he
  cases n with
  | zero =>
    rw [m6_L0] at he
    change e ∈ Cleap.Std.ProdDemand.posts σ (Prod.L.choice p0 [2] _) at he
    simp only [Cleap.Std.ProdDemand.posts] at he
    split at he
    · rename_i k _
      match k, he with
      | 0, he => simp [Cleap.Std.ProdDemand.posts] at he
      | _ + 1, he => simp [Cleap.Std.ProdDemand.posts] at he
    · simp at he
  | succ n =>
    rw [m6_L] at he
    change e ∈ Cleap.Std.ProdDemand.posts σ (Prod.L.choice p0 [2] _) at he
    simp only [Cleap.Std.ProdDemand.posts] at he
    split at he
    · rename_i k _
      match k, he with
      | 0, he =>
        change e ∈ (Prod.L.guard (.prog [1]) (.atom qaAtom) _ |> Cleap.Std.ProdDemand.posts σ) at he
        simp only [Cleap.Std.ProdDemand.posts, List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · split at he
          · change e ∈ DemandBound.posts (β := N) σ (NonDet.hole (.arg 0 p0) : Cleap.Tests.N.L) ++
              DemandBound.posts (β := N) σ (NonDet.hole (.arg 1 p0) : Cleap.Tests.N.L) at he
            rw [show DemandBound.posts (β := N) σ (NonDet.hole (.arg 0 p0) : Cleap.Tests.N.L) = []
              from rfl, show DemandBound.posts (β := N) σ (NonDet.hole (.arg 1 p0) :
                Cleap.Tests.N.L) = [] from rfl] at he
            cases he
          · cases he
      | _ + 1, he => simp [Cleap.Std.ProdDemand.posts] at he
    · simp at he

/-- **M6's key consistency**, at every fuel and valuation. -/
theorem m6_keyCons (n : Nat) (σ : Valuation) : KeyCons (β := N × N) σ (m6.L n Supply.root) :=
  fun _ _ _ h h' => (m6_posts σ n _ h).trans (m6_posts σ n _ h').symm

theorem inScope_field (t : Nat) (ht : t < 2) : InScope [(p0, 2)] (.arg t p0) :=
  ⟨trivial, 2, List.mem_cons_self, ht⟩

/-- **M6's legality**, at every fuel. -/
theorem m6_legal (n : Nat) : LegalS m6.ctx [] (m6.L n Supply.root) := by
  cases n with
  | zero =>
    rw [m6_L0]
    refine Prod.L.LG.choice trivial fun k a h => ?_
    match k, h with
    | 0, h => cases h; exact Prod.L.LG.cut
  | succ n =>
    rw [m6_L]
    refine Prod.L.LG.choice trivial fun k a h => ?_
    match k, h with
    | 0, h =>
      cases h
      refine Prod.L.LG.guard ⟨fun x hx => ?_⟩ (Prod.L.LG.bind (Prod.L.LG.mk ?_ ?_))
      · simp only [qaAtom, LinAtom.refs, List.map, List.mem_singleton] at hx
        subst hx
        exact ⟨.inl (inScope_field 0 (by decide)), rfl⟩
      · exact Cleap.Tests.N.L.hole_lg (inScope_field 0 (by decide)) rfl
      · exact Cleap.Tests.N.L.hole_lg (inScope_field 1 (by decide)) rfl

/-! ## M6, the claims (G5) -/

attribute [logic_capability m6 source] m6_sourceA

@[logic_capability m6 certified]
theorem m6_certified : Certified m6.ctx m6.L := Certified.of_good_typed m6.good m6.typed

@[logic_capability m6 sound]
theorem m6_sound : SourceSound m6.ctx (source% m6) scalarView m6.L :=
  SourceSound.of_sourceLevelA m6.good m6.typed m6_sourceA

@[logic_capability m6 covered]
theorem m6_covered : Covered m6.ctx defaultSchedule (source% m6) scalarView m6.L :=
  Covered.of_sourceLevelA defaultSchedule defaultSchedule_resource defaultSchedule_leaf m6.R
    m6.good m6.typed m6_keyCons m6_legal m6.bbranching m6_sourceA

/-- **G5, M6's coverage of the diagonal**: every `(k, k)` with `k ≥ 1` is covered at the default
schedule. -/
theorem m6_covers_diag (k : Nat) (hk : 1 ≤ k) :
    CoversObs m6.ctx defaultSchedule m6.L scalarView (.pair (Val.ofNat k) (Val.ofNat k)) :=
  m6_covered _ ((m6_obs _).mpr ⟨k, hk, rfl⟩)

/-- **G5, M6's source soundness excludes the rest**: no candidate of any round of any schedule
represents, under any valuation that holds for its branch, a pair off the diagonal or `(0, 0)`. -/
theorem m6_excludes (a b : Nat) (h : a ≠ b ∨ a = 0) {slice : Nat} {sch : ISchedule} {j : Nat}
    {c : Candidate (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)}
    (hc : c ∈ (roundI m6.ctx slice sch m6.L j).candidates) {σ : Valuation} {v : N × N}
    (hH : c.answer.branch.Holds m6.ctx σ) (hI : Instance σ c.answer.value v)
    (hv : (Faithful.enc v : Val (.pair .nat .nat)) = .pair (Val.ofNat a) (Val.ofNat b)) : False := by
  have ho := m6_sound slice sch j c hc σ v _ hH hI (by rw [scalarView, hv])
  obtain ⟨n, hn, e⟩ := (m6_obs _).mp ho
  simp only [Val.pair.injEq] at e
  have e₁ := Cleap.Source.Val.ofNat_injective e.1
  have e₂ := Cleap.Source.Val.ofNat_injective e.2
  omega

/-! ## M7: a second post through the alias (G6) -/

/-- **G6, M7's witness**: rounds 0 to 2 of the default schedule have no candidate and are not
exhaustive; round 3 has one candidate. Its decisions are the alias of the two fields and the pair
opened at the post (step S9); its two atoms have the keys `_3` and `_1`, distinct (no key clashes
with itself); their raw columns are the two fields, but the canonical store has **one** column,
the alias's representative `.arg 1 p0`; and the witness's model gives the two raw entries the
same value, `[2, 2]`. -/
theorem m7_rounds : (List.range 4).map (fun j =>
    let r := roundI m7.ctx 0 defaultSchedule m7.L j
    (r.candidates.length, r.exhaustive)) = [(0, false), (0, false), (0, false), (1, true)] := by
  decide +kernel

/-- The candidates of M7's round 3. -/
abbrev m7c : List (Candidate (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)) :=
  (roundI m7.ctx 0 defaultSchedule m7.L 3).candidates

theorem m7_decisions : m7c.map (·.answer.branch.map) =
    [[(.arg 0 p0, .alias (.arg 1 p0)), (p0, .ctor 0 2)]] := by
  decide +kernel

theorem m7_keys : m7c.map (fun c => c.answer.branch.log.map (·.1)) = [[.prog [3], .prog [1]]] := by
  decide +kernel

theorem m7_columns : m7c.map (fun c => (c.answer.branch.log.cols, c.answer.branch.clog.cols)) =
    [([.arg 1 p0, .arg 0 p0], [.arg 1 p0])] := by
  decide +kernel

theorem m7_witness : m7c.map (fun c => match c.label with
    | .witnessed m => some m | .unresolved => none) = [some [2, 2]] := by
  decide +kernel

/-! ## M8: the contradiction (G7, I4) -/

/-- The atom `p.1 ≤ 0`, posted on the second field. -/
def a8 : LinAtom := ⟨[(.arg 1 p0, 1)], 0, .le⟩

/-- M8's continuation on the opened pair. -/
def k8 : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L → Prod.L Cleap.Tests.N.L Cleap.Tests.N.L
  | .mk x y => .guard (.prog [1]) (.atom qaAtom)
      (.guard (.prog [2]) (.bind bind6) (.guard (.prog [3]) (.atom a8) (.mk x y)))
  | _ => .fail

theorem m8_L (n : Nat) : m8.L (n + 1) Supply.root = Prod.L.narrow p0 k8 := by
  cases n <;> rfl

theorem m8_L0 : m8.L 0 Supply.root =
    @Prod.L.narrow Cleap.Tests.N.L Cleap.Tests.N.L _ _ (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) _ p0
      (fun _ => NonDet.cut) := rfl

theorem a8_truth {σ : Valuation} (h : a8.truth σ = true) :
    KicsLean.N.L.decode (σ (.arg 1 p0)) = some 0 := by
  simp only [LinAtom.truth, LinAtom.truthR, a8, LinAtom.sumRead] at h
  cases hd : KicsLean.N.L.decode (σ (.arg 1 p0)) with
  | none => rw [hd] at h; simp at h
  | some k =>
    rw [hd] at h
    simp only [LinAtom.relHolds, decide_eq_true_eq] at h
    exact congrArg some (by omega)

/-- **M8's joint meaning is empty**: under no valuation, at no fuel, does the program mean a
value. -/
theorem m8_noValue (σ : Valuation) (n : Nat) (b : N × N) :
    BranchTerm.semA σ (m8.L n Supply.root) ≠ .value b := by
  intro h
  cases n with
  | zero =>
    rw [m8_L0, narrow_semA] at h
    cases h.2
  | succ n =>
    rw [m8_L, narrow_semA] at h
    have e : BranchTerm.semA σ (k8 (.mk (NonDet.hole (.arg 0 p0)) (NonDet.hole (.arg 1 p0)))) =
        if qaAtom.truth σ = true then (if (Constraint.bind bind6).holds σ = true then
          (if a8.truth σ = true then
            BranchTerm.semA σ (Prod.L.mk (NonDet.hole (.arg 0 p0) : Cleap.Tests.N.L)
              (NonDet.hole (.arg 1 p0) : Cleap.Tests.N.L)) else .fail) else .fail) else .fail := rfl
    have h2 := h.2
    rw [e] at h2
    by_cases ht : qaAtom.truth σ = true
    · by_cases ha : (Constraint.bind bind6).holds σ = true
      · by_cases h8 : a8.truth σ = true
        · obtain ⟨k, hk, h1⟩ := (qaAtom_truth σ).mp ht
          have he := (bind6_holds σ).mp ha
          have h0 := a8_truth h8
          rw [← he, hk] at h0
          cases Option.some.inj h0
          exact absurd h1 (by decide)
        · rw [if_pos ht, if_pos ha, if_neg h8] at h2; cases h2
      · rw [if_pos ht, if_neg ha] at h2; cases h2
    · rw [if_neg ht] at h2; cases h2

/-- **G7, the second statement: M8's source soundness**, so nothing spurious is represented: no
candidate of any round of any schedule represents anything. A plain theorem, not registered: no
coverage is registered for M8 as evidence. -/
theorem m8_sound : SourceSound m8.ctx (source% m8) scalarView m8.L :=
  SourceSound.of_semA m8.good m8.typed fun n σ b _ _ _ h _ => absurd h (m8_noValue σ n b)

/-- **G7, the third statement**: no candidate of any round is witnessed, at the default schedule
(and at every other), at every fee slice. -/
theorem m8_none_witnessed {slice : Nat} {sch : ISchedule} {j : Nat}
    {c : Candidate (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)}
    (hc : c ∈ (roundI m8.ctx slice sch m8.L j).candidates) (m : List Int) :
    c.label ≠ .witnessed m := by
  intro hl
  obtain ⟨σ, v, hH, hI⟩ := searchP_witnessed _ (m8.good _) (m8.typed _) hc hl
  exact m8_noValue σ _ v (searchP_sound _ (m8.good _) (m8.typed _) hc hH hI)

/-- **G7, cut against exhaustive, at the default schedule**: rounds 0 to 2 have no candidate but
are cut by the node budget, so they are not exhaustive and prove no absence; rounds 3 and 4 have
no candidate and are exhaustive. -/
theorem m8_rounds : (List.range 5).map (fun j =>
    let r := roundI m8.ctx 0 defaultSchedule m8.L j
    (r.candidates.length, r.flags.budgetCut, r.exhaustive)) =
    [(0, true, false), (0, true, false), (0, true, false), (0, false, true), (0, false, true)] := by
  decide +kernel

/-- **I4, a schedule with too few nodes**: the default schedule without nodes. At the rounds where
the default schedule is exhaustive, this one has no candidate either, but each round is reported
cut by the node budget and is not exhaustive: no absence is claimed. -/
theorem i4_starved : [3, 4].map (fun j =>
    let r := roundI m8.ctx 0 (ISchedule.noNodes defaultSchedule) m8.L j
    (r.candidates.length, r.flags.budgetCut, r.exhaustive)) =
    [(0, true, false), (0, true, false)] := by
  decide +kernel

/-! Axioms of the main statements: only `propext` and `Quot.sound`. -/

/-- info: 'Cleap.Bridge.P11Alias.m6_sourceA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m6_sourceA

/-- info: 'Cleap.Bridge.P11Alias.m6_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m6_covered

/-- info: 'Cleap.Bridge.P11Alias.m6_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m6_sound

/-- info: 'Cleap.Bridge.P11Alias.m6_covers_diag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m6_covers_diag

/-- info: 'Cleap.Bridge.P11Alias.m6_excludes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m6_excludes

/-- info: 'Cleap.Bridge.P11Alias.m7_columns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m7_columns

/-- info: 'Cleap.Bridge.P11Alias.m7_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m7_witness

/-- info: 'Cleap.Bridge.P11Alias.m8_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m8_empty

/-- info: 'Cleap.Bridge.P11Alias.m8_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m8_sound

/-- info: 'Cleap.Bridge.P11Alias.m8_none_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m8_none_witnessed

/-- info: 'Cleap.Bridge.P11Alias.m8_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m8_rounds

/-- info: 'Cleap.Bridge.P11Alias.i4_starved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i4_starved

end Cleap.Bridge.P11Alias
