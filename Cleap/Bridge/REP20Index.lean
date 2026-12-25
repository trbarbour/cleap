import Cleap.Bridge.REP11Four
library_module bridge

/-!
# Cleap.Bridge.REP20Index: what the common index of four observations enforces (step REP20)

doc/TASK-LEAN-AFTER-526.md, REP20; doc/DESIGN.md D24, D33, Q22. `Queries e n` (step REP11) holds four generated
queries, each with a proof that it follows its own test of **one** term `e`. May one of the four come from another
source? Three things are kept apart here:

* **What the index says of a query**: `Follows`, so what is seen of it **by identities**, and nothing more.
  `Follows.iff_ids`: a query of `e` is one of `e'` if and only if the two translations are seen the same by
  identities. `Queries.exchange_iff` is that for each of the four. The labels, the declaration and the source it was
  generated from aren't in it.
* **What a client is told**: agreement of outcomes, by places. `Follows.table_iff` says exactly which tables of places
  are right for a query: those that name the place of every identity that it **asks for**. A wrong one shows at a wait,
  and also at an end (`Follows.table_ends_iff`). A relabelling of the source goes with the same relabelling of the
  table (`Follows.relabel`, `Origins.relabel`, `relabel_agree`).
* **What a mixture can't do.** Any bundle for `e` serves as well as any other (`Queries.any_same`), so a mixture that
  has all four proofs is harmless. And all terms of one query have one value for each way to decide the choices
  (`Follows.value_eq`), so queries of two sources without that have **no** common term (`common_values`).
-/

namespace Cleap.Trace.See

open KicsLean
open Cleap.Trace.Obs

/-! ## The translation follows its own term -/

/-- How the values of the reference translation are written and read. -/
def refOutputs (a : Ty) : Outputs (L a) a := ⟨emb a, GroundRead.read, read_emb a⟩

theorem follows_self {a : Ty} (e : Tm [] a) (n : Nat) : Follows (refOutputs a) (target e n) e n := fun d D hD => by
  obtain ⟨hT, hw⟩ := levels_whole (target_not_bad e n) d hD
  rcases whole_tells hT.noAlias (target e n) with hb | ⟨v, hv, _⟩ | ⟨i, hi, _⟩
  · exact (target_not_bad e n _ ((hw []).trans (hb []))).elim
  · rw [hv]; exact .value ⟨v, rfl, rfl⟩
  · rw [hi]; exact .need i _

/-! ## The index is what is seen by identities -/

section Ids

variable {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e e' : Tm [] a} {n n' : Nat}

/-- **Two terms ask alike**: their translations are seen the same **by identities**, at the levels `n` and `n'`. -/
def SameIds (e : Tm [] a) (n : Nat) (e' : Tm [] a) (n' : Nat) : Prop :=
  SeesSame (refOutputs a) (id : ID → ID) (target e n) (refOutputs a) id (target e' n')

/-- From maps that are seen alike by identities, the two searches go on together. -/
theorem Follows.reach (h : Follows o t e n) (hs : SeesSame o (id : ID → ID) t (refOutputs a) id (target e' n')) :
    ∀ (d : Nat) {D : DecisionMap}, D ∈ levels t d → D ∈ levels (target e' n') d ∧
      ∀ ks, see o (id : ID → ID) t ks D = see (refOutputs a) id (target e' n') ks D
  | 0, D, hD => by cases List.mem_singleton.mp hD; exact ⟨root_mem _, hs⟩
  | d + 1, E, hE => by
    obtain ⟨D, hD, hE⟩ := List.mem_flatMap.mp hE
    obtain ⟨hD', hk⟩ := Follows.reach h hs d hD
    unfold kids at hE
    rcases Follows.probe_cases h hD with ⟨v, x, hx, _⟩ | ⟨i, hi, _⟩
    · rw [hx] at hE; exact (List.not_mem_nil hE).elim
    · rw [hi] at hE
      have h₀ := hk []
      rw [see_nil hi] at h₀
      rcases Follows.probe_cases (follows_self e' n') hD' with ⟨v, x, hx, _⟩ | ⟨j, hj, _⟩
      · rw [see_value hx] at h₀; cases h₀
      rw [see_nil hj] at h₀
      cases Seen.need.inj h₀
      have key : ∀ k, (i, dec k) :: D ∈ levels (target e' n') (d + 1) ∧
          ∀ ks, see o (id : ID → ID) t ks ((i, dec k) :: D) =
            see (refOutputs a) id (target e' n') ks ((i, dec k) :: D) :=
        fun k => ⟨mem_child hD' hj k, fun ks => by rw [← see_cons hi, ← see_cons hj]; exact hk (k :: ks)⟩
      rcases List.mem_cons.mp hE with rfl | hE
      · exact key false
      · cases List.mem_singleton.mp hE; exact key true

/-- **What the index enforces, exactly.** A query that follows `e` follows `e'` too if and only if the query is seen,
by identities, as the translation of `e'`. -/
theorem Follows.iff_sees (h : Follows o t e n) :
    Follows o t e' n' ↔ SeesSame o (id : ID → ID) t (refOutputs a) id (target e' n') := by
  constructor
  · exact fun h' ks => (Follows.see_whole h' id ks (root_mem t)).trans
      (Follows.see_whole (follows_self e' n') id ks (root_mem _)).symm
  · intro hs d D hD
    obtain ⟨hD', hk⟩ := Follows.reach h hs d hD
    have h₀ := hk []
    have hp := h d D hD
    obtain ⟨hT, _⟩ := levels_whole (target_not_bad e n) d (StepsWith.levels h d ▸ hD)
    rcases Follows.probe_cases (follows_self e' n') hD' with ⟨v, y, hy, hv, _⟩ | ⟨j, hj, _⟩
    · obtain ⟨_, _, w, _, rfl⟩ := (follows_self e' n' d D hD').to_value hy
      rcases Follows.probe_cases h hD with ⟨u, x', hx, hu, _⟩ | ⟨i, hi, _⟩
      · rw [see_value hx, see_value hy] at h₀
        have hr := (Seen.ok.inj h₀).1
        rw [hx] at hp
        obtain ⟨_, _, w', hw', _⟩ := hp.of_value rfl
        rw [hx, hy]
        rw [hw', o.read_lit] at hr
        have : some w' = some w := hr.trans (read_emb a w)
        cases this
        exact .value ⟨w, hw', rfl⟩
      · rw [see_nil hi, see_value hy] at h₀; cases h₀
    · rcases Follows.probe_cases h hD with ⟨u, x', hx, hu, _⟩ | ⟨i, hi, _⟩
      · rw [see_value hx, see_nil hj] at h₀; cases h₀
      · rw [see_nil hi, see_nil hj] at h₀
        have hij : i = j := Seen.need.inj h₀
        rw [hi, hj, hij]
        exact .need j _

/-- **The same between the two terms.** Nothing of the query is left: which terms may stand in for `e` depends on `e`
alone. -/
theorem Follows.iff_ids (h : Follows o t e n) : Follows o t e' n' ↔ SameIds e n e' n' := by
  have h₀ := (Follows.iff_sees h).mp h
  exact (Follows.iff_sees h).trans
    ⟨fun hs ks => (h₀ ks).symm.trans (hs ks), fun hs ks => (h₀ ks).trans (hs ks)⟩

/-- **What a mixture needs to be about both sources**: one table with the places of both. Without it, one query may
follow two terms that disagree (`exchange`, step REP11). -/
theorem Follows.both_agree {P : ID → Option Nat} (h : Follows o t e n) (h' : Follows o t e' n') (hP : Origins P e)
    (hP' : Origins P e') : Agree e e' := (sees_iff_agree h h' hP hP').mp fun _ => rfl

end Ids

/-! ## Four queries with one index -/

section Four

variable {e e' : Tm [] TwoBits} {n n' : Nat}

/-- **When a query of one bundle may stand in another**, test by test. -/
theorem Queries.exchange_iff (q : Queries e n) :
    (Follows (Own.outputs TwoBits) (q.whole n Supply.root) e' n' ↔ SameIds e n e' n') ∧
    (Follows (Own.outputs .bit) (q.first n Supply.root) (.fst e') n' ↔ SameIds (.fst e) n (.fst e') n') ∧
    (Follows (Own.outputs .bit) (q.second n Supply.root) (.snd e') n' ↔ SameIds (.snd e) n (.snd e') n') ∧
    (Follows (Own.outputs TwoBits) (q.reverse n Supply.root) (.letS e' backward) n' ↔
      SameIds (.letS e backward) n (.letS e' backward) n') :=
  ⟨Follows.iff_ids q.whole_follows, Follows.iff_ids q.first_follows, Follows.iff_ids q.second_follows,
    Follows.iff_ids q.reverse_follows⟩

/-- **Any bundle for `e` serves as well as any other**, a mixture included, at any level and with any right table: the
four are seen the same. So the mixture isn't a danger to a claim about `e`; it is no evidence about another source. -/
theorem Queries.any_same (q : Queries e n) (q' : Queries e n') {P P' : ID → Option Nat} (hP : Origins P e)
    (hP' : Origins P' e) : q.Same P q' P' :=
  (q.same_iff q' hP hP').mpr ⟨.refl _, .refl _, .refl _, .refl _⟩

end Four

/-! ## One value for each way to decide -/

/-- The value of a closed term when `σ` decides its choices. -/
def valueAt {a : Ty} (σ : Oracle) (e : Tm [] a) : Val a := e.fixed σ .nil Supply.root 0

/-- The map at which a reading ends is made of choices between two alternatives. -/
theorem whole_twoMap {a : Ty} (e : Tm [] a) (n : Nat) {v : Val a} {D : DecisionMap} {ks ks' : List Bool}
    (hw : whole a (target e n) [] ks = .ok v D ks') : TwoMap D := by
  have key : ∀ (ks : List Bool) {d : Nat} {E : DecisionMap}, E ∈ levels (target e n) d →
      whole a (target e n) E ks = .ok v D ks' → TwoMap D := by
    intro ks
    induction ks with
    | nil =>
      intro d E hE hw
      rcases Follows.probe_cases (follows_self e n) hE with ⟨u, x, _, _, hk⟩ | ⟨i, _, h₀, _⟩
      · rw [hk] at hw; cases hw; exact (levels_whole (target_not_bad e n) d hE).1
      · rw [h₀] at hw; cases hw
    | cons k ks ih =>
      intro d E hE hw
      rcases Follows.probe_cases (follows_self e n) hE with ⟨u, x, _, _, hk⟩ | ⟨i, hi, _, h₁⟩
      · rw [hk] at hw; cases hw; exact (levels_whole (target_not_bad e n) d hE).1
      · rw [h₁] at hw; exact ih (mem_child hE hi k) hw
  exact key ks (root_mem _) hw

/-- The log by identities loses nothing of such a map. -/
theorem viewBy_id_inj : ∀ {D D' : DecisionMap}, TwoMap D → TwoMap D' →
    D.map (viewBy (id : ID → ID)) = D'.map (viewBy id) → D = D'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => nomatch e
  | _ :: _, [], _, _, e => nomatch e
  | d :: D, d' :: D', h, h', e => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj e
    obtain ⟨k, hk⟩ := h d List.mem_cons_self
    obtain ⟨k', hk'⟩ := h' d' List.mem_cons_self
    have ha : altOf d.2 = altOf d'.2 := congrArg Prod.snd h₁
    rw [hk, hk', altOf_dec, altOf_dec] at ha
    have hi : d.1 = d'.1 := congrArg (fun p : ID × Bool => p.1) h₁
    rw [viewBy_id_inj (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => h' x (List.mem_cons_of_mem _ hx)) h₂,
      show d = d' from Prod.ext hi (by rw [hk, hk', ha])]

/-- **One query, one value for each way to decide.** All terms that a query follows have the same value whenever their
choices are decided alike, at any levels and with any labels. -/
theorem Follows.value_eq {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e e' : Tm [] a} {n n' : Nat}
    (h : Follows o t e n) (h' : Follows o t e' n') (σ : Oracle) : valueAt σ e = valueAt σ e' := by
  obtain ⟨ks, v, D, hr, hσ⟩ := whole_reaches (σ := σ) (target e n) [] (fun _ _ hi => nomatch hi) (target_not_bad e n)
  have hw := hr []
  rw [List.append_nil] at hw
  have hs := (Follows.see_whole h id ks (root_mem t)).symm.trans (Follows.see_whole h' id ks (root_mem t))
  rw [hw] at hs
  cases hw' : whole a (target e' n') [] ks with
  | need i => rw [hw'] at hs; cases hs
  | bad => rw [hw'] at hs; cases hs
  | ok v' D' r =>
    rw [hw'] at hs
    obtain ⟨hv, hl, _⟩ := Seen.ok.inj hs
    cases Option.some.inj hv
    cases viewBy_id_inj (whole_twoMap e n hw) (whole_twoMap e' n' hw') (List.reverse_inj.mp hl)
    have h₁ := ((whole_val hw).2 hσ).symm.trans (tr_val (σ := σ) n e .nil Supply.root 0)
    have h₂ := ((whole_val hw').2 hσ).symm.trans (tr_val (σ := σ) n' e' .nil Supply.root 0)
    exact (Option.some.inj h₁).symm.trans (Option.some.inj h₂)

/-- **What a mixture must have in common.** If the whole pair of one source and the reverse test of another have a
common term, whatever term it is, then the two sources have the same value for each way to decide the choices. -/
theorem common_values {t t' : Own.L TwoBits} {e₁ e₂ : Tm [] TwoBits} {n₁ n₂ : Nat}
    (h₁ : Follows (Own.outputs TwoBits) t e₁ n₁) (h₂ : Follows (Own.outputs TwoBits) t' (.letS e₂ backward) n₂)
    (h : ∃ (e : Tm [] TwoBits) (n n' : Nat), Follows (Own.outputs TwoBits) t e n ∧
      Follows (Own.outputs TwoBits) t' (.letS e backward) n') (σ : Oracle) : valueAt σ e₁ = valueAt σ e₂ := by
  obtain ⟨e, n, n', hw, hr⟩ := h
  have hv := Follows.value_eq h₁ hw σ
  have hv' : ((valueAt σ e₂).2, (valueAt σ e₂).1) = ((valueAt σ e).2, (valueAt σ e).1) := Follows.value_eq h₂ hr σ
  exact hv.trans (Prod.ext (congrArg Prod.snd hv').symm (congrArg Prod.fst hv').symm)

/-- **The same for a projection**: it has the value of the bundle's term in that field. -/
theorem Queries.projection_values {e e' : Tm [] TwoBits} {n n' : Nat} (q : Queries e n) (σ : Oracle) :
    (Follows (Own.outputs .bit) (q.first n Supply.root) (.fst e') n' → (valueAt σ e).1 = (valueAt σ e').1) ∧
    (Follows (Own.outputs .bit) (q.second n Supply.root) (.snd e') n' → (valueAt σ e).2 = (valueAt σ e').2) :=
  ⟨fun h => Follows.value_eq q.first_follows h σ, fun h => Follows.value_eq q.second_follows h σ⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.See.Queries.exchange_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Queries.exchange_iff
/-- info: 'Cleap.Trace.See.common_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms common_values

end Cleap.Trace.See
