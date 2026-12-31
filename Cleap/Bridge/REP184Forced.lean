import Cleap.Bridge.REP126Quiet

/-!
# Cleap.Bridge.REP184Forced: tails that each table has (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. Step REP126 searches for tables
with some given tails and without the absent ones, by a certificate, and leaves most demands of the absent tails open.
It says that there is no table.

* `forced`: the same search, but a state may also end because it has all of some tails `U`. A certificate may be about
  some of the starts only, so that no single check takes the kernel long.
* **`forced_sound`**: if there are certificates for all starts, each table with the given tails has all of `U`. Without
  `U` there is no such table.
* `whole`, `thirds`: the usual choices of starts, for one certificate or for three.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Quiet

open Absent (Word same same_iff)
open Reuse (Setup)
open Missing (start)
open Pairs (puts puts_sound contexts contexts_sound Part in_words)

/-- For each start a certificate, which may end states because they have all of `U`. -/
def ends (Z : Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (gone : List Word)
    (U : Option (List Word)) :
    List (List Word) → List (List Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | C :: Cs, c :: cs =>
      (match walk Z (quiet Z gone C) r c [Nat.lor (start (Z.look t) C)
          (owns Z gone)] U.toList with | some [] => true | _ => false) &&
        ends Z t r gone U Cs cs

/-- Some of the starts, and a certificate for each. -/
structure Share where
  pick : List (List Word) → List (List Word)
  certs : List (List Nat)

/-- **Each table without the words `gone` that has the words `base` and `known` has all of `U`**, as far as the starts
of this share say. The words are chosen for the demands `ds`, each an absent word and a letter. -/
def forced (Z : Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) (base gone known : List Word)
    (U : Option (List Word))
    (ds : List (Word × Nat)) (p : Share) : Bool :=
  (ds.all (fun d => gone.any (same d.1) && Z.xs.any (Nat.beq d.2)) && U.toList.all fun u => u.all fun v => !gone.any
      (same v)) &&
    match puts Z.xs gone known base with
    | none => true
    | some G => ends Z t r gone U (p.pick (contexts Z.xs gone gone ds [G])) p.certs

/-- What such certificates say about a table. -/
def Has (ws : List Word) : Option (List Word) → Prop
  | none => False
  | some U => ∀ v ∈ U, v ∈ ws

/-- Every start has a share. -/
def Covers (ps : List Share) : Prop := ∀ l, ∀ C ∈ l, ∃ p ∈ ps, C ∈ p.pick l

/-- One certificate for all starts. -/
def whole (cs : List (List Nat)) : List Share := [⟨id, cs⟩]

/-- One for the first start, one for the second and one for the rest. -/
def thirds (a b c : List (List Nat)) : List Share := [⟨List.take 1, a⟩, ⟨fun l => (l.drop 1).take 1, b⟩,
    ⟨List.drop 2, c⟩]

theorem whole_covers (cs : List (List Nat)) : Covers (whole cs) := fun _ _ h => ⟨_, List.mem_singleton_self _, h⟩

theorem thirds_covers (a b c : List (List Nat)) : Covers (thirds a b c)
  | _ :: _, _, .head _ => ⟨_, .head _, .head _⟩
  | _ :: _ :: _, _, .tail _ (.head _) => ⟨_, .tail _ (.head _), .head _⟩
  | _ :: _ :: _, _, .tail _ (.tail _ h) => ⟨_, .tail _ (.tail _ (.head _)), h⟩

variable {Z : Setup} (G : Z.Good) {ws gone : List Word} (S : Lacks ws gone Z.xs) (hl : Z.xs.length ≤ Z.long)
  (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs)
include G S hl hg

theorem ends_sound {U : Option (List Word)} (hU : ∀ u ∈ U.toList, (∀ v ∈ u, v ∈ Z.words ∧ v ∉ gone) ∧ ¬ ∀ v ∈ u,
    v ∈ ws) {k : Nat} :
    ∀ {Cs : List (List Word)} {cs : List (List Nat)}, ends Z (Z.masks k) (Z.rows k) gone U Cs cs = true → ∀ C ∈ Cs,
        ¬ Part ws C
  | C :: Cs, c :: cs, h, D, hD => by
    obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hD with rfl | hD
    · intro P
      match e : walk Z (quiet Z gone D) (Z.rows k) c [Nat.lor (start (Z.look (Z.masks k)) D) (owns Z gone)] U.toList,
          h₂ with
      | some [], _ =>
        obtain ⟨_, h, _⟩ := walk_sound G S hl S.absent (ks := U.toList)
          (fun v _ => bits_own G hl (fun _ h => (List.mem_filter.mp h).1) hg v) hU e ⟨_, List.mem_cons_self, by
            rw [Missing.start_look G fun v hv => in_words G S hl (P.sub v hv)]
            exact fits_start G S hl S.absent hg (fun v hv => G.all v (hg v hv).1 (hg v hv).2
              (Nat.le_trans (length_le_of_nodup (hg v hv).1 (hg v hv).2) hl)) P fun g h m hm => quiet_or h hm⟩
        cases h
    · exact ends_sound hU h₃ D hD

/-- **What the certificates prove.** -/
theorem forced_sound {base known : List Word} {U : Option (List Word)} {ds : List (Word × Nat)} {ps : List Share}
    {k : Nat}
    (B : Part ws base) (K : ∀ v ∈ known, v ∈ ws) (hU : ∀ u ∈ U.toList, ∀ v ∈ u, v ∈ Z.words) (hp : Covers ps)
        (he : ps ≠ [])
    (h : ∀ p ∈ ps, forced Z (Z.masks k) (Z.rows k) base gone known U ds p = true) : Has ws U := by
  have key (no : ∀ u ∈ U.toList, ¬ ∀ v ∈ u, v ∈ ws) : False := by
    have hU' (p : Share) (hp : p ∈ ps) : ∀ u ∈ U.toList, (∀ v ∈ u, v ∈ Z.words ∧ v ∉ gone) ∧ ¬ ∀ v ∈ u, v ∈ ws :=
        fun u hu =>
      ⟨fun v hv => ⟨hU u hu v hv, fun a => by
        have := List.all_eq_true.mp (List.all_eq_true.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h p hp)).1).2 u hu) v hv
        rw [List.any_eq_true.mpr ⟨v, a, same_iff.mpr rfl⟩] at this
        cases this⟩, no u hu⟩
    obtain ⟨C, e, P⟩ := puts_sound S B K
    match ps, he with
    | p₀ :: ps, _ =>
    have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (h p₀ List.mem_cons_self)).1).1
    obtain ⟨D, hD, P'⟩ := contexts_sound S hg S.absent (ds := ds) (Gs := [C]) (fun d hd => by
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ d hd)
      obtain ⟨x, hx, a⟩ := List.any_eq_true.mp a
      obtain ⟨y, hy, b⟩ := List.any_eq_true.mp b
      exact ⟨same_iff.mp a ▸ hx, Nat.eq_of_beq_eq_true b ▸ hy⟩) ⟨C, List.mem_singleton_self _, P⟩
    obtain ⟨p, hp', hD⟩ := hp _ D hD
    have h₂ := (Bool.and_eq_true_iff.mp (h p hp')).2
    rw [e] at h₂
    exact ends_sound G S hl hg (hU' p hp') h₂ D hD P'
  match U, key with
  | none, key => exact key fun _ h => nomatch h
  | some U, key =>
    refine Decidable.byContradiction (p := ∀ v ∈ U, v ∈ ws) fun no => key fun u hu => ?_
    cases List.mem_singleton.mp hu
    exact no

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.forced_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms forced_sound

end Cleap.Trace.Obs.FieldsEnv.Quiet
