import Cleap.Bridge.REP20Table
import Cleap.Tests.REP11Witnesses

/-!
# Cleap.Tests.REP20Mix: one of four observations from another source (step REP20)

doc/TASK-LEAN-AFTER-526.md, REP20; `Cleap/Bridge/REP20Index.lean`, `REP20Table.lean`. The queries are those of
step REP11. No query and no command is new.

* **The mixture that the index refuses**, and what goes wrong without the index: `three_of_second`, `moved`,
  `mixture_lies`, `ordered_crossed`.
* **The mixture that it accepts**: `borrowed`, and all four of another source (`allFour`).
* **Places**: a consistent relabelling, and tables that are wrong for one query (`half`) or for one source.
* **The declaration**: the index takes a program that no source has (`pinned`, `onlyAt`).
-/

namespace Cleap.Tests.REP20Mix

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.See Cleap.Tests.TraceCount Cleap.Tests.REP5Independent
open Cleap.Tests.REP11Queries Cleap.Tests.REP11Witnesses
open KicsLean (ID Supply Program)

/-- The table with one place names one identity. -/
theorem oneSite_inj {i j : ID} {s : Nat} (hi : oneSite i = some s) (hj : oneSite j = some s) : i = j := by
  unfold oneSite at hi hj
  split at hi
  · split at hj
    · rfl
    · cases hj
  · cases hi

/-! ## A first projection of another pair

`both` is `let x := zz; (x, x)` and `second` is `(false, zz)`, with `zz := false <|> false`. **Every value that either
can show is `false`.** They differ in the first projection alone: the first asks, and the second doesn't. -/

/-- **Rejected**, at any two levels: the first projection of `both` isn't one of `second`. -/
theorem first_refused (n n' : Nat) : ¬ Follows (Own.outputs Bit) (bothF.L n Supply.root) (.fst second) n' := fun h =>
  needs_fst.2.1 (Follows.both_agree (bothF.follows n) h both_origins.fst second_origins.fst)

/-- Nor the other way round. -/
theorem second_first_refused (n n' : Nat) : ¬ Follows (Own.outputs Bit) (secondF.L n Supply.root) (.fst both) n' :=
  fun h => needs_fst.2.1 (Follows.both_agree (secondF.follows n) h second_origins.fst both_origins.fst).symm

/-- The mixture isn't seen as the replaced query at a wait, nor at an end: with one alternative `both` uses it, and
`second` leaves it. The values are the same. -/
theorem first_shows (n n' : Nat) :
    see (Own.outputs Bit) oneSite (bothF.L n Supply.root) [] [] = .need (some 1) ∧
    see (Own.outputs Bit) oneSite (secondF.L n' Supply.root) [] [] = .ok (some false) [] [] ∧
    see (Own.outputs Bit) oneSite (bothF.L n Supply.root) [true] [] = .ok (some false) [(some 1, true)] [] ∧
    see (Own.outputs Bit) oneSite (secondF.L n' Supply.root) [true] [] = .ok (some false) [] [true] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Follows.see_run (bothF.follows n) both_origins.fst []
  · exact Follows.see_run (secondF.follows n') second_origins.fst []
  · exact Follows.see_run (bothF.follows n) both_origins.fst [true]
  · exact Follows.see_run (secondF.follows n') second_origins.fst [true]

/-- **Three of the four queries of `second` are queries of `both` too.** -/
theorem three_of_second (n n' : Nat) :
    Follows (Own.outputs Bits) (secondW.L n Supply.root) both n' ∧
    Follows (Own.outputs Bit) (secondS.L n Supply.root) (.snd both) n' ∧
    Follows (Own.outputs Bits) (secondR.L n Supply.root) (.letS both backward) n' :=
  ⟨(Follows.iff_ids (secondW.follows n)).mpr
      ((sameIds_iff_agree second_origins both_origins oneSite_inj).mpr needs_fst.1.symm),
    (Follows.iff_ids (secondS.follows n)).mpr
      ((sameIds_iff_agree second_origins.snd both_origins.snd oneSite_inj).mpr needs_fst.2.2.1.symm),
    (Follows.iff_ids (secondR.follows n)).mpr
      ((sameIds_iff_agree second_origins.reverse both_origins.reverse oneSite_inj).mpr needs_fst.2.2.2.symm)⟩

/-- **So one substitution moves the bundle to the other source**: with the first projection of `both`, the other three
queries of `second` are a bundle for `both`, and by `first_refused` not one for `second`. -/
def moved (n : Nat) : Queries both n where
  whole := secondW.L
  first := bothF.L
  second := secondS.L
  reverse := secondR.L
  whole_follows := (three_of_second n n).1
  first_follows := bothF.follows n
  second_follows := (three_of_second n n).2.1
  reverse_follows := (three_of_second n n).2.2

/-- **What goes wrong without the index.** Take each of the four with a proof for *some* source, and compare them with
those of `both`: all four are seen the same. Read as a claim about `second`, whose queries three of them are, that is
false. The missing premise is the one that `first_refused` refutes. -/
theorem mixture_lies (n n' : Nat) : (moved n).Same oneSite
      ⟨bothW.L, bothF.L, bothS.L, bothR.L, bothW.follows n', bothF.follows n', bothS.follows n', bothR.follows n'⟩
      oneSite ∧
    ¬ ∀ {b : Ty} (t : Tm [.shared Bits] b), Agree (.letS second t) (.letS both t) :=
  ⟨(moved n).any_same _ both_origins both_origins, fun h => not_agree [] (by decide) (h (.fst thePair))⟩

/-! ## No source at all -/

/-- An oracle for the two coins of `ordered` and `crossed`: the first is `false`, the second `true`. -/
def coins : Oracle
  | .prog [0, 1] => true
  | _ => false

/-- **The whole pair of `ordered` and the reverse test of `crossed` have no common term**, whatever its places are, at
any levels. Both ask for the first coin and then for the second. After `false` and `true` the one has the second coin
in its first field, and the other the first coin. -/
theorem no_term (m m' : Nat) : ¬ ∃ (e : Tm [] Bits) (n n' : Nat),
    Follows (Own.outputs Bits) (orderedW.L m Supply.root) e n ∧
      Follows (Own.outputs Bits) (crossedR.L m' Supply.root) (.letS e backward) n' :=
  fun h => nomatch congrArg (fun p : Bool × Bool => p.1)
    (common_values (orderedQ m).whole_follows (crossedQ m').reverse_follows h coins)

/-- **Each alone is a valid observation, and the four together prove something false.** The first three queries of
`ordered` and the reverse test of `crossed` are seen as the four of `crossed`, through right tables. The sources
differ for a client. -/
theorem ordered_crossed (n n' : Nat) :
    SeesSame (Own.outputs Bits) coinSites (orderedW.L n Supply.root) (Own.outputs Bits) coinSites
      (crossedW.L n' Supply.root) ∧
    SeesSame (Own.outputs Bit) coinSites (orderedF.L n Supply.root) (Own.outputs Bit) coinSites
      (crossedF.L n' Supply.root) ∧
    SeesSame (Own.outputs Bit) coinSites (orderedS.L n Supply.root) (Own.outputs Bit) coinSites
      (crossedS.L n' Supply.root) ∧
    SeesSame (Own.outputs Bits) coinSites (crossedR.L n Supply.root) (Own.outputs Bits) coinSites
      (crossedR.L n' Supply.root) ∧
    ¬ Agree (.letS ordered backward) (.letS crossed backward) :=
  have c : Origins coinSites crossed := tosses_origins rfl
  ⟨(reverse_tells n n').1, (reverse_tells n n').2.1, (reverse_tells n n').2.2.1,
    (sees_iff_agree (crossedQ n).reverse_follows (crossedQ n').reverse_follows c.reverse c.reverse).mpr (.refl _),
    not_agree [false, true] (by decide)⟩

/-- **The index refuses more than a claim about places needs.** The whole pair of `crossed` shows what `ordered`'s
source shows, and it isn't a query of `ordered`: the two coins have one place and two identities. -/
theorem refused_though_same (n n' : Nat) :
    (∀ ks, see (Own.outputs Bits) coinSites (crossedW.L n Supply.root) ks [] = seen (outcome (run ordered ks))) ∧
    ¬ Follows (Own.outputs Bits) (crossedW.L n Supply.root) ordered n' :=
  have o : Origins coinSites ordered := tosses_origins rfl
  ⟨fun ks => ((reverse_tells n n).1 ks).symm.trans (Follows.see_run (orderedQ n).whole_follows o ks), fun h => by
    have h := h 0 [] List.mem_cons_self
    cases n <;> cases n' <;> exact nomatch h⟩

/-! ## Accepted: another source, the same questions -/

/-- **An accepted mixture.** The first projection is generated from `let x := coin; (x, x)`, and the bundle is for
`(false, false) <|> (true, true)`. The values, the places and the identities of the two projections are the same, and
what the two pairs share isn't. -/
def borrowed (n : Nat) : Queries outside n :=
  { outQ n with
    first := inF.L
    first_follows := (Follows.iff_ids (inF.follows n)).mpr
      ((sameIds_iff_agree inside_origins.fst outside_origins.fst oneSite_inj).mpr (agree_of_bound 1 (by decide))) }

/-- **All four from the other source.** -/
def allFour (n : Nat) : Queries outside n where
  whole := inW.L
  first := inF.L
  second := inS.L
  reverse := inR.L
  whole_follows := (Follows.iff_ids (inW.follows n)).mpr
    ((sameIds_iff_agree inside_origins outside_origins oneSite_inj).mpr (agree_of_bound 1 (by decide)))
  first_follows := (borrowed n).first_follows
  second_follows := (Follows.iff_ids (inS.follows n)).mpr
    ((sameIds_iff_agree inside_origins.snd outside_origins.snd oneSite_inj).mpr (agree_of_bound 1 (by decide)))
  reverse_follows := (Follows.iff_ids (inR.follows n)).mpr
    ((sameIds_iff_agree inside_origins.reverse outside_origins.reverse oneSite_inj).mpr (agree_of_bound 1 (by decide)))

/-- **The index isn't the source.** A bundle for `outside` may be `inside`'s four queries, while the two pairs differ
for a generated client that asks for the constructor alone. A fifth query needs its own proof for the same term. -/
theorem index_isnt_source (n n' : Nat) :
    ((allFour n).whole = inW.L ∧ (allFour n).first = inF.L ∧ (allFour n).second = inS.L ∧ (allFour n).reverse = inR.L) ∧
    ¬ SeesSame (Own.outputs Bit) oneSite (inC.L n Supply.root) (Own.outputs Bit) oneSite (outC.L n' Supply.root) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, constructor_tells oneSite oneSite n n'⟩

/-- The claim about `outside` holds from the mixture as from its own four. -/
example (n n' : Nat) : (borrowed n).Same oneSite (outQ n') oneSite :=
  (borrowed n).any_same _ outside_origins outside_origins

/-! ## Other sharing: the same values, another identity

The second projection of `(coin, coin)` and that of `let x := coin; (x, x)`. -/

/-- `(coin, coin)` with one label for both coins. -/
def twice : Tm [] Bits := .pair (coin 1) (coin 1)

/-- **Refused at the first question**, though the two sources agree in that test: the second coin has another identity
than the shared one. The whole pairs disagree. -/
theorem sharing_refused (n n' : Nat) : Agree (.snd twice) (.snd inside) ∧
    ¬ Follows (Own.outputs Bit) (twoS.L n Supply.root) (.snd inside) n' ∧ ¬ Agree twice inside :=
  ⟨agree_of_bound 1 (by decide), twoS_refused, not_agree [false] (by decide)⟩
where
  twoS_refused (h : Follows (Own.outputs Bit) (twoS.L n Supply.root) (.snd inside) n') : False := by
    have h := h 0 [] List.mem_cons_self
    cases n <;> cases n' <;> exact nomatch h

/-! ## Places -/

/-- The labels 1 and 2 exchanged. -/
def swap12 : Nat → Nat
  | 1 => 2
  | 2 => 1
  | n => n

theorem swap12_twice : ∀ n, swap12 (swap12 n) = n
  | 0 | 1 | 2 => rfl
  | _ + 3 => rfl
theorem swap12_inj {i j : Nat} (h : swap12 i = swap12 j) : i = j := by
  rw [← swap12_twice i, h, swap12_twice]

theorem relabelled_eq : relabel swap12 p5 = relabelled := rfl

/-- The places of `(coin 1, coin 2)`, by hand. -/
def twoPlaces : ID → Option Nat
  | .prog [0] => some 1
  | .prog [1] => some 2
  | _ => none

theorem p5_origins : Origins twoPlaces p5 :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | 1, [], _, _, h => h
    | 1, _ :: _, _, _, h => nomatch h
    | _ + 2, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero _)

/-- **A consistent relabelling**: the relabelled source with the relabelled table. -/
theorem relabelled_origins : Origins (fun i => (twoPlaces i).map swap12) relabelled := p5_origins.relabel (ρ := swap12)

/-- The new places are seen at a wait and at an end, and those of `p5` through the old table. -/
theorem relabelled_shows (n : Nat) (ks : List Bool) :
    see (Own.outputs Bits) (fun i => (twoPlaces i).map swap12) (REP11Witnesses.twoW.L n Supply.root) ks [] =
      seen (outcome (run relabelled ks)) ∧
    see (Own.outputs Bits) twoPlaces (REP11Witnesses.twoW.L n Supply.root) ks [] = seen (outcome (run p5 ks)) :=
  ⟨Follows.see_run ((Follows.relabel_iff swap12).mpr (REP11Witnesses.twoW.follows n)) relabelled_origins ks,
    Follows.see_run (REP11Witnesses.twoW.follows n) p5_origins ks⟩
example : seen (outcome (run relabelled [])) = .need (some 2) ∧
    seen (outcome (run relabelled [false, true])) = .ok (some (false, true)) [(some 2, false), (some 1, true)] [] :=
  ⟨rfl, rfl⟩

/-- Then what is compared, before and after, is the same for any two sources. -/
example {a : Ty} (e e' : Tm [] a) : Agree (relabel swap12 e) (relabel swap12 e') ↔ Agree e e' :=
  relabel_agree swap12_inj

/-- **Labels that become one lose something**: the orders `1, 2` and `2, 1` agree when both labels are 1. -/
theorem merged_labels : Agree (relabel (fun _ => 1) p5) (relabel (fun _ => 1) relabelled) ∧ ¬ Agree p5 relabelled :=
  ⟨.refl _, not_agree [] (by decide)⟩

/-- **One side relabelled, one table for both.** The four are seen the same, since they are the same programs, and the
sources disagree. The table isn't right for `relabelled`, so `queries_iff_clients` doesn't apply. -/
theorem one_table_lies (n : Nat) : (twoQ n).Same twoPlaces (relabelledQ n) twoPlaces ∧ ¬ Agree p5 relabelled ∧
    ¬ Origins twoPlaces relabelled :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, not_agree [] (by decide),
    fun h => nomatch h (.prog [0]) 2 rfl⟩

/-- **An inconsistent table**: right for the first coin and wrong for the second. -/
def half : ID → Option Nat
  | .prog [0] => some 1
  | .prog [1] => some 1
  | _ => none

/-- It is wrong for the term, so no transfer takes it. -/
theorem half_wrong : ¬ Origins half p5 := fun h => nomatch h (.prog [1]) 2 rfl

/-- It is right for another source of the same four queries, `twice`. -/
theorem half_twice : Origins half twice :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | 1, [], _, _, h => h
    | 1, _ :: _, _, _, h => nomatch h
    | _ + 2, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero _)

theorem two_twice (n : Nat) : Follows (Own.outputs Bits) (REP11Witnesses.twoW.L n Supply.root) twice n ∧
    Follows (Own.outputs Bit) (REP11Witnesses.twoF.L n Supply.root) (.fst twice) n ∧
    Follows (Own.outputs Bit) (twoS.L n Supply.root) (.snd twice) n :=
  ⟨(follows_labels rfl).mp (REP11Witnesses.twoW.follows n), (follows_labels rfl).mp (REP11Witnesses.twoF.follows n),
    (follows_labels rfl).mp (twoS.follows n)⟩

/-- **The first projection doesn't notice**, at any list: it never asks for the second coin. -/
theorem half_first (n : Nat) (ks : List Bool) :
    see (Own.outputs Bit) half (REP11Witnesses.twoF.L n Supply.root) ks [] = seen (outcome (run (.fst p5) ks)) :=
  have h : Agree (.fst twice) (.fst p5) := agree_of_bound 1 (by decide)
  (Follows.see_run (two_twice n).2.1 half_twice.fst ks).trans (congrArg seen (h ks))

/-- **The second projection does at its first wait, and at its first end.** -/
theorem half_second (n : Nat) :
    (see (Own.outputs Bit) half (twoS.L n Supply.root) [] [] = .need (some 1) ∧
      seen (outcome (run (.snd p5) [])) = .need (some 2)) ∧
    see (Own.outputs Bit) half (twoS.L n Supply.root) [true] [] = .ok (some true) [(some 1, true)] [] ∧
      seen (outcome (run (.snd p5) [true])) = .ok (some true) [(some 2, true)] [] :=
  have h := Follows.see_run (two_twice n).2.2 half_twice.snd
  ⟨⟨h [], rfl⟩, h [true], rfl⟩

/-- **The whole pair passes its first wait and fails at the second**, and at the end after it. -/
theorem half_whole (n : Nat) :
    (see (Own.outputs Bits) half (REP11Witnesses.twoW.L n Supply.root) [] [] = seen (outcome (run p5 []))) ∧
    (see (Own.outputs Bits) half (REP11Witnesses.twoW.L n Supply.root) [false] [] = .need (some 1) ∧
      seen (outcome (run p5 [false])) = .need (some 2)) ∧
    see (Own.outputs Bits) half (REP11Witnesses.twoW.L n Supply.root) [false, true] [] =
        .ok (some (false, true)) [(some 1, false), (some 1, true)] [] ∧
      seen (outcome (run p5 [false, true])) = .ok (some (false, true)) [(some 1, false), (some 2, true)] [] :=
  have h := Follows.see_run (two_twice n).1 half_twice
  ⟨h [], ⟨h [false], rfl⟩, h [false, true], rfl⟩

/-- **And with the wrong table a false claim goes through**: `(coin 1, coin 2)` is seen as `(coin 1, coin 1)`. -/
theorem half_lies (n n' : Nat) : SeesSame (Own.outputs Bits) half (REP11Witnesses.twoW.L n Supply.root)
      (Own.outputs Bits) (placeOf twice) (REP11Witnesses.twoW.L n' Supply.root) ∧ ¬ Agree p5 twice := by
  exact ⟨fun ks => (Follows.see_run (two_twice n).1 half_twice ks).trans
    (Follows.see_run (two_twice n').1 (origins_placeOf twice) ks).symm, not_agree [false] (by decide)⟩

/-! ## The declaration isn't in the index -/

/-- A program that no written source has: it uses the root supply wherever it is run. -/
def pinned {α : Type} (T : Program α) : Program α := fun n _ => T n Supply.root

/-- **Accepted at every level**, since the index looks at the root supply alone. -/
def handMade (n : Nat) : Queries outside n := { outQ n with first := pinned outF.L }

/-- And it isn't the generated declaration: two runs of it, at two sites, share their choice. -/
theorem pinned_shares (n : Nat) : pinned outF.L n [0] = pinned outF.L n [1] ∧ outF.L n [0] ≠ outF.L n [1] := by
  refine ⟨rfl, fun h => ?_⟩
  cases n <;> exact nomatch h

/-- A program that is right at one level. -/
def onlyAt {α : Type} [KicsLean.NonDet α] (n : Nat) (T : Program α) : Program α := fun m s =>
  if m = n then T m s else KicsLean.NonDet.fail

/-- **The level is part of the index**: a bundle at `n` says nothing of the same declarations at another level. -/
theorem one_level (n : Nat) : Follows (Own.outputs Bit) (onlyAt n outF.L n Supply.root) (.fst outside) n ∧
    ∀ n', ¬ Follows (Own.outputs Bit) (onlyAt n outF.L (n + 1) Supply.root) (.fst outside) n' := by
  have h₀ : onlyAt n outF.L n Supply.root = outF.L n Supply.root := ite_eq_left rfl
  have h₁ : onlyAt n outF.L (n + 1) Supply.root = _root_.Bool.L.fail := ite_eq_right (Nat.succ_ne_self n)
  refine ⟨h₀ ▸ outF.follows n, fun n' h => ?_⟩
  have h : Follows (Own.outputs Bit) _root_.Bool.L.fail (.fst outside) n' := h₁ ▸ h
  have h := h 0 [] List.mem_cons_self
  cases n' <;> exact nomatch h

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP20Mix.mixture_lies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixture_lies
/-- info: 'Cleap.Tests.REP20Mix.no_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_term
/-- info: 'Cleap.Tests.REP20Mix.allFour' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allFour
/-- info: 'Cleap.Tests.REP20Mix.half_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms half_whole

end Cleap.Tests.REP20Mix
