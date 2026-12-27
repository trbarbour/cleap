import Cleap.Bridge.REP18Envs
import Cleap.Bridge.REP80Programs
import Cleap.Bridge.REP87Settle

/-!
# Cleap.Bridge.REP87Programs: the two cases of REP87Settle for programs (step REP87)

Brief REP87 of the work packages after #928 (#976); doc/DESIGN.md D24, D33, Q22.

* `Mutual₂`: each field of the environment needs a choice at the start, and none after a run of the other one.
* `Apart₂`, with `Tm.Avoids` of step REP18: `x₂` begins with a choice, at a place that neither piece has.
* **`mutual_env`, `apart_env`**: in either case the nine tests give `y` and `2y` in one environment.
* **`OwnPlaces`**: the pieces have no place of the environment. Then one of step REP80's case and `Apart₂` holds.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses
open Tr

variable {d : Tm [] Duo} {e e' : Part}

/-! ## The tosses of a piece -/

/-- Each toss of the tree is a choice of the runs. -/
theorem Reads.place {κ : Type} {P : ID → Option Nat} {s : κ → Supply}
    {o : κ → DecisionMap → List Bool → Walk Bool} {p : Option Nat} : ∀ {Q : Pc} {Φ : κ → DecisionMap → Prop},
    Reads d P s Q o Φ → Q.Has p → ∃ w, w ≠ [] ∧ ∀ j, P (.prog (w ++ s j)) = p
  | .done _, _, _, h => h.elim
  | .toss _ _ _, _, ⟨w, hw, hp, _, h₁, h₂⟩, h => by
    rcases h with rfl | h | h
    · exact ⟨w, hw, hp⟩
    · exact h₁.place h
    · exact h₂.place h
  | .ask _ _ _, _, ⟨_, h₁, h₂⟩, h => h.elim h₁.place h₂.place

theorem no_toss {Q : Pc} (hQ : Reads d (placeOf (twice d e)) (sup d) Q (fun j => demand .bit (runOf d e (sup d j)))
    (Start d)) {p : Nat} (h : Tm.Avoids p e = true) : ¬ Q.Has (some p) := fun hp => by
  obtain ⟨w, hw, hj⟩ := hQ.place hp
  have hj := (run_place (d := d) (e := e) w false hw).symm.trans (hj false)
  unfold lab at hj
  cases hr : w.reverse with
  | nil => exact hw (List.reverse_eq_nil_iff.mp hr)
  | cons k rest =>
    rw [hr] at hj
    exact place_avoids p e _ h (RowAvoids.shared (RowAvoids.nil p) Duo) 0 k rest hj

/-! ## One environment -/

/-- **What holds of all trees holds of programs**: if the nine tests give `y` and `2y` for the trees of the two pieces,
they do so for the pieces. The trees toss only where the pieces do. -/
theorem env_of (go : ∀ Q Q' : Pc, (∀ p, Tm.Avoids p e = true → ¬ Q.Has (some p)) →
      (∀ p, Tm.Avoids p e' = true → ¬ Q'.Has (some p)) →
      (∀ ds ∈ nine, seen (fields d (placeOf d)) Q ds empty = seen (fields d (placeOf d)) Q' ds empty) →
      Gives (fields d (placeOf d)) Q Q' empty)
    (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) := by
  obtain ⟨Q, hQ⟩ := tree_of d e
  obtain ⟨Q', hQ'⟩ := tree_of d e'
  have st : ∀ j ∈ [false, true], Start d j [] := fun _ _ => ⟨empty.2, fun _ _ => rfl⟩
  have hs : ∀ ds, Room [false, true] ds → (Same d d e e' (word [false, true] ds) ↔
      seen (fields d (placeOf d)) Q ds empty = seen (fields d (placeOf d)) Q' ds empty) := fun ds hr => by
    have h := seen_word hQ ds [false, true] (t := empty) hr (by decide) empty.2 (fun _ _ => rfl) st
    have h' := seen_word hQ' ds [false, true] (t := empty) hr (by decide) empty.2 (fun _ _ => rfl) st
    constructor
    · intro s
      have := trees_of_like (f := fun y => y) (f' := fun y => y) (fun _ _ _ q => q) (fun _ _ _ q => q) h h' s
      rwa [map_same, map_same] at this
    · exact fun s => like_of_trees (f := fun y => y) (f' := fun y => y) (fun _ _ _ q => q) (fun _ _ _ q => q) h h'
        (by rw [s])
  have room : ∀ ds ∈ nine, Room [false, true] ds := by
    unfold nine
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact trivial
  have all : ∀ ds ∈ nine, seen (fields d (placeOf d)) Q ds empty = seen (fields d (placeOf d)) Q' ds empty := by
    intro ds hds
    by_cases hr : Dem.res ∈ ds
    · exact (hs ds (room ds hds)).mp (h ds hds hr)
    · have : ds = [.fld false] ∨ ds = [.fld true] ∨ ds = [.fld false, .fld true] := by
        revert ds; decide
      rcases this with rfl | rfl | rfl <;> rfl
  obtain ⟨h₁, h₂⟩ := go Q Q' (fun _ => no_toss hQ) (fun _ => no_toss hQ') all
  exact ⟨(hs [.res] trivial).mpr h₁, (hs [.fld true, .res] trivial).mpr h₂⟩

/-- **Each field needs a choice at the start, and none after a run of the other one.** -/
structure Mutual₂ (d : Tm [] Duo) : Prop where
  wait : ∀ l, ∃ i, readF d l [] [] = .need i
  settle : ∀ l ks v D, readF d l [] ks = .ok v D [] → ∀ i, readF d (!l) D [] ≠ .need i

theorem mutual_of (P : ID → Option Nat) (m : Mutual₂ d) : Mutual (fields d P) empty where
  wait l := fun ⟨v, k⟩ => by
    obtain ⟨i, h⟩ := m.wait l
    exact nomatch h.symm.trans ((askF_read k).2 [])
  settle l x hx := by
    obtain ⟨u, v, D, h, _, rfl⟩ := (askF_sees (d := d) (P := P) l empty).mem hx
    have h := h []
    rw [List.append_nil] at h
    cases e : readF d (!l) x.2.1 [] with
    | need i => exact (m.settle l u v _ h i e).elim
    | bad => exact ((readF_like x.2.2 (fun _ _ => rfl) []).left e).elim
    | ok w D r => exact ⟨w, askF_leaf e⟩

/-- **`x₂` begins with a choice, at a place that neither piece has.** -/
def Apart₂ (d : Tm [] Duo) (e e' : Part) : Prop := ∃ i p, readF d true [] [] = .need i ∧ placeOf d i = some p ∧
  Tm.Avoids p e = true ∧ Tm.Avoids p e' = true

theorem begins {i : ID} (P : ID → Option Nat) (h : readF d true [] [] = .need i) :
    ∃ l r, (fields d P).ask true empty = .node (P i) l r := by
  have s := askF_sees (d := d) (P := P) true empty
  show ∃ l r, askF d P true empty = _
  revert s
  cases askF d P true empty with
  | leaf y => rintro ⟨_, _, k, _⟩; exact nomatch h.symm.trans (k [])
  | node p l r =>
    rintro ⟨j, k, rfl, _⟩
    cases h.symm.trans k
    exact ⟨l, r, rfl⟩

/-- A choice that a field waits for has a place. -/
theorem has_place {i : ID} (h : readF d true [] [] = .need i) : ∃ p, placeOf d i = some p := by
  have r := run_log (.snd d) 0 []
  have w : whole .bit (target (.snd d) 0) [] [] = readF d true [] [] :=
    demand_snd (a := .bit) .bit 0 (envOf d) [] [] (by
      show readF d true [] [] ≠ .bad
      rw [h]; exact nofun)
  rw [w, h] at r
  revert r
  cases Trace.run (Tm.snd d) [] with
  | need site => exact fun r => ⟨site, r⟩
  | _ => exact fun r => r.elim

theorem place_of_avoids {p : Nat} (h : Tm.Avoids p d = true) (i : ID) : placeOf d i ≠ some p := by
  cases i with
  | arg _ _ => exact nofun
  | prog q =>
    show (match q.reverse with
      | [] => none
      | k :: rest => d.place .nil 0 k rest) ≠ _
    cases q.reverse with
    | nil => exact nofun
    | cons k rest => exact place_avoids p d _ h (RowAvoids.nil p) 0 k rest

/-- **In one environment nine tests give `y` and `2y` if each field settles the other one.** -/
theorem mutual_env (m : Mutual₂ d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => nine_mutual (mutual_of _ m) all) h

/-- **They do so too if `x₂` begins with a choice at a place that neither piece has.** -/
theorem apart_env (a : Apart₂ d e e') (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) := by
  obtain ⟨i, p, hi, hp, f, f'⟩ := a
  obtain ⟨l, r, b⟩ := begins (placeOf d) hi
  rw [hp] at b
  exact env_of (fun Q Q' q q' all => nine_fresh ⟨some p, l, r, b, q p f⟩ ⟨some p, l, r, b, q' p f'⟩ all) h

/-- **The pieces have no place of the environment.** So it is if all choices of a program
have places of their own. -/
def OwnPlaces (d : Tm [] Duo) (e e' : Part) : Prop :=
  ∀ p, Tm.Avoids p d = false → Tm.Avoids p e = true ∧ Tm.Avoids p e' = true

/-- Then `x₂` needs no choice at the start, or it begins with one that neither piece has. -/
theorem OwnPlaces.cases (o : OwnPlaces d e e') : Leaves₂ d ∨ Apart₂ d e e' := by
  cases h : readF d true [] [] with
  | need i =>
    obtain ⟨p, hp⟩ := has_place h
    cases a : Tm.Avoids p d with
    | true => exact (place_of_avoids a i hp).elim
    | false => exact .inr ⟨i, p, h, hp, o p a⟩
  | ok _ _ _ => exact .inl (.inl fun i hi => nomatch h.symm.trans hi)
  | bad => exact .inl (.inl fun i hi => nomatch h.symm.trans hi)

end Cleap.Trace.Obs.FieldsEnv.Nine
