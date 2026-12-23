import Cleap.Bridge.M6Member

/-!
# Cleap.Bridge.M6Lines: a value whose preimages are several lines (step M6.5)

doc/TASK-M6.md X7, H4. The preimages of a value under a maximum are not one line: `max a b = v` has two,
`(t, v)` and `(v, t)` for `t` from 0 to `v`, that share the point `(v, v)`. Here the preimages are a
finite list of lines (`Lines`), each a `Fibre` of step M5. To exclude the value every line has its
cover (`linesOk`, one list of pieces for each line, so a certificate can't leave one out); to include
it, one member of one line is enough (`linesMember?`).

* `linesOk_excl`: a checked certificate excludes the value.
* `lines_excluded_iff` (H4): in scope, the value is excluded exactly when every line is.
* `lines_decided` (H4): in scope, either a member or a certificate is found.

The empty list says that there is no preimage, and is proved to (`Lines.nil`); a term that is not read
gives no `Lines` at all. No reader of a term produces a list yet (doc/reports/REPORT-M6.md, X7): the
source has no form of maximum that the graph reads.
-/

namespace Cleap.Bridge.ValueAnswer

open Cleap.Source (Ctx Env)
open Cleap.Bridge.AbsRules (Atom)
open Cleap.Bridge.SumFibre

/-- **The lines of a relation** on two private numbers, at an environment and a value: each parameter of
each line gives two numbers in the relation, and every pair in the relation is on some line. The lines
may share points. -/
structure Lines {Γ : Ctx} (ls : List Fibre) (ρ : Env Γ) (n : Nat) (P : Nat → Nat → Prop) : Prop where
  reconstructs : ∀ F ∈ ls, ∀ t, F.Mem ρ n t →
    ∃ a b : Nat, F.unknowns ρ n t = [(a : Int), (b : Int)] ∧ P a b
  represents : ∀ a b : Nat, P a b →
    ∃ F ∈ ls, ∃ t, F.Mem ρ n t ∧ F.unknowns ρ n t = [(a : Int), (b : Int)]

/-- **No lines, no preimage**: the empty list is an answer with a proof. -/
theorem Lines.nil {Γ : Ctx} {ρ : Env Γ} {n : Nat} {P : Nat → Nat → Prop} (h : Lines [] ρ n P) (a b : Nat) :
    ¬ P a b := fun hp => by
  obtain ⟨F, hF, -⟩ := h.represents a b hp
  cases hF

/-- The guards hold at two numbers. -/
def Guards {Γ : Ctx} (gs : List (Atom (Two Γ))) (ρ : Env Γ) (a b : Nat) : Prop :=
  ∀ g ∈ gs, g.Holds (two ρ (.ofNat a) (.ofNat b))

/-- **A certificate for every line** (X7): one cover for each, in order. The lines are an argument of the
checker, not part of the certificate. -/
def linesOk {Γ : Ctx} (ρ : Env Γ) (n : Nat) (gs : List (Atom (Two Γ))) :
    List Fibre → List (List Piece) → Bool
  | [], [] => true
  | F :: Fs, ps :: pss => coverAt F ρ n (gs.map (along F ρ)) ps && linesOk ρ n gs Fs pss
  | _, _ => false

theorem linesOk_mem {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))} :
    ∀ {ls : List Fibre} {pss : List (List Piece)}, linesOk ρ n gs ls pss = true → ∀ F ∈ ls,
      ∃ ps, coverAt F ρ n (gs.map (along F ρ)) ps = true
  | [], _, _, _, hF => nomatch hF
  | _ :: _, [], h, _, _ => nomatch h
  | F' :: Fs, ps :: pss, h, F, hF => by
    simp only [linesOk, Bool.and_eq_true] at h
    cases hF with
    | head => exact ⟨ps, h.1⟩
    | tail _ hF => exact linesOk_mem h.2 F hF

/-- **A certificate is as long as the list of lines**: one with a line left out is refused. -/
theorem linesOk_length {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))} :
    ∀ {ls : List Fibre} {pss : List (List Piece)}, linesOk ρ n gs ls pss = true → pss.length = ls.length
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | F :: Fs, ps :: pss, h => by
    simp only [linesOk, Bool.and_eq_true] at h
    exact congrArg (· + 1) (linesOk_length h.2)

/-- No parameter of a covered line satisfies the guards. -/
theorem coverAt_excl {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))} {F : Fibre}
    {ps : List Piece} (h : coverAt F ρ n (gs.map (along F ρ)) ps = true) {t : Int} {a b : Nat}
    (ht : F.Mem ρ n t) (hu : F.unknowns ρ n t = [(a : Int), (b : Int)]) : ¬ Guards gs ρ a b := by
  intro hg
  obtain ⟨l, hl, hat⟩ := coverAt_spec h ht
  obtain ⟨g, hm, hal⟩ := List.mem_map.mp hl
  have := (along_holds hal hu).mp (hg g hm)
  rw [hat] at this; cases this

/-- **H4, soundness**: a checked certificate excludes the value: no pair of the relation satisfies the
guards. -/
theorem linesOk_excl {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))} {P : Nat → Nat → Prop}
    {ls : List Fibre} {pss : List (List Piece)} (hl : Lines ls ρ n P) (h : linesOk ρ n gs ls pss = true)
    (a b : Nat) : ¬ (P a b ∧ Guards gs ρ a b) := by
  rintro ⟨hp, hg⟩
  obtain ⟨F, hF, t, ht, hu⟩ := hl.represents a b hp
  obtain ⟨ps, hc⟩ := linesOk_mem h F hF
  exact coverAt_excl hc ht hu hg

/-- What one line gives: a member's unknowns, or a cover. A line whose interval is empty is covered by no
piece. -/
inductive LineAnswer where
  | member (a b : Nat)
  | cover (ps : List Piece)
  | unknown
  deriving DecidableEq, Repr

/-- **One line decided**: the cover where one is found, else the parameter proposed, checked. -/
def decideLine {Γ : Ctx} (ρ : Env Γ) (n : Nat) (gs : List (Atom (Two Γ))) (F : Fibre) : LineAnswer :=
  if F.hi.eval ρ n < F.lo.eval ρ n then .cover [] else
  let ls := gs.map (along F ρ)
  match coverAt? F ρ n ls with
  | some ps => .cover ps
  | none =>
    match F.unknowns ρ n (propose F ρ n ls) with
    | [a, b] =>
      if (F.lo.eval ρ n ≤ propose F ρ n ls ∧ propose F ρ n ls ≤ F.hi.eval ρ n) ∧ gs.all (atomTrue (two ρ (.ofNat a.toNat) (.ofNat b.toNat))) = true then
        .member a.toNat b.toNat
      else .unknown
    | _ => .unknown

/-- **The first member found on the lines, or a cover of each**. -/
def decideLines {Γ : Ctx} (ρ : Env Γ) (n : Nat) (gs : List (Atom (Two Γ))) :
    List Fibre → Option ((Nat × Nat) ⊕ List (List Piece))
  | [] => some (.inr [])
  | F :: Fs =>
    match decideLine ρ n gs F with
    | .member a b => some (.inl (a, b))
    | .unknown => match decideLines ρ n gs Fs with
      | some (.inl p) => some (.inl p)
      | _ => none
    | .cover ps => match decideLines ρ n gs Fs with
      | some (.inl p) => some (.inl p)
      | some (.inr pss) => some (.inr (ps :: pss))
      | none => none

theorem decideLine_cover {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))} {F : Fibre}
    {ps : List Piece} (h : decideLine ρ n gs F = .cover ps) :
    coverAt F ρ n (gs.map (along F ρ)) ps = true := by
  unfold decideLine at h
  split at h
  · rename_i hlt
    cases h
    simp only [coverAt, List.all_nil, coversFrom, Bool.true_and, decide_eq_true_eq]
    exact hlt
  · rename_i hle
    dsimp only at h
    split at h
    · rename_i hc; cases h; exact coverAt?_ok (by omega) hc
    · split at h
      · split at h <;> cases h
      · cases h

theorem decideLine_member {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))} {F : Fibre}
    {P : Nat → Nat → Prop} {a b : Nat}
    (hr : ∀ t, F.Mem ρ n t → ∃ a b : Nat, F.unknowns ρ n t = [(a : Int), (b : Int)] ∧ P a b)
    (h : decideLine ρ n gs F = .member a b) : P a b ∧ Guards gs ρ a b := by
  unfold decideLine at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i x y hu
        split at h
        · rename_i hc
          cases h
          obtain ⟨a, b, hu', hp⟩ := hr _ hc.1
          rw [hu] at hu'
          cases hu'
          exact ⟨hp, fun g hg => atomTrue_iff.mp (List.all_eq_true.mp hc.2 g hg)⟩
        · cases h
      · cases h

theorem decideLine_known {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))} {F : Fibre}
    {P : Nat → Nat → Prop}
    (hr : ∀ t, F.Mem ρ n t → ∃ a b : Nat, F.unknowns ρ n t = [(a : Int), (b : Int)] ∧ P a b)
    (hs : ∀ g ∈ gs, inScope F ρ g = true) : decideLine ρ n gs F ≠ .unknown := by
  unfold decideLine
  split
  · exact nofun
  · rename_i hle
    dsimp only
    split
    · exact nofun
    · rename_i hc
      obtain ⟨hm, hg⟩ := propose_ok (by omega) hc
      obtain ⟨a, b, hu, -⟩ := hr _ hm
      rw [hu]
      dsimp only
      have hall : gs.all (atomTrue (two ρ (.ofNat (a : Int).toNat) (.ofNat (b : Int).toNat))) = true := by
        refine List.all_eq_true.mpr fun g hg' => ?_
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hs g hg')
        exact atomTrue_iff.mpr ((along_holds hl hu).mpr (hg l (List.mem_map.mpr ⟨g, hg', hl⟩)))
      rw [ite_eq_left ⟨hm, hall⟩]
      exact nofun

/-- **What the decision finds**: a pair of the relation at which the guards hold, or a certificate that
checks. -/
theorem decideLines_sound {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))}
    {P : Nat → Nat → Prop} : ∀ {ls : List Fibre} {r},
      (∀ F ∈ ls, ∀ t, F.Mem ρ n t → ∃ a b : Nat, F.unknowns ρ n t = [(a : Int), (b : Int)] ∧ P a b) →
      decideLines ρ n gs ls = some r →
      match r with
      | .inl (a, b) => P a b ∧ Guards gs ρ a b
      | .inr pss => linesOk ρ n gs ls pss = true
  | [], _, _, h => by cases h; rfl
  | F :: Fs, r, hr, h => by
    have ih := fun r => decideLines_sound (r := r) (gs := gs) fun F' hF' => hr F' (.tail _ hF')
    unfold decideLines at h
    split at h
    · rename_i hd; cases h; exact decideLine_member (hr F (.head _)) hd
    · split at h
      · rename_i hp; cases h; exact ih _ hp
      · cases h
    · rename_i hd
      split at h
      · rename_i hp; cases h; exact ih _ hp
      · rename_i hp
        cases h
        simp only [linesOk, Bool.and_eq_true]
        exact ⟨decideLine_cover hd, ih _ hp⟩
      · cases h

/-- **H4, one of the two is found**, where every guard is read along every line. -/
theorem lines_decided {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))}
    {P : Nat → Nat → Prop} : ∀ {ls : List Fibre},
      (∀ F ∈ ls, ∀ t, F.Mem ρ n t → ∃ a b : Nat, F.unknowns ρ n t = [(a : Int), (b : Int)] ∧ P a b) →
      (∀ F ∈ ls, ∀ g ∈ gs, inScope F ρ g = true) → ∃ r, decideLines ρ n gs ls = some r
  | [], _, _ => ⟨_, rfl⟩
  | F :: Fs, hr, hs => by
    obtain ⟨r, ih⟩ := lines_decided (gs := gs) (fun F' hF' => hr F' (.tail _ hF'))
      fun F' hF' => hs F' (.tail _ hF')
    have hk := decideLine_known (hr F (.head _)) (hs F (.head _))
    unfold decideLines
    cases hd : decideLine ρ n gs F with
    | member a b => exact ⟨_, rfl⟩
    | cover ps => rw [ih]; cases r <;> exact ⟨_, rfl⟩
    | unknown => exact absurd hd hk

/-- **H4**: where every guard is read, a value is excluded exactly when every line of its preimages is
covered. -/
theorem lines_excluded_iff {Γ : Ctx} {ρ : Env Γ} {n : Nat} {gs : List (Atom (Two Γ))}
    {P : Nat → Nat → Prop} {ls : List Fibre} (hl : Lines ls ρ n P)
    (hs : ∀ F ∈ ls, ∀ g ∈ gs, inScope F ρ g = true) :
    (∀ a b : Nat, ¬ (P a b ∧ Guards gs ρ a b)) ↔
      ∀ F ∈ ls, ∃ ps, coverAt F ρ n (gs.map (along F ρ)) ps = true := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := lines_decided hl.reconstructs hs
    have := decideLines_sound hl.reconstructs hr
    cases r with
    | inl p => exact absurd this (h _ _)
    | inr pss => exact linesOk_mem this
  · rintro h a b ⟨hp, hg⟩
    obtain ⟨F, hF, t, ht, hu⟩ := hl.represents a b hp
    obtain ⟨ps, hc⟩ := h F hF
    exact coverAt_excl hc ht hu hg

/-! ## The lines of a maximum (X7) -/

/-- **The two lines of `max a b = v`**: `(t, v)` and `(v, t)`, for `t` from 0 to `v`. They share
`(v, v)`. -/
def maxLines : List Fibre :=
  [⟨.const 0, ⟨1, [], 0⟩, [(1, .const 0), (0, ⟨1, [], 0⟩)]⟩,
    ⟨.const 0, ⟨1, [], 0⟩, [(0, ⟨1, [], 0⟩), (1, .const 0)]⟩]

/-- **They are the lines of the maximum**, at every environment and value. -/
theorem maxLines_ok {Γ : Ctx} (ρ : Env Γ) (v : Nat) : Lines maxLines ρ v fun a b => max a b = v := by
  constructor
  · intro F hF t ht
    simp only [maxLines, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    all_goals
      simp only [Fibre.Mem, End.eval, End.const, sumIx] at ht
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (a := t) (by omega)
      simp only [Fibre.unknowns, End.eval, End.const, sumIx, List.map_cons, List.map_nil,
        List.cons.injEq, and_true]
    · exact ⟨m, v, by and_intros <;> omega⟩
    · exact ⟨v, m, by and_intros <;> omega⟩
  · intro a b h
    simp only [maxLines, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Fibre.Mem, Fibre.unknowns, End.eval, End.const, sumIx, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    rcases Nat.le_total a b with hab | hab
    · exact .inl ⟨a, by and_intros <;> omega⟩
    · exact .inr ⟨b, by and_intros <;> omega⟩

end Cleap.Bridge.ValueAnswer
