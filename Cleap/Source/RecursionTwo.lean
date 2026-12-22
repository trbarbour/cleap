import Cleap.Source.Renaming
theorem CleapLibraryModule.Cleap.Source.RecursionTwo.source : True := trivial

/-!
# A recursion that steps by two (step A8, Z6)

doc/TASK-A8.md. The recursion with the alternatives `zero`, `succ zero` and `succ (succ n)`, whose
recursive call is at `n`. **`Iter2` is its direct meaning**: `z` at 0, `o` at 1, and at `n + 2` the
step `f`, with the result at `n` as `#0` and `n` as `#1`. A reader of a statement needs nothing else.

The source language gets no new constructor for it. `Tm.rec2 s z o f` is a defined term over the
constructors there are: it computes the results at `n` and `n + 1` together, starting from those at
0 and 1, and takes the first. **`rec2_iff`**: it derives exactly what the direct recursion derives,
at every value of the argument, undefined numbers included. A pair is lazy in the source, so
the result at `n` does not demand the one at `n + 1`.
-/

namespace Cleap.Source

variable {Γ : Ctx} {c : Ty}

/-- Recursion on a number whose step sees the result two below: `z` at 0, `o` at 1, `f` at `n + 2` with
`n` as `#1` and the result at `n` as `#0`. -/
inductive Iter2 (ρ : Env Γ) (z o : Tm Γ c) (f : Tm (c :: .nat :: Γ) c) : Val .nat → Val c → Prop
  | bot {n : Val .nat} : Iter2 ρ z o f n .bot
  | zero {v : Val c} : Derives ρ z v → Iter2 ρ z o f .nzero v
  | one {v : Val c} : Derives ρ o v → Iter2 ρ z o f (.succ .nzero) v
  | succ {u : Val .nat} {r v : Val c} :
      Iter2 ρ z o f u r → Derives (.cons r (.cons u ρ)) f v → Iter2 ρ z o f (.succ (.succ u)) v

/-- The step's variables where the pair of adjacent results is `#0` and the smaller number `#1`, below
one more binding of the result. -/
def twoRenT : Ren (.nat :: Γ) (c :: .pair c c :: .nat :: Γ)
  | _, .here => .there (.there .here)
  | _, .there x => .there (.there (.there x))

/-- As `twoRenT`, with the step's result variable kept innermost. -/
def twoRen : Ren (c :: .nat :: Γ) (c :: .pair c c :: .nat :: Γ)
  | _, .here => .here
  | _, .there x => twoRenT _ x

/-- Back from the variables of the step on pairs: the pair itself, which a renamed step never reads, goes
to `failed`. `pStep` is recognised with it (`foldRecTwo`), in a term written in constructors. -/
def unTwo : Sub (c :: .pair c c :: .nat :: Γ) (c :: .nat :: Γ)
  | _, .here => .var .here
  | _, .there .here => .failed
  | _, .there (.there x) => .var (.there x)

/-- The step on pairs of adjacent results: the second passes on, the next is computed from the first. -/
def pStep (f : Tm (c :: .nat :: Γ) c) : Tm (.pair c c :: .nat :: Γ) (.pair c c) :=
  .pair (.snd (.var .here)) (.let_ (.fst (.var .here)) (f.rename twoRen))

/-- **The recursion by adjacent results.** -/
def Tm.rec2 (s : Tm Γ .nat) (z o : Tm Γ c) (f : Tm (c :: .nat :: Γ) c) : Tm Γ c :=
  .fst (.recNat s (.pair z o) (pStep f))

/-- The step's variables keep their values. -/
theorem ren_ok {ρ : Env Γ} {u : Val .nat} {p : Val (.pair c c)} {r : Val c} :
    Env.Agree twoRen (Env.cons r (.cons u ρ)) (.cons r (.cons p (.cons u ρ))) := by
  intro a x
  cases x with
  | here => rfl
  | there x => cases x with
    | here => rfl
    | there _ => rfl

/-- What one step on pairs derives. -/
theorem pStep_iff {ρ : Env Γ} {u : Val .nat} {p : Val (.pair c c)} {f : Tm (c :: .nat :: Γ) c} {a b : Val c} :
    Derives (.cons p (.cons u ρ)) (pStep f) (.pair a b) ↔
      (a = .bot ∨ Le (.pair .bot a) p) ∧ ∃ r, (r = .bot ∨ Le (.pair r .bot) p) ∧ Derives (.cons r (.cons u ρ)) f b := by
  simp only [pStep, Derives.pair_pair_iff, Derives.snd_iff, Derives.var_iff, Derives.let_iff, Derives.fst_iff,
    Derives.rename_iff f ren_ok, Env.get]

/-- What the iteration on pairs derives, the direct recursion derives. -/
theorem iter2_of_iter {ρ : Env Γ} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {n : Val .nat} {w : Val (.pair c c)}
    (h : Iter ρ (.pair z o) (pStep f) n w) : ∀ a b, Le (.pair a b) w → Iter2 ρ z o f n a ∧ Iter2 ρ z o f (.succ n) b := by
  induction h with
  | bot => intro a b h; cases h
  | zero h =>
    intro a b hl
    obtain ⟨h1, h2⟩ := Derives.pair_pair_iff.mp (h.mono hl)
    exact ⟨.zero h1, .one h2⟩
  | succ _ hd ih =>
    intro a b hl
    obtain ⟨h1, r, h2, h3⟩ := pStep_iff.mp (hd.mono hl)
    refine ⟨?_, .succ ?_ h3⟩
    · rcases h1 with rfl | h1
      · exact .bot
      · exact (ih _ _ h1).2
    · rcases h2 with rfl | h2
      · exact .bot
      · exact (ih _ _ h2).1

/-- The second result of a pair is the first one level up. -/
theorem iter_up {ρ : Env Γ} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {m : Val .nat} {v : Val c}
    (h : Iter ρ (.pair z o) (pStep f) m (.pair .bot v)) :
    Iter ρ (.pair z o) (pStep f) (.succ m) (.pair v .bot) :=
  .succ h (pStep_iff.mpr ⟨.inr (.refl _), .bot, .inl rfl, .bot⟩)

/-- What the direct recursion derives, the iteration on pairs derives. -/
theorem iter_of_iter2 {ρ : Env Γ} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {n : Val .nat} {v : Val c}
    (h : Iter2 ρ z o f n v) : (v = .bot ∨ Iter ρ (.pair z o) (pStep f) n (.pair v .bot)) ∧
      ∀ m, n = .succ m → v = .bot ∨ Iter ρ (.pair z o) (pStep f) m (.pair .bot v) := by
  induction h with
  | bot => exact ⟨.inl rfl, fun _ _ => .inl rfl⟩
  | zero h => exact ⟨.inr (.zero (Derives.pair_pair_iff.mpr ⟨h, .bot⟩)), fun _ h => nomatch h⟩
  | one h =>
    have h1 := Iter.zero (z := .pair z o) (f := pStep f) (Derives.pair_pair_iff.mpr ⟨.bot, h⟩)
    exact ⟨.inr (iter_up h1), fun m e => by cases e; exact .inr h1⟩
  | @succ u r v _ hd ih =>
    have h1 : Iter ρ (.pair z o) (pStep f) (.succ u) (.pair .bot v) := by
      rcases ih.1 with e | h
      · exact Iter.succ (r := .bot) .bot (pStep_iff.mpr ⟨.inl rfl, _, .inl e, hd⟩)
      · exact .succ h (pStep_iff.mpr ⟨.inl rfl, _, .inr (.refl _), hd⟩)
    exact ⟨.inr (iter_up h1), fun m e => by cases e; exact .inr h1⟩

/-- **Both directions, undefined numbers included.** -/
theorem rec2_iff {ρ : Env Γ} {s : Tm Γ .nat} {z o : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {v : Val c} :
    Derives ρ (Tm.rec2 s z o f) v ↔ ∃ n, Derives ρ s n ∧ Iter2 ρ z o f n v := by
  simp only [Tm.rec2, Derives.fst_iff, Derives.recNat_iff]
  constructor
  · rintro (rfl | ⟨n, hs, h⟩)
    · exact ⟨.bot, .bot, .bot⟩
    · exact ⟨n, hs, (iter2_of_iter h _ _ (.refl _)).1⟩
  · rintro ⟨n, hs, h⟩
    exact (iter_of_iter2 h).1.imp id fun h => ⟨n, hs, h⟩

/-- Half of a number, rounded down. -/
def Tm.half (s : Tm Γ .nat) : Tm Γ .nat := .rec2 s .nzero .nzero (.succ (.var .here))

theorem half_failed {v : Val .nat} : Derives .nil (Tm.half .failed) v ↔ v = .bot := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := rec2_iff.mp h
    cases Derives.failed_iff.mp h1
    cases h2; rfl
  · rintro rfl; exact .bot

theorem half_succ_failed {v : Val .nat} : Derives .nil (Tm.half (.succ .failed)) v ↔ v = .bot := by
  constructor
  · intro h
    obtain ⟨n, h1, h2⟩ := rec2_iff.mp h
    cases h2 with
    | bot => rfl
    | zero => cases h1
    | one => cases h1 with | succ h1 => cases Derives.failed_iff.mp h1
    | succ => cases h1 with | succ h1 => cases Derives.failed_iff.mp h1
  · rintro rfl; exact .bot

theorem half_succ_succ_failed : Derives .nil (Tm.half (.succ (.succ .failed))) (.succ .bot) :=
  rec2_iff.mpr ⟨.succ (.succ .bot), .succ (.succ .bot), .succ .bot (.succ .bot)⟩

/-- `half`'s step gives a successor only over a result that is the predecessor. -/
private theorem step_total {ρ : Env Γ} {r u : Val .nat} {k : Nat}
    (h : Derives (.cons r (.cons u ρ)) (.succ (.var .here)) (Val.ofNat (k + 1))) : r = Val.ofNat k := by
  rcases Derives.succ_iff.mp h with h | ⟨w, e, h⟩
  · cases h
  · cases e
    exact (Total.le_eq (Total.ofNat k) (Derives.var_iff.mp h)).symm

/-- `half` of a number, two at a time. -/
theorem iter2_half_ofNat {ρ : Env Γ} :
    (m : Nat) → Iter2 ρ .nzero .nzero (.succ (.var .here)) (Val.ofNat m) (Val.ofNat (m / 2))
  | 0 => .zero .nzero
  | 1 => .one .nzero
  | m + 2 => by
    rw [show (m + 2) / 2 = m / 2 + 1 by omega]
    exact .succ (iter2_half_ofNat m) (.succ (.var (Le.refl _)))

/-- **What `half` computes**, by its direct recursion: a total result `v` at `n` exactly when `n` is a
number `m` and `v` is `m / 2`. -/
theorem iter2_half {ρ : Env Γ} {n : Val .nat} {k : Nat} :
    Iter2 ρ .nzero .nzero (.succ (.var .here)) n (Val.ofNat k) ↔ ∃ m, n = Val.ofNat m ∧ k = m / 2 := by
  constructor
  · intro h
    generalize hv : Val.ofNat k = v at h
    induction h generalizing k with
    | bot => cases k <;> cases hv
    | zero h =>
      subst hv
      cases k with
      | zero => exact ⟨0, rfl, rfl⟩
      | succ k => cases h
    | one h =>
      subst hv
      cases k with
      | zero => exact ⟨1, rfl, rfl⟩
      | succ k => cases h
    | succ _ hd ih =>
      subst hv
      cases k with
      | zero => cases hd
      | succ k =>
        obtain ⟨m, rfl, rfl⟩ := ih (step_total hd).symm
        exact ⟨m + 2, rfl, by omega⟩
  · rintro ⟨m, rfl, rfl⟩
    exact iter2_half_ofNat m

/-- **`half` of a term**: its total results are the halves of the numbers the term derives. -/
theorem half_iff {ρ : Env Γ} {s : Tm Γ .nat} {k : Nat} :
    Derives ρ (Tm.half s) (Val.ofNat k) ↔ ∃ m, Derives ρ s (Val.ofNat m) ∧ k = m / 2 := by
  rw [Tm.half, rec2_iff]
  constructor
  · rintro ⟨n, hs, h⟩
    obtain ⟨m, rfl, e⟩ := iter2_half.mp h
    exact ⟨m, hs, e⟩
  · rintro ⟨m, hs, e⟩
    exact ⟨_, hs, iter2_half.mpr ⟨m, rfl, e⟩⟩

/-- info: 'Cleap.Source.half_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms half_iff
/-- info: 'Cleap.Source.rec2_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rec2_iff

end Cleap.Source
