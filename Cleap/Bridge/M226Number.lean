import Cleap.Bridge.GraphRead
import Cleap.Bridge.M219Split
import Cleap.Bridge.M226Front

/-!
# Cleap.Bridge.M226Number: a case for 0 and one for a successor, for each number that the query matches on (step M226)

doc/TASK-LEAN-AFTER-1702.md M226; doc/reports/REPORT-M226.md. No reader of the "no result" proofs reads a `match`. Here an alternative that matches on a number is written out twice: once where the number is 0, and once where it is a successor.

* **One number, one predecessor for all its matches** (`zeroAt`, `succAt`). In the second case a new unknown `p` stands in front with the guard `x = p + 1`, and each `match` on `x` is the successor's branch at this `p` (`pick`).
* `halves_iff`: the two cases together are the query, wherever the number has a total value. Each case by itself is sound without that (`halves_sound`).
* A number that has no name gets one first (`name`), such as the sum in `match add a b with`, and so does a `match` inside a sum. `name_iff`: the same values.
* **`full` says whether each value of a name extends to a total one.** That holds for unknowns, inputs, sums and successors. It fails for a name like `succ failed`: a `match` can read its constructor, but no total number is there, so the guard `x = p + 1` would lose the
  result. Such a `match` stays as it was written.
* A case that ends in `failed` gets a guard that never holds instead (`shut`), which the readers read.
* **`split_iff`: where the inputs are total, the split query has a total value exactly where the query has it.** So an answer about the one is an answer about the other.
-/

namespace Cleap.Bridge.M226Number

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Ren Iter linVal)
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.M226Front (front front_iff isSum)
open Cleap.Bridge.M211Each (gather)

/-! ## A match on a name whose value is known -/

/-- What is known of a number: it is 0, or the successor of `p`. -/
inductive Known (Γ : Ctx) where
  | zero
  | succ (p : Var Γ .nat)

/-- The same number, behind one more name. -/
def Known.there {Γ : Ctx} {b : Ty} : Known Γ → Known (b :: Γ)
  | .zero => .zero
  | .succ p => .succ (.there p)

/-- That it holds of the value `u`. -/
def Known.Holds {Γ : Ctx} (ρ : Env Γ) (u : Val .nat) : Known Γ → Prop
  | .zero => u = .nzero
  | .succ p => u = .succ (ρ.get p)

theorem Known.Holds.there {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} {b : Ty} {w : Val b} : ∀ {k : Known Γ}, k.Holds ρ u → k.there.Holds (.cons w ρ) u
  | .zero, h => h
  | .succ _, h => h

/-- The innermost name is another name for `p`. -/
def at_ {Γ : Ctx} {b : Ty} (p : Var Γ b) : Ren (b :: Γ) Γ
  | _, .here => p
  | _, .there x => x

theorem at_iff {Γ : Ctx} {a b : Ty} {ρ : Env Γ} (p : Var Γ b) (f : Tm (b :: Γ) a) {v : Val a} : Derives ρ (f.rename (at_ p)) v ↔ Derives (.cons (ρ.get p) ρ) f v :=
  Derives.rename_iff f fun _ x => by cases x <;> rfl

/-- Whether the variable stands there. -/
def isVar {Γ : Ctx} (x : Var Γ .nat) : Tm Γ .nat → Bool
  | .var y => decide (x = y)
  | _ => false

theorem isVar_eq {Γ : Ctx} {x : Var Γ .nat} {s : Tm Γ .nat} (h : isVar x s = true) : s = .var x := by
  unfold isVar at h
  split at h
  · rw [of_decide_eq_true h]
  · cases h

/-- **Each match on `x` is the branch of what is known of it**, in every place where `x` is in sight. So all of them have the same predecessor. -/
def pick : {Γ : Ctx} → {a : Ty} → Var Γ .nat → Known Γ → Tm Γ a → Tm Γ a
  | _, _, x, k, .caseNat s z f => if isVar x s then (match k with | .zero => pick x k z | .succ p => (pick (.there x) k.there f).rename (at_ p)) else .caseNat (pick x k s) (pick x k z) (pick (.there x) k.there f)
  | _, _, x, k, .caseBit s t f => .caseBit (pick x k s) (pick x k t) (pick x k f)
  | _, _, x, k, .let_ e body => .let_ (pick x k e) (pick (.there x) k.there body)
  | _, _, x, k, .guard c e => .guard c (pick x k e)
  | _, _, x, k, .choice l r => .choice (pick x k l) (pick x k r)
  | _, _, x, k, .succ e => .succ (pick x k e)
  | _, _, x, k, .recNat s z f => .recNat (pick x k s) (pick x k z) f
  | _, _, _, _, e => e

theorem iter_congr {Γ : Ctx} {c : Ty} {ρ : Env Γ} {z z' : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} (h : ∀ v, Derives ρ z v → Derives ρ z' v) {n : Val .nat} {v : Val c} (hi : Iter ρ z f n v) : Iter ρ z' f n v := by
  induction hi with
  | bot => exact .bot
  | zero hz => exact .zero (h _ hz)
  | succ _ hf ih => exact .succ ih hf

theorem pick_iff {Γ : Ctx} {a : Ty} (x : Var Γ .nat) (k : Known Γ) (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, k.Holds ρ (ρ.get x) → (Derives ρ (pick x k e) v ↔ Derives ρ e v) := by
  fun_induction pick x k e with
  | case1 _ _ x s z f hs ih =>
    intro ρ v h
    cases isVar_eq hs
    rw [ih h, Derives.caseNat_iff, Derives.var_iff, show ρ.get x = .nzero from h]
    constructor
    · exact fun hv => .inr (.inl ⟨.nzero, hv⟩)
    · rintro (rfl | ⟨_, hv⟩ | ⟨u, hu, _⟩)
      · exact .bot
      · exact hv
      · rw [Derives.var_iff, show ρ.get x = .nzero from h] at hu; cases hu
  | case2 _ _ x s z f hs p ih =>
    intro ρ v h
    cases isVar_eq hs
    rw [at_iff, ih (ρ := .cons (ρ.get p) ρ) h, Derives.caseNat_iff, Derives.var_iff, show ρ.get x = .succ (ρ.get p) from h]
    constructor
    · exact fun hv => .inr (.inr ⟨_, by rw [Derives.var_iff, show ρ.get x = .succ (ρ.get p) from h]; exact .refl _, hv⟩)
    · rintro (rfl | ⟨hu, _⟩ | ⟨u, hu, hv⟩)
      · exact .bot
      · cases hu
      · rw [Derives.var_iff, show ρ.get x = .succ (ρ.get p) from h] at hu
        cases hu with
        | succ hu => exact Derives.env_mono hv (.cons hu fun _ _ => .refl _)
  | case3 _ _ x k s z f _ ih1 ih2 ih3 =>
    intro ρ v h
    rw [Derives.caseNat_iff, Derives.caseNat_iff, ih1 h, ih2 h]
    exact or_congr_right (or_congr_right (exists_congr fun u => and_congr (ih1 h) (ih3 (ρ := .cons u ρ) h.there)))
  | case4 _ _ x k s t f ih1 ih2 ih3 => intro ρ v h; rw [Derives.caseBit_iff, Derives.caseBit_iff, ih1 h, ih1 h, ih2 h, ih3 h]
  | case5 _ _ x k _ e body ih1 ih2 => intro ρ v h; simp only [Derives.let_iff, ih1 h]; exact exists_congr fun u => and_congr_right fun _ => ih2 (ρ := .cons u ρ) h.there
  | case6 _ _ x k c e ih => intro ρ v h; simp only [Derives.guard_iff, ih h]
  | case7 _ _ x k l r ih1 ih2 => intro ρ v h; rw [Derives.choice_iff, Derives.choice_iff, ih1 h, ih2 h]
  | case8 _ x k e ih => intro ρ v h; simp only [Derives.succ_iff, ih h]
  | case9 _ _ x k s z f ih1 ih2 =>
    intro ρ v h
    simp only [Derives.recNat_iff, ih1 h]
    exact exists_congr fun n => and_congr_right fun _ => ⟨iter_congr fun _ => (ih2 h).mp, iter_congr fun _ => (ih2 h).mpr⟩
  | case10 => exact fun _ => .rfl

/-- Whether there is a `match` on `x` in such a place. -/
def matched : {Γ : Ctx} → {a : Ty} → Var Γ .nat → Tm Γ a → Bool
  | _, _, x, .caseNat s z f => isVar x s || matched x s || matched x z || matched (.there x) f
  | _, _, x, .caseBit s t f => matched x s || matched x t || matched x f
  | _, _, x, .let_ e body => matched x e || matched (.there x) body
  | _, _, x, .guard _ e => matched x e
  | _, _, x, .choice l r => matched x l || matched x r
  | _, _, x, .succ e => matched x e
  | _, _, x, .recNat s z _ => matched x s || matched x z
  | _, _, _, _ => false

/-! ## The two cases of one number -/

/-- **Where `x` is 0.** -/
def zeroAt {Γ : Ctx} {a : Ty} (x : Var Γ .nat) (e : Tm Γ a) : Tm Γ a := .guard (.atom .eq [(1, x)] 0) (pick x .zero e)

/-- **Where `x` is the successor of one new unknown.** -/
def succAt {Γ : Ctx} {a : Ty} (x : Var Γ .nat) (e : Tm Γ a) : Tm Γ a := .let_ .free (.guard (.atom .eq [(1, .there x), (-1, .here)] (-1)) (pick (.there x) (.succ .here) (e.rename Ren.skip)))

theorem zero_atom {Γ : Ctx} {ρ : Env Γ} {x : Var Γ .nat} : Derives ρ (.atom .eq [(1, x)] 0) .one ↔ ρ.get x = .nzero := by
  rw [Derives.atom_one_iff]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨n, r, hn, hr, rfl⟩ := M154Named.linVal_cons.mp hs
    cases hr
    have ht : 1 * (n : Int) + 0 + 0 = 0 := of_decide_eq_true ht
    have h0 : n = 0 := by omega
    subst h0
    exact hn
  · intro h
    exact ⟨0, M154Named.linVal_cons.mpr ⟨0, 0, h, rfl, rfl⟩, rfl⟩

theorem total_nat (u : Val .nat) : Total u → ∃ m, u = .ofNat m := by
  refine Val.nat_ind (P := fun u => Total u → ∃ m, u = .ofNat m) (fun h => ?_) (fun _ => ⟨0, rfl⟩) (fun u ih h => ?_) u
  · cases h
  · obtain ⟨m, hm⟩ := ih (Total.succ_iff.mp h)
    exact ⟨m + 1, by rw [hm]; rfl⟩

theorem succ_atom {Γ : Ctx} {ρ : Env Γ} {x p : Var Γ .nat} : Derives ρ (.atom .eq [(1, x), (-1, p)] (-1)) .one ↔ Total (ρ.get p) ∧ ρ.get x = .succ (ρ.get p) := by
  rw [Derives.atom_one_iff]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨n, r, hn, hr, rfl⟩ := M154Named.linVal_cons.mp hs
    obtain ⟨m, r', hm, hr', rfl⟩ := M154Named.linVal_cons.mp hr
    cases (show some (0 : Int) = some r' from hr')
    have ht : 1 * (n : Int) + (-1 * (m : Int) + 0) + -1 = 0 := of_decide_eq_true ht
    have h0 : n = m + 1 := by omega
    subst h0
    exact ⟨hm ▸ Total.ofNat m, by rw [hn, hm]; rfl⟩
  · rintro ⟨ht, h⟩
    obtain ⟨m, hm⟩ := total_nat _ ht
    refine ⟨1, M154Named.linVal_cons.mpr ⟨m + 1, -m, by rw [h, hm]; rfl, M154Named.linVal_cons.mpr ⟨m, 0, hm, rfl, by omega⟩, by omega⟩, rfl⟩

theorem zeroAt_iff {Γ : Ctx} {a : Ty} {x : Var Γ .nat} {e : Tm Γ a} {ρ : Env Γ} {v : Val a} (hv : Total v) : Derives ρ (zeroAt x e) v ↔ ρ.get x = .nzero ∧ Derives ρ e v := by
  unfold zeroAt
  rw [Derives.guard_iff, zero_atom]
  constructor
  · rintro (rfl | ⟨h, hd⟩)
    · cases hv
    · exact ⟨h, (pick_iff x .zero e h).mp hd⟩
  · rintro ⟨h, hd⟩; exact .inr ⟨h, (pick_iff x .zero e h).mpr hd⟩

theorem succAt_iff {Γ : Ctx} {a : Ty} {x : Var Γ .nat} {e : Tm Γ a} {ρ : Env Γ} {v : Val a} (hv : Total v) : Derives ρ (succAt x e) v ↔ (∃ u, Total u ∧ ρ.get x = .succ u) ∧ Derives ρ e v := by
  unfold succAt
  rw [Derives.let_iff]
  constructor
  · rintro ⟨u, _, h⟩
    rcases Derives.guard_iff.mp h with rfl | ⟨hg, hd⟩
    · cases hv
    · obtain ⟨ht, hx⟩ := succ_atom.mp hg
      exact ⟨⟨u, ht, hx⟩, (Derives.rename_iff e (Source.Env.Agree.skip ρ u)).mp ((pick_iff (ρ := .cons u ρ) (.there x) (.succ .here) _ hx).mp hd)⟩
  · rintro ⟨⟨u, ht, hx⟩, hd⟩
    exact ⟨u, .free, Derives.guard_iff.mpr (.inr ⟨succ_atom.mpr ⟨ht, hx⟩, (pick_iff (ρ := .cons u ρ) (.there x) (.succ .here) _ hx).mpr ((Derives.rename_iff e (Source.Env.Agree.skip ρ u)).mpr hd)⟩)⟩

/-- **Each case is sound**, whatever the environment. -/
theorem halves_sound {Γ : Ctx} {a : Ty} {x : Var Γ .nat} {e : Tm Γ a} {ρ : Env Γ} {v : Val a} (hv : Total v) (h : Derives ρ (zeroAt x e) v ∨ Derives ρ (succAt x e) v) : Derives ρ e v :=
  h.elim (fun h => ((zeroAt_iff hv).mp h).2) fun h => ((succAt_iff hv).mp h).2

/-- **One of the two cases has each result**, where the number has a total value. -/
theorem halves_iff {Γ : Ctx} {a : Ty} {x : Var Γ .nat} {e : Tm Γ a} {ρ : Env Γ} {v : Val a} (hx : Total (ρ.get x)) (hv : Total v) : (Derives ρ (zeroAt x e) v ∨ Derives ρ (succAt x e) v) ↔ Derives ρ e v := by
  refine ⟨halves_sound hv, fun h => ?_⟩
  rw [zeroAt_iff hv, succAt_iff hv]
  generalize ρ.get x = w at hx
  cases hx with
  | nzero => exact .inl ⟨rfl, h⟩
  | succ ht => exact .inr ⟨⟨_, ht, rfl⟩, h⟩

/-! ## The names whose values extend to total ones -/

/-- Which names are known to have a total value. -/
abbrev Sure (Γ : Ctx) : Type := (a : Ty) → Var Γ a → Bool

def Sure.cons {Γ : Ctx} {b : Ty} (c : Bool) (T : Sure Γ) : Sure (b :: Γ)
  | _, .here => c
  | a, .there x => T a x

def Sure.Holds {Γ : Ctx} (T : Sure Γ) (ρ : Env Γ) : Prop := ∀ (a : Ty) (x : Var Γ a), T a x = true → Total (ρ.get x)

theorem Sure.Holds.cons {Γ : Ctx} {T : Sure Γ} {ρ : Env Γ} (h : T.Holds ρ) {b : Ty} {c : Bool} {u : Val b} (hu : c = true → Total u) : (T.cons c).Holds (.cons u ρ)
  | _, .here => hu
  | _, .there x => h _ x

/-- **Whether each value of the term extends to a total one.** `false` says nothing. -/
def full : {Γ : Ctx} → {a : Ty} → Sure Γ → Tm Γ a → Bool
  | _, _, T, .var x => T _ x
  | _, _, _, .free => true
  | _, _, _, .nzero => true
  | _, _, _, .zero => true
  | _, _, _, .one => true
  | _, _, T, .succ e => full T e
  | _, _, T, .choice l r => full T l && full T r
  | _, _, T, .let_ e body => full T e && full (T.cons true) body
  | _, _, T, .caseNat s z f => full T s && (full T z && full (T.cons true) f)
  | _, _, T, .caseBit s t f => full T s && (full T t && full T f)
  | _, _, T, .recNat s z f => full T s && (full T z && full ((T.cons true).cons true) f)
  | _, _, _, _ => false

theorem full_total {Γ : Ctx} {a : Ty} (T : Sure Γ) (e : Tm Γ a) : ∀ {ρ : Env Γ} {u : Val a}, full T e = true → T.Holds ρ → Derives ρ e u → ∃ w, Total w ∧ u ⊑ w ∧ Derives ρ e w := by
  fun_induction full T e with
  | case1 _ _ T x => intro ρ u h hT hd; exact ⟨_, hT _ x h, Derives.var_iff.mp hd, .var (.refl _)⟩
  | case2 => intro ρ u _ _ _; obtain ⟨w, hw, hu⟩ := GraphRead.Val.exists_total_ext u; exact ⟨w, hw, hu, .free⟩
  | case3 => intro ρ u _ _ hd; exact ⟨_, .nzero, Derives.nzero_iff.mp hd, .nzero⟩
  | case4 => intro ρ u _ _ hd; exact ⟨_, .zero, Derives.zero_iff.mp hd, .zero⟩
  | case5 => intro ρ u _ _ hd; exact ⟨_, .one, Derives.one_iff.mp hd, .one⟩
  | case6 _ T e ih =>
    intro ρ u h hT hd
    rcases Derives.succ_iff.mp hd with rfl | ⟨u, rfl, hd'⟩
    · obtain ⟨w, hw, _, hd⟩ := ih h hT .bot; exact ⟨_, .succ hw, .bot, .succ hd⟩
    · obtain ⟨w, hw, hu, hd⟩ := ih h hT hd'; exact ⟨_, .succ hw, .succ hu, .succ hd⟩
  | case7 _ _ T l r ih1 ih2 =>
    intro ρ u h hT hd
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases Derives.choice_iff.mp hd with hd | hd
    · obtain ⟨w, hw, hu, hd⟩ := ih1 h1 hT hd; exact ⟨w, hw, hu, .choiceL hd⟩
    · obtain ⟨w, hw, hu, hd⟩ := ih2 h2 hT hd; exact ⟨w, hw, hu, .choiceR hd⟩
  | case8 _ _ T _ e body ih1 ih2 =>
    intro ρ u h hT hd
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨n, hn, hd⟩ := Derives.let_iff.mp hd
    obtain ⟨m, hm, hl, hn⟩ := ih1 h1 hT hn
    obtain ⟨w, hw, hu, hd⟩ := ih2 h2 (hT.cons fun _ => hm) (Derives.env_mono hd (.cons hl fun _ _ => .refl _))
    exact ⟨w, hw, hu, .let_ hn hd⟩
  | case9 _ _ T s z f ih1 ih2 ih3 =>
    intro ρ u h hT hd
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h
    rcases Derives.caseNat_iff.mp hd with rfl | ⟨hs, hd⟩ | ⟨n, hs, hd⟩
    · obtain ⟨m, hm, _, hs⟩ := ih1 h1 hT .bot
      cases hm with
      | nzero => obtain ⟨w, hw, hu, hd⟩ := ih2 h2 hT .bot; exact ⟨w, hw, hu, .caseNZero hs hd⟩
      | succ hm => obtain ⟨w, hw, hu, hd⟩ := ih3 h3 (hT.cons fun _ => hm) .bot; exact ⟨w, hw, hu, .caseSucc hs hd⟩
    · obtain ⟨w, hw, hu, hd⟩ := ih2 h2 hT hd; exact ⟨w, hw, hu, .caseNZero hs hd⟩
    · obtain ⟨m, hm, hl, hs⟩ := ih1 h1 hT hs
      cases hl with
      | succ hl =>
        obtain ⟨w, hw, hu, hd⟩ := ih3 h3 (hT.cons fun _ => Total.succ_iff.mp hm) (Derives.env_mono hd (.cons hl fun _ _ => .refl _))
        exact ⟨w, hw, hu, .caseSucc hs hd⟩
  | case10 _ _ T s t f ih1 ih2 ih3 =>
    intro ρ u h hT hd
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h
    rcases Derives.caseBit_iff.mp hd with rfl | ⟨hs, hd⟩ | ⟨hs, hd⟩
    · obtain ⟨m, hm, _, hs⟩ := ih1 h1 hT .bot
      cases hm with
      | zero => obtain ⟨w, hw, hu, hd⟩ := ih2 h2 hT .bot; exact ⟨w, hw, hu, .caseZero hs hd⟩
      | one => obtain ⟨w, hw, hu, hd⟩ := ih3 h3 hT .bot; exact ⟨w, hw, hu, .caseOne hs hd⟩
    · obtain ⟨w, hw, hu, hd⟩ := ih2 h2 hT hd; exact ⟨w, hw, hu, .caseZero hs hd⟩
    · obtain ⟨w, hw, hu, hd⟩ := ih3 h3 hT hd; exact ⟨w, hw, hu, .caseOne hs hd⟩
  | case11 _ _ T s z f ih1 ih2 ih3 =>
    intro ρ u h hT hd
    obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨n, hs, hi⟩ := Derives.recNat_iff.mp hd
    obtain ⟨m, hm, hl, hs⟩ := ih1 h1 hT hs
    obtain ⟨k, rfl⟩ := total_nat _ hm
    have run : ∀ (k : Nat) {u}, Iter ρ z f (.ofNat k) u → ∃ w, Total w ∧ u ⊑ w ∧ Iter ρ z f (.ofNat k) w := by
      intro k
      induction k with
      | zero =>
        intro u hi
        have hd : Derives ρ z u := by cases hi with
          | bot => exact .bot
          | zero hd => exact hd
        obtain ⟨w, hw, hu, hd⟩ := ih2 h2 hT hd
        exact ⟨w, hw, hu, .zero hd⟩
      | succ k run =>
        intro u hi
        obtain ⟨r, hi, hd⟩ : ∃ r, Iter ρ z f (.ofNat k) r ∧ Derives (.cons r (.cons (.ofNat k) ρ)) f u := by cases hi with
          | bot => exact ⟨_, .bot, .bot⟩
          | succ hi hd => exact ⟨_, hi, hd⟩
        obtain ⟨r, hr, hl, hi⟩ := run hi
        obtain ⟨w, hw, hu, hd⟩ := ih3 h3 ((hT.cons fun _ => Total.ofNat k).cons fun _ => hr) (Derives.env_mono hd (.cons hl fun _ _ => .refl _))
        exact ⟨w, hw, hu, .succ hi hd⟩
    obtain ⟨w, hw, hu, hi⟩ := run k (hi.le hl)
    exact ⟨w, hw, hu, Derives.recNat_iff.mpr ⟨_, hs, hi⟩⟩
  | case12 => intro _ _ h; cases h

/-! ## A name for each number that is matched on -/

theorem skip_iff {Γ : Ctx} {a b : Ty} {ρ : Env Γ} (e : Tm Γ a) (u : Val b) {v : Val a} : Derives (.cons u ρ) (e.rename Ren.skip) v ↔ Derives ρ e v := Derives.rename_iff e (Source.Env.Agree.skip ρ u)

theorem skip_iff1 {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} (e : Tm (c :: Γ) a) (u : Val b) {w : Val c} {v : Val a} : Derives (.cons w (.cons u ρ)) (e.rename Ren.skip.lift) v ↔ Derives (.cons w ρ) e v :=
  Derives.rename_iff e ((Source.Env.Agree.skip ρ u).lift w)

/-- A `match` on a name for `s`. -/
def caseOn {Γ : Ctx} {c : Ty} (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) : Tm Γ c := .let_ s (.caseNat (.var .here) (z.rename Ren.skip) (f.rename Ren.skip.lift))

theorem caseOn_iff {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c} {f : Tm (.nat :: Γ) c} {v : Val c} : Derives ρ (caseOn s z f) v ↔ Derives ρ (.caseNat s z f) v := by
  unfold caseOn
  rw [Derives.let_iff, Derives.caseNat_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    rcases Derives.caseNat_iff.mp h with h | ⟨h, hd⟩ | ⟨w, h, hd⟩
    · exact .inl h
    · cases Derives.var_iff.mp h with | nzero => exact .inr (.inl ⟨hu, (skip_iff _ _).mp hd⟩)
    · exact .inr (.inr ⟨w, hu.mono (Derives.var_iff.mp h), (skip_iff1 _ _).mp hd⟩)
  · rintro (rfl | ⟨h, hd⟩ | ⟨w, h, hd⟩)
    · exact ⟨_, .bot, .bot⟩
    · exact ⟨_, h, .caseNZero (.var (.refl _)) ((skip_iff _ _).mpr hd)⟩
    · exact ⟨_, h, .caseSucc (.var (.refl _)) ((skip_iff1 _ _).mpr hd)⟩

/-- Whether the readers read the term where it stands: a number, a name or a sum of them. -/
def plain : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .var _ => true
  | _, _, .nzero => true
  | _, _, .succ e => plain e
  | _, _, .recNat s z f => isSum f && (plain s && plain z)
  | _, _, _ => false

/-- The successor of a term, which gets a name if it isn't plain. -/
def succOn {Γ : Ctx} (e : Tm Γ .nat) : Tm Γ .nat := if plain e then .succ e else .let_ e (.succ (.var .here))

theorem succOn_iff {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {v : Val .nat} : Derives ρ (succOn e) v ↔ Derives ρ (.succ e) v := by
  unfold succOn
  split
  · rfl
  · simp only [Derives.let_iff, Derives.succ_iff, Derives.var_iff]
    constructor
    · rintro ⟨u, hu, h | ⟨w, h, hw⟩⟩
      · exact .inl h
      · exact .inr ⟨w, h, hu.mono hw⟩
    · rintro (h | ⟨w, h, hw⟩)
      · exact ⟨_, .bot, .inl h⟩
      · exact ⟨w, hw, .inr ⟨w, h, .refl _⟩⟩

theorem iter_iff {Γ Δ : Ctx} {c : Ty} {ρ : Env Γ} {σ : Env Δ} {z : Tm Γ c} {z' : Tm Δ c} {f : Tm (c :: .nat :: Γ) c} {f' : Tm (c :: .nat :: Δ) c} (hz : ∀ v, Derives σ z' v → Derives ρ z v)
    (hf : ∀ r u v, Derives (.cons r (.cons u σ)) f' v → Derives (.cons r (.cons u ρ)) f v) {n : Val .nat} {v : Val c} (hi : Iter σ z' f' n v) : Iter ρ z f n v := by
  induction hi with
  | bot => exact .bot
  | zero h => exact .zero (hz _ h)
  | succ _ h ih => exact .succ ih (hf _ _ _ h)

theorem skip_iff2 {Γ : Ctx} {a b c d : Ty} {ρ : Env Γ} (e : Tm (d :: c :: Γ) a) (u : Val b) {w : Val c} {r : Val d} {v : Val a} :
    Derives (.cons r (.cons w (.cons u ρ))) (e.rename Ren.skip.lift.lift) v ↔ Derives (.cons r (.cons w ρ)) e v := Derives.rename_iff e (((Source.Env.Agree.skip ρ u).lift w).lift r)

/-- The recursion with a name for its first value, if that isn't plain. -/
def baseOn {Γ : Ctx} {c : Ty} (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (c :: .nat :: Γ) c) : Tm Γ c :=
  if plain z then .recNat s z f else .let_ z (.recNat (s.rename Ren.skip) (.var .here) (f.rename Ren.skip.lift.lift))

theorem base_below {Γ : Ctx} {c : Ty} {ρ : Env Γ} {z : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {n : Val .nat} {v : Val c} (hi : Iter ρ z f n v) : ∃ w, Derives ρ z w ∧ Iter (.cons w ρ) (.var .here) (f.rename Ren.skip.lift.lift) n v := by
  induction hi with
  | bot => exact ⟨_, .bot, .bot⟩
  | zero h => exact ⟨_, h, .zero (.var (.refl _))⟩
  | succ _ h ih => obtain ⟨w, hw, ih⟩ := ih; exact ⟨w, hw, .succ ih ((skip_iff2 _ _).mpr h)⟩

theorem baseOn_iff {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {v : Val c} : Derives ρ (baseOn s z f) v ↔ Derives ρ (.recNat s z f) v := by
  unfold baseOn
  split
  · rfl
  · rw [Derives.let_iff]
    simp only [Derives.recNat_iff, skip_iff]
    constructor
    · rintro ⟨u, hu, n, hn, hi⟩
      exact ⟨n, hn, iter_iff (fun _ h => hu.mono (Derives.var_iff (ρ := .cons u ρ) (x := .here).mp h)) (fun _ _ _ => (skip_iff2 _ _).mp) hi⟩
    · rintro ⟨n, hn, hi⟩
      obtain ⟨w, hw, hi⟩ := base_below hi
      exact ⟨w, hw, n, hn, hi⟩

/-- The recursion with a name for its number too, if that isn't plain. -/
def recOn {Γ : Ctx} {c : Ty} (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (c :: .nat :: Γ) c) : Tm Γ c :=
  if plain s then baseOn s z f else .let_ s (baseOn (.var .here) (z.rename Ren.skip) (f.rename Ren.skip.lift.lift))

theorem recOn_iff {Γ : Ctx} {c : Ty} {ρ : Env Γ} {s : Tm Γ .nat} {z : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {v : Val c} : Derives ρ (recOn s z f) v ↔ Derives ρ (.recNat s z f) v := by
  unfold recOn
  split
  · exact baseOn_iff
  · rw [Derives.let_iff]
    simp only [baseOn_iff, Derives.recNat_iff, Derives.var_iff]
    constructor
    · rintro ⟨u, hu, n, hn, hi⟩
      exact ⟨n, hu.mono hn, iter_iff (fun _ => (skip_iff _ _).mp) (fun _ _ _ => (skip_iff2 _ _).mp) hi⟩
    · rintro ⟨n, hn, hi⟩
      exact ⟨n, hn, n, .refl _, iter_iff (fun _ => (skip_iff _ _).mpr) (fun _ _ _ => (skip_iff2 _ _).mpr) hi⟩

/-- **Each term that is matched on has a name**, and so the match is on a name. In a sum each part has one that isn't plain, such as a `match`. Its branch may have guards and unknowns, which stand in front of the sum then. -/
def name : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .caseNat (.var x) z f => .caseNat (.var x) (name z) (name f)
  | _, _, .caseNat s z f => caseOn (name s) (name z) (name f)
  | _, _, .caseBit s t f => .caseBit (name s) (name t) (name f)
  | _, _, .let_ e body => .let_ (name e) (name body)
  | _, _, .guard c e => .guard c (name e)
  | _, _, .choice l r => .choice (name l) (name r)
  | _, _, .succ e => succOn (name e)
  | _, _, .recNat s z f => recOn (name s) (name z) f
  | _, _, e => e

/-- **The same values**, total or not. -/
theorem name_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ (name e) v ↔ Derives ρ e v := by
  fun_induction name e with
  | case1 _ _ x z f ih1 ih2 => intro ρ v; rw [Derives.caseNat_iff, Derives.caseNat_iff, ih1]; simp only [ih2]
  | case2 _ _ s z f _ ih1 ih2 ih3 => intro ρ v; rw [caseOn_iff, Derives.caseNat_iff, Derives.caseNat_iff, ih1, ih2]; simp only [ih1, ih3]
  | case3 _ _ s t f ih1 ih2 ih3 => intro ρ v; rw [Derives.caseBit_iff, Derives.caseBit_iff, ih1, ih1, ih2, ih3]
  | case4 _ _ _ e body ih1 ih2 => intro ρ v; simp only [Derives.let_iff, ih1, ih2]
  | case5 _ _ c e ih => intro ρ v; simp only [Derives.guard_iff, ih]
  | case6 _ _ l r ih1 ih2 => intro ρ v; rw [Derives.choice_iff, Derives.choice_iff, ih1, ih2]
  | case7 _ e ih => intro ρ v; rw [succOn_iff]; simp only [Derives.succ_iff, ih]
  | case8 _ _ s z f ih1 ih2 =>
    intro ρ v
    rw [recOn_iff]
    simp only [Derives.recNat_iff, ih1]
    exact exists_congr fun n => and_congr_right fun _ => ⟨iter_congr fun _ => ih2.mp, iter_congr fun _ => ih2.mpr⟩
  | case9 => exact .rfl

/-! ## The query with its cases -/

/-- **The two cases of the first named number that the query matches on**, if there is one that is `full`. -/
def toss : {Γ : Ctx} → {a : Ty} → Sure Γ → Tm Γ a → Option (Tm Γ a × Tm Γ a)
  | _, _, T, .let_ (a := .nat) e body =>
    if matched .here body && full T e then some (.let_ e (zeroAt .here body), .let_ e (succAt .here body))
    else (toss (T.cons (full T e)) body).map fun c => (.let_ e c.1, .let_ e c.2)
  | _, _, T, .let_ e body => (toss (T.cons (full T e)) body).map fun c => (.let_ e c.1, .let_ e c.2)
  | _, _, T, .guard c e => (toss T e).map fun d => (.guard c d.1, .guard c d.2)
  | _, _, _, _ => none

/-- A name with a total value as far as `full` says it: no total result is lost. -/
theorem let_full {Γ : Ctx} {a b : Ty} {T : Sure Γ} {e : Tm Γ b} {body : Tm (b :: Γ) a} {ρ : Env Γ} (hT : T.Holds ρ) {v : Val a} :
    Derives ρ (.let_ e body) v ↔ ∃ u, Derives ρ e u ∧ (full T e = true → Total u) ∧ Derives (.cons u ρ) body v := by
  rw [Derives.let_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    by_cases hf : full T e = true
    · obtain ⟨w, hw, hl, hd⟩ := full_total T e hf hT hu
      exact ⟨w, hd, fun _ => hw, Derives.env_mono h (.cons hl fun _ _ => .refl _)⟩
    · exact ⟨u, hu, fun h => (hf h).elim, h⟩
  · rintro ⟨u, hu, _, h⟩; exact ⟨u, hu, h⟩

theorem toss_let {Γ : Ctx} {a b : Ty} {T : Sure Γ} {e : Tm Γ b} {body l r : Tm (b :: Γ) a} {ρ : Env Γ} (hT : T.Holds ρ) {v : Val a}
    (h : ∀ u, Derives ρ e u → (full T e = true → Total u) → ((Derives (.cons u ρ) l v ∨ Derives (.cons u ρ) r v) ↔ Derives (.cons u ρ) body v)) :
    (Derives ρ (.let_ e l) v ∨ Derives ρ (.let_ e r) v) ↔ Derives ρ (.let_ e body) v := by
  rw [let_full hT, let_full hT, let_full hT]
  constructor
  · rintro (⟨u, hu, ht, hd⟩ | ⟨u, hu, ht, hd⟩)
    · exact ⟨u, hu, ht, (h u hu ht).mp (.inl hd)⟩
    · exact ⟨u, hu, ht, (h u hu ht).mp (.inr hd)⟩
  · rintro ⟨u, hu, ht, hd⟩
    exact ((h u hu ht).mpr hd).elim (fun hd => .inl ⟨u, hu, ht, hd⟩) fun hd => .inr ⟨u, hu, ht, hd⟩

theorem toss_iff {Γ : Ctx} {a : Ty} (T : Sure Γ) (e : Tm Γ a) : ∀ {c : Tm Γ a × Tm Γ a}, toss T e = some c → ∀ {ρ : Env Γ} {v : Val a}, T.Holds ρ → Total v → ((Derives ρ c.1 v ∨ Derives ρ c.2 v) ↔ Derives ρ e v) := by
  fun_induction toss T e with
  | case1 _ _ T e body h =>
    rintro _ ⟨⟩ ρ v hT hv
    exact toss_let hT fun u _ ht => halves_iff (ρ := .cons u ρ) (ht (Bool.and_eq_true_iff.mp h).2) hv
  | case2 _ _ T e body _ ih =>
    intro c h ρ v hT hv
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toss_let hT fun u _ ht => ih hd (hT.cons ht) hv
  | case3 _ _ T _ e body _ ih =>
    intro c h ρ v hT hv
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact toss_let hT fun u _ ht => ih hd (hT.cons ht) hv
  | case4 _ _ T c e ih =>
    intro d h ρ v hT hv
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    have hb : v ≠ .bot := fun h => by rw [h] at hv; cases hv
    simp only [Derives.guard_iff, hb, false_or, ← and_or_left, ih hd hT hv]
  | case5 => intro _ h; cases h

/-- The numbers in the environment, the innermost first. -/
def numbers : (Γ : Ctx) → List (Var Γ .nat)
  | [] => []
  | .nat :: Γ => .here :: (numbers Γ).map .there
  | _ :: Γ => (numbers Γ).map .there

/-- **An input comes first, and then the names from the outside.** -/
def first {Γ : Ctx} {a : Ty} (T : Sure Γ) (e : Tm Γ a) : Option (Tm Γ a × Tm Γ a) := match (numbers Γ).find? fun x => T _ x && matched x e with
  | some x => some (zeroAt x e, succAt x e)
  | none => toss T e

theorem first_iff {Γ : Ctx} {a : Ty} {T : Sure Γ} {e : Tm Γ a} {c : Tm Γ a × Tm Γ a} (h : first T e = some c) {ρ : Env Γ} {v : Val a} (hT : T.Holds ρ) (hv : Total v) : (Derives ρ c.1 v ∨ Derives ρ c.2 v) ↔ Derives ρ e v := by
  unfold first at h
  split at h
  · rename_i x hx
    cases h
    exact halves_iff (hT _ x (Bool.and_eq_true_iff.mp (List.find?_some (p := fun x => T _ x && matched x e) hx)).1) hv
  · exact toss_iff T e h hT hv

/-- How a case came about. -/
inductive Step where
  /-- The alternative `i + 1` of `n` of a choice. -/
  | way (i n : Nat)
  /-- The next number that is matched on is 0. -/
  | zero
  /-- It is a successor. -/
  | succ
  deriving DecidableEq, Repr

/-- **The cases of one alternative.** The numbers are taken one after the other, and a branch may have alternatives and numbers of its own. So one that is matched on only in a branch has cases only there. After a choice each alternative is looked at afresh, since it may need a name that the others don't (`front`). `fuel` bounds how many numbers are taken. -/
def cases {Γ : Ctx} {a : Ty} (T : Sure Γ) : Nat → List Step → Tm Γ a → List (List Step × Tm Γ a)
  | 0, p, b => [(p, b)]
  | fuel + 1, p, b => match ways (front b) with
    | [c] => match first T c with
      | some d => cases T fuel (p ++ [.zero]) d.1 ++ cases T fuel (p ++ [.succ]) d.2
      | none => [(p, c)]
    | bs => bs.zipIdx.flatMap fun (c, i) => cases T fuel (p ++ [.way i bs.length]) c

theorem cases_iff {Γ : Ctx} {a : Ty} {T : Sure Γ} {ρ : Env Γ} {v : Val a} (hT : T.Holds ρ) (hv : Total v) : ∀ (fuel : Nat) (p : List Step) (b : Tm Γ a), (∃ c ∈ cases T fuel p b, Derives ρ c.2 v) ↔ Derives ρ b v
  | 0, p, b => by simp [cases]
  | fuel + 1, p, b => by
    rw [← front_iff b hv, M178Ways.derives_iff (front b)]
    unfold cases
    split
    · rename_i c hc
      rw [hc]
      simp only [List.mem_singleton, exists_eq_left]
      split
      · rename_i d hd
        rw [← first_iff hd hT hv, ← cases_iff hT hv fuel (p ++ [Step.zero]) d.1, ← cases_iff hT hv fuel (p ++ [Step.succ]) d.2]
        simp only [List.mem_append, or_and_right, exists_or]
      · simp
    · constructor
      · rintro ⟨d, hd, h⟩
        obtain ⟨c, hc, hd⟩ := List.mem_flatMap.mp hd
        exact ⟨c.1, List.fst_mem_of_mem_zipIdx hc, (cases_iff hT hv fuel _ c.1).mp ⟨d, hd, h⟩⟩
      · rintro ⟨c, hc, h⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨d, hd, h⟩ := (cases_iff hT hv fuel _ _).mpr h
        exact ⟨d, List.mem_flatMap.mpr ⟨(_, i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), hd⟩, h⟩

/-- **A case that ends in `failed`, behind its names and guards, ends in a guard that never holds**: `1 ≤ 0`. A branch that can't be is often written as `failed`, and no reader reads that, but each of them reads such a guard. -/
def shut : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, .nat, .failed => .guard (.atom .le [] 1) .nzero
  | _, _, .let_ e body => .let_ e (shut body)
  | _, _, .guard c e => .guard c (shut e)
  | _, _, e => e

theorem shut_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ (shut e) v ↔ Derives ρ e v := by
  fun_induction shut e with
  | case1 =>
    intro ρ v
    rw [Derives.guard_iff, Derives.failed_iff, Derives.atom_one_iff]
    refine ⟨fun h => h.elim id ?_, .inl⟩
    rintro ⟨⟨_, ⟨⟩, h⟩, _⟩
    cases h
  | case2 _ _ _ _ body ih => intro ρ v; simp only [Derives.let_iff, ih]
  | case3 _ _ _ e ih => intro ρ v; simp only [Derives.guard_iff, ih]
  | case4 => exact .rfl

/-- Each number that is taken gives one more alternative at least, and the command searches eight (`M178Find.maxWays`). So more wouldn't help. -/
def most : Nat := 8

/-- Every input is total. -/
def inputs (Γ : Ctx) : Sure Γ := fun _ _ => true

/-- **The query written out once for each of its cases.** -/
def split {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := match (cases (inputs Γ) most [] (name e)).map fun c => shut (front c.2) with
  | [] => e
  | b :: bs => gather b bs

/-- **The same total values where the inputs are total**: both directions. -/
theorem split_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) {ρ : Env Γ} (hρ : (inputs Γ).Holds ρ) {v : Val a} (hv : Total v) : Derives ρ (split e) v ↔ Derives ρ e v := by
  have h : (∃ c ∈ (cases (inputs Γ) most [] (name e)).map fun c => shut (front c.2), Derives ρ c v) ↔ Derives ρ e v := by
    rw [← name_iff e, ← cases_iff hρ hv most [] (name e)]
    constructor
    · rintro ⟨_, hc, h⟩
      obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc
      exact ⟨c, hm, (front_iff _ hv).mp ((shut_iff _).mp h)⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, (shut_iff _).mpr ((front_iff _ hv).mpr h)⟩
  unfold split
  split
  · rfl
  · rename_i b bs hb
    rw [M219Split.gather_iff, ← hb]
    exact h

/-- What a reply about the split query needs in order to be one about the query. -/
theorem same_split {Γ : Ctx} {a : Ty} {ρ : Env Γ} (hρ : (inputs Γ).Holds ρ) (e : Tm Γ a) : M202Front.Same ρ e (split e) := fun _ hv => split_iff e hρ hv

end Cleap.Bridge.M226Number
