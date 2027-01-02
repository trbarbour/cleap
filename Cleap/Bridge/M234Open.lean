import Cleap.Bridge.M225Lower
import Cleap.Bridge.M226Number

/-!
# Cleap.Bridge.M234Open: a `match` on a sum whose second part may have no value (step M234, an experiment)

doc/TASK-LEAN-AFTER-1763.md M234; doc/reports/REPORT-M234.md. Step M226 writes a `match` on a number out as two cases: the number is 0, or `p + 1` for a new unknown `p`. That needs a total value of the number. In

```
let y : N := (atom!(3 ≤ hi) &> w)
match add n y with | .zero => … | .succ p => …
```

`y` has no value where its guard fails, and then `n + y` has none either. But it still is a successor if `n` is, since addition looks at `n` first. So M226 leaves this `match` alone.

* **`on s z f`: the `match` looks at what the sum looks at**: first at `n`, and only where that is 0 at `y`. Where `n` is `p + 1`, the predecessor is `p + y`, a name that only a branch which uses it looks at.
* **`on_iff`: the same values, total or not, in every environment.** Nothing is assumed about `y`.
* `sink`: the same for each `match` on a name whose value is such a sum (`sink_iff`). A sum, a name and a successor have one best value (`best`), so writing the sum again in place of its name is the same.
* `go`: step M226's cases, and `open_` where these leave a `match` unread. What they read already stays as it was.
* **`split_iff`: where the inputs are total, the query so written has the same total values.**
-/

namespace Cleap.Bridge.M234Open

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives Ren Iter)
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.M211Each (gather)
open Cleap.Bridge.M225Lower (lower unskip lower_eq undoes_skip)
open Cleap.Bridge.M226Front (front front_iff isSum)
open Cleap.Bridge.M226Number (Step Sure inputs most name name_iff first first_iff shut shut_iff isVar isVar_eq matched plain skip_iff skip_iff1)

/-! ## One `match` -/

/-- **`match s with | 0 => z | p + 1 => f`, where the `match` looks at the first part of a sum `s` before the second.** Only for a number `s`; the last line is there because Lean wants to see every type. -/
def on : {Γ : Ctx} → {a c : Ty} → Tm Γ a → Tm Γ c → Tm (.nat :: Γ) c → Tm Γ c
  | _, _, _, .nzero, z, _ => z
  | _, _, _, .succ e, _, f => .let_ e f
  | _, .nat, _, .recNat s y g, z, f =>
    if isSum g then on s (on y z f) (.let_ (.recNat (.var .here) (y.rename Ren.skip) (.succ (.var .here))) (f.rename Ren.skip.lift)) else .caseNat (.recNat s y g) z f
  | _, .nat, _, s, z, f => .caseNat s z f
  | _, _, _, _, z, _ => z

theorem isSum_eq {Γ : Ctx} {g : Tm (.nat :: .nat :: Γ) .nat} (h : isSum g = true) : g = .succ (.var .here) := by
  unfold isSum at h
  split at h
  · rfl
  · cases h

theorem iter_mono {Γ : Ctx} {c : Ty} {ρ : Env Γ} {z : Tm Γ c} {f : Tm (c :: .nat :: Γ) c} {n : Val .nat} {u v : Val c} (hi : Iter ρ z f n v) (hl : u ⊑ v) : Iter ρ z f n u := by
  cases hi with
  | bot => cases hl; exact .bot
  | zero h => exact .zero (h.mono hl)
  | succ hi h => exact .succ hi (h.mono hl)

/-- What a sum is, one step at a time. The second part is only looked at where the first is 0. -/
theorem sum_zero {Γ : Ctx} {ρ : Env Γ} {s y : Tm Γ .nat} : Derives ρ (.recNat s y (.succ (.var .here))) .nzero ↔ Derives ρ s .nzero ∧ Derives ρ y .nzero := by
  rw [Derives.recNat_iff]
  constructor
  · rintro ⟨n, hn, hi⟩
    cases hi with
    | zero h => exact ⟨hn, h⟩
    | succ _ h => rcases Derives.succ_iff.mp h with h | ⟨_, h, _⟩ <;> cases h
  · exact fun ⟨hs, hy⟩ => ⟨_, hs, .zero hy⟩

theorem sum_succ {Γ : Ctx} {ρ : Env Γ} {s y : Tm Γ .nat} {u : Val .nat} : Derives ρ (.recNat s y (.succ (.var .here))) (.succ u) ↔
    (Derives ρ s .nzero ∧ Derives ρ y (.succ u)) ∨ ∃ m, Derives ρ s (.succ m) ∧ Derives (.cons m ρ) (.recNat (.var .here) (y.rename Ren.skip) (.succ (.var .here))) u := by
  have move (m : Val .nat) (n u : Val .nat) : Iter (.cons m ρ) (y.rename Ren.skip) (.succ (.var .here)) n u ↔ Iter ρ y (.succ (.var .here)) n u :=
    ⟨M226Number.iter_iff (fun _ => (skip_iff y m).mp) fun _ _ _ h => by simpa only [Derives.succ_iff, Derives.var_iff, Env.get] using h,
     M226Number.iter_iff (fun _ => (skip_iff y m).mpr) fun _ _ _ h => by simpa only [Derives.succ_iff, Derives.var_iff, Env.get] using h⟩
  rw [Derives.recNat_iff]
  constructor
  · rintro ⟨n, hn, hi⟩
    cases hi with
    | zero h => exact .inl ⟨hn, h⟩
    | succ hi h =>
      rcases Derives.succ_iff.mp h with h | ⟨_, h, hr⟩
      · cases h
      · cases h
        refine .inr ⟨_, hn, Derives.recNat_iff.mpr ⟨_, .var (.refl _), (move ..).mpr ?_⟩⟩
        exact iter_mono hi (Derives.var_iff.mp hr)
  · rintro (⟨hs, hy⟩ | ⟨m, hs, h⟩)
    · exact ⟨_, hs, .zero hy⟩
    · obtain ⟨n, hn, hi⟩ := Derives.recNat_iff.mp h
      exact ⟨_, hs, .succ (((move ..).mp hi).le (Derives.var_iff.mp hn)) (.succ (.var (.refl _)))⟩

theorem on_all {Γ : Ctx} {a c : Ty} (s : Tm Γ a) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) : ∀ (h : a = .nat) {ρ : Env Γ} {v : Val c}, Derives ρ (on s z f) v ↔ Derives ρ (.caseNat (h ▸ s) z f) v := by
  fun_induction on s z f with
  | case1 _ z f =>
    rintro ⟨⟩ ρ v
    rw [Derives.caseNat_iff]
    constructor
    · exact fun h => .inr (.inl ⟨.nzero, h⟩)
    · rintro (rfl | ⟨_, h⟩ | ⟨_, h, _⟩)
      · exact .bot
      · exact h
      · cases Derives.nzero_iff.mp h
  | case2 _ e z f =>
    rintro ⟨⟩ ρ v
    rw [Derives.caseNat_iff, Derives.let_iff]
    constructor
    · exact fun ⟨u, hu, h⟩ => .inr (.inr ⟨u, .succ hu, h⟩)
    · rintro (rfl | ⟨h, _⟩ | ⟨u, h, hf⟩)
      · exact ⟨_, .bot, .bot⟩
      · rcases Derives.succ_iff.mp h with h | ⟨_, h, _⟩ <;> cases h
      · rcases Derives.succ_iff.mp h with h | ⟨_, h, hu⟩ <;> cases h
        exact ⟨_, hu, hf⟩
  | case3 _ s y g hg z f ih1 ih2 =>
    rintro ⟨⟩ ρ v
    cases isSum_eq hg
    rw [ih2 rfl, Derives.caseNat_iff, ih1 rfl, Derives.caseNat_iff, Derives.caseNat_iff]
    simp only [Derives.let_iff, skip_iff1, sum_zero, sum_succ]
    constructor
    · rintro (h | ⟨hs, h | ⟨hy, h⟩ | ⟨u, hy, h⟩⟩ | ⟨m, hs, u, hu, h⟩)
      · exact .inl h
      · exact .inl h
      · exact .inr (.inl ⟨⟨hs, hy⟩, h⟩)
      · exact .inr (.inr ⟨u, .inl ⟨hs, hy⟩, h⟩)
      · exact .inr (.inr ⟨u, .inr ⟨m, hs, hu⟩, h⟩)
    · rintro (h | ⟨⟨hs, hy⟩, h⟩ | ⟨u, ⟨hs, hy⟩ | ⟨m, hs, hu⟩, h⟩)
      · exact .inl h
      · exact .inr (.inl ⟨hs, .inr (.inl ⟨hy, h⟩)⟩)
      · exact .inr (.inl ⟨hs, .inr (.inr ⟨u, hy, h⟩)⟩)
      · exact .inr (.inr ⟨m, hs, u, hu, h⟩)
  | case4 => rintro ⟨⟩ _ _; exact .rfl
  | case5 => rintro ⟨⟩ _ _; exact .rfl
  | case6 => rintro ⟨⟩; rename_i h; exact (h _ rfl .rfl).elim

/-- **The same values**, total or not. -/
theorem on_iff {Γ : Ctx} {c : Ty} (s : Tm Γ .nat) (z : Tm Γ c) (f : Tm (.nat :: Γ) c) {ρ : Env Γ} {v : Val c} : Derives ρ (on s z f) v ↔ Derives ρ (.caseNat s z f) v := on_all s z f rfl

/-! ## Each `match` on a name for the sum -/

/-- `w` is the best value of `s`: its values are `w` and what is below it. -/
def Best {Γ : Ctx} (ρ : Env Γ) (s : Tm Γ .nat) (w : Val .nat) : Prop := ∀ u, Derives ρ s u ↔ u ⊑ w

theorem Best.skip {Γ : Ctx} {ρ : Env Γ} {s : Tm Γ .nat} {w : Val .nat} (h : Best ρ s w) {b : Ty} (u : Val b) : Best (.cons u ρ) (s.rename Ren.skip) w := fun v => (skip_iff s u).trans (h v)

theorem succ_best {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {w : Val .nat} (h : Best ρ e w) : Best ρ (.succ e) (.succ w) := fun u => by
  rw [Derives.succ_iff]
  constructor
  · rintro (rfl | ⟨v, rfl, hv⟩)
    · exact .bot
    · exact .succ ((h v).mp hv)
  · intro hl
    cases hl with
    | bot => exact .inl rfl
    | succ hl => exact .inr ⟨_, rfl, (h _).mpr hl⟩

/-- **A name, a number, a successor and a sum of them have a best value.** -/
theorem best {Γ : Ctx} {a : Ty} (s : Tm Γ a) (ρ : Env Γ) : plain s = true → ∃ w, ∀ u, Derives ρ s u ↔ u ⊑ w := by
  fun_induction plain s with
  | case1 _ _ x => exact fun _ => ⟨ρ.get x, fun _ => Derives.var_iff⟩
  | case2 => exact fun _ => ⟨.nzero, fun _ => Derives.nzero_iff⟩
  | case3 _ e ih => exact fun h => let ⟨w, hw⟩ := ih ρ h; ⟨_, succ_best hw⟩
  | case4 _ _ s z f ih1 ih2 =>
    intro h
    obtain ⟨hf, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hs, hz⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨n, hn⟩ := ih1 ρ hs
    obtain ⟨m, hm⟩ := ih2 ρ hz
    unfold isSum at hf
    split at hf
    · have run : ∀ n : Val .nat, ∃ w, ∀ u, Iter ρ z (.succ (.var .here)) n u ↔ u ⊑ w := by
        refine fun n => Val.nat_ind (P := fun n => ∃ w, ∀ u, Iter ρ z (.succ (.var .here)) n u ↔ u ⊑ w) ?_ ?_ ?_ n
        · refine ⟨.bot, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
          · cases h; exact .bot
          · cases h; exact .bot
        · refine ⟨m, fun u => ⟨fun h => ?_, fun h => .zero ((hm u).mpr h)⟩⟩
          cases h with
          | bot => exact .bot
          | zero h => exact (hm u).mp h
        · rintro n ⟨w, hw⟩
          refine ⟨.succ w, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
          · cases h with
            | bot => exact .bot
            | succ hi h =>
              rcases Derives.succ_iff.mp h with rfl | ⟨_, rfl, hr⟩
              · exact .bot
              · exact .succ ((hw _).mp (iter_mono hi (Derives.var_iff.mp hr)))
          · cases h with
            | bot => exact .bot
            | succ h => exact .succ ((hw _).mpr h) (.succ (.var (.refl _)))
      obtain ⟨w, hw⟩ := run n
      refine ⟨w, fun u => ?_⟩
      rw [Derives.recNat_iff, ← hw]
      exact ⟨fun ⟨k, hk, hi⟩ => hi.le ((hn k).mp hk), fun h => ⟨n, (hn n).mpr (.refl _), h⟩⟩
    · cases hf
  | case5 => intro h; cases h

/-- **Each `match` on `x` looks at the parts of `s`**, in every place where `x` is in sight. -/
def sink : {Γ : Ctx} → {a : Ty} → Var Γ .nat → Tm Γ .nat → Tm Γ a → Tm Γ a
  | _, _, x, s, .caseNat t z f => let (z, f) := (sink x s z, sink (.there x) (s.rename Ren.skip) f); if isVar x t then on s z f else .caseNat (sink x s t) z f
  | _, _, x, s, .caseBit t l r => .caseBit (sink x s t) (sink x s l) (sink x s r)
  | _, _, x, s, .let_ e body => .let_ (sink x s e) (sink (.there x) (s.rename Ren.skip) body)
  | _, _, x, s, .guard c e => .guard c (sink x s e)
  | _, _, x, s, .choice l r => .choice (sink x s l) (sink x s r)
  | _, _, x, s, .succ e => .succ (sink x s e)
  | _, _, x, s, .recNat t z f => .recNat (sink x s t) (sink x s z) f
  | _, _, _, _, e => e

theorem sink_iff {Γ : Ctx} {a : Ty} (x : Var Γ .nat) (s : Tm Γ .nat) (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Best ρ s (ρ.get x) → (Derives ρ (sink x s e) v ↔ Derives ρ e v) := by
  fun_induction sink x s e with
  | case1 _ _ x s t z f _ _ hp ht ih1 ih2 =>
    intro ρ v h
    cases hp
    cases isVar_eq ht
    rw [on_iff, Derives.caseNat_iff, Derives.caseNat_iff, ih1 h]
    simp only [h _, Derives.var_iff]
    exact or_congr_right (or_congr_right (exists_congr fun u => and_congr_right fun _ => ih2 (ρ := .cons u ρ) (h.skip u)))
  | case2 _ _ x s t z f _ _ hp _ ih1 ih2 ih3 =>
    intro ρ v h
    cases hp
    rw [Derives.caseNat_iff, Derives.caseNat_iff, ih1 h, ih3 h]
    exact or_congr_right (or_congr_right (exists_congr fun u => and_congr (ih3 h) (ih2 (ρ := .cons u ρ) (h.skip u))))
  | case3 _ _ x s t l r ih1 ih2 ih3 => intro ρ v h; rw [Derives.caseBit_iff, Derives.caseBit_iff, ih1 h, ih1 h, ih2 h, ih3 h]
  | case4 _ _ x s _ e body ih1 ih2 => intro ρ v h; simp only [Derives.let_iff, ih1 h]; exact exists_congr fun u => and_congr_right fun _ => ih2 (ρ := .cons u ρ) (h.skip u)
  | case5 _ _ x s c e ih => intro ρ v h; simp only [Derives.guard_iff, ih h]
  | case6 _ _ x s l r ih1 ih2 => intro ρ v h; rw [Derives.choice_iff, Derives.choice_iff, ih1 h, ih2 h]
  | case7 _ x s e ih => intro ρ v h; simp only [Derives.succ_iff, ih h]
  | case8 _ _ x s t z f ih1 ih2 =>
    intro ρ v h
    simp only [Derives.recNat_iff, ih1 h]
    exact exists_congr fun n => and_congr_right fun _ => ⟨M226Number.iter_congr fun _ => (ih2 h).mp, M226Number.iter_congr fun _ => (ih2 h).mpr⟩
  | case9 => exact fun _ => .rfl

/-- **The first name for a plain term that is matched on is opened**, if there is one behind the names and guards in front. -/
def open_ : {Γ : Ctx} → {a : Ty} → Tm Γ a → Option (Tm Γ a)
  | _, _, .let_ (a := .nat) e body => if matched .here body && plain e then some (.let_ e (sink .here (e.rename Ren.skip) body)) else (open_ body).map (.let_ e)
  | _, _, .let_ e body => (open_ body).map (.let_ e)
  | _, _, .guard c e => (open_ e).map (.guard c)
  | _, _, _ => none

/-- **The same values**, total or not. -/
theorem open_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {e' : Tm Γ a}, open_ e = some e' → ∀ {ρ : Env Γ} {v : Val a}, Derives ρ e' v ↔ Derives ρ e v := by
  fun_induction open_ e with
  | case1 _ _ e body h =>
    rintro _ ⟨⟩ ρ v
    obtain ⟨w, hw⟩ := best e ρ (Bool.and_eq_true_iff.mp h).2
    have up {b : Tm (.nat :: _) _} : Derives ρ (.let_ e b) v ↔ Derives (.cons w ρ) b v := by
      rw [Derives.let_iff]
      exact ⟨fun ⟨u, hu, hb⟩ => Derives.env_mono hb (.cons ((hw u).mp hu) fun _ _ => .refl _), fun hb => ⟨w, (hw w).mpr (.refl _), hb⟩⟩
    rw [up, up]
    exact sink_iff (ρ := .cons w ρ) .here _ body (Best.skip (w := w) hw w)
  | case2 _ _ e body _ ih =>
    intro e' h ρ v
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Derives.let_iff, ih hb]
  | case3 _ _ _ e body _ ih =>
    intro e' h ρ v
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Derives.let_iff, ih hb]
  | case4 _ _ c e ih =>
    intro e' h ρ v
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Derives.guard_iff, ih hb]
  | case5 => intro _ h; cases h

/-! ## Names that are left over -/

/-- **Each name that nothing uses any more is left out**, whatever its value: `y`, where only `p` is looked at. -/
def prune : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .let_ e body => (lower unskip (prune body)).getD (.let_ e (prune body))
  | _, _, .guard c e => .guard c (prune e)
  | _, _, .choice l r => .choice (prune l) (prune r)
  | _, _, e => e

theorem prune_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ {ρ : Env Γ} {v : Val a}, Derives ρ (prune e) v ↔ Derives ρ e v := by
  fun_induction prune e with
  | case1 _ _ _ e body ih =>
    intro ρ v
    have hb : Derives ρ (.let_ e (prune body)) v ↔ Derives ρ (.let_ e body) v := by simp only [Derives.let_iff, ih]
    cases h : lower unskip (prune body) with
    | none => exact hb
    | some b =>
      rw [← hb, ← lower_eq unskip (prune body) undoes_skip h]
      exact Derives.let_unused_iff.symm
  | case2 _ _ c e ih => intro ρ v; simp only [Derives.guard_iff, ih]
  | case3 _ _ l r ih1 ih2 => intro ρ v; rw [Derives.choice_iff, Derives.choice_iff, ih1, ih2]
  | case4 => exact .rfl

/-! ## The cases -/

/-- What is left to do: how the term came about, whether a name was opened on the way, and the term. -/
structure Todo (Γ : Ctx) (a : Ty) where
  path : List Step
  opened : Bool
  term : Tm Γ a

/-- What the names of a term have in front, and without the names that an opened `match` left over. -/
def tidy {Γ : Ctx} {a : Ty} (t : Todo Γ a) : Tm Γ a := if t.opened then prune (front t.term) else front t.term

theorem tidy_iff {Γ : Ctx} {a : Ty} (t : Todo Γ a) {ρ : Env Γ} {v : Val a} (hv : Total v) : Derives ρ (tidy t) v ↔ Derives ρ t.term v := by
  unfold tidy
  split
  · exact (prune_iff _).trans (front_iff _ hv)
  · exact front_iff _ hv

/-- **The cases, as in step M226, and a name is opened where these leave a `match`.** `none` if there are more than `most`: each term that is left is one at least. -/
def go {Γ : Ctx} {a : Ty} (T : Sure Γ) : Nat → List (Todo Γ a) → List (Todo Γ a) → Option (List (Todo Γ a))
  | _, found, [] => some found.reverse
  | 0, _, _ => none
  | fuel + 1, found, t :: todo =>
    if found.length + todo.length + 1 > most then none else match ways (tidy t) with
      | [c] => match first T c with
        | some d => go T fuel found (⟨t.path ++ [.zero], t.opened, d.1⟩ :: ⟨t.path ++ [.succ], t.opened, d.2⟩ :: todo)
        | none => match open_ c with
          | some c => go T fuel found (⟨t.path, true, c⟩ :: todo)
          | none => go T fuel (⟨t.path, t.opened, shut (tidy { t with term := c })⟩ :: found) todo
      | cs => go T fuel found (cs.zipIdx.map (fun (c, i) => ⟨t.path ++ [.way i cs.length], t.opened, c⟩) ++ todo)

/-- One of the terms has the value. -/
def Some_ {Γ : Ctx} {a : Ty} (ρ : Env Γ) (v : Val a) (ts : List (Todo Γ a)) : Prop := ∃ t ∈ ts, Derives ρ t.term v

theorem some_cons {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} {t : Todo Γ a} {ts : List (Todo Γ a)} : Some_ ρ v (t :: ts) ↔ Derives ρ t.term v ∨ Some_ ρ v ts := by
  simp only [Some_, List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- **No total result is lost, and none is new.** -/
theorem go_iff {Γ : Ctx} {a : Ty} {T : Sure Γ} {ρ : Env Γ} {v : Val a} (hT : T.Holds ρ) (hv : Total v) (fuel : Nat) (found todo : List (Todo Γ a)) :
    ∀ {ts}, go T fuel found todo = some ts → (Some_ ρ v ts ↔ Some_ ρ v found ∨ Some_ ρ v todo) := by
  have one {t : Todo Γ a} {c : Tm Γ a} (hw : ways (tidy t) = [c]) : Derives ρ c v ↔ Derives ρ t.term v := by
    rw [← tidy_iff t hv, M178Ways.derives_iff (tidy t), hw]; simp only [List.mem_singleton, exists_eq_left]
  fun_induction go T fuel found todo with
  | case1 _ found => rintro _ ⟨⟩; simp only [Some_, List.mem_reverse, List.not_mem_nil, false_and, exists_false, or_false]
  | case2 => intro _ h; cases h
  | case3 => intro _ h; cases h
  | case4 fuel found t todo _ c hw d hd ih =>
    intro ts h
    rw [ih h, some_cons, some_cons, some_cons, ← or_assoc (a := Derives ρ d.1 v), first_iff hd hT hv, one hw]
  | case5 fuel found t todo _ c hw hd c' hc ih => intro ts h; rw [ih h, some_cons, some_cons, open_iff c hc, one hw]
  | case6 fuel found t todo _ c hw hd hc ih =>
    intro ts h
    rw [ih h, some_cons, some_cons, shut_iff, tidy_iff _ hv, one hw, or_assoc, or_left_comm]
  | case7 fuel found t todo _ _ ih =>
    intro ts h
    have all : Some_ ρ v ((ways (tidy t)).zipIdx.map (fun (c, i) => (⟨t.path ++ [.way i (ways (tidy t)).length], t.opened, c⟩ : Todo Γ a)) ++ todo) ↔ Derives ρ t.term v ∨ Some_ ρ v todo := by
      rw [← tidy_iff t hv, M178Ways.derives_iff (tidy t)]
      simp only [Some_, List.mem_append, or_and_right, exists_or, List.mem_map]
      refine or_congr_left ⟨?_, ?_⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩; exact ⟨p.1, List.fst_mem_of_mem_zipIdx hp, h⟩
      · rintro ⟨c, hc, h⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact ⟨_, ⟨(_, i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩, h⟩
    rw [ih h, all, some_cons]

/-- The cases of a query, or none if there are too many. Each step makes one more, opens a name or finishes a case. -/
def cases {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Option (List (Todo Γ a)) := go (inputs Γ) (8 * most) [] [⟨[], false, name e⟩]

/-- **The query written out once for each of its cases**, or as it was where there are too many. -/
def split {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := match cases e with
  | some (t :: ts) => gather t.term (ts.map (·.term))
  | _ => e

/-- **The same total values where the inputs are total**: both directions. -/
theorem split_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) {ρ : Env Γ} (hρ : (inputs Γ).Holds ρ) {v : Val a} (hv : Total v) : Derives ρ (split e) v ↔ Derives ρ e v := by
  unfold split
  split
  · rename_i t ts h
    have h := go_iff hρ hv _ _ _ h
    rw [some_cons, some_cons, name_iff] at h
    simp only [Some_, List.not_mem_nil, false_and, exists_false, false_or, or_false] at h
    rw [M219Split.gather_iff, ← h]
    simp only [List.mem_cons, List.mem_map, or_and_right, exists_or, exists_eq_left, ← exists_and_right, and_assoc]
    exact or_congr_right ⟨fun ⟨_, t, ht, e, h⟩ => ⟨t, ht, e ▸ h⟩, fun ⟨t, ht, h⟩ => ⟨_, t, ht, rfl, h⟩⟩
  · rfl

end Cleap.Bridge.M234Open
