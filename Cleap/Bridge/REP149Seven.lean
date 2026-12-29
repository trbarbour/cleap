import Cleap.Bridge.REP149Names
import Cleap.Bridge.REP141Faces

/-!
# Cleap.Bridge.REP149Seven: the two absent lists beside the empty one (step REP149)

doc/TASK-LEAN-AFTER-1314.md; doc/DESIGN.md D24, D33, Q22. The extra lists of a table are the empty one and two absent lists `p`
and `q` (`With₀`, step REP141). A letter `x` that is in `q` alone gives a table without `x`, with one absent list `p`. So what is
known about such tables limits the pairs `p`, `q`.

* `With₀.exact`: this table, with exact counts.
* **`With₀.same_letters`**: if no such smaller table exists, `p` and `q` have the same letters. This is the local hypothesis
  of the brief, and nothing is assumed about the number of fields.
* **`With₀.not_two`**: two lists with the same two letters are impossible. This needs no search.
* `Exact.not_empty`: `p` isn't empty.
-/

namespace Cleap.Trace.Obs.FieldsEnv

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

open Rest Bij

/-- The absent list isn't empty. -/
theorem Bij.Exact.not_empty {F : List α → Prop} (h : Exact [] xs F) (h₀ : xs ≠ []) : False := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil xs h₀
  obtain ⟨w, v, hw, hv, ne, e₁, e₂⟩ := h.lone.two m hm
  have one {w : List α} (hw : F w) (e : without m w = without m []) : w = [m] := by
    match w, hw, e with
    | [], hw, _ => exact (h.lone.none hw).elim
    | x :: w, hw, e =>
      have all : ∀ y ∈ x :: w, y = m := fun y hy => Decidable.byContradiction fun ne => by
        have := mem_without.mpr ⟨hy, ne⟩
        rw [e] at this; cases this
      have hn := (h.lone.word _ hw).1
      match w, all, hn with
      | [], all, _ => rw [all x List.mem_cons_self]
      | y :: w, all, hn =>
        exact ((List.nodup_cons.mp hn).1 (by
          rw [all x List.mem_cons_self, ← all y (.tail _ (.head _))]; exact .head _)).elim
  exact ne ((one hw e₁).trans (one hv e₂).symm)

omit [DecidableEq α] in
/-- A list without repetition whose only letter is `a`. -/
theorem single_of {a : α} : ∀ {l : List α}, l.Nodup → a ∈ l → (∀ x ∈ l, x = a) → l = [a]
  | [x], _, _, h => by rw [h x List.mem_cons_self]
  | x :: y :: l, hn, _, h => ((List.nodup_cons.mp hn).1 (by
      rw [h x List.mem_cons_self, ← h y (.tail _ (.head _))]; exact .head _)).elim

namespace Rest.With₀

/-- **Without a letter of `q` alone** the table has the empty list and `p` as its extra lists. -/
theorem exact (h : With₀ ws xs p q) (hn : xs.Nodup) {x : α} (hp : x ∉ p) (hq : x ∈ q) (h₀ : without x xs ≠ []) :
    Exact p (without x xs) (· ∈ (FieldsEnv.keep (without x xs) ws).erase []) := by
  have F := h.surplus.face hn h.over x
  rw [left_cons_of hp, left_cons_not hq, left_cons_of List.not_mem_nil, show left x ([] : List (List α)) = [] from rfl] at F
  have c := h.clean p List.mem_cons_self
  exact exact_of F (hn.sublist List.filter_sublist) h₀ (h.distinct.sublist List.filter_sublist)
    ⟨c.1, fun y hy => mem_without.mpr ⟨c.2 y hy, fun e => hp (e ▸ hy)⟩⟩ fun hw => h.absent.1 (mem_keep.mp hw).1

/-- **If no smaller table has the empty list and one absent list as its extra lists, both lists have the same letters.** -/
theorem same_letters (h : With₀ ws xs p q) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length)
    (no : ∀ r ys F, ys.Nodup → ys.length + 1 = xs.length → r.Nodup → (∀ x ∈ r, x ∈ ys) → ¬ Exact (α := α) r ys F) :
    ∀ x, x ∈ p ↔ x ∈ q := by
  have one {p q : List α} (h : With₀ ws xs p q) : ∀ x ∈ q, x ∈ p := fun x hx => Decidable.byContradiction fun hp => by
    have l := without_length hn ((h.clean q (.tail _ (.head _))).2 x hx)
    have h₀ : without x xs ≠ [] := fun e => by rw [e, List.length_nil] at l; omega
    have c := h.clean p (.head _)
    exact no p _ _ (hn.sublist List.filter_sublist) l c.1 (fun y hy => mem_without.mpr ⟨c.2 y hy, fun e => hp (e ▸ hy)⟩)
      (h.exact hn hp hx h₀)
  exact fun x => ⟨one h.swap x, one h x⟩

/-- **The two lists don't have the same two letters.** Without the second letter both leave the first one alone, so three
tails would do so: this letter alone, and it with the other one before and behind. But one of these is `p`. -/
theorem not_two (h : With₀ ws xs p q) (h₂ : p.length = 2) (same : ∀ x, x ∈ p ↔ x ∈ q) : False := by
  match p, h₂, h, same with
  | [a, b], _, h, same =>
    have cp := h.clean _ (.head _)
    have cq := h.clean q (.tail _ (.head _))
    have ab : a ≠ b := fun e => (List.nodup_cons.mp cp.1).1 (e ▸ .head _)
    have ep : without b [a, b] = [a] := by rw [without_other ab, without_same]; rfl
    have eq : without b q = [a] := single_of (cq.1.sublist List.filter_sublist)
      (mem_without.mpr ⟨(same a).mp (.head _), ab⟩) fun x hx => by
        obtain ⟨hx, ne⟩ := mem_without.mp hx
        rcases List.mem_cons.mp ((same x).mpr hx) with e | hx
        · exact e
        · exact (ne (List.mem_singleton.mp hx)).elim
    have P := h.surplus.all b (cp.2 b (.tail _ (.head _)))
    have t : [a] ∈ Extra.targets xs b := Extra.mem_targets.mpr ⟨List.nodup_cons.mpr ⟨nofun, .nil⟩, fun x hx =>
      List.mem_singleton.mp hx ▸ ⟨cp.2 a (.head _), ab⟩⟩
    -- The value `[a]` comes three times.
    obtain ⟨r, hr⟩ : ∃ r, (ws.map (without b)).Perm ([a] :: [a] :: [a] :: r) := by
      refine ⟨without b [] :: (Extra.targets xs b).erase [a], P.trans ?_⟩
      rw [List.map_cons, List.map_cons, List.map_cons, ep, eq]
      exact (((List.Perm.cons _ (perm_front t)).trans (List.Perm.swap ..)).cons _).cons _
    have out {ws : List (List α)} {r : List (List α)} (h : (ws.map (without b)).Perm ([a] :: r)) :
        ∃ w ws', ws.Perm (w :: ws') ∧ without b w = [a] ∧ (ws'.map (without b)).Perm r := by
      obtain ⟨w, hw, e⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
      have f := perm_front hw
      have g := (f.map (without b)).symm.trans h
      rw [List.map_cons, e] at g
      exact ⟨w, _, f, e, g.cons_inv⟩
    obtain ⟨u, ws₁, f₁, e₁, hr⟩ := out hr
    obtain ⟨v, ws₂, f₂, e₂, hr⟩ := out hr
    obtain ⟨w, ws₃, f₃, e₃, _⟩ := out hr
    have f := f₁.trans ((f₂.trans (f₃.cons v)).cons u)
    have d := f.nodup_iff.mp h.distinct
    obtain ⟨d₁, d⟩ := List.nodup_cons.mp d
    obtain ⟨d₂, _⟩ := List.nodup_cons.mp d
    have two {w : List α} (hw : w ∈ u :: v :: w :: ws₃ → w ∈ ws) (hm : w ∈ u :: v :: w :: ws₃) (e : without b w = [a]) :
        w = [a] ∨ w = [b, a] := by
      have hw := hw hm
      rcases Lone.from_one (h.surplus.nodup w hw) e with e | e | e
      · exact .inl e
      · exact .inr e
      · exact (h.absent.1 (e ▸ hw)).elim
    have mu : u ∈ ws := f.mem_iff.mpr (.head _)
    have mv : v ∈ ws := f.mem_iff.mpr (.tail _ (.head _))
    have mw : w ∈ ws := f.mem_iff.mpr (.tail _ (.tail _ (.head _)))
    have uv : u ≠ v := fun e => d₁ (e ▸ .head _)
    have uw : u ≠ w := fun e => d₁ (e ▸ .tail _ (.head _))
    have vw : v ≠ w := fun e => d₂ (e ▸ .head _)
    have k {w : List α} (hw : w ∈ ws) (e : without b w = [a]) : w = [a] ∨ w = [b, a] := two (fun _ => hw) (by simp) e
    rcases k mu e₁ with a₁ | a₁ <;> rcases k mv e₂ with a₂ | a₂ <;> rcases k mw e₃ with a₃ | a₃ <;>
      first
      | exact uv (a₁.trans a₂.symm)
      | exact uw (a₁.trans a₃.symm)
      | exact vw (a₂.trans a₃.symm)

end Rest.With₀

end Cleap.Trace.Obs.FieldsEnv
