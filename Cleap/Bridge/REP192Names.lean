import Cleap.Bridge.REP110Reduce
import Cleap.Bridge.REP150Kinds
import Cleap.Bridge.REP112Weigh

/-!
# Cleap.Bridge.REP192Names: from fields that are numbers to any fields (step REP192)

doc/trace/REP192.md; results in doc/reports/REPORT-REP192.md. Steps REP191 to REP194 state in one wording which pairs of lists a table for
six fields can lack: `common`, `label` and **`Only`**. Step REP191 proposed it, and each step has its own copy, because they start
independently. `rename` is step REP191's lemma too.

**`only_none`**: if no table over numbers lacks such a pair, then none does over any fields.
-/

namespace Cleap.Trace.Obs.FieldsEnv.REP192

open Absent (pos pos_inj Word)

/-- **Other names for the fields**, different ones for different fields of the table. -/
theorem rename {α β : Type} [DecidableEq α] [DecidableEq β] {ws gone : List (List α)} {xs : List α} {f : α → β}
    (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (og : ∀ g ∈ gone, ∀ x ∈ g, x ∈ xs) (h : Lacks ws gone xs) :
    Lacks (ws.map (List.map f)) (gone.map (List.map f)) (xs.map f) := by
  have same {m : α} (hm : m ∈ xs) {u : List α} (hu : ∀ x ∈ u, x ∈ xs) {vs : List (List α)}
      (hv : ∀ v ∈ vs, ∀ x ∈ v, x ∈ xs) :
      serving (f m) (u.map f) (vs.map (List.map f)) = serving m u vs := by
    unfold serving
    rw [List.filter_map, List.length_map]
    refine congrArg _ (List.filter_congr fun v hv' => ?_)
    show decide (without (f m) (v.map f) = u.map f) = _
    have e : without (f m) (v.map f) = (without m v).map f := by
      unfold without
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun x hx => ?_)
      exact decide_eq_decide.mpr (not_congr ⟨hf _ (hv v hv' x hx) _ hm, congrArg f⟩)
    rw [e]
    exact decide_eq_decide.mpr ⟨Rest.names_inj hf (fun x hx => hv v hv' x (mem_without.mp hx).1) hu, congrArg _⟩
  exact {
    empty := List.mem_map.mpr ⟨[], h.empty, rfl⟩
    distinct := List.pairwise_map.mpr (h.distinct.imp_of_mem fun ha hb ne e => ne
        (Rest.names_inj hf (h.over _ ha) (h.over _ hb) e))
    nodup := fun _ hv₀ => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
      exact List.pairwise_map.mpr ((h.nodup v hv).imp_of_mem fun ha hb ne e => ne
          (hf _ (h.over v hv _ ha) _ (h.over v hv _ hb) e))
    over := fun _ hv₀ _ hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₀
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (h.over v hv y hy)
    absent := fun _ hg₀ hw => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg₀
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
      exact h.absent g hg (Rest.names_inj hf (h.over v hv) (og g hg) e ▸ hv)
    quota := fun _ hm₀ u hu hs => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm₀
      obtain ⟨v, hv, rfl⟩ : ∃ v : List α, (∀ x ∈ v, x ∈ xs) ∧ v.map f = u := by
        clear hu
        induction u with
        | nil => exact ⟨[], nofun, rfl⟩
        | cons x u ih =>
          obtain ⟨v, hv, rfl⟩ := ih fun y hy => hs y (.tail _ hy)
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hs x (.head _)).1
          exact ⟨y :: v, List.forall_mem_cons.mpr ⟨hy, hv⟩, rfl⟩
      rw [same hm hv h.over, same hm hv og]
      exact h.quota m hm v ((List.pairwise_map.mp hu).imp fun h e => h (congrArg f e)) fun x hx =>
        ⟨hv x hx, fun e => (hs _ (List.mem_map_of_mem hx)).2 (congrArg f e)⟩ }

/-! ## The common wording -/

section
variable {α : Type} [DecidableEq α]

/-- The fields that two lists share. -/
def common (p q : List α) : Nat := (q.filter fun x => decide (x ∈ p)).length

/-- `q` in the names that `p` gives: the fields of `p` are `0, 1, …` in its order, then come those of `q` alone, in the order of `q`. -/
def label (p q : List α) : List Nat := q.map fun x => pos x (p ++ q.filter fun y => !decide (y ∈ p))

/-- The fields of `q` are in both, or new. -/
theorem common_new {p : List α} : ∀ {q : List α}, common p q + (q.filter fun x => !decide (x ∈ p)).length = q.length
  | [] => rfl
  | x :: q => by
    have ih := common_new (p := p) (q := q)
    unfold common at ih ⊢
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    by_cases c : x ∈ p
    · rw [decide_eq_true c, ite_eq_left rfl, ite_eq_right (by decide), List.length_cons]; omega
    · rw [decide_eq_false c, ite_eq_right Bool.false_ne_true, ite_eq_left (by decide), List.length_cons]; omega

end

/-- **Which lists fit.** If a table for six fields lacks just `p` and `q`, with `a` and `b` fields and `c` in common, then `q` is one of
`qs` in the names that `p` gives. -/
def Only (a b c : Nat) (qs : List (List Nat)) : Prop :=
  ∀ (α : Type) [DecidableEq α] (ws : List (List α)) (xs p q : List α), xs.Nodup → xs.length = 6 → p.Nodup → q.Nodup →
    (∀ x ∈ p, x ∈ xs) → (∀ x ∈ q, x ∈ xs) → Lacks ws [p, q] xs → p.length = a → q.length = b → common p q = c → label p q ∈ qs

/-- **It is enough to look at fields that are numbers.** -/
theorem only_none {a b c : Nat} (no : ∀ (ws : List Word) (xs p q : Word), xs.Nodup → xs.length = 6 → p.Nodup → q.Nodup →
    (∀ x ∈ p, x ∈ xs) → (∀ x ∈ q, x ∈ xs) → Lacks ws [p, q] xs → p.length = a → q.length = b →
      c + (q.filter fun x => !decide (x ∈ p)).length = b → False) : Only a b c [] := fun α _ ws xs p q hx h₆ hp hq op oq S lp lq lc => by
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x xs = pos y xs → x = y := fun x h y h' => pos_inj h h'
  have T := rename hf (List.forall_mem_cons.mpr ⟨op, List.forall_mem_singleton.mpr oq⟩) S
  have nd {l : List α} (hl : l.Nodup) (o : ∀ x ∈ l, x ∈ xs) : (l.map (pos · xs)).Nodup :=
    List.pairwise_map.mpr (hl.imp_of_mem fun ha hb ne e => ne (hf _ (o _ ha) _ (o _ hb) e))
  have ov {l : List α} (o : ∀ x ∈ l, x ∈ xs) : ∀ x ∈ l.map (pos · xs), x ∈ xs.map (pos · xs) := fun x h => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact List.mem_map_of_mem (o y hy)
  refine (no _ _ _ _ (nd hx fun _ h => h) ((List.length_map _).trans h₆) (nd hp op) (nd hq oq) (ov op) (ov oq) T
    ((List.length_map _).trans lp) ((List.length_map _).trans lq) ?_).elim
  have e : ((q.map (pos · xs)).filter fun x => !decide (x ∈ p.map (pos · xs))).length = (q.filter fun x => !decide (x ∈ p)).length := by
    rw [List.filter_map, List.length_map]
    refine congrArg _ (List.filter_congr fun x hx => congrArg _ (decide_eq_decide.mpr ⟨fun h => ?_, List.mem_map_of_mem⟩))
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    exact hf y (op y hy) x (oq x hx) e ▸ hy
  rw [e, ← lc, ← lq]
  exact common_new

end Cleap.Trace.Obs.FieldsEnv.REP192
