import Cleap.Bridge.M201Sum

/-!
# Cleap.Bridge.M218Joint: a guard about a whole sum against the requested value (steps M218 and M218A)

doc/TASK-LEAN-AFTER-1635.md M218; doc/reports/REPORT-M218.md, doc/reports/REPORT-M218A.md. `k ≤ a + b` excludes every result of `a + b` below `k`, but it says nothing of `a` alone: 0 is allowed for each. Steps M191 and M201 raise one unknown at a time, so they don't read it.
Here the guard that the table's evidence names is added to one side of the value's equation, each with a multiplier.

* `weights`: the pairs of multipliers that are tried. Either part alone, and for each unknown the pair that cancels it.
* `weights_complete`: **no other pair is needed.** If any two multipliers make the two rows contradict one another, one of these pairs does.
* `jointTree`: the tree of evidence about a value, with one leaf. Only guards that the evidence names are tried (`cited`). `joint_found`: it finds one wherever a named guard and one side of the value are enough.
* `whole_sum`: what such a guard means, for any coefficients. `r·R ≥ k` with `k > r·m` leaves no result up to `m`.

**Nothing here is trusted but step M201's check** (`M201Sum.explainPieces`), which adds the rows again. `#logic_neg_show (explaining)` asks `tree` for each result that is a sum (`M191Explain.Read.orSum`).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M218Joint

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.ValRule (LineCert)
open Cleap.Bridge.M13Sum (combine sumOk)
open Cleap.Bridge.AbsCases (lin2)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M170Value (planOf valueRows rows_iff)
open Cleap.Bridge.M177Tree

/-! ## Two rows -/

/-- **The two rows contradict one another with these multipliers**: nothing negative is left of any unknown, and the constant is positive. -/
structure Clash (g r : Con) (l m : Int) : Prop where
  first : 0 ≤ l
  second : 0 ≤ m
  left : ∀ c ∈ lin2 l g.cs m r.cs, 0 ≤ c
  const : 0 < l * g.k + m * r.k

/-- For each unknown that the two rows pull in opposite directions, the pair that cancels it. -/
def cancels : List Int → List Int → List (Int × Int)
  | a :: as, b :: bs => if a < 0 ∧ 0 < b then (b, -a) :: cancels as bs else if 0 < a ∧ b < 0 then (-b, a) :: cancels as bs else cancels as bs
  | _, _ => []

/-- **The multipliers that are tried.** -/
def weights (g r : List Int) : List (Int × Int) := (1, 0) :: (0, 1) :: cancels g r

private theorem mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Int.mul_nonneg ha hb

/-- What changes when the multipliers do. -/
private theorem shift (l m p q a b : Int) : l * (p * a + q * b) = p * (l * a + m * b) + (q * l - p * m) * b := by
  rw [Int.mul_add, Int.mul_add, Int.sub_mul, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm l p, Int.mul_comm l q]; omega

private theorem moved {l m p q a b : Int} (hl : 0 < l) (hp : 0 ≤ p) (h : 0 ≤ l * a + m * b) (hb : 0 ≤ (q * l - p * m) * b) : 0 ≤ p * a + q * b := by
  have h1 := shift l m p q a b
  have h2 := mul_nonneg hp h
  exact Int.nonneg_of_mul_nonneg_right (by omega) hl

private theorem moved_pos {l m p q a b : Int} (hl : 0 < l) (hp : 0 < p) (h : 0 < l * a + m * b) (hb : 0 ≤ (q * l - p * m) * b) : 0 < p * a + q * b := by
  have h1 := shift l m p q a b
  have h2 := Int.mul_pos hp h
  exact Int.pos_of_mul_pos_right (by omega) hl

/-- **More of the second row**: it can be taken alone, or as much of it as cancels one unknown is allowed. -/
private theorem raised {l m : Int} (hl : 0 < l) (hm : 0 < m) : ∀ {as bs : List Int}, (∀ c ∈ lin2 l as m bs, 0 ≤ c) →
    (∀ c ∈ lin2 0 as 1 bs, 0 ≤ c) ∨ ∃ w ∈ cancels as bs, 0 < w.1 ∧ 0 < w.2 ∧ w.1 * m ≤ w.2 * l ∧ ∀ c ∈ lin2 w.1 as w.2 bs, 0 ≤ c
  | [], _, _ => .inl nofun
  | _ :: _, [], _ => .inl nofun
  | a :: as, b :: bs, h => by
    have h0 : 0 ≤ l * a + m * b := h _ (.head _)
    have ht : ∀ c ∈ lin2 l as m bs, 0 ≤ c := fun c hc => h c (.tail _ hc)
    have keep {w : Int × Int} (hw : w ∈ cancels as bs) : w ∈ cancels (a :: as) (b :: bs) := by
      unfold cancels; split
      · exact .tail _ hw
      · split
        · exact .tail _ hw
        · exact hw
    -- Here the second row alone is too much, and then `a` is positive.
    have here (hb : b < 0) : 0 < a ∧ (-b, a) ∈ cancels (a :: as) (b :: bs) ∧ -b * m ≤ a * l ∧ 0 ≤ -b * a + a * b := by
      have hmb := Int.mul_pos hm (Int.neg_pos_of_neg hb)
      rw [Int.mul_neg] at hmb
      have ha : 0 < a := Int.pos_of_mul_pos_right (show 0 < l * a by omega) hl
      refine ⟨ha, ?_, by rw [Int.neg_mul, Int.mul_comm b m, Int.mul_comm a l]; omega, by rw [Int.neg_mul, Int.mul_comm b a]; omega⟩
      unfold cancels
      rw [ite_eq_right (by omega), ite_eq_left ⟨ha, hb⟩]
      exact .head _
    have entry {p q : Int} : ∀ {xs ys : List Int}, (∀ x y, (x, y) ∈ xs.zip ys → 0 ≤ p * x + q * y) → ∀ c ∈ lin2 p xs q ys, 0 ≤ c := fun {xs ys} hxy c hc => by
      unfold lin2 at hc
      rw [← List.map_uncurry_zip_eq_zipWith] at hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      exact hxy _ _ hz
    have back {p q : Int} {xs ys : List Int} (hxy : ∀ c ∈ lin2 p xs q ys, 0 ≤ c) {x y : Int} (hz : (x, y) ∈ xs.zip ys) : 0 ≤ p * x + q * y := by
      refine hxy _ ?_
      unfold lin2
      rw [← List.map_uncurry_zip_eq_zipWith]
      exact List.mem_map.mpr ⟨_, hz, rfl⟩
    rcases raised hl hm ht with h1 | ⟨w, hw, hp, hq, hr, h1⟩
    · rcases Int.lt_or_le b 0 with hb | hb
      · obtain ⟨ha, hc, hr, hz⟩ := here hb
        refine .inr ⟨_, hc, by show 0 < -b; omega, ha, hr, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hz
        · refine entry (fun x y hxy => moved hl (by omega) (back ht hxy) (mul_nonneg (by show 0 ≤ a * l - -b * m; omega) ?_)) c hc
          have := back h1 hxy; omega
      · refine .inl fun c hc => ?_
        rcases List.mem_cons.mp hc with rfl | hc
        · show 0 ≤ 0 * a + 1 * b; omega
        · exact h1 c hc
    · rcases Int.lt_or_le (w.1 * a + w.2 * b) 0 with hn | hn
      · have hb : b < 0 := by
          rcases Int.lt_or_le b 0 with hb | hb
          · exact hb
          · have := moved hl (Int.le_of_lt hp) h0 (mul_nonneg (show 0 ≤ w.2 * l - w.1 * m by omega) hb); omega
        obtain ⟨ha, hc, hr', hz⟩ := here hb
        refine .inr ⟨_, hc, by show 0 < -b; omega, ha, hr', fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hz
        · refine entry (fun x y hxy => ?_) c hc
          rcases Int.lt_or_le y 0 with hy | hy
          · refine moved hp (by omega) (back h1 hxy) ?_
            have : a * w.1 - -b * w.2 ≤ 0 := by rw [Int.neg_mul, Int.mul_comm a, Int.mul_comm b]; omega
            have := mul_nonneg (show 0 ≤ -(a * w.1 - -b * w.2) by omega) (show 0 ≤ -y by omega)
            rwa [Int.neg_mul_neg] at this
          · exact moved hl (by omega) (back ht hxy) (mul_nonneg (by show 0 ≤ a * l - -b * m; omega) hy)
      · refine .inr ⟨w, keep hw, hp, hq, hr, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hn
        · exact h1 c hc

private theorem lin2_swap (l m : Int) : ∀ as bs : List Int, lin2 l as m bs = lin2 m bs l as
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    show (l * a + m * b) :: lin2 l as m bs = (m * b + l * a) :: lin2 m bs l as
    rw [lin2_swap l m as bs, Int.add_comm]

private theorem cancels_swap : ∀ {as bs : List Int} {l m : Int}, (l, m) ∈ cancels as bs → (m, l) ∈ cancels bs as
  | [], _, _, _, h => by unfold cancels at h; cases h
  | _ :: _, [], _, _, h => by unfold cancels at h; cases h
  | a :: as, b :: bs, l, m, h => by
    unfold cancels at h ⊢
    split at h
    · rename_i c
      rw [ite_eq_right fun x => by omega, ite_eq_left ⟨c.2, c.1⟩]
      rcases List.mem_cons.mp h with h | h
      · cases h; exact .head _
      · exact .tail _ (cancels_swap h)
    · rename_i c
      split at h
      · rename_i d
        rw [ite_eq_left ⟨d.2, d.1⟩]
        rcases List.mem_cons.mp h with h | h
        · cases h; exact .head _
        · exact .tail _ (cancels_swap h)
      · rename_i d
        rw [ite_eq_right fun x => d ⟨x.2, x.1⟩, ite_eq_right fun x => c ⟨x.2, x.1⟩]; exact cancels_swap h

private theorem alone {g r : Con} {l : Int} (hl : 0 < l) (h : ∀ c ∈ lin2 l g.cs 0 r.cs, 0 ≤ c) (hk : 0 < l * g.k) : Clash g r 1 0 := by
  refine ⟨by decide, by decide, fun c hc => ?_, by have := Int.pos_of_mul_pos_right hk hl; omega⟩
  unfold lin2 at h hc
  rw [← List.map_uncurry_zip_eq_zipWith] at h hc
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
  have := h _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have : 0 ≤ z.1 := Int.nonneg_of_mul_nonneg_right (show 0 ≤ l * z.1 by simpa [Function.uncurry] using this) hl
  simpa [Function.uncurry] using this

theorem Clash.swap {g r : Con} {l m : Int} (h : Clash g r l m) : Clash r g m l := ⟨h.second, h.first, lin2_swap l m g.cs r.cs ▸ h.left, by have := h.const; omega⟩

private theorem upward {g r : Con} {l m : Int} (h : Clash g r l m) (hl : 0 < l) (hm : 0 < m) (hk : 0 < r.k) : Clash g r 0 1 ∨ ∃ w ∈ cancels g.cs r.cs, Clash g r w.1 w.2 := by
  rcases raised hl hm h.left with h1 | ⟨w, hw, hp, hq, hr, h1⟩
  · exact .inl ⟨by decide, by decide, h1, by omega⟩
  · exact .inr ⟨w, hw, by omega, by omega, h1, moved_pos hl hp h.const (mul_nonneg (by omega) (by omega))⟩

/-- **No other multipliers are needed.** If any two make the rows contradict one another, then two of these do. -/
theorem weights_complete {g r : Con} {l m : Int} (h : Clash g r l m) : ∃ w ∈ weights g.cs r.cs, Clash g r w.1 w.2 := by
  have h1 := h.first; have h2 := h.second; have h3 := h.const
  rcases Int.lt_or_le 0 m with hm | hm
  · rcases Int.lt_or_le 0 l with hl | hl
    · rcases Int.lt_or_le 0 r.k with hk | hk
      · rcases upward h hl hm hk with h | ⟨w, hw, h⟩
        · exact ⟨(0, 1), .tail _ (.head _), h⟩
        · exact ⟨w, .tail _ (.tail _ hw), h⟩
      · have hk' : 0 < g.k := by
          have := mul_nonneg h2 (show 0 ≤ -r.k by omega)
          rw [Int.mul_neg] at this
          exact Int.pos_of_mul_pos_right (show 0 < l * g.k by omega) hl
        rcases upward h.swap hm hl hk' with h | ⟨w, hw, h⟩
        · exact ⟨(1, 0), .head _, h.swap⟩
        · exact ⟨(w.2, w.1), .tail _ (.tail _ (cancels_swap hw)), h.swap⟩
    · cases Int.le_antisymm hl h1
      exact ⟨(0, 1), .tail _ (.head _), (alone hm h.swap.left (by omega)).swap⟩
  · cases Int.le_antisymm hm h2
    rcases Int.lt_or_le 0 l with hl | hl
    · exact ⟨(1, 0), .head _, alone hl h.left (by omega)⟩
    · cases Int.le_antisymm hl h1; exfalso; omega

/-! ## The leaf that has them -/

/-- `l` times row `i` of the guards, and `m` times the value's row "at most" or, with the mark, "at least". -/
def leafOf (guards i : Nat) (atLeast : Bool) (l m : Int) : Leaf := ⟨List.replicate i 0 ++ l :: (List.replicate (guards - i - 1) 0 ++ if atLeast then [0, m] else [m, 0]), []⟩

private theorem combine_zeros {n : Nat} {ds : List Con} {ls : List Int} : ∀ cs : List Con, combine n (cs ++ ds) (List.replicate cs.length 0 ++ ls) = combine n ds ls
  | [] => rfl
  | c :: cs => by
    show combine n (c :: (cs ++ ds)) (0 :: (List.replicate cs.length 0 ++ ls)) = _
    rw [show combine n (c :: (cs ++ ds)) (0 :: (List.replicate cs.length 0 ++ ls)) = match combine n (cs ++ ds) (List.replicate cs.length 0 ++ ls) with
      | none => none
      | some (A, K) => some (A, K) from rfl, combine_zeros cs]
    cases combine n ds ls <;> rfl

private theorem combine_cons {n : Nat} {c : Con} {cs : List Con} {l K : Int} {ls A : List Int} (hl : 0 ≤ l) (hc : c.cs.length = n) (hA : A.length = n) (h : combine n cs ls = some (A, K)) :
    combine n (c :: cs) (l :: ls) = some (lin2 l c.cs 1 A, l * c.k + K) := by
  unfold combine
  rw [h]
  dsimp only
  split
  · rename_i h0
    rw [h0, M158Value.lin2_none (hc.trans hA.symm), Int.zero_mul, Int.zero_add]
  · rw [ite_eq_left (by rw [Bool.and_eq_true_iff]; exact ⟨decide_eq_true hl, beq_iff_eq.mpr hc⟩)]

private theorem lin2_length {l m : Int} {as bs : List Int} {n : Nat} (h1 : as.length = n) (h2 : bs.length = n) : (lin2 l as m bs).length = n := by
  unfold lin2; rw [List.length_zipWith, h1, h2, Nat.min_self]

private theorem lin2_zeros (l m : Int) : ∀ {as bs : List Int} {n : Nat}, as.length = n → bs.length = n → lin2 l as 1 (lin2 m bs 1 (List.replicate n 0)) = lin2 l as m bs
  | [], [], _, rfl, _ => rfl
  | a :: as, b :: bs, _, rfl, h => by
    show (l * a + 1 * (m * b + 1 * 0)) :: lin2 l as 1 (lin2 m bs 1 (List.replicate as.length 0)) = _
    rw [lin2_zeros l m rfl (Nat.succ.inj h)]
    rw [show l * a + 1 * (m * b + 1 * 0) = l * a + m * b by omega]; rfl
  | [], _ :: _, _, rfl, h | _ :: _, [], _, rfl, h => by cases h

/-- **A clash passes the check of a leaf.** -/
theorem leafOf_ok {n i : Nat} {gs : List Con} {g r r' : Con} {s : Bool} {l m : Int} (hg : gs[i]? = some g) (h1 : g.cs.length = n) (h2 : r.cs.length = n) (h2' : r'.cs.length = n) (h : Clash g r l m) :
    leafOk n (gs ++ if s then [r', r] else [r, r']) [] (leafOf gs.length i s l m) = true := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  have hz : (List.replicate n (0 : Int)).length = n := List.length_replicate
  have two : combine n (if s then [r', r] else [r, r']) (if s then [0, m] else [m, 0]) = some (lin2 m r.cs 1 (List.replicate n 0), m * r.k + 0) := by
    have e : combine n [] [] = some (List.replicate n 0, 0) := rfl
    cases s with
    | true =>
      have := combine_cons (c := r') (Int.le_refl 0) h2' (lin2_length h2 hz) (combine_cons h.second h2 hz e)
      rwa [M158Value.lin2_none (h2'.trans (lin2_length h2 hz).symm), Int.zero_mul, Int.zero_add] at this
    | false =>
      have h0 := combine_cons (c := r') (Int.le_refl 0) h2' hz e
      rw [M158Value.lin2_none (h2'.trans hz.symm), Int.zero_mul, Int.zero_add] at h0
      exact combine_cons h.second h2 hz h0
  have split : gs = gs.take i ++ gs[i] :: gs.drop (i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  have all : combine n (gs ++ if s then [r', r] else [r, r']) (leafOf gs.length i s l m).rows = some (lin2 l gs[i].cs m r.cs, l * gs[i].k + (m * r.k + 0)) := by
    have hd := combine_cons (c := gs[i]) h.first h1 (lin2_length h2 hz) ((combine_zeros (gs.drop (i + 1))).trans two)
    rw [lin2_zeros l m h1 h2] at hd
    have := (combine_zeros (gs.take i)).trans hd
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), List.length_drop] at this
    unfold leafOf
    rw [show gs.length - i - 1 = gs.length - (i + 1) by omega]
    have e : gs ++ (if s then [r', r] else [r, r']) = gs.take i ++ gs[i] :: (gs.drop (i + 1) ++ if s then [r', r] else [r, r']) := by
      conv => lhs; rw [split]
      rw [List.append_assoc]; rfl
    rw [e]; exact this
  unfold leafOk
  rw [Bool.and_eq_true_iff]
  refine ⟨decide_eq_true ?_, ?_⟩
  · unfold leafOf
    cases s <;> simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, Bool.false_eq_true, ite_true, ite_false] <;> omega
  · unfold sumOk
    rw [show (leafOf gs.length i s l m).assumed = [] from rfl, List.append_nil, List.map_nil, List.append_nil, List.length_replicate, all]
    have hd : ∀ A : List Int, dot A (List.replicate n 0) = 0 := fun A => by
      clear all two split hz h1 h2 h2'
      induction n generalizing A with
      | zero => cases A <;> rfl
      | succ n ih => cases A with
        | nil => rfl
        | cons a A => show a * ((0 : Nat) : Int) + dot A (List.replicate n 0) = 0; rw [ih]; omega
    dsimp only
    rw [Bool.and_eq_true_iff]
    exact ⟨List.all_eq_true.mpr fun c hc => decide_eq_true (h.left c hc), decide_eq_true (by rw [hd]; have := h.const; omega)⟩

/-! ## The tree of a table's evidence -/

/-- The guards that evidence about a value names. -/
def cited : LineCert → List Nat
  | .fibreCover ps => (ps.map (·.guard)).eraseDups
  | .valueClash g _ => [g]
  | _ => []

/-- All leaves of one named guard and one side of the value. -/
def leaves (guards value : List Con) (named : List Nat) : List Leaf :=
  guards.zipIdx.flatMap fun (g, i) => if named.contains g.guard then
    value.zipIdx.flatMap fun (r, j) => (weights g.cs r.cs).map fun (l, m) => leafOf guards.length i (j == 1) l m
  else []

/-- **One guard that the evidence names, and one side of the value.** `value` has the two rows "at most" and "at least". -/
def jointTree (n : Nat) (guards value : List Con) (c : LineCert) : Except Why Tree :=
  match (leaves guards value (cited c)).find? (leafOk n (guards ++ value) []) with
  | some x => .ok (.leaf x)
  | none => .error .otherRule

/-- **A tree is found wherever a named guard and one side of the value are enough**, with any multipliers. -/
theorem joint_found {n : Nat} {gs : List Con} {r r' g : Con} {c : LineCert} {s : Bool} {l m : Int} (hg : g ∈ gs) (hc : g.guard ∈ cited c) (h1 : g.cs.length = n) (h2 : r.cs.length = n) (h2' : r'.cs.length = n)
    (h : Clash g r l m) : ∃ t, jointTree n gs (if s then [r', r] else [r, r']) c = .ok t ∧ treeOk n (gs ++ if s then [r', r] else [r, r']) [] t = true := by
  obtain ⟨⟨l, m⟩, hw, h⟩ := weights_complete h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
  have ok := leafOf_ok (s := s) hi h1 h2 h2' h
  have hm : leafOf gs.length i s l m ∈ leaves gs (if s then [r', r] else [r, r']) (cited c) := by
    refine List.mem_flatMap.mpr ⟨(g, i), List.mem_zipIdx_iff_getElem?.mpr hi, ?_⟩
    dsimp only
    rw [ite_eq_left (List.contains_iff_mem.mpr hc)]
    refine List.mem_flatMap.mpr ⟨(r, if s then 1 else 0), by cases s <;> simp, List.mem_map.mpr ⟨(l, m), hw, by cases s <;> rfl⟩⟩
  unfold jointTree
  cases hf : (leaves gs (if s then [r', r] else [r, r']) (cited c)).find? (leafOk n (gs ++ if s then [r', r] else [r, r']) []) with
  | none => exact absurd ok (List.find?_eq_none.mp hf _ hm)
  | some x => exact ⟨.leaf x, rfl, List.find?_some (p := leafOk n _ []) hf⟩

/-- The reader of a sum: step M201's first, so that nothing that it reads gets other words. -/
def tree (n : Nat) (guards value : List Con) (c : LineCert) : Except Why Tree :=
  match M201Sum.sumTree n guards value c with
  | .ok t => .ok t
  | .error w => match jointTree n guards value c with
    | .ok t => .ok t
    | .error _ => .error w

/-! ## What such a guard means -/

/-- **A guard "`t` times the result's unknowns is at least `k`"** leaves no result up to `m`, if `k` is more than `t` times what `m` needs. The result may have any coefficients, so `a + a + b` too, and `t` is the guard's scale. -/
theorem whole_sum {Γ : Ctx} {a : Ty} {ρ : Env Γ} {b : Tm Γ a} {ns : Nums Γ} (hr : Reads ρ ns) {p : M163Plan.Plan} (hp : planOf ns b = some p) {g : Con} (hg : g ∈ p.rows) {t m : Nat}
    (hcs : ∀ y : List Nat, y.length = p.unknowns → dot g.cs y = -(t * M163Plan.dotN p.result.cs y : Int)) (hk : (t : Int) * ((m : Int) - p.result.k) < g.k)
    {v : Val a} {m' : Nat} (hv : v.num? = some m') (hm : m' ≤ m) : ¬ Derives ρ b v := fun hd => by
  obtain ⟨y, hl, hy⟩ := (rows_iff hr (e := b) hv (show valueRows ns b (some m') = some (p.unknowns, p.rows ++ M170Value.pair p.unknowns p.result m') by unfold valueRows; rw [hp]; rfl)).mp hd
  obtain ⟨hy, hq⟩ := M163Plan.sol_append.mp hy
  have hq : M163Plan.dotN p.result.cs y + p.result.k = m' := M170Value.sol_pair.mp hq
  have hh : dot g.cs y + g.k ≤ 0 := of_decide_eq_true (hy g hg)
  rw [hcs y hl] at hh
  have h1 : (t : Int) * M163Plan.dotN p.result.cs y ≤ t * ((m : Int) - p.result.k) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg t)
  omega

end Cleap.Bridge.M218Joint
