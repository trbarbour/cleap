import Cleap.Bridge.REP120Pack

/-!
# Cleap.Bridge.REP130Fixed: weights for surplus lists that are known (step REP130)

doc/TASK-LEAN-AFTER-1201.md; doc/DESIGN.md D24, D33, Q22. The pruning rule of step REP112 asks how much `n` surplus lists can
weigh at most. If the lists are known, what they weigh is known too, and nothing else is needed.

* **`Surplus.fixed`**: the demands and the surplus lists together weigh as much as the tails. So the known tails weigh at
  least as much, if no other tail weighs more than `0`. There is no lower bound for the other tails.
* `Trie.put`: another number for one word. **`Trie.find_put`**: the numbers of the others stay.
* **`Books.atMost`**: no tail with some fields weighs more than `0`, as in step REP120, but without a lower bound, and
  apart from a few tails that aren't in the table.
* **`Books.over`**: the check in one line of numbers: some tails weigh less than the demands and two lists.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

variable {α : Type} [DecidableEq α] {ws rs F R : List (List α)} {xs : List α} (y : α → List α → Int)

/-- **The pruning rule for known surplus lists.** The table is made of the tails `F`, which are known, and of others `R`. -/
theorem Surplus.fixed (S : Surplus ws xs rs) (p : ws.Perm (F ++ R)) (rest : ∀ v ∈ R, weigh y xs v ≤ 0) :
    load y xs + total (weigh y xs) rs ≤ total (weigh y xs) F := by
  have b := S.balance y
  rw [total_perm p, total_append] at b
  have := total_le rest
  rw [Int.zero_mul] at this
  omega

namespace Pack

open Cleap.Trace.Obs.FieldsEnv.Absent (Word Upto era era_eq and_iff beq_iff)

/-- The word `v` gets the number `n`, if it is there. -/
def Trie.put (n : Nat) : Trie → Word → Trie
  | t, [] => t
  | .nil, _ :: _ => .nil
  | .node x a kids next, [y] => bif Nat.beq x y then .node x n kids next else .node x a kids (next.put n [y])
  | .node x a kids next, y :: z :: v => bif Nat.beq x y then .node x a (kids.put n (z :: v)) next
      else .node x a kids (next.put n (y :: z :: v))

/-- **All other words keep their numbers.** -/
theorem Trie.find_put {n d : Nat} : ∀ {t : Trie} {v w : Word}, w ≠ v → (t.put n v).find d w = t.find d w
  | t, [], _, _ => by cases t <;> rfl
  | .nil, _ :: _, _, _ => rfl
  | .node x a kids next, [y], w, h => by
    unfold put
    cases e : Nat.beq x y with
    | true =>
      cases beq_iff.mp e
      match w with
      | [] => rfl
      | [z] =>
        have ne : x ≠ z := fun e => h (e ▸ rfl)
        exact (find_next ne).trans (find_next ne).symm
      | z :: z' :: w =>
        by_cases e : x = z
        · subst e; exact find_more.trans find_more.symm
        · exact (find_next e).trans (find_next e).symm
    | false =>
      match w with
      | [] => rfl
      | z :: w =>
        by_cases e : x = z
        · subst e
          cases w with
          | nil => exact find_one.trans find_one.symm
          | cons _ _ => exact find_more.trans find_more.symm
        · exact ((find_next e).trans (find_put h)).trans (find_next e).symm
  | .node x a kids next, y :: y' :: v, w, h => by
    unfold put
    cases e : Nat.beq x y with
    | true =>
      cases beq_iff.mp e
      match w with
      | [] => rfl
      | z :: w =>
        by_cases e : x = z
        · subst e
          cases w with
          | nil => exact find_one.trans find_one.symm
          | cons z w => exact (find_more.trans (find_put fun e => h (congrArg (x :: ·) e))).trans find_more.symm
        · exact (find_next e).trans (find_next e).symm
    | false =>
      match w with
      | [] => rfl
      | z :: w =>
        by_cases e : x = z
        · subst e
          cases w with
          | nil => exact find_one.trans find_one.symm
          | cons _ _ => exact find_more.trans find_more.symm
        · exact ((find_next e).trans (find_put h)).trans (find_next e).symm

variable {t u u' : Trie} {d c B j : Nat}

/-- **The tails with the fields `ms` weigh at most `0`** in the set number `j`. Only the tails that begin with `x` are
looked at, and `u'` may have other numbers than `u` for some of them. -/
theorem Books.atMost (h : Books t u d c B) {hi high : Nat} {ms : Word} {x : Nat} (hd : Inside high hi high d)
    (hl : ∀ i < c, dig i high ≤ 2147483648) (hh : ∀ i < c, dig i hi ≤ 2147483648) (h₂ : ∃ m ∈ ms, m ≠ x)
    (hb : bounds high hi high u' (era x ms) true = true)
    (hj : j < c) (b₁ : high.testBit (32 * j + 31) = true) (b₂ : dig j hi = 2147254271) {w : Word}
    (same : u'.find d w = (u.sub [x]).find d w) (hn : (x :: w).Nodup) (ho : ∀ y ∈ x :: w, y ∈ Upto 6)
    (hm : ∀ m ∈ ms, m ∈ x :: w) : weigh (weight (t.find 0) j) (Upto 6) (x :: w) ≤ 0 := by
  match w with
  | [] => obtain ⟨m, h, ne⟩ := h₂; exact (ne (List.mem_singleton.mp (hm m h))).elim
  | y :: w =>
    have i := (bounds_iff hd hb).2 y w fun m h => by
      rw [era_eq] at h
      obtain ⟨h, ne⟩ := mem_without.mp h
      exact (List.mem_cons.mp (hm m h)).resolve_left ne
    rw [same, ← Trie.find_sub d u [x] y w] at i
    replace i : Inside high hi high (u.find d (x :: y :: w)) := i
    rw [h.tail x (y :: w) hn ho] at i
    have g := inside_iff (fun i hi => pay_small h.small hi _) hl hh i hj b₁
    have e := pay_weigh h.small hj (x :: y :: w)
    rw [b₂] at g
    omega

/-- **The tails `W` weigh less than all demands and the lists `p` and `q`.** -/
theorem Books.over (h : Books t u d c B) (hj : j < c) {W : List Word} {p q : Word}
    (hW : ∀ v ∈ W, v.Nodup ∧ ∀ y ∈ v, y ∈ Upto 6) (hp : p.Nodup ∧ ∀ y ∈ p, y ∈ Upto 6) (hq : q.Nodup ∧ ∀ y ∈ q, y ∈ Upto 6)
    (hl : W.length ≤ 9000) (w : dig j (sum (look t u d) W) + 449347584 <
      dig j B + dig j (look t u d p) + dig j (look t u d q) + 229376 * W.length) :
    total (weigh (weight (t.find 0) j) (Upto 6)) W < load (weight (t.find 0) j) (Upto 6) +
      total (weigh (weight (t.find 0) j) (Upto 6)) [p, q] := by
  have e₁ := packed_sum h.small hj hl
  have e₂ := burden_load h.small hj
  have e₃ := pay_weigh h.small hj p
  have e₄ := pay_weigh h.small hj q
  rw [h.all] at e₂
  have e : sum (look t u d) W = packed (t.find 0) W := sum_congr fun v hv => h.looks (hW v hv).1 (hW v hv).2
  rw [← e] at e₁
  rw [← h.looks hp.1 hp.2] at e₃
  rw [← h.looks hq.1 hq.2] at e₄
  show _ < _ + (weigh _ _ p + (weigh _ _ q + 0))
  omega

end Pack

end Cleap.Trace.Obs.FieldsEnv.Rest
