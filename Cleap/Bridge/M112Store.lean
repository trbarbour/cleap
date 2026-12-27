import Cleap.Bridge.M48Reason

/-!
# Cleap.Bridge.M112Store: a derivation checked with its lines in a store (step M112, an experiment)

doc/TASK-LEAN-AFTER-928.md M112; doc/reports/REPORT-M112.md. Step M23's check finds an earlier line by walking through the list of all lines. Here the lines are looked up in another way, and
**the answer is the same**: accepted, or the same first refusal for the same reason, also where a number is out of range. That is proved for every system and every derivation.

* `checkBy`: the check, with a function that finds lines. `checkBy_eq`: where the function finds what the list has, it is M23's check.
* `Tree`, `Tree.get`: lines in a balanced tree. `checkTree`: the tree is built from the list. `checkGiven`: the evidence brings the tree, and `Tree.sized` is checked first.
* `checkNear`: the earlier lines with the latest first, so that a line finds its neighbours at once.
* `checkTree_eq`, `checkGiven_eq`, `checkNear_eq`.

**No rule, table or command reads this module.**
-/

namespace Cleap.Bridge.M112Store

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round

/-! ## The check with any way to find a line -/

/-- `find`, where `get` finds a line. -/
def findBy (n : Nat) (gs : List Con) (get : Nat → Option Line) (before : Nat) : Src → Except Why Row
  | .row i => match gs[i]? with
    | some c => if c.cs.length = n then .ok (c.cs, c.k) else .error (.width i c.cs.length)
    | none => .error (.noRow i)
  | .line i => if i < before then (match get i with | some l => .ok l.says | none => .error (.notEarlier i)) else .error (.notEarlier i)
  | .unknown j => if j < n then .ok (AbsCases.unit n j (-1), 0) else .error (.noUnknown j)

def firstBy (n : Nat) (gs : List Con) (get : Nat → Option Line) : Nat → List Line → Option Refused
  | _, [] => none
  | i, l :: ls => match wrong n (findBy n gs get i) l with
    | some w => some (.line i w)
    | none => firstBy n gs get (i + 1) ls

/-- What the check says of the end. -/
def endBy (n : Nat) (gs : List Con) (get : Nat → Option Line) (count : Nat) (last : Src) : Option Refused :=
  match findBy n gs get count last with
  | .error w => some (.last w)
  | .ok r => (ends r).map .last

def checkBy (n : Nat) (gs : List Con) (get : Nat → Option Line) (D : Derivation) : Option Refused :=
  match firstBy n gs get 0 D.lines with
  | some r => some r
  | none => endBy n gs get D.lines.length D.last

section Equal

variable {n : Nat} {gs : List Con} {get : Nat → Option Line}

/-- **Below the present line the two find the same**, and above it both refuse alike. -/
theorem findBy_eq {ls : List Line} {b : Nat} (h : ∀ i, i < b → get i = ls[i]?) : findBy n gs get b = find n gs ls b := by
  funext s
  cases s with
  | row _ | unknown _ => rfl
  | line i =>
    dsimp only [findBy, find]
    by_cases hi : i < b
    · rw [ite_eq_left hi, h i hi]
      cases ls[i]? with
      | none => rfl
      | some l => exact (ite_eq_left hi).symm
    · rw [ite_eq_right hi]
      cases ls[i]? with
      | none => rfl
      | some l => exact (ite_eq_right hi).symm

theorem firstBy_eq {all : List Line} (h : ∀ i, get i = all[i]?) : ∀ {ls : List Line} {i : Nat}, firstBy n gs get i ls = firstWrong n gs all i ls
  | [], _ => rfl
  | l :: ls, i => by
    unfold firstBy firstWrong
    rw [findBy_eq fun i _ => h i, firstBy_eq h]
    rfl

/-- **The same answer**: accepted, or the same first refusal. -/
theorem checkBy_eq {D : Derivation} (h : ∀ i, get i = D.lines[i]?) : checkBy n gs get D = check n gs D := by
  unfold checkBy check endBy
  rw [firstBy_eq h, findBy_eq fun i _ => h i]
  rfl

end Equal

/-! ## A tree of lines -/

/-- `left` is the number of lines in the left part. -/
inductive Tree where
  | leaf
  | node (left : Nat) (l : Tree) (v : Line) (r : Tree)
  deriving Repr

namespace Tree

def get : Tree → Nat → Option Line
  | leaf, _ => none
  | node k l v r, i => if i < k then l.get i else if i = k then some v else r.get (i - (k + 1))

def toList : Tree → List Line
  | leaf => []
  | node _ l v r => l.toList ++ v :: r.toList

/-- The number of lines, if every node says the right number for its left part. -/
def sized : Tree → Option Nat
  | leaf => some 0
  | node k l _ r => match l.sized with
    | some a => if a = k then r.sized.map (k + 1 + ·) else none
    | none => none

theorem sized_length : ∀ {t : Tree} {k : Nat}, t.sized = some k → t.toList.length = k
  | leaf, _, h => by cases h; rfl
  | node k l v r, m, h => by
    unfold sized at h
    split at h
    · rename_i a ha
      split at h
      · rename_i e
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        show (l.toList ++ v :: r.toList).length = _
        rw [List.length_append, List.length_cons, sized_length ha, sized_length hb]
        omega
      · cases h
    · cases h

/-- **The tree finds what its list has**, also outside it. -/
theorem get_eq : ∀ {t : Tree} {k : Nat}, t.sized = some k → ∀ i, t.get i = t.toList[i]?
  | leaf, _, _, _ => rfl
  | node k l v r, m, h, i => by
    unfold sized at h
    split at h
    · rename_i a ha
      split at h
      · rename_i e
        subst e
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        have hl := sized_length ha
        show (if i < a then l.get i else if i = a then some v else r.get (i - (a + 1))) = (l.toList ++ v :: r.toList)[i]?
        rw [List.getElem?_append, hl]
        by_cases hi : i < a
        · rw [ite_eq_left hi, ite_eq_left hi, get_eq ha]
        · rw [ite_eq_right hi, ite_eq_right hi]
          by_cases he : i = a
          · rw [ite_eq_left he, he, Nat.sub_self]; rfl
          · rw [ite_eq_right he, get_eq hb]
            have : i - a = i - (a + 1) + 1 := by omega
            rw [this]; rfl
      · cases h
    · cases h

/-- A tree of the first `k` lines, and the lines after them. `fuel` bounds the depth. -/
def build : Nat → Nat → List Line → Tree × List Line
  | _, 0, ls => (leaf, ls)
  | 0, _ + 1, ls => (leaf, ls)
  | f + 1, k + 1, ls =>
    let a := k / 2
    match build f a ls with
    | (l, v :: rest) => match build f (k - a) rest with
      | (r, rest) => (node a l v r, rest)
    | (_, []) => (leaf, ls)

/-- **The whole list in a balanced tree.** The depth is below the number of binary digits of the length. -/
def ofList (ls : List Line) : Tree := (build (Nat.log2 ls.length + 1) ls.length ls).1

/-- Core's `List.take_add` uses the axiom of choice. -/
theorem take_more : ∀ (a b : Nat) (ls : List Line), ls.take (a + b) = ls.take a ++ (ls.drop a).take b
  | 0, b, _ => by rw [Nat.zero_add]; rfl
  | a + 1, b, [] => by rw [List.take_nil, List.take_nil, List.drop_nil, List.take_nil]; rfl
  | a + 1, b, l :: ls => by
    rw [Nat.add_right_comm]
    exact congrArg (l :: ·) (take_more a b ls)

theorem build_ok : ∀ {f k : Nat} {ls : List Line}, k < 2 ^ f → k ≤ ls.length →
    (build f k ls).1.sized = some k ∧ (build f k ls).1.toList = ls.take k ∧ (build f k ls).2 = ls.drop k
  | f, 0, ls, _, _ => by cases f <;> exact ⟨rfl, rfl, rfl⟩
  | 0, k + 1, _, h, _ => absurd h (by omega)
  | f + 1, k + 1, ls, h, hk => by
    have h2 : 2 ^ (f + 1) = 2 * 2 ^ f := Nat.pow_succ'
    obtain ⟨a1, a2, a3⟩ := build_ok (f := f) (k := k / 2) (ls := ls) (by omega) (by omega)
    unfold build
    dsimp only
    cases hb : build f (k / 2) ls with
    | mk l rest =>
      rw [hb] at a1 a2 a3
      dsimp only at a1 a2 a3
      have hlt : k / 2 < ls.length := by omega
      have hd : ls.drop (k / 2) = ls[k / 2] :: ls.drop (k / 2 + 1) := List.drop_eq_getElem_cons hlt
      rw [hd] at a3
      subst a3
      dsimp only
      obtain ⟨b1, b2, b3⟩ := build_ok (f := f) (k := k - k / 2) (ls := ls.drop (k / 2 + 1)) (by omega) (by rw [List.length_drop]; omega)
      refine ⟨?_, ?_, ?_⟩
      · show (match l.sized with | some a => if a = k / 2 then (build f (k - k / 2) (ls.drop (k / 2 + 1))).1.sized.map (k / 2 + 1 + ·) else none | none => none) = _
        rw [a1, b1]
        dsimp only
        rw [ite_eq_left rfl]
        exact congrArg some (show k / 2 + 1 + (k - k / 2) = k + 1 by omega)
      · show l.toList ++ ls[k / 2] :: (build f (k - k / 2) (ls.drop (k / 2 + 1))).1.toList = _
        rw [a2, b2, ← List.singleton_append, ← List.append_assoc]
        have e1 : ls.take (k / 2) ++ [ls[k / 2]] = ls.take (k / 2 + 1) := (List.take_succ_eq_append_getElem hlt).symm
        rw [e1]
        have e2 : k + 1 = k / 2 + 1 + (k - k / 2) := by omega
        rw [e2]
        exact (take_more _ _ ls).symm
      · show (build f (k - k / 2) (ls.drop (k / 2 + 1))).2 = _
        rw [b3, List.drop_drop]
        exact congrArg (List.drop · ls) (by omega)

theorem ofList_ok (ls : List Line) : (ofList ls).sized = some ls.length ∧ (ofList ls).toList = ls := by
  have ⟨h1, h2, _⟩ := build_ok (f := Nat.log2 ls.length + 1) (k := ls.length) (ls := ls) Nat.lt_log2_self (Nat.le_refl _)
  exact ⟨h1, h2.trans List.take_length⟩

end Tree

/-! ## The three checks -/

/-- The tree is made from the list. -/
def checkTree (n : Nat) (gs : List Con) (D : Derivation) : Option Refused := checkBy n gs (Tree.ofList D.lines).get D

theorem checkTree_eq {n : Nat} {gs : List Con} {D : Derivation} : checkTree n gs D = check n gs D := by
  have ⟨h1, h2⟩ := Tree.ofList_ok D.lines
  exact checkBy_eq fun i => (Tree.get_eq h1 i).trans (congrArg (·[i]?) h2)

/-- The evidence as a tree of lines. -/
structure Given where
  lines : Tree
  last : Src

/-- The derivation that it stands for. -/
def Given.plain (G : Given) : Derivation := ⟨G.lines.toList, G.last⟩

/-- **The tree comes with the evidence.** Nothing, where its numbers are wrong. -/
def checkGiven (n : Nat) (gs : List Con) (G : Given) : Option (Option Refused) := match G.lines.sized with
  | some _ => some (checkBy n gs G.lines.get G.plain)
  | none => none

/-- **Where the numbers are right, it is the check of the plain derivation.** A wrong number is never taken for an answer. -/
theorem checkGiven_eq {n : Nat} {gs : List Con} {G : Given} {o : Option Refused} (h : checkGiven n gs G = some o) : o = check n gs G.plain := by
  unfold checkGiven at h
  split at h
  · rename_i k hk; cases h; exact checkBy_eq (Tree.get_eq hk)
  · cases h

/-- The tree that a program would write down for a derivation. -/
def Given.of (D : Derivation) : Given := ⟨Tree.ofList D.lines, D.last⟩

theorem given_of {n : Nat} {gs : List Con} {D : Derivation} : checkGiven n gs (.of D) = some (check n gs D) := by
  have ⟨h1, h2⟩ := Tree.ofList_ok D.lines
  have hp : (Given.of D).plain = D := congrArg (Derivation.mk · D.last) h2
  show (match (Tree.ofList D.lines).sized with | some _ => _ | none => none) = _
  rw [h1]
  dsimp only
  exact congrArg some ((checkBy_eq (D := (Given.of D).plain) (Tree.get_eq h1)).trans (by rw [hp]))

/-! ### The latest line first -/

/-- Line `i` of the first `b`, in a list with the latest first. -/
def near (back : List Line) (b : Nat) (i : Nat) : Option Line := back[b - 1 - i]?

def firstNear (n : Nat) (gs : List Con) : Nat → List Line → List Line → Option Refused × List Line
  | _, back, [] => (none, back)
  | i, back, l :: ls => match wrong n (findBy n gs (near back i) i) l with
    | some w => (some (.line i w), back)
    | none => firstNear n gs (i + 1) (l :: back) ls

def checkNear (n : Nat) (gs : List Con) (D : Derivation) : Option Refused := match firstNear n gs 0 [] D.lines with
  | (some r, _) => some r
  | (none, back) => endBy n gs (near back D.lines.length) D.lines.length D.last

theorem near_eq {ls : List Line} {b i : Nat} (hb : b ≤ ls.length) (hi : i < b) : near (ls.take b).reverse b i = ls[i]? := by
  unfold near
  have hl : (ls.take b).length = b := by rw [List.length_take]; omega
  rw [List.getElem?_reverse (by omega), hl]
  have : b - 1 - (b - 1 - i) = i := by omega
  rw [this, List.getElem?_take, ite_eq_left hi]

theorem firstNear_eq {n : Nat} {gs : List Con} {all : List Line} : ∀ {ls : List Line} {i : Nat}, all.drop i = ls → i ≤ all.length →
    (firstNear n gs i (all.take i).reverse ls).1 = firstWrong n gs all i ls ∧ ((firstWrong n gs all i ls) = none → (firstNear n gs i (all.take i).reverse ls).2 = all.reverse)
  | [], i, h, hi => ⟨rfl, fun _ => by
      have : all.take i = all := List.take_of_length_le (List.drop_eq_nil_iff.mp h)
      exact congrArg List.reverse this⟩
  | l :: ls, i, h, hi => by
    have hlt : i < all.length := by
      refine Nat.lt_of_not_le fun hn => ?_
      rw [List.drop_eq_nil_iff.mpr hn] at h; cases h
    have hd := (List.drop_eq_getElem_cons hlt).symm.trans h
    cases hd
    have ht : all[i] :: (all.take i).reverse = (all.take (i + 1)).reverse := by rw [List.take_succ_eq_append_getElem hlt, List.reverse_append]; rfl
    unfold firstNear firstWrong
    rw [findBy_eq (ls := all) fun j hj => near_eq hi hj, ht]
    cases wrong n (find n gs all i) all[i] with
    | some w => exact ⟨rfl, nofun⟩
    | none => exact firstNear_eq rfl hlt

theorem checkNear_eq {n : Nat} {gs : List Con} {D : Derivation} : checkNear n gs D = check n gs D := by
  have ⟨h1, h2⟩ := firstNear_eq (n := n) (gs := gs) (all := D.lines) (ls := D.lines) (i := 0) rfl (Nat.zero_le _)
  change (firstNear n gs 0 [] D.lines).1 = _ at h1
  change _ → (firstNear n gs 0 [] D.lines).2 = _ at h2
  unfold checkNear check
  cases hf : firstNear n gs 0 [] D.lines with
  | mk o back =>
    rw [hf] at h1 h2
    dsimp only at h1 h2
    rw [← h1]
    cases o with
    | some r => rfl
    | none =>
      dsimp only
      rw [h2 h1.symm]
      unfold endBy
      have : D.lines.reverse = (D.lines.take D.lines.length).reverse := by rw [List.take_length]
      rw [this, findBy_eq (ls := D.lines) fun j hj => near_eq (Nat.le_refl _) hj]
      rfl

end Cleap.Bridge.M112Store
