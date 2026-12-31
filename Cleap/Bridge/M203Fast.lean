import Cleap.Bridge.M166Rows

/-!
# Cleap.Bridge.M203Fast: the check of a derivation, written for the kernel, and put together from pieces (step M203, an experiment)

doc/TASK-LEAN-AFTER-1508.md M203; doc/reports/REPORT-M203.md. The kernel's check of long evidence (`M166Rows.rowCheck`) spends most of its time on finding rows by their position in a list, and on the position of each unknown, which it counts out by a recursive function.

* **The same functions for the kernel**, written with recursors, as step M150 did for `scanRaw`: `vixF`, `placeF`, `gatherF`, `rowsF`, `addToF`, `lineF`. Each has a theorem that it is the function that it stands for.
* `Tree`, `grow`, `Tree.at`: rows in a tree, so that a position is found in as many steps as the tree is deep. `at_grow`: it is the list's.
* `linesF`: the lines from a number on. `linesF_eq`: **it accepts what `rowFirst` accepts.** `linesF_append`: it can be cut anywhere.
* `rowCheckF`, `confirmFast`, `confirmFastAny`: the whole check as one computation. `confirmFast_eq`, `confirmFastAny_eq`: **they are step M19's.**
* `rowCheck_of_pieces`, `rowCheck_of_split`: the whole check from lemmas about its pieces, with these functions and with those of step M166.

**No rule, table or public command reads this module.**
-/

namespace Cleap.Bridge.M203Fast

open Cleap.Source (Ctx Ty Tm Env Val Var Rel)
open Cleap.Bridge.LeastPoint (Con pubSum system system_length valueCons valueSystem valueSystem_length)
open Cleap.Bridge.SumFibre (vix numIx ixs)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M150Sparse
open Cleap.Bridge.M166Rows

/-! ## The rows of the request -/

/-- `vix`, the position of an unknown. -/
noncomputable def vixF {Γ : Ctx} {a : Ty} (x : Var Γ a) : Nat := Var.rec (motive := fun _ _ _ => Nat) 0 (fun _ ih => Nat.succ ih) x

theorem vixF_eq : ∀ {Γ : Ctx} {a : Ty} (x : Var Γ a), vixF x = vix x
  | _, _, .here => rfl
  | _, _, .there x => congrArg Nat.succ (vixF_eq x)

/-- `place`. -/
noncomputable def placeF (i : Nat) (c : Int) (rest : Terms → Terms) (ts : Terms) : Terms :=
  List.rec (motive := fun _ => Terms) (put i c (rest []))
    (fun p ts ih => bif Nat.blt i p.1 then put i c (rest (p :: ts)) else bif Nat.beq i p.1 then put i (Int.add c p.2) (rest ts) else p :: ih) ts

theorem placeF_eq (i : Nat) (c : Int) (rest : Terms → Terms) : ∀ ts, placeF i c rest ts = place i c rest ts
  | [] => rfl
  | (j, b) :: ts => by
    show (bif Nat.blt i j then _ else bif Nat.beq i j then _ else (j, b) :: placeF i c rest ts) = _
    rw [placeF_eq i c rest ts]; rfl

/-- `gather` on the terms of a guard, with their unknowns. -/
noncomputable def gatherF {Δ : Ctx} (n : Nat) (ts : List (Int × Var Δ .nat)) : Terms :=
  List.rec (motive := fun _ => Terms) [] (fun p _ ih => bif Nat.blt (vixF p.2) n then placeF (vixF p.2) p.1 id ih else ih) ts

theorem gatherF_eq {Δ : Ctx} (n : Nat) : ∀ ts : List (Int × Var Δ .nat), gatherF n ts = gather n (ixs ts)
  | [] => rfl
  | (c, x) :: ts => by
    show (bif Nat.blt (vixF x) n then placeF (vixF x) c id (gatherF n ts) else gatherF n ts) = _
    rw [gatherF_eq n ts, placeF_eq, vixF_eq]; rfl

/-- The public part of a guard, and its constant. -/
noncomputable def pubF {Δ : Ctx} (n : Nat) (pub : Nat → Int) (k : Int) (ts : List (Int × Var Δ .nat)) : Int :=
  List.rec (motive := fun _ => Int) k (fun p _ ih => bif Nat.blt (vixF p.2) n then ih else Int.add (Int.mul p.1 (pub (Nat.sub (vixF p.2) n))) ih) ts

theorem pubF_eq {Δ : Ctx} (n : Nat) (pub : Nat → Int) (k : Int) : ∀ ts : List (Int × Var Δ .nat), pubF n pub k ts = pubSum n pub (ixs ts) + k
  | [] => (Int.zero_add k).symm
  | (c, x) :: ts => by
    show (bif Nat.blt (vixF x) n then pubF n pub k ts else c * pub (vixF x - n) + pubF n pub k ts) = (if vix x < n then 0 else c * pub (vix x - n)) + pubSum n pub (ixs ts) + k
    rw [pubF_eq n pub k ts, vixF_eq]
    cases h : Nat.blt (vix x) n with
    | true => rw [ite_eq_left (Nat.blt_eq.mp h), Int.zero_add]; rfl
    | false => rw [ite_eq_right (fun e => by rw [Nat.blt_eq.mpr e] at h; cases h), Int.add_assoc]; rfl

/-- The rows of one guard in front of others: one for an inequality, two for an equation. -/
def withRows (r : Rel) (t : Thin) (rest : List Thin) : List Thin := match r with
  | .le => t :: rest
  | .eq => t :: (flip t.1, -t.2) :: rest

/-- The rows of the leading guards. After `fuel` guards the rest is left to the function that this one stands for. So the result doesn't depend on `fuel`. -/
noncomputable def leadF (n : Nat) (pub : Nat → Int) (fuel : Nat) : {Δ : Ctx} → {c : Ty} → Tm Δ c → List Thin :=
  Nat.rec (motive := fun _ => {Δ : Ctx} → {c : Ty} → Tm Δ c → List Thin) (fun e => atomsThin n pub (AbsRules.leadAtoms e))
    (fun _ ih {_ _} e => match e with
      | .guard (.atom r ts k) e => withRows r (gatherF n ts, pubF n pub k ts) (ih e)
      | _ => []) fuel

theorem leadF_eq (n : Nat) (pub : Nat → Int) : ∀ (fuel : Nat) {Δ : Ctx} {c : Ty} (e : Tm Δ c), leadF n pub fuel e = atomsThin n pub (AbsRules.leadAtoms e)
  | 0, _, _, _ => rfl
  | fuel + 1, _, _, e => by
    show (match e with | .guard (.atom r ts k) e => withRows r (gatherF n ts, pubF n pub k ts) (leadF n pub fuel e) | _ => []) = _
    split
    · rename_i r ts k e
      rw [leadF_eq n pub fuel e, gatherF_eq, pubF_eq]
      cases r <;> rfl
    · rename_i h
      unfold AbsRules.leadAtoms
      split
      · rename_i r ts k e; exact absurd rfl (h r ts k e)
      · rfl

/-- More guards than any query has. -/
def many : Nat := 100000

/-- `thinRows`: the unknowns are counted, and then the guards are read. -/
noncomputable def rowsF (pub : Nat → Int) (fuel : Nat) : {Δ : Ctx} → {c : Ty} → Tm Δ c → Nat → Nat × List Thin :=
  Nat.rec (motive := fun _ => {Δ : Ctx} → {c : Ty} → Tm Δ c → Nat → Nat × List Thin) (fun e n => thinRows pub n e)
    (fun _ ih {_ _} e n => match e with
      | .let_ (a := .nat) .free b => ih b (Nat.succ n)
      | e => (n, leadF n pub many e)) fuel

theorem rowsF_eq (pub : Nat → Int) : ∀ (fuel : Nat) {Δ : Ctx} {c : Ty} (e : Tm Δ c) (n : Nat), rowsF pub fuel e n = thinRows pub n e
  | 0, _, _, _, _ => rfl
  | fuel + 1, _, _, e, n => by
    show (match e with | .let_ (a := .nat) .free b => rowsF pub fuel b (Nat.succ n) | e => (n, leadF n pub many e)) = _
    split
    · rename_i b
      rw [rowsF_eq pub fuel b, thinRows]
    · rename_i e h
      rw [leadF_eq, thinRows]
      exact h

/-! ## Rows in a tree -/

inductive Tree (α : Type) where
  | leaf (a : Option α)
  | node (l r : Tree α)

/-- The first `2 ^ d` things of a list as a tree of depth `d`, and the rest of the list.

The kernel takes each half apart before it goes on (`Prod.rec`, not `.1` and `.2`). So it holds the list's rest as it stands, not as a chain of rests to work out, and its recursion is about as deep as the tree. With `.1` and `.2` it was in proportion to `2 ^ d`, and 13 exams reached Lean's limit (`REPORT-M203.md`, section 5). -/
noncomputable def grow {α : Type} (d : Nat) : List α → Tree α × List α :=
  Nat.rec (motive := fun _ => List α → Tree α × List α)
    (fun xs => List.rec (motive := fun _ => Tree α × List α) (.leaf none, []) (fun a xs _ => (.leaf (some a), xs)) xs)
    (fun _ ih xs => Prod.rec (motive := fun _ => Tree α × List α) (fun l rest => Prod.rec (motive := fun _ => Tree α × List α) (fun r rest => (.node l r, rest)) (ih rest)) (ih xs)) d

/-- What a tree of depth `d` has at a position. -/
noncomputable def Tree.at {α : Type} (t : Tree α) (d i : Nat) : Option α :=
  Tree.rec (motive := fun _ => Nat → Nat → Option α) (fun a _ _ => a)
    (fun _ _ il ir d i => bif Nat.blt i (Nat.pow 2 (Nat.pred d)) then il (Nat.pred d) i else ir (Nat.pred d) (Nat.sub i (Nat.pow 2 (Nat.pred d)))) t d i

theorem grow_rest {α : Type} : ∀ (d : Nat) (xs : List α), (grow d xs).2 = xs.drop (2 ^ d)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | d + 1, xs => by
    show (grow d (grow d xs).2).2 = _
    rw [grow_rest d, grow_rest d, List.drop_drop, Nat.pow_succ, Nat.mul_two]

theorem at_grow {α : Type} : ∀ (d : Nat) (xs : List α) (i : Nat), i < 2 ^ d → (grow d xs).1.at d i = xs[i]?
  | 0, [], _, _ => rfl
  | 0, _ :: _, 0, _ => rfl
  | 0, _ :: _, i + 1, h => absurd h (by rw [Nat.pow_zero]; omega)
  | d + 1, xs, i, h => by
    show (bif Nat.blt i (2 ^ d) then (grow d xs).1.at d i else (grow d (grow d xs).2).1.at d (i - 2 ^ d)) = _
    rw [Nat.pow_succ] at h
    cases hb : Nat.blt i (2 ^ d) with
    | true => exact at_grow d xs i (Nat.blt_eq.mp hb)
    | false =>
      have hi : ¬ i < 2 ^ d := fun e => by rw [Nat.blt_eq.mpr e] at hb; cases hb
      show (grow d (grow d xs).2).1.at d (i - 2 ^ d) = _
      rw [at_grow d _ _ (by omega), grow_rest, List.getElem?_drop, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]

/-- `t` has the things of `xs`, and `d` is deep enough for all of them. -/
def Holds (d : Nat) (t : Tree Thin) (xs : List Thin) : Prop := grow d xs = (t, [])

/-- What the tree has at a position below its size, and nothing beyond. -/
noncomputable def look (t : Tree Thin) (d i : Nat) : Option Thin := bif Nat.blt i (Nat.pow 2 d) then t.at d i else none

theorem look_eq {d : Nat} {t : Tree Thin} {xs : List Thin} (h : Holds d t xs) (i : Nat) : look t d i = xs[i]? := by
  have h1 : (grow d xs).1 = t := congrArg Prod.fst h
  have h2 : xs.drop (2 ^ d) = [] := (grow_rest d xs).symm.trans (congrArg Prod.snd h)
  show (bif Nat.blt i (2 ^ d) then _ else _) = _
  cases hb : Nat.blt i (2 ^ d) with
  | true => rw [← h1]; exact at_grow d xs i (Nat.blt_eq.mp hb)
  | false =>
    have hi : ¬ i < 2 ^ d := fun e => by rw [Nat.blt_eq.mpr e] at hb; cases hb
    have := List.drop_eq_nil_iff.mp h2
    exact (List.getElem?_eq_none (by omega)).symm

/-! ## Comparing and adding up -/

noncomputable def intBeq (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) b) a

theorem intBeq_eq (a b : Int) : intBeq a b = decide (a = b) := by
  have key {x : Bool} {p : Prop} [Decidable p] (h : x = true ↔ p) : x = decide p := by
    cases x with
    | true => exact (decide_eq_true (h.mp rfl)).symm
    | false => exact (decide_eq_false fun hp => Bool.false_ne_true (h.mpr hp)).symm
  refine key ?_
  cases a <;> cases b
  · exact ⟨fun h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h), fun h => by cases h; exact Nat.beq_refl _⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨fun h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h), fun h => by cases h; exact Nat.beq_refl _⟩

theorem intBeq_iff {a b : Int} : intBeq a b = true ↔ a = b := by rw [intBeq_eq]; exact decide_eq_true_iff

/-- Whether each term of the first list is the one of the second, by a test of the two coefficients. -/
noncomputable def pairs (test : Int → Int → Bool) (a : Terms) : Terms → Bool :=
  List.rec (motive := fun _ => Terms → Bool) (fun b => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) b)
    (fun p _ ih b => List.rec (motive := fun _ => Bool) false (fun q qs _ => bif Nat.beq p.1 q.1 then bif test p.2 q.2 then ih qs else false else false) b) a

theorem both_iff {p q r : Bool} : (bif p then bif q then r else false else false) = true ↔ p = true ∧ q = true ∧ r = true := by
  cases p <;> cases q <;> cases r <;> simp

theorem pairs_eq : ∀ {a b : Terms}, pairs intBeq a b = true ↔ a = b
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨nofun, nofun⟩
  | _ :: _, [] => ⟨nofun, nofun⟩
  | (i, x) :: a, (j, y) :: b => by
    refine both_iff.trans ?_
    show Nat.beq i j = true ∧ intBeq x y = true ∧ pairs intBeq a b = true ↔ _
    rw [pairs_eq, intBeq_iff, Nat.beq_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3], fun h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

/-- `addTo`. -/
noncomputable def addToF (m : Int) (rs : Terms) : Terms → Terms :=
  List.rec (motive := fun _ => Terms → Terms) id (fun p _ ih ts => placeF p.1 (Int.mul m p.2) ih ts) rs

theorem addToF_eq (m : Int) : ∀ rs, addToF m rs = addTo m rs
  | [] => rfl
  | (i, a) :: rs => by
    funext ts
    show placeF i (m * a) (addToF m rs) ts = _
    rw [addToF_eq m rs, placeF_eq]; rfl

/-- Dividing by `d` gives the second list, by multiplying. -/
noncomputable def divides (d : Nat) : Terms → Terms → Bool := pairs fun a b => intBeq a (Int.mul b (Int.ofNat d))

theorem divides_iff {d : Nat} (hd : d ≠ 0) : ∀ {a b : Terms}, divides d a b = true ↔ thinLeft d a = none ∧ a.map (fun p => (p.1, p.2 / (d : Int))) = b
  | [], [] => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | [], _ :: _ => ⟨nofun, fun h => nomatch h.2⟩
  | _ :: _, [] => ⟨nofun, fun h => nomatch h.2⟩
  | (i, x) :: a, (j, y) :: b => by
    have hd' : (d : Int) ≠ 0 := fun e => hd (Int.ofNat.inj e)
    refine both_iff.trans ?_
    show Nat.beq i j = true ∧ intBeq x (y * (d : Int)) = true ∧ divides d a b = true ↔ (if x % (d : Int) = 0 then thinLeft d a else some (i, x)) = none ∧ (i, x / (d : Int)) :: a.map _ = _
    rw [divides_iff hd, intBeq_iff, Nat.beq_eq]
    constructor
    · rintro ⟨rfl, rfl, h, rfl⟩
      rw [ite_eq_left (Int.mul_emod_left y d), Int.mul_ediv_cancel y hd']
      exact ⟨h, rfl⟩
    · intro ⟨h1, h2⟩
      split at h1
      · rename_i hx
        cases h2
        exact ⟨rfl, (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hx)).symm, h1, rfl⟩
      · cases h1

/-! ## One line -/

/-- An answer without its reason. -/
def good {α ε : Type} : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

/-- What a source names. -/
noncomputable def srcF (n d : Nat) (rs ls : Tree Thin) (before : Nat) (s : Src) : Option Thin :=
  Src.rec (motive := fun _ => Option Thin) (fun i => look rs d i) (fun i => bif Nat.blt i before then look ls d i else none)
    (fun j => bif Nat.blt j n then some ([(j, -1)], 0) else none) s

section
variable {n d : Nat} {R T : Tree Thin} {rs : List Thin} {ls : List ThinLine}

theorem srcF_eq (hR : Holds d R rs) (hT : Holds d T (ls.map (·.says))) (b : Nat) (s : Src) : srcF n d R T b s = good (rowFind n rs ls b s) := by
  cases s with
  | row i =>
    show look R d i = good (match rs[i]? with | some t => .ok t | none => .error (Why.noRow i))
    rw [look_eq hR]; cases rs[i]? <;> rfl
  | line i =>
    show (bif Nat.blt i b then look T d i else none) = good (match ls[i]? with | some l => if i < b then .ok l.says else .error (Why.notEarlier i) | none => .error (Why.notEarlier i))
    rw [look_eq hT, List.getElem?_map]
    cases h : Nat.blt i b with
    | true => cases ls[i]? with
      | none => rfl
      | some l => dsimp only; rw [ite_eq_left (Nat.blt_eq.mp h)]; rfl
    | false => cases ls[i]? with
      | none => rfl
      | some l => dsimp only; rw [ite_eq_right fun e => by rw [Nat.blt_eq.mpr e] at h; cases h]; rfl
  | unknown j =>
    show (bif Nat.blt j n then _ else _) = good (if j < n then _ else _)
    cases h : Nat.blt j n with
    | true => rw [ite_eq_left (Nat.blt_eq.mp h)]; rfl
    | false => rw [ite_eq_right fun e => by rw [Nat.blt_eq.mpr e] at h; cases h]; rfl
end

noncomputable def negF (a : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) a

theorem negF_iff {a : Int} : negF a = true ↔ a < 0 := by
  cases a with
  | ofNat n => exact ⟨nofun, fun h => absurd h (Int.not_lt.mpr (Int.natCast_nonneg n))⟩
  | negSucc n => exact ⟨fun _ => Int.negSucc_lt_zero n, fun _ => rfl⟩

/-- The rows added up, if each can be found and no multiplier is negative. -/
noncomputable def sumF (find : Src → Option Thin) (ps : List (Int × Src)) : Option Thin :=
  List.rec (motive := fun _ => Option Thin) (some ([], 0))
    (fun p _ ih => bif negF p.1 then none else
      Option.rec (motive := fun _ => Option Thin) none
        (fun r => Option.rec (motive := fun _ => Option Thin) none (fun t => some (addToF p.1 r.1 t.1, Int.add (Int.mul p.1 r.2) t.2)) ih) (find p.2)) ps

theorem sumF_eq {find : Src → Option Thin} {find' : Src → Except Why Thin} (h : ∀ s, find s = good (find' s)) : ∀ ps, sumF find ps = good (thinTotal find' ps)
  | [] => rfl
  | (m, s) :: ps => by
    show (bif negF m then none else Option.rec (motive := fun _ => Option Thin) none
      (fun r => Option.rec (motive := fun _ => Option Thin) none (fun t => some (addToF m r.1 t.1, Int.add (Int.mul m r.2) t.2)) (sumF find ps)) (find s)) =
      good (if m < 0 then .error (.negative m) else match find' s, thinTotal find' ps with | .ok r, .ok t => .ok (addTo m r.1 t.1, m * r.2 + t.2) | .error w, _ | .ok _, .error w => .error w)
    rw [sumF_eq h ps, h s]
    cases hm : negF m with
    | true => rw [ite_eq_left (negF_iff.mp hm)]; rfl
    | false =>
      rw [ite_eq_right fun e => by rw [negF_iff.mpr e] at hm; cases hm]
      cases find' s with
      | error => rfl
      | ok r => cases thinTotal find' ps with
        | error => rfl
        | ok t => exact congrArg (fun f => some (f t.1, m * r.2 + t.2)) (addToF_eq m r.1)

/-- Whether a line follows. -/
noncomputable def lineF (find : Src → Option Thin) (l : ThinLine) : Bool :=
  Rule.rec (motive := fun _ => Bool)
    (fun ps => Option.rec (motive := fun _ => Bool) false (fun r => bif intBeq r.2 l.says.2 then pairs intBeq r.1 l.says.1 else false) (sumF find ps))
    (fun d s => bif Nat.beq d 0 then false else
      Option.rec (motive := fun _ => Bool) false (fun r => bif intBeq (ceil r.2 d) l.says.2 then divides d r.1 l.says.1 else false) (find s)) l.how

theorem two_iff {p q : Bool} : (bif p then q else false) = true ↔ p = true ∧ q = true := by cases p <;> cases q <;> simp

theorem bool_eq {p q : Bool} (h : p = true ↔ q = true) : p = q := Bool.eq_iff_iff.mpr h

theorem lineF_eq {find : Src → Option Thin} {n : Nat} {find' : Src → Except Why Thin} (h : ∀ s, find s = good (find' s)) (l : ThinLine) :
    lineF find l = (thinWrong n find' l).isNone := by
  obtain ⟨how, says⟩ := l
  have fin (r : Thin) : (if r = says then none else some (Why.differs (expandRow n r))).isNone = true ↔ r = says := by
    split
    · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
    · exact ⟨nofun, fun e => absurd e ‹_›⟩
  cases how with
  | sum ps =>
    show Option.rec (motive := fun _ => Bool) false (fun r => bif intBeq r.2 says.2 then pairs intBeq r.1 says.1 else false) (sumF find ps) = (match thinTotal find' ps with | .error w => some w | .ok r => if r = says then none else some (.differs (expandRow n r))).isNone
    rw [sumF_eq h]
    cases thinTotal find' ps with
    | error => rfl
    | ok r =>
      refine bool_eq (two_iff.trans (Iff.trans ?_ (fin r).symm))
      rw [intBeq_iff, pairs_eq]
      exact ⟨fun ⟨h1, h2⟩ => Prod.ext h2 h1, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  | div d s =>
    show (bif Nat.beq d 0 then false else Option.rec (motive := fun _ => Bool) false (fun r => bif intBeq (ceil r.2 d) says.2 then divides d r.1 says.1 else false) (find s)) =
      (match thinDerive find' (.div d s) with | .error w => some w | .ok r => if r = says then none else some (.differs (expandRow n r))).isNone
    unfold thinDerive
    by_cases hd : d = 0
    · subst hd; rfl
    · dsimp only
      rw [ite_eq_right hd, show Nat.beq d 0 = false from Bool.eq_false_iff.mpr fun e => hd (Nat.eq_of_beq_eq_true e), h s]
      cases find' s with
      | error => rfl
      | ok r =>
        show (bif intBeq (ceil r.2 d) says.2 then divides d r.1 says.1 else false) = _
        dsimp only
        refine bool_eq (two_iff.trans ?_)
        rw [intBeq_iff, divides_iff hd]
        cases hl : thinLeft d r.1 with
        | some p => exact ⟨fun h => (nomatch h.2.1), nofun⟩
        | none =>
          refine Iff.trans ?_ (fin (thinDivide d r)).symm
          exact ⟨fun ⟨h1, _, h2⟩ => Prod.ext h2 h1, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-! ## The lines -/

/-- Whether the lines from number `i` on follow. -/
noncomputable def linesF (n d : Nat) (rs ls : Tree Thin) (all : List ThinLine) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun l _ ih i => bif lineF (srcF n d rs ls i) l then ih (Nat.succ i) else false) all

section
variable {n d : Nat} {R T : Tree Thin} {rs : List Thin} {ls : List ThinLine}

/-- **It accepts what step M166's check accepts.** -/
theorem linesF_eq (hR : Holds d R rs) (hT : Holds d T (ls.map (·.says))) : ∀ (i : Nat) (part : List ThinLine), linesF n d R T part i = (rowFirst n rs ls i part).isNone
  | _, [] => rfl
  | i, l :: part => by
    show (bif lineF (srcF n d R T i) l then linesF n d R T part (i + 1) else false) =
      (match thinWrong n (rowFind n rs ls i) l with | some w => some (Refused.line i w) | none => rowFirst n rs ls (i + 1) part).isNone
    rw [lineF_eq (n := n) (srcF_eq hR hT i), linesF_eq hR hT (i + 1) part]
    cases thinWrong n (rowFind n rs ls i) l <;> rfl

/-- **The lines may be cut anywhere.** `j` is the number of the first line of the second part. -/
theorem linesF_append {b : List ThinLine} : ∀ {a : List ThinLine} {i j : Nat}, linesF n d R T a i = true → Nat.add i a.length = j → linesF n d R T b j = true → linesF n d R T (a ++ b) i = true
  | [], _, _, _, rfl, h => h
  | l :: a, i, j, h, hj, hb => by
    have h := two_iff.mp h
    refine two_iff.mpr ⟨h.1, linesF_append h.2 (Eq.trans ?_ hj) hb⟩
    show i + 1 + a.length = i + (a.length + 1)
    omega

/-- Step M166's lines may be cut anywhere too. -/
theorem rowFirst_append {b : List ThinLine} : ∀ {a : List ThinLine} {i j : Nat}, rowFirst n rs ls i a = none → Nat.add i a.length = j → rowFirst n rs ls j b = none → rowFirst n rs ls i (a ++ b) = none
  | [], _, _, _, rfl, h => h
  | l :: a, i, j, h, hj, hb => by
    unfold rowFirst at h
    show rowFirst n rs ls i (l :: (a ++ b)) = none
    unfold rowFirst
    split at h
    · cases h
    · exact rowFirst_append h (Eq.trans (by show i + 1 + a.length = i + (a.length + 1); omega) hj) hb
end

/-- Whether the last row can't be satisfied. -/
noncomputable def lastF (n d : Nat) (rs ls : Tree Thin) (lines : Nat) (s : Src) : Bool :=
  Option.rec (motive := fun _ => Bool) false (fun r => (thinEnds r).isNone) (srcF n d rs ls lines s)

/-- The end of step M166's check. -/
def rowLast (n : Nat) (rs : List Thin) (E : ThinDerivation) : Option Refused :=
  match rowFind n rs E.lines E.lines.length E.last with
  | .error w => some (.last w)
  | .ok r => (thinEnds r).map .last

theorem rowCheck_none {n : Nat} {rs : List Thin} {E : ThinDerivation} : (rowCheck n rs E).isNone = ((rowFirst n rs E.lines 0 E.lines).isNone && (rowLast n rs E).isNone) := by
  unfold rowCheck
  cases rowFirst n rs E.lines 0 E.lines <;> rfl

theorem lastF_eq {n d : Nat} {R T : Tree Thin} {rs : List Thin} {E : ThinDerivation} (hR : Holds d R rs) (hT : Holds d T (E.lines.map (·.says))) :
    lastF n d R T E.lines.length E.last = (rowLast n rs E).isNone := by
  unfold lastF rowLast
  rw [srcF_eq hR hT]
  cases rowFind n rs E.lines E.lines.length E.last with
  | error => rfl
  | ok r => show (thinEnds r).isNone = ((thinEnds r).map Refused.last).isNone; cases thinEnds r <;> rfl

/-! ## The whole check at once -/

def isNil {α : Type} : List α → Bool
  | [] => true
  | _ :: _ => false

/-- `rowCheck` with trees of depth `d`. If a list is longer than that, it is step M166's own. -/
noncomputable def rowCheckF (d n : Nat) (rs : List Thin) (E : ThinDerivation) : Bool :=
  bif isNil (grow d rs).2 && isNil (grow d (E.lines.map (·.says))).2 then
    bif linesF n d (grow d rs).1 (grow d (E.lines.map (·.says))).1 E.lines 0 then lastF n d (grow d rs).1 (grow d (E.lines.map (·.says))).1 E.lines.length E.last else false
  else (rowCheck n rs E).isNone

theorem holds_of_nil {d : Nat} {xs : List Thin} (h : isNil (grow d xs).2 = true) : Holds d (grow d xs).1 xs := by
  refine Prod.ext rfl ?_
  show (grow d xs).2 = []
  cases hx : (grow d xs).2 with
  | nil => rfl
  | cons => rw [hx] at h; cases h

theorem rowCheckF_eq (d n : Nat) (rs : List Thin) (E : ThinDerivation) : rowCheckF d n rs E = (rowCheck n rs E).isNone := by
  unfold rowCheckF
  cases h : isNil (grow d rs).2 && isNil (grow d (E.lines.map (·.says))).2 with
  | false => rfl
  | true =>
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [linesF_eq (holds_of_nil h1) (holds_of_nil h2), lastF_eq (holds_of_nil h1) (holds_of_nil h2), rowCheck_none]
    cases (rowFirst n rs E.lines 0 E.lines).isNone <;> rfl

noncomputable def lengthF {α : Type} (xs : List α) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) xs

/-- A depth for trees that hold the rows and the lines. No theorem asks for it: with too small a depth step M166's check would run. -/
noncomputable def deep (rs : List Thin) (ls : List Line) : Nat := Nat.succ (Nat.log2 (Nat.add (lengthF rs) (lengthF ls)))

/-- The same for a derivation with all its zeros. Lines of another width are left to `check`. -/
noncomputable def checkF (d n : Nat) (rs : List Thin) (D : Derivation) (dense : Bool) : Bool :=
  Option.rec (motive := fun _ => Bool) dense (fun ls => rowCheckF d n rs ⟨ls, D.last⟩) (thinLines (scanFast n) D.lines)

theorem checkF_eq (d n : Nat) (rs : List Thin) (D : Derivation) (dense : Option Refused) : checkF d n rs D dense.isNone = (checkRowsWith (scanFast n) n rs D dense).isNone := by
  unfold checkF checkRowsWith
  cases thinLines (scanFast n) D.lines with
  | none => rfl
  | some ls => exact rowCheckF_eq ..

section
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
variable {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence)

/-- The width and the rows for evidence about the guards, and for evidence with the value's equation. -/
noncomputable def guardRowsF : Nat × List Thin := rowsF (numIx ρ) many e 0
noncomputable def valueRowsF : Nat × List Thin := ((guardRowsF ρ e).1, (guardRowsF ρ e).2 ++ (valueCons ρ e v).map thinCon)

/-- `okRows`, with trees that are deep enough. -/
noncomputable def okFast : Evidence → Bool
  | .guards D => checkF (deep (guardRowsF ρ e).2 D.lines) (guardRowsF ρ e).1 (guardRowsF ρ e).2 D (check (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 D).isNone
  | .value D => checkF (deep (valueRowsF ρ e v).2 D.lines) (valueRowsF ρ e v).1 (valueRowsF ρ e v).2 D (check (valueSystem ρ e v).1 (valueSystem ρ e v).2 D).isNone
  | w => w.ok ρ e v

theorem okFast_eq : okFast ρ e v w = w.ok ρ e v := by
  refine Eq.trans ?_ (okRows_eq ρ e v w)
  cases w with
  | rule | sum => rfl
  | guards D => unfold okFast okRows checkGuardRows guardRowsF; dsimp only; rw [checkF_eq, rowsF_eq]
  | value D => unfold okFast okRows checkValueRows valueRowsF guardRowsF; dsimp only; rw [checkF_eq, rowsF_eq]

/-- **`confirm` and `confirmAny` as one computation.** -/
noncomputable def confirmFast : Bool := decide (w.root ∈ tbl.names) && okFast ρ e v w
noncomputable def confirmFastAny : Bool := decide (w.scope = .noResult) && confirmFast tbl ρ e .bot w

/-- **They are step M19's.** -/
theorem confirmFast_eq : confirmFast tbl ρ e v w = confirm tbl ρ e v w := by unfold confirmFast confirm; rw [okFast_eq]
theorem confirmFastAny_eq : confirmFastAny tbl ρ e w = confirmAny tbl ρ e w := by unfold confirmFastAny confirmAny; rw [confirmFast_eq]

variable {tbl ρ e v w}

theorem confirm_of_fast (h : confirmFast tbl ρ e v w = true) : confirm tbl ρ e v w = true := (confirmFast_eq ..).symm.trans h
theorem confirmAny_of_fast (h : confirmFastAny tbl ρ e w = true) : confirmAny tbl ρ e w = true := (confirmFastAny_eq ..).symm.trans h

/-! ## The whole check from its pieces -/

/-- **From lemmas about pieces**: the rows of the request are those of the tree `R`, the lines without their zeros are `ls`, `T` has their rows, all lines follow, and the last row can't hold. The premise about the lines is put together with `linesF_append`. -/
theorem rowCheck_of_pieces {n d : Nat} {rs : List Thin} {D : Derivation} {dense : Option Refused} {R T : Tree Thin} {ls : List ThinLine} (hR : Holds d R rs) (hL : thinLines (scanFast n) D.lines = some ls)
    (hT : Holds d T (ls.map (·.says))) (h : linesF n d R T ls 0 = true) (hE : lastF n d R T ls.length D.last = true) : (checkRowsWith (scanFast n) n rs D dense).isNone = true := by
  unfold checkRowsWith
  rw [hL]
  show (rowCheck n rs ⟨ls, D.last⟩).isNone = true
  rw [rowCheck_none]
  exact Bool.and_eq_true_iff.mpr ⟨(linesF_eq hR hT 0 ls).symm.trans h, (lastF_eq (E := ⟨ls, D.last⟩) hR hT).symm.trans hE⟩

/-- The same with step M166's own functions. -/
theorem rowCheck_of_split {n : Nat} {rs : List Thin} {D : Derivation} {dense : Option Refused} {ls : List ThinLine} (hL : thinLines (scanFast n) D.lines = some ls)
    (h : rowFirst n rs ls 0 ls = none) (hE : rowLast n rs ⟨ls, D.last⟩ = none) : (checkRowsWith (scanFast n) n rs D dense).isNone = true := by
  unfold checkRowsWith
  rw [hL]
  show (rowCheck n rs ⟨ls, D.last⟩).isNone = true
  rw [rowCheck_none, h, hE]; rfl

/-- The rows of evidence about the guards, as a tree. -/
theorem guards_of_pieces {n d : Nat} {D : Derivation} {R T : Tree Thin} {ls : List ThinLine} (hn : (guardRowsF ρ e).1 = n) (hR : Holds d R (guardRowsF ρ e).2) (hL : thinLines (scanFast n) D.lines = some ls)
    (hT : Holds d T (ls.map (·.says))) (h : linesF n d R T ls 0 = true) (hE : lastF n d R T ls.length D.last = true) : (Evidence.guards D).ok ρ e v = true := by
  subst hn
  rw [← okRows_eq]
  unfold okRows checkGuardRows; dsimp only
  rw [← rowsF_eq (numIx ρ) many e 0]
  exact rowCheck_of_pieces hR hL hT h hE

theorem value_of_pieces {n d : Nat} {D : Derivation} {R T : Tree Thin} {ls : List ThinLine} (hn : (valueRowsF ρ e v).1 = n) (hR : Holds d R (valueRowsF ρ e v).2) (hL : thinLines (scanFast n) D.lines = some ls)
    (hT : Holds d T (ls.map (·.says))) (h : linesF n d R T ls 0 = true) (hE : lastF n d R T ls.length D.last = true) : (Evidence.value D).ok ρ e v = true := by
  subst hn
  rw [← okRows_eq]
  unfold okRows checkValueRows; dsimp only
  rw [← rowsF_eq (numIx ρ) many e 0]
  exact rowCheck_of_pieces hR hL hT h hE

/-- With step M166's rows and lines, as they are. -/
theorem guards_of_split {n : Nat} {rs : List Thin} {D : Derivation} {ls : List ThinLine} (hR : thinRows (numIx ρ) 0 e = (n, rs)) (hL : thinLines (scanFast n) D.lines = some ls)
    (h : rowFirst n rs ls 0 ls = none) (hE : rowLast n rs ⟨ls, D.last⟩ = none) : (Evidence.guards D).ok ρ e v = true := by
  rw [← okRows_eq]
  unfold okRows checkGuardRows; dsimp only
  rw [hR]
  exact rowCheck_of_split hL h hE

/-- The table has the rule, and the evidence checks: that is `confirm`. -/
theorem confirm_of_ok (hr : decide (w.root ∈ tbl.names) = true) (h : w.ok ρ e v = true) : confirm tbl ρ e v w = true := Bool.and_eq_true_iff.mpr ⟨hr, h⟩
theorem confirmAny_of_ok (hr : decide (w.root ∈ tbl.names) = true) (hs : w.scope = .noResult) (h : w.ok ρ e .bot = true) : confirmAny tbl ρ e w = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs, confirm_of_ok hr h⟩
end

end Cleap.Bridge.M203Fast
