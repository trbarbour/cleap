import Cleap.Bridge.REP31Source

/-!
# Cleap.Bridge.REP35Fresh: labels that are fresh by construction (step REP35, an experiment)

doc/TASK-LEAN-AFTER-654.md, "REP35"; doc/DESIGN.md D23, Q22; doc/reports/REPORT-REP35.md. Step REP31 ties a count of answers to
the source under the premise that no label is used for two draws. Here the source has no labels, so nobody can use one twice,
and the translation gives them out.

* `Raw` is REP31's grammar without labels. A `let` still shares one draw.
* `Raw.trans` is the translation in one pass. It takes the next free label and returns the one after its last.
* `Raw.alloc` gives the labels alone, and `trans_eq` says that `trans` is REP31's translation of `alloc`.
* **`alloc_sites`**: the labels of a program are exactly the numbers from the first up to the last, each once, in the order of
  the text. So two parts that are translated one after the other have no label in common, and every program is `Fresh`.
* `Raw.outcomes` is the meaning of a program without labels. **`outcomes_erase`**: labels never mattered to the source's
  meaning, so `alloc` keeps every result with its multiplicity.
* **`Raw.count_ways`** is REP31's count without the premise of freshness. A result that is read and a node budget that sufficed
  are still premises.

**No command, rule or table reads this module, and it says nothing about the production generator.**
-/

namespace Cleap.REP35

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31

/-! ## The language without labels -/

/-- REP31's programs without labels. `Γ` variables are in scope. -/
inductive Raw : Nat → Type
  | lit {Γ : Nat} (b : Bool) : Raw Γ
  | var {Γ : Nat} (x : Fin Γ) : Raw Γ
  /-- An unknown bit. -/
  | free {Γ : Nat} : Raw Γ
  /-- One draw among literal bits. -/
  | pick {Γ : Nat} (b : Bool) (bs : List Bool) : Raw Γ
  /-- `a <|> b`. -/
  | or {Γ : Nat} (a b : Raw Γ) : Raw Γ
  /-- `let x := e; body`. All uses of `x` read one draw. -/
  | bind {Γ : Nat} (e : Raw Γ) (body : Raw (Γ + 1)) : Raw Γ
  /-- `match e with | true => t | false => f`. -/
  | test {Γ : Nat} (e t f : Raw Γ) : Raw Γ
  /-- `a =:= b`. -/
  | eq {Γ : Nat} (a b : Raw Γ) : Raw Γ
  /-- `a &> b`. -/
  | post {Γ : Nat} (a b : Raw Γ) : Raw Γ

/-- A labelled program without its labels. -/
def erase : {Γ : Nat} → Src Γ → Raw Γ
  | _, .lit b => .lit b
  | _, .var x => .var x
  | _, .free _ => .free
  | _, .pick _ b bs => .pick b bs
  | _, .or _ a b => .or (erase a) (erase b)
  | _, .bind e body => .bind (erase e) (erase body)
  | _, .test e t f => .test (erase e) (erase t) (erase f)
  | _, .eq _ a b => .eq (erase a) (erase b)
  | _, .post a b => .post (erase a) (erase b)

/-- All labels of a program in the order of the text: those of the draws, and those that name a guard. -/
def sites : {Γ : Nat} → Src Γ → List Nat
  | _, .lit _ | _, .var _ => []
  | _, .free k | _, .pick k _ _ => [k]
  | _, .or k a b | _, .eq k a b => k :: (sites a ++ sites b)
  | _, .bind e body => sites e ++ sites body
  | _, .test e t f => sites e ++ (sites t ++ sites f)
  | _, .post a b => sites a ++ sites b

/-- The labels of the draws are among all labels, in order. -/
theorem draws_sites {Γ : Nat} (p : Src Γ) : (p.draws.map Prod.fst).Sublist (sites p) := by
  induction p with
  | lit | var => exact .slnil
  | free | pick => exact .refl _
  | or k a b iha ihb =>
    show ((k, 2) :: (a.draws ++ b.draws)).map Prod.fst |>.Sublist _
    rw [List.map_cons, List.map_append]; exact (iha.append ihb).cons_cons k
  | bind e body ihe ihb => rw [Src.draws, List.map_append]; exact ihe.append ihb
  | test e t f ihe iht ihf => rw [Src.draws, List.map_append, List.map_append]; exact ihe.append (iht.append ihf)
  | eq g a b iha ihb => rw [Src.draws, List.map_append]; exact (iha.append ihb).cons g
  | post a b iha ihb => rw [Src.draws, List.map_append]; exact iha.append ihb

theorem fresh_of_sites {Γ : Nat} {p : Src Γ} (h : (sites p).Nodup) : p.Fresh := h.sublist (draws_sites p)

namespace Raw

/-! ## Giving out the labels -/

/-- **Labels from `k` on.** The second component is the next free label. -/
def alloc : {Γ : Nat} → Raw Γ → Nat → Src Γ × Nat
  | _, lit b, k => (.lit b, k)
  | _, var x, k => (.var x, k)
  | _, free, k => (.free k, k + 1)
  | _, pick b bs, k => (.pick k b bs, k + 1)
  | _, or a b, k =>
    let a' := alloc a (k + 1)
    let b' := alloc b a'.2
    (.or k a'.1 b'.1, b'.2)
  | _, bind e body, k =>
    let e' := alloc e k
    let body' := alloc body e'.2
    (.bind e'.1 body'.1, body'.2)
  | _, test e t f, k =>
    let e' := alloc e k
    let t' := alloc t e'.2
    let f' := alloc f t'.2
    (.test e'.1 t'.1 f'.1, f'.2)
  | _, eq a b, k =>
    let a' := alloc a (k + 1)
    let b' := alloc b a'.2
    (.eq k a'.1 b'.1, b'.2)
  | _, post a b, k =>
    let a' := alloc a k
    let b' := alloc b a'.2
    (.post a'.1 b'.1, b'.2)

/-- **The translation in one pass**, at fuel `n`, with the labels from `k` on. A `let` translates its expression once. -/
def trans (ι : Names) (n : Nat) : {Γ : Nat} → Raw Γ → (Fin Γ → Bool.L) → Nat → Bool.L × Nat
  | _, lit b, _, k => (.ofBool b, k)
  | _, var x, env, k => (env x, k)
  | _, free, _, k => (.hole (ι.id k), k + 1)
  | _, pick b bs, _, k => (bits (ι.id k) (b :: bs), k + 1)
  | _, or a b, env, k =>
    let a' := trans ι n a env (k + 1)
    let b' := trans ι n b env a'.2
    (.choice (ι.id k) [0, 0] fun
      | 0 => a'.1
      | 1 => b'.1
      | _ => .fail, b'.2)
  | _, bind e body, env, k =>
    let e' := trans ι n e env k
    trans ι n body (push e'.1 env) e'.2
  | _, test e t f, env, k =>
    let e' := trans ι n e env k
    let t' := trans ι n t env e'.2
    let f' := trans ι n f env t'.2
    (REP31.test t'.1 f'.1 n e'.1, f'.2)
  | _, eq a b, env, k =>
    let a' := trans ι n a env (k + 1)
    let b' := trans ι n b env a'.2
    (unify (ι.site k) a'.1 b'.1, b'.2)
  | _, post a b, env, k =>
    let a' := trans ι n a env k
    let b' := trans ι n b env a'.2
    (ensure.L n a'.1 b'.1, b'.2)

/-- **The one pass is REP31's translation of the labelled program.** -/
theorem trans_eq (ι : Names) (n : Nat) {Γ : Nat} (r : Raw Γ) : ∀ (env : Fin Γ → Bool.L) (k : Nat),
    r.trans ι n env k = ((r.alloc k).1.lift ι n env, (r.alloc k).2) := by
  induction r with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or a b iha ihb => intro env k; simp only [trans, alloc, Src.lift, iha, ihb]; rfl
  | eq a b iha ihb | post a b iha ihb => intro env k; simp only [trans, alloc, Src.lift, iha, ihb]
  | bind e body ihe ihb => intro env k; simp only [trans, alloc, Src.lift, ihe, ihb]
  | test e t f ihe iht ihf => intro env k; simp only [trans, alloc, Src.lift, ihe, iht, ihf]

/-- How many labels a program needs. -/
def size : {Γ : Nat} → Raw Γ → Nat
  | _, lit _ | _, var _ => 0
  | _, free | _, pick .. => 1
  | _, or a b | _, eq a b => size a + size b + 1
  | _, bind e body => size e + size body
  | _, test e t f => size e + (size t + size f)
  | _, post a b => size a + size b

theorem range_append (k : Nat) : ∀ m n, List.range' k m ++ List.range' (k + m) n = List.range' k (m + n)
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by
    rw [Nat.succ_add]
    show k :: (List.range' (k + 1) m ++ _) = k :: List.range' (k + 1) (m + n)
    rw [← range_append (k + 1) m n, Nat.add_assoc k 1 m, Nat.add_comm 1 m]

theorem range_mem {x : Nat} : ∀ {k m : Nat}, x ∈ List.range' k m → k ≤ x ∧ x < k + m
  | _, 0, h => nomatch h
  | k, m + 1, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos m)⟩
    · have ⟨h₁, h₂⟩ := range_mem h
      exact ⟨Nat.le_of_succ_le h₁, by rw [Nat.add_succ, ← Nat.succ_add]; exact h₂⟩

theorem range_nodup : ∀ k m, (List.range' k m).Nodup
  | _, 0 => .nil
  | k, m + 1 => List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl k (range_mem h).1, range_nodup (k + 1) m⟩

/-- **What is given out**: the labels are the numbers from `k` up to the returned one, each once, in the order of the text. -/
theorem alloc_sites {Γ : Nat} (r : Raw Γ) : ∀ k, sites (r.alloc k).1 = List.range' k r.size ∧ (r.alloc k).2 = k + r.size := by
  have two : ∀ {l l' : List Nat} {k e k' m m' : Nat}, l = List.range' k m ∧ e = k + m → l' = List.range' e m' ∧ k' = e + m' →
      l ++ l' = List.range' k (m + m') ∧ k' = k + (m + m') := by
    rintro _ _ k _ _ m m' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨range_append k m m', Nat.add_assoc k m m'⟩
  have one : ∀ {l : List Nat} {k k' m : Nat}, l = List.range' (k + 1) m ∧ k' = k + 1 + m →
      k :: l = List.range' k (m + 1) ∧ k' = k + (m + 1) := by
    rintro _ k _ m ⟨rfl, rfl⟩
    exact ⟨rfl, by rw [Nat.add_assoc, Nat.add_comm 1]⟩
  induction r with
  | lit | var | free | pick => exact fun _ => ⟨rfl, rfl⟩
  | or a b iha ihb | eq a b iha ihb => exact fun _ => one (two (iha _) (ihb _))
  | bind e body ihe ihb => exact fun _ => two (ihe _) (ihb _)
  | test e t f ihe iht ihf => exact fun _ => two (ihe _) (two (iht _) (ihf _))
  | post a b iha ihb => exact fun _ => two (iha _) (ihb _)

theorem alloc_nodup {Γ : Nat} (r : Raw Γ) (k : Nat) : (sites (r.alloc k).1).Nodup := by
  rw [(r.alloc_sites k).1]; exact range_nodup _ _

/-- **Freshness for every program**, from any first label. -/
theorem alloc_fresh {Γ : Nat} (r : Raw Γ) (k : Nat) : (r.alloc k).1.Fresh := fresh_of_sites (r.alloc_nodup k)

/-- **Disjoint allocation**: what is translated later, from any label that the first part didn't pass, shares no label with
it. -/
theorem alloc_disjoint {Γ Δ : Nat} (r : Raw Γ) (r' : Raw Δ) {k k' : Nat} (h : (r.alloc k).2 ≤ k') :
    ∀ x ∈ sites (r.alloc k).1, x ∉ sites (r'.alloc k').1 := by
  intro x hx hx'
  rw [(r.alloc_sites k).1] at hx
  rw [(r'.alloc_sites k').1] at hx'
  rw [(r.alloc_sites k).2] at h
  exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le (range_mem hx).2 (Nat.le_trans h (range_mem hx').1))

/-- Only labels are added. -/
theorem erase_alloc {Γ : Nat} (r : Raw Γ) : ∀ k, erase (r.alloc k).1 = r := by
  induction r with
  | lit | var | free | pick => exact fun _ => rfl
  | or a b iha ihb | eq a b iha ihb | post a b iha ihb | bind a b iha ihb =>
    intro k; simp only [alloc, erase, iha, ihb]
  | test e t f ihe iht ihf => intro k; simp only [alloc, erase, ihe, iht, ihf]

/-! ## The meaning, without labels -/

/-- **All results of a program, one for each way to make its draws**, as in REP31. There is no label to look at. -/
def outcomes : {Γ : Nat} → Raw Γ → (Fin Γ → Option Bool) → List (Option Bool)
  | _, lit b, _ => [some b]
  | _, var x, env => [env x]
  | _, free, _ => [some false, some true]
  | _, pick b bs, _ => (b :: bs).map some
  | _, or a b, env => [true, false].flatMap fun first => (outcomes a env).flatMap fun x => (outcomes b env).map fun y =>
      bif first then x else y
  | _, bind e body, env => (outcomes e env).flatMap fun x => outcomes body (push x env)
  | _, test e t f, env => (outcomes e env).flatMap fun x => (outcomes t env).flatMap fun y => (outcomes f env).map fun z =>
      match x with
      | some true => y
      | some false => z
      | none => none
  | _, eq a b, env => (outcomes a env).flatMap fun x => (outcomes b env).map fun y => match x, y with
      | some x, some y => bif x == y then some true else none
      | _, _ => none
  | _, post a b, env => (outcomes a env).flatMap fun x => (outcomes b env).map fun y => match x with
      | some true => y
      | _ => none

/-- The number of ways in which a program gives `v`. -/
def ways (r : Raw 0) (v : Bool) : Nat := (r.outcomes nobody).countP fun x => decide (x = some v)

/-- Whether the result can't be an unread unknown, given the same for the variables. -/
def settledIn : {Γ : Nat} → Raw Γ → (Fin Γ → Bool) → Bool
  | _, lit _, _ | _, pick .., _ | _, eq .., _ => true
  | _, var x, env => env x
  | _, free, _ => false
  | _, or a b, env => settledIn a env && settledIn b env
  | _, bind e body, env => settledIn body (push (settledIn e env) env)
  | _, test _ t f, env => settledIn t env && settledIn f env
  | _, post _ b, env => settledIn b env

def settled (r : Raw 0) : Bool := r.settledIn nobody

end Raw

open Raw

/-- **REP31's meaning never read a label**: the same results in the same order, each as often. -/
theorem outcomes_erase {Γ : Nat} (p : Src Γ) : ∀ env, (erase p).outcomes env = p.outcomes env := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or k a b iha ihb | bind a b iha ihb => intro env; simp only [erase, Raw.outcomes, Src.outcomes, iha, ihb]
  | eq k a b iha ihb | post a b iha ihb => intro env; simp only [erase, Raw.outcomes, Src.outcomes, iha, ihb]; rfl
  | test e t f ihe iht ihf => intro env; simp only [erase, Raw.outcomes, Src.outcomes, ihe, iht, ihf]; rfl

theorem ways_erase (p : Src 0) (v : Bool) : (erase p).ways v = p.ways v := by
  unfold Raw.ways Src.ways; rw [outcomes_erase]

theorem settled_erase (p : Src 0) : (erase p).settled = p.settled := by
  have : ∀ {Γ : Nat} (p : Src Γ) env, (erase p).settledIn env = p.settledIn env := by
    intro Γ p
    induction p with
    | lit | var | free | pick | eq => exact fun _ => rfl
    | or k a b iha ihb | bind a b iha ihb => intro env; simp only [erase, Raw.settledIn, Src.settledIn, iha, ihb]
    | test e t f _ iht ihf => intro env; simp only [erase, Raw.settledIn, Src.settledIn, iht, ihf]
    | post a b _ ihb => intro env; simp only [erase, Raw.settledIn, Src.settledIn, ihb]
  exact this p _

namespace Raw

/-- **Giving out labels keeps every result with its multiplicity.** -/
theorem outcomes_alloc {Γ : Nat} (r : Raw Γ) (k : Nat) (env : Fin Γ → Option Bool) :
    (r.alloc k).1.outcomes env = r.outcomes env := by rw [← outcomes_erase, erase_alloc]

/-! ## The count -/

/-- The program with the labels from 0 on. -/
def label (r : Raw 0) : Src 0 := (r.alloc 0).1

/-- The program that the runtime searches: the one-pass translation. -/
def run (r : Raw 0) : Program Bool.L := fun n s => (r.trans (.at s) n nobody 0).1

theorem run_eq (r : Raw 0) : r.run = r.label.run :=
  funext fun n => funext fun s => congrArg Prod.fst (r.trans_eq (.at s) n nobody 0)

/-- The draws, as choices at the names `ι`. -/
def world (ι : Names) (r : Raw 0) : World := r.label.world ι

/-- **The tree of every program is linked**, at every fuel, with no premise. -/
theorem trans_linked (ι : Names) (r : Raw 0) (n : Nat) : LinkedTree (r.world ι) (r.trans ι n nobody 0).1 := by
  rw [trans_eq]; exact Src.lift_linked_fresh (r.alloc_fresh 0) n

/-- **REP31's count without the premise of freshness.** The shares of the answers with the value `v` add up to the number of
ways in which the source gives `v`, if the result is read and the node budget sufficed. -/
theorem count_ways {r : Raw 0} (hS : r.settled = true) {n budget : Nat}
    (hq : (searchAt r.run (n + 1) budget).flags.budgetCut = false) (v : Bool) :
    r.ways v = shares (r.world .top) (occurrences bit v (searchAt r.run (n + 1) budget).answers) := by
  have e : erase r.label = r := r.erase_alloc 0
  rw [run_eq] at hq ⊢
  have h := Src.count_ways (p := r.label) (r.alloc_fresh 0) (by rw [← settled_erase, e]; exact hS) hq v
  rwa [← ways_erase, e] at h

end Raw

/-- **Any two fresh labellings of one text give the same count**, whatever their labels, fuel and budget, if both runs
finish. -/
theorem count_erase {p q : Src 0} (e : erase p = erase q) (hp : p.Fresh) (hq : q.Fresh) (hS : p.settled = true)
    {n m b c : Nat} (cp : (searchAt p.run (n + 1) b).flags.budgetCut = false)
    (cq : (searchAt q.run (m + 1) c).flags.budgetCut = false) (v : Bool) :
    shares (p.world .top) (occurrences bit v (searchAt p.run (n + 1) b).answers) =
      shares (q.world .top) (occurrences bit v (searchAt q.run (m + 1) c).answers) := by
  have hS' : q.settled = true := by rw [← settled_erase, ← e, settled_erase]; exact hS
  rw [← Src.count_ways hp hS cp, ← Src.count_ways hq hS' cq, ← ways_erase, ← ways_erase, e]

end Cleap.REP35
