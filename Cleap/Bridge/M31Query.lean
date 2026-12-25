import Cleap.Bridge.M21Client
import Cleap.Bridge.M26Answer

/-!
# Cleap.Bridge.M31Query: a written system and its term have the same results (step M31, an experiment)

doc/TASK-LEAN-AFTER-562.md M31; doc/reports/REPORT-M31.md. The steps M17 to M27 check their evidence on the rows of a term, and compare these rows with
the text of the system for one request after another. Here that is a theorem for every system. **No rule and no table reads this module.**

* `system_query`: the rows of the guards are the text.
* `yes_iff`: a question about the term is a question about the text: whether natural numbers satisfy some rows. So evidence about these rows, of any
  kind, is evidence about the term.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Total Derives)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.AbsRules (leadAtoms Excl)
open Cleap.Bridge.AbsCases (natCtx lets)
open Cleap.Bridge.SumFibre
open Cleap.Bridge.M21Client (Guards unknown? terms query)
open Cleap.Bridge.AnyWitness (sumBody)

namespace Cleap.Bridge.M31Query

/-! ## The rows of the guards -/

/-- The rows of the guards from the text alone, numbered from `g`. -/
def guardRows (g : Nat) (gs : Guards) : List Con := (gs.zipIdx g).map fun ((cs, k), i) => ⟨i, cs, k⟩

/-- There is an unknown, and each guard has a coefficient for each. -/
structure Fits (n : Nat) (gs : Guards) : Prop where
  pos : 0 < n
  width : ∀ g ∈ gs, g.1.length = n

theorem system_lets {Γ : Ctx} {a : Ty} (pub : Nat → Int) : ∀ (n m : Nat) (body : Tm (natCtx n Γ) a),
    system pub m (lets n body) = system pub (m + n) body
  | 0, _, _ => rfl
  | n + 1, m, body => by
    show system pub m (lets n (.let_ .free body)) = _
    rw [system_lets pub n m]; rfl

theorem unknown?_vix : ∀ {n j : Nat}, j < n → ∃ x, unknown? n j = some x ∧ vix x = j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => ⟨.here, rfl, rfl⟩
  | n + 1, j + 1, h => by
    obtain ⟨x, hx, hj⟩ := unknown?_vix (Nat.lt_of_succ_lt_succ h)
    exact ⟨.there x, by unfold unknown?; rw [hx]; rfl, congrArg (· + 1) hj⟩

theorem addAt_replicate (c d : Int) (ds : List Int) : ∀ i : Nat, addAt i c (List.replicate i 0 ++ d :: ds) = List.replicate i 0 ++ (c + d) :: ds
  | 0 => rfl
  | i + 1 => congrArg (0 :: ·) (addAt_replicate c d ds i)

/-- The terms that a row is written with, from a position on. -/
theorem terms_from (pub : Nat → Int) (n : Nat) : ∀ (cs : List Int) (i : Nat), i + cs.length = n →
    let ts := ixs ((cs.zipIdx i).filterMap fun (c, j) => if c == 0 then none else (unknown? n j).map (c, ·))
    coefs n ts = List.replicate i 0 ++ cs ∧ pubSum n pub ts = 0
  | [], i, h => ⟨by rw [List.append_nil, ← h]; rfl, rfl⟩
  | c :: cs, i, h => by
    rw [List.length_cons] at h
    obtain ⟨h1, h2⟩ := terms_from pub n cs (i + 1) (by omega)
    have hr : List.replicate (i + 1) (0 : Int) ++ cs = List.replicate i 0 ++ 0 :: cs := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [hr] at h1
    dsimp only
    rw [List.zipIdx_cons, List.filterMap_cons]
    by_cases hc : c = 0
    · subst hc; exact ⟨h1, h2⟩
    · obtain ⟨x, hx, hj⟩ := unknown?_vix (n := n) (j := i) (by omega)
      have hb : (c == 0) = false := beq_false_of_ne hc
      simp only [hb, hx]
      refine ⟨?_, ?_⟩
      · refine (congrArg (addAt (vix x) c) h1).trans ?_
        rw [hj, addAt_replicate, Int.add_zero]
      · refine (congrArg ((if vix x < n then (0 : Int) else c * pub (vix x - n)) + ·) h2).trans ?_
        rw [hj, ite_eq_left (by omega)]; rfl

/-- **The transport**: the rows of the term are its text, for every system, and not only for those that were looked at. -/
theorem system_query (pub : Nat → Int) {n : Nat} {gs : Guards} (h : ∀ g ∈ gs, g.1.length = n) : system pub 0 (query n gs) = (n, guardRows 1 gs) := by
  unfold query
  rw [system_lets, Nat.zero_add]
  have hz : ∀ {gs : Guards} (g : Nat), (∀ g ∈ gs, g.1.length = n) →
      atomsCons n pub g (leadAtoms (gs.foldr (fun (cs, k) e => .guard (.atom .le (terms n cs) k) e)
        (match unknown? n 0 with | some x => .var x | none => .failed) : Tm (natCtx n []) .nat)) = guardRows g gs := by
    intro gs
    induction gs with
    | nil => intro g _; show atomsCons n pub g (leadAtoms (match unknown? n 0 with | some x => .var x | none => .failed)) = []; split <;> rfl
    | cons c gs ih =>
      intro g h
      obtain ⟨h1, h2⟩ := terms_from pub n c.1 0 ((Nat.zero_add _).trans (h c (.head _)))
      show Con.mk g (coefs n (ixs (terms n c.1))) (pubSum n pub (ixs (terms n c.1)) + c.2) :: atomsCons n pub (g + 1) _ = ⟨g, c.1, c.2⟩ :: guardRows (g + 1) gs
      rw [ih (g + 1) fun d hd => h d (.tail _ hd)]
      unfold terms
      rw [h1, h2, Int.zero_add]; rfl
  rw [← hz 1 h]
  cases gs with
  | nil => show system pub n (match unknown? n 0 with | some x => .var x | none => .failed) = _; split <;> rfl
  | cons => rfl

theorem sumBody_lets {Γ : Ctx} {a : Ty} : ∀ (n : Nat) (body : Tm (natCtx n Γ) a), sumBody (lets n body) = sumBody body
  | 0, _ => rfl
  | n + 1, body => by
    show sumBody (lets n (.let_ .free body)) = _
    rw [sumBody_lets n]; rfl

theorem equation_lets {Γ : Ctx} {a : Ty} (pub : Nat → Int) : ∀ (n m : Nat) (body : Tm (natCtx n Γ) a),
    equation pub m (lets n body) = equation pub (m + n) body
  | 0, _, _ => rfl
  | n + 1, m, body => by
    show equation pub m (lets n (.let_ .free body)) = _
    rw [equation_lets pub n m]; rfl

/-! ## The result -/

/-- What stands under the unknowns: the guards, and then the innermost unknown. -/
def body (n : Nat) (gs : Guards) (x : Var (natCtx n []) .nat) : Tm (natCtx n []) .nat :=
  gs.foldr (fun (cs, k) e => .guard (.atom .le (terms n cs) k) e) (.var x)

theorem afterLead_body {n : Nat} {x : Var (natCtx n []) .nat} : ∀ gs : Guards, afterLead (body n gs x) = .var x
  | [] => rfl
  | _ :: gs => afterLead_body gs

/-- The innermost unknown. -/
def first (n : Nat) : Var (natCtx (n + 1) []) .nat := .here

theorem query_succ (n : Nat) (gs : Guards) : query (n + 1) gs = lets (n + 1) (body (n + 1) gs (first n)) := rfl

theorem sumBody_query (n : Nat) (gs : Guards) : sumBody (query (n + 1) gs) = true := by
  rw [query_succ, sumBody_lets]
  have h : sumBody (body (n + 1) gs (first n)) = WitnessLaw.isSum (afterLead (body (n + 1) gs (first n))) := by cases gs <;> rfl
  rw [h, afterLead_body]; rfl

/-- The result is the first unknown. -/
theorem equation_query (pub : Nat → Int) (n : Nat) (gs : Guards) : equation pub 0 (query (n + 1) gs) = some (1 :: List.replicate n 0, 0) := by
  rw [query_succ, equation_lets]
  have h : ∀ m, equation pub m (body (n + 1) gs (first n)) =
      (sumView? (afterLead (body (n + 1) gs (first n)))).map fun d => (coefs m (ixs d.ts), pubSum m pub (ixs d.ts) + d.k) := by
    intro m; cases gs <;> rfl
  rw [h, afterLead_body, Nat.zero_add]
  show some (addAt 0 1 (List.replicate (n + 1) 0), (if 0 < n + 1 then 0 else _) + 0 + 0) = _
  rw [ite_eq_left (Nat.succ_pos n)]; rfl

/-! ## Questions -/

/-- What is asked: whether there is any result, or whether one value is a result. -/
inductive Ask where
  | any
  | value (v : Nat)
  deriving DecidableEq, Repr

/-- The answer "yes" to a question about a term. -/
def Yes (e : Tm [] .nat) : Ask → Prop
  | .any => ∃ v, Total v ∧ Derives .nil e v
  | .value v => Derives .nil e (.ofNat v)

/-- "No" to the question for any result is the exclusion that the rules use. -/
theorem no_any {e : Tm [] .nat} : ¬ Yes e .any ↔ Excl .nil e :=
  ⟨fun h v hv hd => h ⟨v, hv, hd⟩, fun h ⟨v, hv, hd⟩ => h v hv hd⟩

/-- The rows that a value adds: the first unknown is at most and at least the value. -/
def Ask.rows (n : Nat) : Ask → List Con
  | .any => []
  | .value v => let one := (1 : Int) :: List.replicate (n - 1) 0; [⟨0, one, -v⟩, ⟨0, one.map (-·), v⟩]

/-- **All the rows of a question**, from the text alone. -/
def rowsOf (n : Nat) (gs : Guards) (a : Ask) : List Con := guardRows 1 gs ++ a.rows n

theorem ask_rows {n v : Nat} {y : List Nat} : Sol (Ask.rows (n + 1) (.value v)) y ↔ dot ((1 : Int) :: List.replicate n 0) y = v := by
  constructor
  · intro h
    have h1 := of_decide_eq_true (h _ (.head _))
    have h2 := of_decide_eq_true (h _ (.tail _ (.head _)))
    dsimp only at h1 h2
    rw [dot_neg] at h2
    rw [Nat.add_sub_cancel] at h1 h2
    omega
  · intro h c hc
    refine decide_eq_true ?_
    cases hc with
    | head => dsimp only; rw [Nat.add_sub_cancel]; omega
    | tail _ hc => cases hc with
      | head => dsimp only; rw [dot_neg, Nat.add_sub_cancel]; omega
      | tail _ hc => nomatch hc

/-- **Numbers that satisfy the guards give the first of them as a result.** -/
theorem derives_of_sol {n : Nat} {gs : Guards} (h : Fits n gs) {y : List Nat} (hl : y.length = n) (hy : Sol (guardRows 1 gs) y) :
    Derives .nil (query n gs) (.ofNat (y.headD 0)) := by
  cases n with
  | zero => exact absurd h.pos (Nat.lt_irrefl 0)
  | succ n =>
    have hs := system_query (numIx .nil) h.width
    obtain ⟨x, -, -, hq⟩ := M26Answer.answer?_of_rows (ρ := .nil) (e := query (n + 1) gs)
      (show (true && sumBody (query (n + 1) gs)) = true by rw [sumBody_query]; rfl) (by rw [hs]; exact hl) (by rw [hs]; exact hy)
    obtain ⟨m, hm, hd⟩ := hq _ _ (equation_query (numIx .nil) n gs)
    cases y with
    | nil => cases hl
    | cons t y =>
      have hm' : m = t := by
        have : 1 * (t : Int) + dot (List.replicate n 0) y + 0 = m := hd
        rw [dot_zeros] at this; omega
      have hv := num?_inj hm (PairSound.num?_ofNat m)
      rw [hm'] at hv
      exact hv ▸ x.derives

/-- **The transport**: the question about the term is whether natural numbers satisfy the rows of the text. -/
theorem yes_iff {n : Nat} {gs : Guards} (h : Fits n gs) (a : Ask) :
    Yes (query n gs) a ↔ ∃ y : List Nat, y.length = n ∧ Sol (rowsOf n gs a) y := by
  have hs := system_query (numIx .nil) h.width
  cases a with
  | any =>
    show _ ↔ ∃ y : List Nat, _ ∧ Sol (guardRows 1 gs ++ []) y
    rw [List.append_nil]
    refine ⟨fun ⟨v, hv, hd⟩ => ?_, fun ⟨y, hl, hy⟩ => ⟨_, Total.ofNat _, derives_of_sol h hl hy⟩⟩
    have := system_sol (Under.zero _) hv hd
    rwa [hs] at this
  | value v =>
    cases n with
    | zero => exact absurd h.pos (Nat.lt_irrefl 0)
    | succ n =>
      constructor
      · intro hd
        obtain ⟨y, m, hl, hy, -, hm, he⟩ := equation_sol (Under.zero _) (Total.ofNat v) hd (equation_query (numIx .nil) n gs)
        rw [hs] at hl hy
        have hv : m = v := Option.some.inj (hm.symm.trans (PairSound.num?_ofNat v))
        refine ⟨y, hl, fun c hc => (List.mem_append.mp hc).elim (hy c) (ask_rows.mpr ?_ c)⟩
        rw [← hv]; omega
      · intro ⟨y, hl, hy⟩
        have hq := ask_rows.mp fun c hc => hy c (List.mem_append.mpr (.inr hc))
        have hd := derives_of_sol h hl fun c hc => hy c (List.mem_append.mpr (.inl hc))
        cases y with
        | nil => cases hl
        | cons t y =>
          have : 1 * (t : Int) + dot (List.replicate n 0) y = v := hq
          rw [dot_zeros] at this
          have ht : t = v := by omega
          exact ht ▸ hd

end Cleap.Bridge.M31Query
