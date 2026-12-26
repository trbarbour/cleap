import Cleap.Bridge.REP40Calls
import Cleap.Bridge.REP44Source

/-!
# Cleap.Bridge.REP56Nested: a node bound from the source when there are calls (step REP56, an experiment)

doc/TASK-LEAN-AFTER-754.md, "REP56"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP56.md. Step REP36 computes a node
budget from a text without calls. Here the text calls closed definitions, and a definition may call earlier ones.

* **Recursion can't be written**: `Body m Γ` calls only the definitions below `m`, and `Defs m` adds them one by one. So calls
  nest at most `m` deep. That is the assumption on the depth, and the type states it.
* `Body.cost` computes the bound from the text and one summary for each definition. No label is given out for it.
* `Body.trans` is the translation in one pass. A call runs the definition's text again, with labels from the next free one on,
  and hands back the first label after them (`Body.next_eq`).
* **`Body.enough`**: at that bound the budget is never exceeded, at every fuel, place and first label.
* `Body.count`: the count, with the check on the source that the result is read. A run that isn't cut doesn't give it alone.
* **`Call.enough`**: the same bound for step REP40's names, which are made from the place of the call.

All proofs go through `Body.inline`, the program with its calls written out. **No command, rule or table reads this module.**
-/

namespace Cleap.REP35.Raw

open KicsLean Cleap.REP31 Cleap.REP36

/-! ## A text with other variables -/

/-- The text with the variable `x` renamed to `r x`. -/
def rename : {Γ Δ : Nat} → (Fin Γ → Fin Δ) → Raw Γ → Raw Δ
  | _, _, _, lit b => .lit b
  | _, _, r, var x => .var (r x)
  | _, _, _, free => .free
  | _, _, _, pick b bs => .pick b bs
  | _, _, r, or a b => .or (rename r a) (rename r b)
  | _, _, r, bind e body => .bind (rename r e) (rename (Src.under r) body)
  | _, _, r, test e t f => .test (rename r e) (rename r t) (rename r f)
  | _, _, r, eq a b => .eq (rename r a) (rename r b)
  | _, _, r, post a b => .post (rename r a) (rename r b)

/-- A closed text below any variables. -/
def weaken {Γ : Nat} (r : Raw 0) : Raw Γ := r.rename fun x => x.elim0

theorem rename_alternatives {Γ : Nat} (p : Raw Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ),
    (p.rename r).alternatives = p.alternatives := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or _ _ iha ihb | bind _ _ iha ihb | eq _ _ iha ihb | post _ _ iha ihb =>
    intro _ r; simp only [rename, alternatives, iha, ihb]
  | test _ _ _ ihe iht ihf => intro _ r; simp only [rename, alternatives, ihe, iht, ihf]

theorem rename_need {Γ : Nat} (p : Raw Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ) (O : List Nat),
    (p.rename r).need O = p.need O := by
  induction p with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or _ _ iha ihb => intro _ r O; simp only [rename, need, iha, ihb]
  | bind _ _ _ ihb => intro _ r O; simp only [rename, need, ihb, rename_alternatives]
  | test e t f => exact fun r O => congrArg (fun l => most (O ++ l)) (rename_alternatives (.test e t f) r)
  | eq a b => exact fun r O => congrArg (fun l => most (O ++ l)) (rename_alternatives (.eq a b) r)
  | post a b => exact fun r O => congrArg (fun l => most (O ++ l)) (rename_alternatives (.post a b) r)

theorem rename_outcomes {Γ : Nat} (p : Raw Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ) (env : Fin Δ → Option Bool),
    (p.rename r).outcomes env = p.outcomes fun x => env (r x) := by
  induction p with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb | post _ _ iha ihb => intro _ r env; simp only [rename, outcomes, iha, ihb]
  | bind _ _ iha ihb => intro _ r env; simp only [rename, outcomes, iha, ihb, Src.push_under]
  | test _ _ _ ihe iht ihf => intro _ r env; simp only [rename, outcomes, ihe, iht, ihf]

theorem rename_settledIn {Γ : Nat} (p : Raw Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ) (env : Fin Δ → Bool),
    (p.rename r).settledIn env = p.settledIn fun x => env (r x) := by
  induction p with
  | lit | var | free | pick | eq => exact fun _ _ => rfl
  | or _ _ iha ihb => intro _ r env; simp only [rename, settledIn, iha, ihb]
  | bind _ _ iha ihb => intro _ r env; simp only [rename, settledIn, iha, ihb, Src.push_under]
  | test _ _ _ _ iht ihf => intro _ r env; simp only [rename, settledIn, iht, ihf]
  | post _ _ _ ihb => intro _ r env; simp only [rename, settledIn, ihb]

theorem rename_trans (ι : Names) (n : Nat) {Γ : Nat} (p : Raw Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ) (env : Fin Δ → Bool.L)
    (k : Nat), (p.rename r).trans ι n env k = p.trans ι n (fun x => env (r x)) k := by
  induction p with
  | lit | var | free | pick => exact fun _ _ _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb | post _ _ iha ihb => intro _ r env k; simp only [rename, trans, iha, ihb]
  | bind _ _ iha ihb => intro _ r env k; simp only [rename, trans, iha, ihb, Src.push_under]
  | test _ _ _ ihe iht ihf => intro _ r env k; simp only [rename, trans, ihe, iht, ihf]

/-- There is one environment without variables. -/
theorem nobody_eq {α : Type} (env : Fin 0 → α) : env = nobody := funext fun x => x.elim0

/-- The number of labels that a text uses: its draws and its equalities. -/
def labels : {Γ : Nat} → Raw Γ → Nat
  | _, lit _ | _, var _ => 0
  | _, free | _, pick .. => 1
  | _, or a b | _, eq a b => 1 + (labels a + labels b)
  | _, bind a b | _, post a b => labels a + labels b
  | _, test e t f => labels e + (labels t + labels f)

theorem trans_next (ι : Names) (n : Nat) {Γ : Nat} (p : Raw Γ) : ∀ env k, (p.trans ι n env k).2 = k + p.labels := by
  induction p with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb => intro env k; simp only [trans, labels, iha, ihb, Nat.add_assoc]
  | bind _ _ iha ihb | post _ _ iha ihb => intro env k; simp only [trans, labels, iha, ihb, Nat.add_assoc]
  | test _ _ _ ihe iht ihf => intro env k; simp only [trans, labels, ihe, iht, ihf, Nat.add_assoc]

/-- **REP36's bound never read a label.** -/
theorem need_erase {Γ : Nat} (p : Src Γ) : ∀ O : List (Nat × Nat), REP36.need O p = (erase p).need (O.map Prod.snd) := by
  have draws : ∀ {Γ : Nat} (p : Src Γ), p.draws.map Prod.snd = (erase p).alternatives := by
    intro Γ p
    induction p with
    | lit | var | free | pick => rfl
    | or _ _ _ iha ihb =>
      simp only [Src.draws, erase, alternatives, List.map_append, List.map_cons, List.map_nil, iha, ihb]; rfl
    | bind _ _ iha ihb | eq _ _ _ iha ihb | post _ _ iha ihb =>
      simp only [Src.draws, erase, alternatives, List.map_append, iha, ihb]
    | test _ _ _ ihe iht ihf => simp only [Src.draws, erase, alternatives, List.map_append, ihe, iht, ihf]
  have rest : ∀ {Γ : Nat} (p : Src Γ) (O : List (Nat × Nat)),
      most ((O ++ p.draws).map Prod.snd) = most (O.map Prod.snd ++ (erase p).alternatives) := fun p O => by
    rw [List.map_append, draws]
  induction p with
  | or _ _ _ iha ihb => intro O; simp only [REP36.need, erase, need, iha, ihb]
  | bind _ _ _ ihb => intro O; simp only [REP36.need, erase, need, ihb, List.map_append, draws]
  | lit b => exact rest (.lit b)
  | var x => exact rest (.var x)
  | free k => exact rest (.free k)
  | pick k b bs => exact rest (.pick k b bs)
  | test e t f => exact rest (.test e t f)
  | eq k a b => exact rest (.eq k a b)
  | post a b => exact rest (.post a b)

theorem nodes_erase (p : Src 0) : REP36.nodes p = (erase p).nodes := need_erase p []

end Cleap.REP35.Raw

namespace Cleap.REP56

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35 Cleap.REP36

/-! ## Programs with calls -/

/-- **A text with `Γ` variables that may call the definitions `0` to `m - 1`.** It has no labels. -/
inductive Body (m : Nat) : Nat → Type
  | lit {Γ : Nat} (b : Bool) : Body m Γ
  | var {Γ : Nat} (x : Fin Γ) : Body m Γ
  | free {Γ : Nat} : Body m Γ
  | pick {Γ : Nat} (b : Bool) (bs : List Bool) : Body m Γ
  | or {Γ : Nat} (a b : Body m Γ) : Body m Γ
  | bind {Γ : Nat} (e : Body m Γ) (body : Body m (Γ + 1)) : Body m Γ
  | test {Γ : Nat} (e t f : Body m Γ) : Body m Γ
  | eq {Γ : Nat} (a b : Body m Γ) : Body m Γ
  | post {Γ : Nat} (a b : Body m Γ) : Body m Γ
  /-- A call of the closed definition `f`. -/
  | call {Γ : Nat} (f : Fin m) : Body m Γ

/-- **`m` closed definitions**, each of which may call the ones before it. So there is no recursion. -/
inductive Defs : Nat → Type
  | nil : Defs 0
  | snoc {m : Nat} (ds : Defs m) (body : Body m 0) : Defs (m + 1)

/-- The meanings of `m + 1` definitions, from those of the first `m` and that of the last. -/
def extend {α : Type} {m : Nat} (old : Fin m → α) (last : α) (f : Fin (m + 1)) : α :=
  if h : f.val < m then old ⟨f.val, h⟩ else last

theorem extend_map {α β : Type} (g : α → β) {m : Nat} {old : Fin m → α} {old' : Fin m → β} {last : α} {last' : β}
    (h : ∀ f, old' f = g (old f)) (h' : last' = g last) (f : Fin (m + 1)) : extend old' last' f = g (extend old last f) := by
  unfold extend; split
  · exact h _
  · exact h'

/-- What the bound needs to know of a text. -/
structure Cost where
  /-- The numbers of alternatives of its draws, those of its calls included. -/
  alternatives : List Nat
  /-- The bound, if the variables may ask draws with these numbers of alternatives. -/
  need : List Nat → Nat

/-- A text that may ask all its draws on one path. -/
def Cost.flat (l : List Nat) : Cost := ⟨l, fun O => most (O ++ l)⟩

/-- The cost of a text without calls, by REP36 and REP44. -/
def Cost.of {Γ : Nat} (r : Raw Γ) : Cost := ⟨r.alternatives, fun O => r.need O⟩

namespace Body

/-- **The cost of a text**, from one summary for each definition. A call is not written out. -/
def cost {m : Nat} (defs : Fin m → Cost) : {Γ : Nat} → Body m Γ → Cost
  | _, lit _ | _, var _ => .flat []
  | _, free => .flat [2]
  | _, pick _ bs => .flat [bs.length + 1]
  | _, or a b =>
    let a := cost defs a
    let b := cost defs b
    ⟨2 :: (a.alternatives ++ b.alternatives), fun O => 1 + (a.need O + b.need O)⟩
  | _, bind e body =>
    let e := cost defs e
    let body := cost defs body
    ⟨e.alternatives ++ body.alternatives, fun O => body.need (O ++ e.alternatives)⟩
  | _, test e t f => .flat ((cost defs e).alternatives ++ ((cost defs t).alternatives ++ (cost defs f).alternatives))
  | _, eq a b | _, post a b => .flat ((cost defs a).alternatives ++ (cost defs b).alternatives)
  | _, call f => defs f

/-- **The translation in one pass**, with the labels from `k` on. A call runs the definition from the next free label. -/
def trans {m : Nat} (ι : Names) (n : Nat) (defs : Fin m → Nat → Bool.L × Nat) : {Γ : Nat} → Body m Γ → (Fin Γ → Bool.L) →
    Nat → Bool.L × Nat
  | _, lit b, _, k => (.ofBool b, k)
  | _, var x, env, k => (env x, k)
  | _, free, _, k => (.hole (ι.id k), k + 1)
  | _, pick b bs, _, k => (bits (ι.id k) (b :: bs), k + 1)
  | _, or a b, env, k =>
    let a' := trans ι n defs a env (k + 1)
    let b' := trans ι n defs b env a'.2
    (.choice (ι.id k) [0, 0] fun
      | 0 => a'.1
      | 1 => b'.1
      | _ => .fail, b'.2)
  | _, bind e body, env, k =>
    let e' := trans ι n defs e env k
    trans ι n defs body (push e'.1 env) e'.2
  | _, test e t f, env, k =>
    let e' := trans ι n defs e env k
    let t' := trans ι n defs t env e'.2
    let f' := trans ι n defs f env t'.2
    (REP31.test t'.1 f'.1 n e'.1, f'.2)
  | _, eq a b, env, k =>
    let a' := trans ι n defs a env (k + 1)
    let b' := trans ι n defs b env a'.2
    (unify (ι.site k) a'.1 b'.1, b'.2)
  | _, post a b, env, k =>
    let a' := trans ι n defs a env k
    let b' := trans ι n defs b env a'.2
    (ensure.L n a'.1 b'.1, b'.2)
  | _, call f, _, k => defs f k

/-- **All results, one for each way to draw.** Every call draws anew. -/
def outcomes {m : Nat} (defs : Fin m → List (Option Bool)) : {Γ : Nat} → Body m Γ → (Fin Γ → Option Bool) → List (Option Bool)
  | _, lit b, _ => [some b]
  | _, var x, env => [env x]
  | _, free, _ => [some false, some true]
  | _, pick b bs, _ => (b :: bs).map some
  | _, or a b, env => [true, false].flatMap fun first => (outcomes defs a env).flatMap fun x => (outcomes defs b env).map fun y =>
      bif first then x else y
  | _, bind e body, env => (outcomes defs e env).flatMap fun x => outcomes defs body (push x env)
  | _, test e t f, env => (outcomes defs e env).flatMap fun x => (outcomes defs t env).flatMap fun y =>
      (outcomes defs f env).map fun z => match x with
      | some true => y
      | some false => z
      | none => none
  | _, eq a b, env => (outcomes defs a env).flatMap fun x => (outcomes defs b env).map fun y => match x, y with
      | some x, some y => bif x == y then some true else none
      | _, _ => none
  | _, post a b, env => (outcomes defs a env).flatMap fun x => (outcomes defs b env).map fun y => match x with
      | some true => y
      | _ => none
  | _, call f, _ => defs f

/-- Whether the result is read, given the same for the definitions and the variables. -/
def settledIn {m : Nat} (defs : Fin m → Bool) : {Γ : Nat} → Body m Γ → (Fin Γ → Bool) → Bool
  | _, lit _, _ | _, pick .., _ | _, eq .., _ => true
  | _, var x, env => env x
  | _, free, _ => false
  | _, or a b, env => settledIn defs a env && settledIn defs b env
  | _, bind e body, env => settledIn defs body (push (settledIn defs e env) env)
  | _, test _ t f, env => settledIn defs t env && settledIn defs f env
  | _, post _ b, env => settledIn defs b env
  | _, call f, _ => defs f

/-- The program with its calls written out, given the definitions without calls. For proofs. -/
def inline {m : Nat} (defs : Fin m → Raw 0) : {Γ : Nat} → Body m Γ → Raw Γ
  | _, lit b => .lit b
  | _, var x => .var x
  | _, free => .free
  | _, pick b bs => .pick b bs
  | _, or a b => .or (inline defs a) (inline defs b)
  | _, bind e body => .bind (inline defs e) (inline defs body)
  | _, test e t f => .test (inline defs e) (inline defs t) (inline defs f)
  | _, eq a b => .eq (inline defs a) (inline defs b)
  | _, post a b => .post (inline defs a) (inline defs b)
  | _, call f => (defs f).weaken

/-! ## What writing out the calls keeps -/

section Inline

variable {m : Nat} (raw : Fin m → Raw 0)

theorem cost_inline {defs : Fin m → Cost} (h : ∀ f, defs f = .of (raw f)) {Γ : Nat} (p : Body m Γ) :
    p.cost defs = .of (p.inline raw) := by
  induction p with
  | lit | var | free | pick => rfl
  | or _ _ iha ihb | bind _ _ iha ihb | eq _ _ iha ihb | post _ _ iha ihb => simp only [cost, inline, iha, ihb]; rfl
  | test _ _ _ ihe iht ihf => simp only [cost, inline, ihe, iht, ihf]; rfl
  | call f =>
    show defs f = ⟨((raw f).rename _).alternatives, fun O => ((raw f).rename _).need O⟩
    simp only [h, Raw.rename_alternatives, Raw.rename_need]; rfl

theorem trans_inline {ι : Names} {n : Nat} {defs : Fin m → Nat → Bool.L × Nat}
    (h : ∀ f, defs f = (raw f).trans ι n nobody) {Γ : Nat} (p : Body m Γ) : ∀ env k,
    p.trans ι n defs env k = (p.inline raw).trans ι n env k := by
  induction p with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or _ _ iha ihb | eq _ _ iha ihb | post _ _ iha ihb | bind _ _ iha ihb =>
    intro env k; simp only [trans, inline, Raw.trans, iha, ihb]; try rfl
  | test _ _ _ ihe iht ihf => intro env k; simp only [trans, inline, Raw.trans, ihe, iht, ihf]
  | call f =>
    intro env k
    show defs f k = ((raw f).rename _).trans ι n env k
    rw [h, Raw.rename_trans]; exact congrArg (fun e => (raw f).trans ι n e k) (Raw.nobody_eq _).symm

theorem outcomes_inline {defs : Fin m → List (Option Bool)} (h : ∀ f, defs f = (raw f).outcomes nobody) {Γ : Nat}
    (p : Body m Γ) : ∀ env, p.outcomes defs env = (p.inline raw).outcomes env := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or _ _ iha ihb | bind _ _ iha ihb | eq _ _ iha ihb | post _ _ iha ihb =>
    intro env; simp only [outcomes, inline, Raw.outcomes, iha, ihb]; try rfl
  | test _ _ _ ihe iht ihf => intro env; simp only [outcomes, inline, Raw.outcomes, ihe, iht, ihf]; try rfl
  | call f =>
    intro env
    show defs f = ((raw f).rename _).outcomes env
    rw [h, Raw.rename_outcomes]; exact congrArg (raw f).outcomes (Raw.nobody_eq _).symm

theorem settled_inline {defs : Fin m → Bool} (h : ∀ f, defs f = (raw f).settled) {Γ : Nat} (p : Body m Γ) : ∀ env,
    p.settledIn defs env = (p.inline raw).settledIn env := by
  induction p with
  | lit | var | free | pick | eq => exact fun _ => rfl
  | or _ _ iha ihb | bind _ _ iha ihb => intro env; simp only [settledIn, inline, Raw.settledIn, iha, ihb]
  | test _ _ _ _ iht ihf => intro env; simp only [settledIn, inline, Raw.settledIn, iht, ihf]
  | post _ _ _ ihb => intro env; simp only [settledIn, inline, Raw.settledIn, ihb]
  | call f =>
    intro env
    show defs f = ((raw f).rename _).settledIn env
    rw [h, Raw.rename_settledIn]; exact congrArg (raw f).settledIn (Raw.nobody_eq _).symm

end Inline

end Body

/-! ## The definitions, one after the other -/

namespace Defs

/-- One summary for each definition, each computed once from those before it. -/
def cost : {m : Nat} → Defs m → Fin m → Cost
  | _, nil => fun f => f.elim0
  | _, snoc ds body => let old := cost ds; extend old (body.cost old)

def trans (ι : Names) (n : Nat) : {m : Nat} → Defs m → Fin m → Nat → Bool.L × Nat
  | _, nil => fun f => f.elim0
  | _, snoc ds body => extend (trans ι n ds) (body.trans ι n (trans ι n ds) nobody)

def outcomes : {m : Nat} → Defs m → Fin m → List (Option Bool)
  | _, nil => fun f => f.elim0
  | _, snoc ds body => extend (outcomes ds) (body.outcomes (outcomes ds) nobody)

def settled : {m : Nat} → Defs m → Fin m → Bool
  | _, nil => fun f => f.elim0
  | _, snoc ds body => extend (settled ds) (body.settledIn (settled ds) nobody)

/-- The definitions without calls. -/
def inline : {m : Nat} → Defs m → Fin m → Raw 0
  | _, nil => fun f => f.elim0
  | _, snoc ds body => extend (inline ds) (body.inline (inline ds))

theorem cost_inline {m : Nat} (ds : Defs m) : ∀ f, ds.cost f = .of (ds.inline f) := by
  induction ds with
  | nil => exact fun f => f.elim0
  | snoc ds body ih => exact extend_map _ ih (body.cost_inline _ ih)

theorem trans_inline (ι : Names) (n : Nat) {m : Nat} (ds : Defs m) : ∀ f, ds.trans ι n f = (ds.inline f).trans ι n nobody := by
  induction ds with
  | nil => exact fun f => f.elim0
  | snoc ds body ih => exact extend_map (fun r : Raw 0 => r.trans ι n nobody) ih (funext (body.trans_inline _ ih nobody))

theorem outcomes_inline {m : Nat} (ds : Defs m) : ∀ f, ds.outcomes f = (ds.inline f).outcomes nobody := by
  induction ds with
  | nil => exact fun f => f.elim0
  | snoc ds body ih => exact extend_map (fun r : Raw 0 => r.outcomes nobody) ih (body.outcomes_inline _ ih nobody)

theorem settled_inline {m : Nat} (ds : Defs m) : ∀ f, ds.settled f = (ds.inline f).settled := by
  induction ds with
  | nil => exact fun f => f.elim0
  | snoc ds body ih => exact extend_map Raw.settled ih (body.settled_inline _ ih nobody)

end Defs

/-! ## The bound -/

namespace Body

variable {m : Nat} (ds : Defs m) (p : Body m 0)

/-- **The program with its calls written out.** -/
def flat : Raw 0 := p.inline ds.inline

/-- **A node bound from the text**, computed without labels and without writing out a call. -/
def nodes : Nat := (p.cost ds.cost).need []

/-- The program at the names `ι`, with the labels from `k` on. -/
def runFrom (ι : Names) (k : Nat) : Program Bool.L := fun n _ => (p.trans ι n (ds.trans ι n) nobody k).1

def run : Program Bool.L := p.runFrom ds .top 0

def ways (v : Bool) : Nat := (p.outcomes ds.outcomes nobody).countP fun x => decide (x = some v)

def settled : Bool := p.settledIn ds.settled nobody

theorem nodes_flat : p.nodes ds = (p.flat ds).nodes := congrArg (fun c => c.need []) (p.cost_inline _ ds.cost_inline)

theorem runFrom_flat (ι : Names) (k : Nat) : p.runFrom ds ι k = (p.flat ds).runFrom ι k :=
  funext fun n => funext fun _ => congrArg Prod.fst (p.trans_inline _ (ds.trans_inline ι n) nobody k)

theorem ways_flat (v : Bool) : p.ways ds v = (p.flat ds).ways v :=
  congrArg (List.countP _) (p.outcomes_inline _ ds.outcomes_inline nobody)

theorem settled_flat : p.settled ds = (p.flat ds).settled := p.settled_inline _ ds.settled_inline nobody

/-- **The first label after a program** doesn't depend on fuel or names. Each call moves it by the labels of its definition. -/
theorem next_eq (ι : Names) (n k : Nat) : (p.trans ι n (ds.trans ι n) nobody k).2 = k + (p.flat ds).labels := by
  rw [p.trans_inline _ (ds.trans_inline ι n)]; exact Raw.trans_next ι n _ nobody k

/-- The first label after one call. -/
theorem call_next (ι : Names) (n k : Nat) (f : Fin m) {Γ : Nat} (env : Fin Γ → Bool.L) :
    ((call f : Body m Γ).trans ι n (ds.trans ι n) env k).2 = k + (ds.inline f).labels := by
  show (ds.trans ι n f k).2 = _
  rw [ds.trans_inline]; exact Raw.trans_next ι n _ nobody k

/-- **The bound suffices for every program with calls**, at every fuel, place and first label. No path is lost to the budget.
Fuel may still cut one, and the result may be unread. -/
theorem enough (ι : Names) (k n : Nat) {budget : Nat} (hb : p.nodes ds ≤ budget) :
    (searchAt (p.runFrom ds ι k) n budget).flags.budgetCut = false := by
  rw [runFrom_flat]; exact Raw.enough_from ι k _ n (p.nodes_flat ds ▸ hb)

/-- **The count for a program with calls.** Besides the bound it needs positive fuel and the check that the result is read. The
world has the draws of all calls. -/
theorem count (ι : Names) (k n : Nat) (hS : p.settled ds = true) {budget : Nat} (hb : p.nodes ds ≤ budget) (v : Bool) :
    p.ways ds v =
      shares ((p.flat ds).worldFrom ι k) (occurrences bit v (searchAt (p.runFrom ds ι k) (n + 1) budget).answers) := by
  rw [ways_flat, runFrom_flat]
  exact Raw.count_from ι k (p.settled_flat ds ▸ hS) n (p.nodes_flat ds ▸ hb) v

end Body

/-! ## The names of step REP40 -/

/-- A text without calls, as a definition. -/
def ofRaw {m : Nat} : {Γ : Nat} → Raw Γ → Body m Γ
  | _, .lit b => .lit b
  | _, .var x => .var x
  | _, .free => .free
  | _, .pick b bs => .pick b bs
  | _, .or a b => .or (ofRaw a) (ofRaw b)
  | _, .bind e body => .bind (ofRaw e) (ofRaw body)
  | _, .test e t f => .test (ofRaw e) (ofRaw t) (ofRaw f)
  | _, .eq a b => .eq (ofRaw a) (ofRaw b)
  | _, .post a b => .post (ofRaw a) (ofRaw b)

theorem ofRaw_inline {m : Nat} (raw : Fin m → Raw 0) {Γ : Nat} (r : Raw Γ) : (ofRaw r).inline raw = r := by
  induction r with
  | lit | var | free | pick => rfl
  | or _ _ iha ihb | bind _ _ iha ihb | eq _ _ iha ihb | post _ _ iha ihb => simp only [ofRaw, Body.inline, iha, ihb]
  | test _ _ _ ihe iht ihf => simp only [ofRaw, Body.inline, ihe, iht, ihf]

end Cleap.REP56

namespace Cleap.REP40.Call

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP36 Cleap.REP56

/-- REP40's program without its labels, and its definition as the only one. -/
def strip : {Γ : Nat} → Call Γ → Body 1 Γ
  | _, lit b => .lit b
  | _, var x => .var x
  | _, free _ => .free
  | _, pick _ b bs => .pick b bs
  | _, or _ a b => .or (strip a) (strip b)
  | _, bind e body => .bind (strip e) (strip body)
  | _, test e t f => .test (strip e) (strip t) (strip f)
  | _, eq _ a b => .eq (strip a) (strip b)
  | _, post a b => .post (strip a) (strip b)
  | _, call _ => .call 0

def single (d : Src 0) : Defs 1 := .snoc .nil (ofRaw (erase d))

/-- **The bound of a program with calls**, from its text and that of its definition. No label is read. -/
def nodes (d : Src 0) (p : Call 0) : Nat := p.strip.nodes (single d)

theorem erase_place (f : Nat → Nat) {Γ : Nat} (p : Src Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ),
    erase (p.place f r) = (erase p).rename r := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or _ _ _ iha ihb | bind _ _ iha ihb | eq _ _ _ iha ihb | post _ _ iha ihb =>
    intro _ r; simp only [Src.place, erase, Raw.rename, iha, ihb]
  | test _ _ _ ihe iht ihf => intro _ r; simp only [Src.place, erase, Raw.rename, ihe, iht, ihf]

theorem erase_expand (w : Nat) (d : Src 0) {Γ : Nat} (p : Call Γ) :
    erase (p.expand w d) = p.strip.inline (single d).inline := by
  induction p with
  | lit | var | free | pick => rfl
  | or _ _ _ iha ihb | bind _ _ iha ihb | eq _ _ _ iha ihb | post _ _ iha ihb =>
    simp only [expand, erase, strip, Body.inline, iha, ihb]
  | test _ _ _ ihe iht ihf => simp only [expand, erase, strip, Body.inline, ihe, iht, ihf]
  | call c =>
    refine (erase_place _ d _).trans ?_
    show _ = (Raw.weaken ((ofRaw (erase d)).inline _))
    rw [ofRaw_inline]; exact congrArg (fun r => (erase d).rename r) (funext fun x => x.elim0)

/-- **The bound suffices for the names that step REP40 makes at run time**, at every fuel, if the labels are right. -/
theorem enough {d : Src 0} {p : Call 0} (h : Fresh d p) (n : Nat) {budget : Nat} (hb : p.nodes d ≤ budget) :
    (searchAt (p.run d) n budget).flags.budgetCut = false := by
  have e : REP36.nodes (p.expand (width d p) d) = p.nodes d := by
    rw [Raw.nodes_erase, erase_expand]; exact (Body.nodes_flat _ _).symm
  refine takes_enough (N := p.nodes d) ?_ hb
  show Takes (p.lift d .root n nobody) [[]] _
  rw [← lift_expand def_width .root n p own_width, ← e]
  exact need_takes n _ (S := []) (O := []) (env := nobody)
    ⟨linked_nil _, (fun _ h => nomatch h), (fun x => x.elim0), (fun _ h => nomatch h)⟩ (fresh_expand h)

/-- **REP40's count without a premise about the run.** -/
theorem count_nodes {d : Src 0} {p : Call 0} (h : Fresh d p) (hS : p.settled d = true) (n : Nat) {budget : Nat}
    (hb : p.nodes d ≤ budget) (v : Bool) :
    p.ways d v = Cleap.REP24.shares (p.world d .root)
      (Cleap.REP24.occurrences bit v (searchAt (p.run d) (n + 1) budget).answers) :=
  count_ways h hS (enough h (n + 1) hb) v

end Cleap.REP40.Call
