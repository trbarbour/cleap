import Cleap.Bridge.REP31Source

/-!
# Cleap.Bridge.REP40Calls: labels for each call of a definition that is used more than once (step REP40, an experiment)

doc/TASK-LEAN-AFTER-692.md, "REP40"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP40.md. In step REP31 a label names a
place in the text. A definition that is called twice has one text and must draw twice, so the names have to come from the
calls. Here is REP31's language with one more construct, a call of a definition.

* The definition is a closed program `d : Src 0`. It has no calls, so it isn't recursive. A program `p : Call Γ` calls it at
  labelled places. Each call is one place of the text, so the places identify the invocations.
* `Call.lift` is the translation. The call at place `c` runs `d` at the supply `c :: s`. Its draw `k` is then named
  `k :: c :: s`, and a draw `k` of `p` itself `k :: s`. **`calls_apart`** and **`own_apart`**: these names never meet.
* `Call.expand` writes the program without calls, as a labelled program of REP31. **`Call.lift_expand`** and
  **`Call.outcomes_expand`**: it has the same translation and the same results. So REP31's theorems apply.
* **`Call.count_ways`**: REP31's count for programs with calls. The labels must differ among the draws of `d`, among those of
  `p`, and among the calls. A draw and a call may have the same label.
* `two_calls`, `one_call`, **`reuse_is_sharing`**: two calls at two places draw twice, one call read twice draws once, and two
  calls with one label are translated as one call.
* `unchosen_same`, `unchosen_ways`: a call in a branch that isn't chosen has names, and takes no part in the search.
-/

namespace Cleap.REP31.Src

open KicsLean Cleap.REP24 Cleap.REP28

/-! ## A program moved to another place -/

/-- Rename under a binder. -/
def under {Γ Δ : Nat} (r : Fin Γ → Fin Δ) : Fin (Γ + 1) → Fin (Δ + 1)
  | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
  | ⟨x + 1, h⟩ => (r ⟨x, Nat.lt_of_succ_lt_succ h⟩).succ

theorem push_under {α : Type} {Γ Δ : Nat} (r : Fin Γ → Fin Δ) (a : α) (env : Fin Δ → α) :
    (fun x => push a env (under r x)) = push a fun x => env (r x) :=
  funext fun
    | ⟨0, _⟩ => rfl
    | ⟨_ + 1, _⟩ => rfl

/-- **The same program with other labels and variables.** -/
def place (f : Nat → Nat) : {Γ Δ : Nat} → (Fin Γ → Fin Δ) → Src Γ → Src Δ
  | _, _, _, lit b => lit b
  | _, _, r, var x => var (r x)
  | _, _, _, free k => free (f k)
  | _, _, _, pick k b bs => pick (f k) b bs
  | _, _, r, or k a b => or (f k) (place f r a) (place f r b)
  | _, _, r, bind e body => bind (place f r e) (place f (under r) body)
  | _, _, r, test e t e' => test (place f r e) (place f r t) (place f r e')
  | _, _, r, eq g a b => eq (f g) (place f r a) (place f r b)
  | _, _, r, post a b => post (place f r a) (place f r b)

/-- All labels: those of the draws and those that name guards. -/
def labels : {Γ : Nat} → Src Γ → List Nat
  | _, lit _ | _, var _ => []
  | _, free k | _, pick k _ _ => [k]
  | _, or k a b | _, eq k a b => k :: (labels a ++ labels b)
  | _, bind a b | _, post a b => labels a ++ labels b
  | _, test e t f => labels e ++ (labels t ++ labels f)

theorem draws_labels {Γ : Nat} (p : Src Γ) : ∀ d ∈ p.draws, d.1 ∈ p.labels := by
  have two : ∀ {l l' : List (Nat × Nat)} {m m' : List Nat}, (∀ d ∈ l, d.1 ∈ m) → (∀ d ∈ l', d.1 ∈ m') →
      ∀ d ∈ l ++ l', d.1 ∈ m ++ m' := fun h h' d hd =>
    (List.mem_append.mp hd).elim (fun hd => List.mem_append_left _ (h d hd)) fun hd => List.mem_append_right _ (h' d hd)
  have one : ∀ k m : Nat, ∀ d ∈ [(k, m)], d.1 ∈ [k] := fun _ _ d hd => List.mem_singleton.mp hd ▸ List.mem_singleton_self _
  induction p with
  | lit | var => exact fun _ h => nomatch h
  | free k => exact one k 2
  | pick k _ bs => exact one k _
  | or k _ _ iha ihb => exact two (one k 2) (two iha ihb)
  | bind _ _ iha ihb | post _ _ iha ihb => exact two iha ihb
  | test _ _ _ ihe iht ihf => exact two ihe (two iht ihf)
  | eq _ _ _ iha ihb => exact fun d hd => List.mem_cons_of_mem _ (two iha ihb d hd)

theorem place_draws (f : Nat → Nat) {Γ : Nat} (p : Src Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ),
    (p.place f r).draws = p.draws.map fun d => (f d.1, d.2) := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or k a b iha ihb => intro _ r; simp only [place, draws, iha, ihb, List.map_append]; rfl
  | bind a b iha ihb | eq _ a b iha ihb | post a b iha ihb =>
    intro _ r; simp only [place, draws, iha, ihb, List.map_append]
  | test e t f ihe iht ihf => intro _ r; simp only [place, draws, ihe, iht, ihf, List.map_append]

/-- **Labels don't matter for the results.** -/
theorem place_outcomes (f : Nat → Nat) {Γ : Nat} (p : Src Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ) (env : Fin Δ → Option Bool),
    (p.place f r).outcomes env = p.outcomes fun x => env (r x) := by
  induction p with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or _ _ _ iha ihb | eq _ _ _ iha ihb | post _ _ iha ihb => intro _ r env; simp only [place, outcomes, iha, ihb]
  | bind _ _ iha ihb => intro _ r env; simp only [place, outcomes, iha, ihb, push_under]
  | test _ _ _ ihe iht ihf => intro _ r env; simp only [place, outcomes, ihe, iht, ihf]

theorem place_settledIn (f : Nat → Nat) {Γ : Nat} (p : Src Γ) : ∀ {Δ : Nat} (r : Fin Γ → Fin Δ) (env : Fin Δ → Bool),
    (p.place f r).settledIn env = p.settledIn fun x => env (r x) := by
  induction p with
  | lit | var | free | pick | eq => exact fun _ _ => rfl
  | or _ _ _ iha ihb => intro _ r env; simp only [place, settledIn, iha, ihb]
  | bind _ _ iha ihb => intro _ r env; simp only [place, settledIn, iha, ihb, push_under]
  | test _ _ _ _ iht ihf => intro _ r env; simp only [place, settledIn, iht, ihf]
  | post _ _ _ ihb => intro _ r env; simp only [place, settledIn, ihb]

/-- **The translation of a moved program** is that of the program itself, if the new names of its labels are the old ones. -/
theorem place_lift {ι ι' : Names} {f : Nat → Nat} (n : Nat) {Γ : Nat} (p : Src Γ) :
    (∀ k ∈ p.labels, ι.site (f k) = ι'.site k) → ∀ {Δ : Nat} (r : Fin Γ → Fin Δ) (env : Fin Δ → Bool.L),
    (p.place f r).lift ι n env = p.lift ι' n fun x => env (r x) := by
  have left : ∀ {l l' : List Nat}, (∀ k ∈ l ++ l', ι.site (f k) = ι'.site k) → ∀ k ∈ l, ι.site (f k) = ι'.site k :=
    fun h k hk => h k (List.mem_append_left _ hk)
  have right : ∀ {l l' : List Nat}, (∀ k ∈ l ++ l', ι.site (f k) = ι'.site k) → ∀ k ∈ l', ι.site (f k) = ι'.site k :=
    fun h k hk => h k (List.mem_append_right _ hk)
  have tail : ∀ {g : Nat} {l : List Nat}, (∀ k ∈ g :: l, ι.site (f k) = ι'.site k) → ∀ k ∈ l, ι.site (f k) = ι'.site k :=
    fun h k hk => h k (List.mem_cons_of_mem _ hk)
  induction p with
  | lit | var => exact fun _ _ _ _ => rfl
  | free k | pick k => intro h _ r env; simp only [place, lift, Names.id, h k (List.mem_singleton_self _)]
  | or k a b iha ihb =>
    intro h _ r env
    simp only [place, lift, Names.id, h k List.mem_cons_self, iha (left (tail h)), ihb (right (tail h))]
  | bind a b iha ihb => intro h _ r env; simp only [place, lift, iha (left h), ihb (right h), push_under]
  | test e t f ihe iht ihf =>
    intro h _ r env; simp only [place, lift, ihe (left h), iht (left (right h)), ihf (right (right h))]
  | eq g a b iha ihb =>
    intro h _ r env
    simp only [place, lift, h g List.mem_cons_self, iha (left (tail h)), ihb (right (tail h))]
  | post a b iha ihb => intro h _ r env; simp only [place, lift, iha (left h), ihb (right h)]

/-- A number above all of these labels. -/
def above : List Nat → Nat
  | [] => 1
  | k :: l => max (k + 1) (above l)

theorem above_pos : ∀ l, 0 < above l
  | [] => Nat.succ_pos 0
  | _ :: l => Nat.lt_of_lt_of_le (above_pos l) (Nat.le_max_right _ _)

theorem lt_above : ∀ {l : List Nat} {k : Nat}, k ∈ l → k < above l
  | _ :: _, _, h => (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _)
      fun h => Nat.lt_of_lt_of_le (lt_above h) (Nat.le_max_right _ _)

end Cleap.REP31.Src

namespace Cleap.REP40

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31

/-! ## Names -/

/-- **Two calls never share a name**, whatever they draw. -/
theorem calls_apart (s : Supply) {c c' : Nat} (h : c ≠ c') (k k' : Nat) :
    (Names.at (c :: s)).id k ≠ (Names.at (c' :: s)).id k' := fun e =>
  h (List.cons.inj (List.cons.inj (ID.prog.inj e)).2).1

/-- **A draw of the program and one of a call never share a name**, even if the labels are equal. -/
theorem own_apart (s : Supply) (c k k' : Nat) : (Names.at s).id k ≠ (Names.at (c :: s)).id k' := fun e =>
  absurd (congrArg List.length (List.cons.inj (ID.prog.inj e)).2) (Nat.ne_of_lt (Nat.lt_succ_self s.length))

/-- The number for the label `k` inside the call at `c`. Labels below `w` are those of the program itself. -/
def inside (w c k : Nat) : Nat := w * (c + 1) + k

/-- **The names as one numbering**: a number below `w` is a label at `s`, and `inside w c k` is the label `k` at `c :: s`. -/
def split (w : Nat) (s : Supply) : Names where
  site x := match x / w with
    | 0 => x % w :: s
    | c + 1 => x % w :: c :: s
  inj {x y} h := by
    have parts : ∀ {a b : Nat} {i j : Nat}, (match i with
        | 0 => a :: s
        | c + 1 => a :: c :: s) = (match j with
        | 0 => b :: s
        | c + 1 => b :: c :: s) → a = b ∧ i = j := by
      intro a b i j h
      have hl : ∀ c : Nat, s ≠ c :: s := fun c e =>
        absurd (congrArg List.length e) (Nat.ne_of_lt (Nat.lt_succ_self s.length))
      match i, j with
      | 0, 0 => exact ⟨(List.cons.inj h).1, rfl⟩
      | 0, c + 1 => exact (hl c (List.cons.inj h).2).elim
      | c + 1, 0 => exact (hl c (List.cons.inj h).2.symm).elim
      | c + 1, c' + 1 => exact ⟨(List.cons.inj h).1, congrArg (· + 1) (List.cons.inj (List.cons.inj h).2).1⟩
    obtain ⟨hm, hd⟩ := parts h
    rw [← Nat.div_add_mod x w, ← Nat.div_add_mod y w, hm, hd]

theorem split_own {w k : Nat} (h : k < w) (s : Supply) : (split w s).site k = (Names.at s).site k := by
  simp only [split, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl

theorem split_inside {w k : Nat} (h : k < w) (s : Supply) (c : Nat) :
    (split w s).site (inside w c k) = (Names.at (c :: s)).site k := by
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le k) h
  have hd : inside w c k / w = c + 1 := by rw [inside, Nat.mul_add_div hw, Nat.div_eq_of_lt h]
  have hm : inside w c k % w = k := by rw [inside, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  simp only [split, hd, hm]; rfl

/-! ## Programs with calls -/

/-- **REP31's programs with calls of one definition.** The label of a call names a place and is no draw. -/
inductive Call : Nat → Type
  | lit {Γ : Nat} (b : Bool) : Call Γ
  | var {Γ : Nat} (x : Fin Γ) : Call Γ
  | free {Γ : Nat} (k : Nat) : Call Γ
  | pick {Γ : Nat} (k : Nat) (b : Bool) (bs : List Bool) : Call Γ
  | or {Γ : Nat} (k : Nat) (a b : Call Γ) : Call Γ
  | bind {Γ : Nat} (e : Call Γ) (body : Call (Γ + 1)) : Call Γ
  | test {Γ : Nat} (e t f : Call Γ) : Call Γ
  | eq {Γ : Nat} (g : Nat) (a b : Call Γ) : Call Γ
  | post {Γ : Nat} (a b : Call Γ) : Call Γ
  /-- A call of the definition, at the place `c`. -/
  | call {Γ : Nat} (c : Nat) : Call Γ

namespace Call

/-- **The translation**, as the generator names things: a call passes on the supply of its place. -/
def lift (d : Src 0) (s : Supply) (n : Nat) : {Γ : Nat} → Call Γ → (Fin Γ → Bool.L) → Bool.L
  | _, lit b, _ => .ofBool b
  | _, var x, env => env x
  | _, free k, _ => .hole ((Names.at s).id k)
  | _, pick k b bs, _ => bits ((Names.at s).id k) (b :: bs)
  | _, or k a b, env => .choice ((Names.at s).id k) [0, 0] fun
    | 0 => lift d s n a env
    | 1 => lift d s n b env
    | _ => .fail
  | _, bind e body, env => lift d s n body (push (lift d s n e env) env)
  | _, test e t f, env => REP31.test (lift d s n t env) (lift d s n f env) n (lift d s n e env)
  | _, eq g a b, env => unify ((Names.at s).site g) (lift d s n a env) (lift d s n b env)
  | _, post a b, env => ensure.L n (lift d s n a env) (lift d s n b env)
  | _, call c, _ => d.lift (.at (c :: s)) n nobody

/-- **The meaning.** Every call makes the draws of `d` anew. No label is mentioned. -/
def outcomes (d : Src 0) : {Γ : Nat} → Call Γ → (Fin Γ → Option Bool) → List (Option Bool)
  | _, lit b, _ => [some b]
  | _, var x, env => [env x]
  | _, free _, _ => [some false, some true]
  | _, pick _ b bs, _ => (b :: bs).map some
  | _, or _ a b, env => [true, false].flatMap fun first => (outcomes d a env).flatMap fun x => (outcomes d b env).map fun y =>
      bif first then x else y
  | _, bind e body, env => (outcomes d e env).flatMap fun x => outcomes d body (push x env)
  | _, test e t f, env => (outcomes d e env).flatMap fun x => (outcomes d t env).flatMap fun y =>
      (outcomes d f env).map fun z => match x with
      | some true => y
      | some false => z
      | none => none
  | _, eq _ a b, env => (outcomes d a env).flatMap fun x => (outcomes d b env).map fun y => match x, y with
      | some x, some y => bif x == y then some true else none
      | _, _ => none
  | _, post a b, env => (outcomes d a env).flatMap fun x => (outcomes d b env).map fun y => match x with
      | some true => y
      | _ => none
  | _, call _, _ => d.outcomes nobody

/-- The number of ways in which the program gives `v`. -/
def ways (d : Src 0) (p : Call 0) (v : Bool) : Nat := (p.outcomes d nobody).countP fun x => decide (x = some v)

/-- The draws of the program itself, without those of the calls. -/
def own : {Γ : Nat} → Call Γ → List (Nat × Nat)
  | _, lit _ | _, var _ | _, call _ => []
  | _, free k => [(k, 2)]
  | _, pick k _ bs => [(k, bs.length + 1)]
  | _, or k a b => (k, 2) :: (own a ++ own b)
  | _, bind a b | _, eq _ a b | _, post a b => own a ++ own b
  | _, test e t f => own e ++ (own t ++ own f)

/-- The places of the calls. -/
def calls : {Γ : Nat} → Call Γ → List Nat
  | _, lit _ | _, var _ | _, free _ | _, pick .. => []
  | _, call c => [c]
  | _, or _ a b | _, bind a b | _, eq _ a b | _, post a b => calls a ++ calls b
  | _, test e t f => calls e ++ (calls t ++ calls f)

/-- The labels of the program itself, with those of its guards. -/
def labels : {Γ : Nat} → Call Γ → List Nat
  | _, lit _ | _, var _ | _, call _ => []
  | _, free k | _, pick k _ _ => [k]
  | _, or k a b | _, eq k a b => k :: (labels a ++ labels b)
  | _, bind a b | _, post a b => labels a ++ labels b
  | _, test e t f => labels e ++ (labels t ++ labels f)

/-- **The names of a program**: its own draws at `s`, and those of `d` once for each call, at the supply of the call. -/
def world (d : Src 0) (s : Supply) : {Γ : Nat} → Call Γ → World
  | _, lit _ | _, var _ => []
  | _, free k => [((Names.at s).id k, 2)]
  | _, pick k _ bs => [((Names.at s).id k, bs.length + 1)]
  | _, or k a b => ((Names.at s).id k, 2) :: (world d s a ++ world d s b)
  | _, bind a b | _, eq _ a b | _, post a b => world d s a ++ world d s b
  | _, test e t f => world d s e ++ (world d s t ++ world d s f)
  | _, call c => d.world (.at (c :: s))

/-- Whether the result is read, given the same for the variables. -/
def settledIn (d : Src 0) : {Γ : Nat} → Call Γ → (Fin Γ → Bool) → Bool
  | _, lit _, _ | _, pick .., _ | _, eq .., _ => true
  | _, var x, env => env x
  | _, free _, _ => false
  | _, or _ a b, env => settledIn d a env && settledIn d b env
  | _, bind e body, env => settledIn d body (push (settledIn d e env) env)
  | _, test _ t f, env => settledIn d t env && settledIn d f env
  | _, post _ b, env => settledIn d b env
  | _, call _, _ => d.settled

/-- **The labels are right**: no two draws of `d` have one label, no two draws of `p`, and no two calls. -/
def Fresh (d : Src 0) {Γ : Nat} (p : Call Γ) : Prop := d.Fresh ∧ (p.own.map Prod.fst).Nodup ∧ p.calls.Nodup

instance (d : Src 0) {Γ : Nat} (p : Call Γ) : Decidable (Fresh d p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## The program without calls -/

/-- **Write out every call**, with the labels of `d` moved to the numbers of the call. -/
def expand (w : Nat) (d : Src 0) : {Γ : Nat} → Call Γ → Src Γ
  | _, lit b => .lit b
  | _, var x => .var x
  | _, free k => .free k
  | _, pick k b bs => .pick k b bs
  | _, or k a b => .or k (expand w d a) (expand w d b)
  | _, bind e body => .bind (expand w d e) (expand w d body)
  | _, test e t f => .test (expand w d e) (expand w d t) (expand w d f)
  | _, eq g a b => .eq g (expand w d a) (expand w d b)
  | _, post a b => .post (expand w d a) (expand w d b)
  | _, call c => d.place (inside w c) nobody

/-- **The same results, in the same order**, for every numbering. -/
theorem outcomes_expand (w : Nat) (d : Src 0) {Γ : Nat} (p : Call Γ) : ∀ env,
    (p.expand w d).outcomes env = p.outcomes d env := by
  induction p with
  | lit | var | free | pick => exact fun _ => rfl
  | or _ _ _ iha ihb | bind _ _ iha ihb => intro env; simp only [expand, outcomes, Src.outcomes, iha, ihb]
  | eq _ _ _ iha ihb =>
    intro env
    simp only [expand, outcomes, Src.outcomes, iha, ihb]
    exact congrArg (List.flatMap · _) (funext fun x => congrArg (List.map · _) (funext fun y => by cases x <;> cases y <;> rfl))
  | post _ _ iha ihb =>
    intro env
    simp only [expand, outcomes, Src.outcomes, iha, ihb]
    exact congrArg (List.flatMap · _) (funext fun x => congrArg (List.map · _) (funext fun y => by
      match x with
      | none | some true | some false => rfl))
  | test _ _ _ ihe iht ihf =>
    intro env
    simp only [expand, outcomes, Src.outcomes, ihe, iht, ihf]
    exact congrArg (List.flatMap · _) (funext fun x => congrArg (List.flatMap · _) (funext fun y =>
      congrArg (List.map · _) (funext fun z => by
        match x with
        | none | some true | some false => rfl)))
  | call c => exact fun env => (Src.place_outcomes _ d _ env).trans (congrArg d.outcomes (funext fun x => nomatch x))

theorem settled_expand (w : Nat) (d : Src 0) {Γ : Nat} (p : Call Γ) : ∀ env,
    (p.expand w d).settledIn env = p.settledIn d env := by
  induction p with
  | lit | var | free | pick | eq => exact fun _ => rfl
  | or _ _ _ iha ihb | bind _ _ iha ihb | post _ _ iha ihb =>
    intro env; simp only [expand, settledIn, Src.settledIn, iha, ihb]
  | test _ _ _ ihe iht ihf => intro env; simp only [expand, settledIn, Src.settledIn, iht, ihf]
  | call c => exact fun env => (Src.place_settledIn _ d _ env).trans (congrArg d.settledIn (funext fun x => nomatch x))

section Expand

variable {w : Nat} {d : Src 0} (hd : ∀ k ∈ d.labels, k < w)
include hd

/-- **The same translation**, at every fuel and supply. -/
theorem lift_expand (s : Supply) (n : Nat) {Γ : Nat} (p : Call Γ) : (∀ k ∈ p.labels, k < w) → ∀ env,
    (p.expand w d).lift (split w s) n env = p.lift d s n env := by
  have left : ∀ {l l' : List Nat}, (∀ k ∈ l ++ l', k < w) → ∀ k ∈ l, k < w := fun h k hk => h k (List.mem_append_left _ hk)
  have right : ∀ {l l' : List Nat}, (∀ k ∈ l ++ l', k < w) → ∀ k ∈ l', k < w := fun h k hk => h k (List.mem_append_right _ hk)
  have tail : ∀ {g : Nat} {l : List Nat}, (∀ k ∈ g :: l, k < w) → ∀ k ∈ l, k < w := fun h k hk =>
    h k (List.mem_cons_of_mem _ hk)
  induction p with
  | lit | var => exact fun _ _ => rfl
  | free k | pick k =>
    intro h env; simp only [expand, lift, Src.lift, Names.id, split_own (h k (List.mem_singleton_self _))]
  | or k a b iha ihb =>
    intro h env
    simp only [expand, lift, Src.lift, Names.id, split_own (h k List.mem_cons_self), iha (left (tail h)), ihb (right (tail h))]
    exact congrArg (Bool.L.choice _ _) (funext fun
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl)
  | bind a b iha ihb | post a b iha ihb =>
    intro h env; simp only [expand, lift, Src.lift, iha (left h), ihb (right h)]
  | test e t f ihe iht ihf =>
    intro h env; simp only [expand, lift, Src.lift, ihe (left h), iht (left (right h)), ihf (right (right h))]
  | eq g a b iha ihb =>
    intro h env
    simp only [expand, lift, Src.lift, split_own (h g List.mem_cons_self), iha (left (tail h)), ihb (right (tail h))]
  | call c =>
    exact fun _ env => (Src.place_lift n d (fun k hk => split_inside (hd k hk) s c) _ env).trans
      (congrArg (d.lift _ n) (funext fun x => nomatch x))

/-- **The same names.** -/
theorem world_expand (s : Supply) {Γ : Nat} (p : Call Γ) : (∀ k ∈ p.labels, k < w) →
    (p.expand w d).world (split w s) = p.world d s := by
  have left : ∀ {l l' : List Nat}, (∀ k ∈ l ++ l', k < w) → ∀ k ∈ l, k < w := fun h k hk => h k (List.mem_append_left _ hk)
  have right : ∀ {l l' : List Nat}, (∀ k ∈ l ++ l', k < w) → ∀ k ∈ l', k < w := fun h k hk => h k (List.mem_append_right _ hk)
  have tail : ∀ {g : Nat} {l : List Nat}, (∀ k ∈ g :: l, k < w) → ∀ k ∈ l, k < w := fun h k hk =>
    h k (List.mem_cons_of_mem _ hk)
  have own : ∀ {k : Nat}, k < w → (split w s).id k = (Names.at s).id k := fun h => congrArg Supply.id (split_own h s)
  unfold Src.world
  induction p with
  | lit | var => exact fun _ => rfl
  | free k | pick k => intro h; exact congrArg (fun i => [(i, _)]) (own (h k (List.mem_singleton_self _)))
  | or k a b iha ihb =>
    intro h
    simp only [expand, Src.draws, world, Src.worldOf_append, iha (left (tail h)), ihb (right (tail h))]
    exact congrArg (fun i => (i, 2) :: _) (own (h k List.mem_cons_self))
  | bind a b iha ihb | post a b iha ihb =>
    intro h; simp only [expand, Src.draws, world, Src.worldOf_append, iha (left h), ihb (right h)]
  | test e t f ihe iht ihf =>
    intro h
    simp only [expand, Src.draws, world, Src.worldOf_append, ihe (left h), iht (left (right h)), ihf (right (right h))]
  | eq g a b iha ihb =>
    intro h; simp only [expand, Src.draws, world, Src.worldOf_append, iha (left (tail h)), ihb (right (tail h))]
  | call c =>
    intro _
    simp only [expand, world, Src.place_draws, Src.worldOf, List.map_map, Src.world]
    exact List.map_congr_left fun e he =>
      congrArg (fun i => (Supply.id i, e.2)) (split_inside (hd _ (Src.draws_labels d e he)) s c)

end Expand

/-- The draws of the written-out program: those of `p`, and those of `d` once for each call. -/
theorem draws_expand (w : Nat) (d : Src 0) {Γ : Nat} (p : Call Γ) : ((p.expand w d).draws.map Prod.fst).Perm
    (p.own.map Prod.fst ++ p.calls.flatMap fun c => d.draws.map fun e => inside w c e.1) := by
  have mix : ∀ {a a' b b' x y : List Nat}, x.Perm (a ++ a') → y.Perm (b ++ b') → (x ++ y).Perm ((a ++ b) ++ (a' ++ b')) := by
    intro a a' b b' x y h h'
    refine (h.append h').trans ?_
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc a' b b', ← List.append_assoc b a' b']
    exact (List.perm_append_comm.append_right b').append_left a
  induction p with
  | lit | var | free | pick => exact .refl _
  | or k a b iha ihb =>
    have := (mix iha ihb).cons k
    rw [← List.map_append, ← List.map_append, ← List.flatMap_append] at this
    exact this
  | bind a b iha ihb | eq _ a b iha ihb | post a b iha ihb =>
    have := mix iha ihb
    rw [← List.map_append, ← List.map_append, ← List.flatMap_append] at this
    exact this
  | test e t f ihe iht ihf =>
    have := mix ihe (mix iht ihf)
    rw [← List.map_append, ← List.map_append, ← List.flatMap_append, ← List.map_append, ← List.map_append,
      ← List.flatMap_append] at this
    exact this
  | call c =>
    show ((d.place _ _).draws.map Prod.fst).Perm ([] ++ ([c].flatMap _))
    rw [Src.place_draws, List.map_map, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact .refl _

/-- **The written-out program is fresh**, if the labels are right. -/
theorem expand_fresh {w : Nat} {d : Src 0} (hd : ∀ k ∈ d.labels, k < w) {Γ : Nat} {p : Call Γ} (hp : ∀ e ∈ p.own, e.1 < w)
    (h : Fresh d p) : (p.expand w d).Fresh := by
  obtain ⟨hF, ho, hc⟩ := h
  have low : ∀ {e : Nat × Nat}, e ∈ d.draws → e.1 < w := fun he => hd _ (Src.draws_labels d _ he)
  refine (draws_expand w d p).nodup_iff.mpr (List.nodup_append.mpr ⟨ho, ?_, ?_⟩)
  · clear ho hp
    generalize p.calls = l at hc
    induction l with
    | nil => exact .nil
    | cons c l ih =>
      rw [List.nodup_cons] at hc
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hc.2, ?_⟩
      · have : (d.draws.map fun e => inside w c e.1) = (d.draws.map Prod.fst).map (inside w c) := by rw [List.map_map]; rfl
        rw [this]
        exact List.pairwise_map.mpr (hF.imp fun hne e => hne (Nat.add_left_cancel e))
      · intro x hx y hy e
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c', hc', hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        have := congrArg (split w []).site e
        rw [split_inside (low ha), split_inside (low hb)] at this
        exact hc.1 ((List.cons.inj (List.cons.inj this).2).1 ▸ hc')
  · intro x hx y hy e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    refine absurd (hp a ha) (Nat.not_lt.mpr ?_)
    rw [e]
    exact Nat.le_trans (Nat.le_mul_of_pos_right w (Nat.succ_pos c)) (Nat.le_add_right _ _)

/-! ## The count -/

/-- The program that the runtime searches. -/
def run (d : Src 0) (p : Call 0) : Program Bool.L := fun n s => p.lift d s n nobody

/-- **The check that the result is read.** -/
def settled (d : Src 0) (p : Call 0) : Bool := p.settledIn d nobody

/-- REP31's count at any names, for any program that the runtime runs as `q` there. -/
theorem count_named (ι : Names) {q : Src 0} (hF : q.Fresh) (hS : q.settled = true) {P : Program Bool.L} {n budget : Nat}
    (hP : P (n + 1) Supply.root = q.lift ι (n + 1) nobody) (hq : (searchAt P (n + 1) budget).flags.budgetCut = false)
    (v : Bool) : q.ways v = shares (q.world ι) (occurrences bit v (searchAt P (n + 1) budget).answers) := by
  have hR : Reads bit (searchAt P (n + 1) budget).answers := by
    rw [(searchAt_round P (n + 1) budget).1, hP]
    exact fun a ha => reads_of_settled (Src.lift_settled hS (n + 1)) budget a (List.mem_reverse.mp ha)
  rw [Src.ways_eq ι hF n v, ← hP]
  exact searchAt_guarded (Src.world_nodup hF) (Src.world_pos q) (hP ▸ Src.lift_linked_fresh hF (n + 1))
    (hP ▸ Src.lift_good (n + 1) q (fun x => nomatch x) []) hq hR v

/-- Every own draw is a label. -/
theorem own_labels {Γ : Nat} (p : Call Γ) : ∀ e ∈ p.own, e.1 ∈ p.labels := by
  have two : ∀ {l l' : List (Nat × Nat)} {m m' : List Nat}, (∀ d ∈ l, d.1 ∈ m) → (∀ d ∈ l', d.1 ∈ m') →
      ∀ d ∈ l ++ l', d.1 ∈ m ++ m' := fun h h' d hd =>
    (List.mem_append.mp hd).elim (fun hd => List.mem_append_left _ (h d hd)) fun hd => List.mem_append_right _ (h' d hd)
  have one : ∀ k m : Nat, ∀ d ∈ [(k, m)], d.1 ∈ [k] := fun _ _ d hd => List.mem_singleton.mp hd ▸ List.mem_singleton_self _
  induction p with
  | lit | var | call => exact fun _ h => nomatch h
  | free k => exact one k 2
  | pick k _ bs => exact one k _
  | or k _ _ iha ihb => exact two (one k 2) (two iha ihb)
  | bind _ _ iha ihb | post _ _ iha ihb => exact two iha ihb
  | test _ _ _ ihe iht ihf => exact two ihe (two iht ihf)
  | eq _ _ _ iha ihb => exact fun d hd => List.mem_cons_of_mem _ (two iha ihb d hd)

section Count

variable {d : Src 0} {p : Call 0}

/-- A numbering that has room for all labels. -/
def width (d : Src 0) {Γ : Nat} (p : Call Γ) : Nat := Src.above (d.labels ++ p.labels)

theorem def_width : ∀ k ∈ d.labels, k < width d p := fun _ hk => Src.lt_above (List.mem_append_left _ hk)
theorem own_width : ∀ k ∈ p.labels, k < width d p := fun _ hk => Src.lt_above (List.mem_append_right _ hk)

theorem fresh_expand (h : Fresh d p) : (p.expand (width d p) d).Fresh :=
  expand_fresh def_width (fun e he => own_width _ (own_labels p e he)) h

/-- **Right labels give every name once.** -/
theorem world_nodup (h : Fresh d p) (s : Supply) : ((p.world d s).map Prod.fst).Nodup := by
  rw [← world_expand def_width s p own_width]; exact Src.world_nodup (fresh_expand h)

/-- The tree of a program with calls is linked in the names of the program, at every fuel and supply. -/
theorem lift_linked (h : Fresh d p) (s : Supply) (n : Nat) : LinkedTree (p.world d s) (p.lift d s n nobody) := by
  rw [← world_expand def_width s p own_width, ← lift_expand def_width s n p own_width]
  exact Src.lift_linked_fresh (fresh_expand h) n

/-- **REP31's count for programs with calls.** Each premise is about the source except the last: right labels, a result that is
read, one unit of fuel, and a node budget that sufficed. -/
theorem count_ways (h : Fresh d p) (hS : p.settled d = true) {n budget : Nat}
    (hq : (searchAt (p.run d) (n + 1) budget).flags.budgetCut = false) (v : Bool) :
    p.ways d v = shares (p.world d .root) (occurrences bit v (searchAt (p.run d) (n + 1) budget).answers) := by
  have := count_named (split (width d p) .root) (fresh_expand h) ((settled_expand _ d p nobody).trans hS) (P := p.run d)
    (lift_expand def_width .root (n + 1) p own_width nobody).symm hq v
  rw [world_expand def_width _ p own_width] at this
  unfold ways
  rw [← outcomes_expand (width d p) d p nobody]
  exact this

end Count

/-! ## Two calls, and one call read twice -/

section Twice

variable (d : Src 0)

/-- `let x := f; let y := f; body`, with the calls at `c` and `c'`. In the body `y` is variable 0 and `x` variable 1. -/
def twice (c c' : Nat) (body : Call 2) : Call 0 := .bind (.call c) (.bind (.call c') body)

/-- `let x := f; let y := x; body`. -/
def once (c : Nat) (body : Call 2) : Call 0 := .bind (.call c) (.bind (.var 0) body)

/-- **Two calls draw twice**: every pair of results occurs, each as often as the product says. -/
theorem two_calls (c c' : Nat) (body : Call 2) : (twice c c' body).outcomes d nobody =
    (d.outcomes nobody).flatMap fun x => (d.outcomes nobody).flatMap fun y => body.outcomes d (push y (push x nobody)) := rfl

/-- **One call read twice draws once**: only equal pairs occur. -/
theorem one_call (c : Nat) (body : Call 2) : (once c body).outcomes d nobody =
    (d.outcomes nobody).flatMap fun x => body.outcomes d (push x (push x nobody)) := by
  show (d.outcomes nobody).flatMap (fun x => [x].flatMap _) = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **Two calls with one label are one call.** The translation can't tell them apart, for any definition and body, though the
source means two draws. -/
theorem reuse_is_sharing (c : Nat) (body : Call 2) (s : Supply) (n : Nat) :
    (twice c c body).lift d s n nobody = (once c body).lift d s n nobody := rfl

/-- `x` and `y` differ. -/
def differ : Call 2 := .test (.var 1) (.test (.var 0) (.lit false) (.lit true)) (.test (.var 0) (.lit true) (.lit false))

/-- **Two calls differ in `2ab` ways**, if the definition gives `true` in `a` ways and `false` in `b`. -/
theorem twice_differ (c c' : Nat) :
    (twice c c' differ).ways d true = d.ways true * d.ways false + d.ways false * d.ways true := by
  have inner : ∀ (x : Option Bool) (l : List (Option Bool)),
      (l.flatMap fun y => differ.outcomes d (push y (push x nobody))).countP (fun x => decide (x = some true)) =
      match x with
      | some b => l.countP fun y => decide (y = some !b)
      | none => 0 := by
    intro x l
    induction l with
    | nil => cases x <;> rfl
    | cons y l ih =>
      rw [List.flatMap_cons, List.countP_append, ih]
      match x, y with
      | none, none | none, some true | none, some false => rfl
      | some a, y =>
        show _ + List.countP _ l = List.countP _ (y :: l)
        rw [List.countP_cons, Nat.add_comm]
        match a, y with
        | true, none | true, some true | true, some false | false, none | false, some true | false, some false => rfl
  have outer : ∀ l m : List (Option Bool),
      (l.flatMap fun x => m.flatMap fun y => differ.outcomes d (push y (push x nobody))).countP
        (fun x => decide (x = some true)) =
      l.countP (fun x => decide (x = some true)) * m.countP (fun x => decide (x = some false)) +
        l.countP (fun x => decide (x = some false)) * m.countP (fun x => decide (x = some true)) := by
    intro l m
    induction l with
    | nil => simp only [List.flatMap_nil, List.countP_nil, Nat.zero_mul]
    | cons x l ih =>
      rw [List.flatMap_cons, List.countP_append, ih, inner, List.countP_cons, List.countP_cons, Nat.add_mul, Nat.add_mul]
      match x with
      | none => show 0 + (_ + _) = _ + 0 * _ + (_ + 0 * _); omega
      | some true =>
        show _ + (_ + _) = _ + 1 * _ + (_ + 0 * _)
        rw [Nat.one_mul, Nat.zero_mul]
        show List.countP (fun y => decide (y = some false)) m + _ = _
        omega
      | some false =>
        show _ + (_ + _) = _ + 0 * _ + (_ + 1 * _)
        rw [Nat.one_mul, Nat.zero_mul]
        show List.countP (fun y => decide (y = some true)) m + _ = _
        omega
  exact outer _ _

/-- **One call never differs from itself.** -/
theorem once_differ (c : Nat) : (once c differ).ways d true = 0 := by
  unfold ways
  rw [one_call]
  induction d.outcomes nobody with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.countP_append, ih]
    match x with
    | none | some true | some false => rfl

/-- **So a reused label loses all `2ab` ways**, for every definition: the search finds no answer `true`. -/
theorem reuse_differ {d : Src 0} (hF : d.Fresh) (c : Nat) {n budget : Nat}
    (hq : (searchAt ((twice c c differ).run d) (n + 1) budget).flags.budgetCut = false) :
    shares ((once c differ).world d .root)
      (occurrences bit true (searchAt ((twice c c differ).run d) (n + 1) budget).answers) = 0 := by
  have hr : (twice c c differ).run d = (once c differ).run d := rfl
  rw [hr] at hq ⊢
  have := count_ways (p := once c differ) ⟨hF, .nil, List.pairwise_singleton _ _⟩ rfl hq true
  rw [← this, once_differ]

end Twice

/-! ## Names and decisions -/

/-- **A call in a branch that isn't chosen takes no part in the search**: the translation is that of the chosen branch. -/
theorem unchosen_same (d : Src 0) (t f : Call 0) (s : Supply) (n : Nat) :
    (Call.test (.lit true) t f).lift d s n nobody = t.lift d s n nobody := by cases n <;> rfl

/-- **Its names are in the world all the same.** -/
theorem unchosen_world (d : Src 0) (t : Call 0) (c : Nat) (s : Supply) :
    (Call.test (.lit true) t (.call c)).world d s = t.world d s ++ d.world (.at (c :: s)) := rfl

/-- **And its draws count**: each way of the chosen branch stands for all ways to draw in the other. -/
theorem unchosen_ways (d : Src 0) (t : Call 0) (c : Nat) (v : Bool) :
    (Call.test (.lit true) t (.call c)).ways d v = t.ways d v * (d.outcomes nobody).length := by
  have copies : ∀ (x : Option Bool) (l : List (Option Bool)), (l.map fun _ => x).countP (fun x => decide (x = some v)) =
      (if decide (x = some v) = true then 1 else 0) * l.length := by
    intro x l
    induction l with
    | nil => rfl
    | cons _ l ih => rw [List.map_cons, List.countP_cons, ih, List.length_cons, Nat.mul_succ]
  show ([some true].flatMap _).countP _ = _
  unfold ways
  rw [show ∀ F : Option Bool → List (Option Bool), [some true].flatMap F = F (some true) ++ [] from fun _ => rfl,
    List.append_nil]
  show ((t.outcomes d nobody).flatMap fun x => (d.outcomes nobody).map fun _ => x).countP _ = _
  induction t.outcomes d nobody with
  | nil => exact (Nat.zero_mul _).symm
  | cons x l ih => rw [List.flatMap_cons, List.countP_append, ih, copies, List.countP_cons, Nat.add_mul, Nat.add_comm]

end Call

end Cleap.REP40
