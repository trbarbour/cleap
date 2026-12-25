import Cleap.Bridge.REP31Linked
library_module bridge

/-!
# Cleap.Bridge.REP31Source: a small source language whose search trees are linked (step REP31)

doc/TASK-LEAN-AFTER-625.md, "REP31"; doc/DESIGN.md D23, D24, Q22. The language has bits, unknown bits, choices, `let`, tests,
`=:=` and `&>`. Variables are scoped by the type, so an unbound one can't be written. Each draw carries a label.

* `Src.lift` is the translation, with the library's `NonDet.hole`, `unify` and `ensure.L` and the match of
  `Cleap.Bridge.REP31Linked`. A `let` shares the lifted term, so all uses read one draw.
* `Src.world` lists the draws of a source program with their numbers of alternatives. This is the explicit finite world.
* `Src.outcomes` is the meaning of the source: every draw of the text is made once, independently of the others. It mentions
  no label, no ID and no search.

**The premises, each on its own.**

| Premise | Where it comes from |
| --- | --- |
| Linked tree | `lift_linked`: every program, every fuel. The world must have one entry for each ID and hold the program's draws |
| Goodness | `lift_good`: every program, every fuel, no premise |
| Freshness | `Fresh p`, decidable on the source: no label twice. It gives the world one entry for each ID (`world_nodup`), and it is what makes the draws independent (`outcomes_eq`) |
| Reader | `settled p`, computed on the source: the result isn't an unread unknown (`lift_settled`) |
| Budget | `budgetCut = false`, a fact about the run. It isn't derived |

`count_at` is REP28's count at any fuel. `count_ways` ties it to the source: with one unit of fuel and a budget that sufficed,
the shares of the answers `v` add up to the number of ways in which the source gives `v`.
-/

namespace Cleap.REP31

open KicsLean Cleap.REP24 Cleap.REP28

/-! ## Names -/

/-- A place in the supply for each label: no two labels share one. -/
structure Names where
  site : Nat → Supply
  inj : ∀ {k k' : Nat}, site k = site k' → k = k'

/-- The ID of a draw. It is never an argument of another ID. -/
def Names.id (ι : Names) (k : Nat) : ID := (ι.site k).id

theorem Names.id_inj (ι : Names) {k k' : Nat} (h : ι.id k = ι.id k') : k = k' := ι.inj (ID.prog.inj h)

/-- The places that the generator gives to the sites of one definition. -/
def Names.at (s : Supply) : Names where
  site k := k :: s
  inj h := (List.cons.inj h).1

/-- The names at the root supply, where a search starts. -/
abbrev Names.top : Names := .at Supply.root

/-! ## The language -/

/-- Programs with `Γ` variables in scope. -/
inductive Src : Nat → Type
  /-- `true` or `false`. -/
  | lit {Γ : Nat} (b : Bool) : Src Γ
  | var {Γ : Nat} (x : Fin Γ) : Src Γ
  /-- `free`: an unknown bit, that a program may leave unread. -/
  | free {Γ : Nat} (k : Nat) : Src Γ
  /-- `b <|> b' <|> …` as one draw. There is always a first alternative. -/
  | pick {Γ : Nat} (k : Nat) (b : Bool) (bs : List Bool) : Src Γ
  /-- `a <|> b`. -/
  | or {Γ : Nat} (k : Nat) (a b : Src Γ) : Src Γ
  /-- `let x := e; body`. The body's variable 0 is `x`. -/
  | bind {Γ : Nat} (e : Src Γ) (body : Src (Γ + 1)) : Src Γ
  /-- `match e with | true => t | false => f`. -/
  | test {Γ : Nat} (e t f : Src Γ) : Src Γ
  /-- `a =:= b`. The label names the guard and is no draw. -/
  | eq {Γ : Nat} (g : Nat) (a b : Src Γ) : Src Γ
  /-- `a &> b`. -/
  | post {Γ : Nat} (a b : Src Γ) : Src Γ

/-- One more variable. -/
def push {α : Type} {Γ : Nat} (a : α) (env : Fin Γ → α) : Fin (Γ + 1) → α
  | ⟨0, _⟩ => a
  | ⟨x + 1, h⟩ => env ⟨x, Nat.lt_of_succ_lt_succ h⟩

theorem push_all {α : Type} {Γ : Nat} {P : α → Prop} {a : α} {env : Fin Γ → α} (ha : P a) (h : ∀ x, P (env x)) :
    ∀ x, P (push a env x)
  | ⟨0, _⟩ => ha
  | ⟨_ + 1, _⟩ => h _

def nobody {α : Type} : Fin 0 → α := fun x => nomatch x

/-- One draw among literal bits. -/
def bits (i : ID) (bs : List Bool) : Bool.L := .choice i (List.replicate bs.length 0) fun q => match nth bs q with
  | some b => .ofBool b
  | none => .fail

namespace Src

/-- **The translation**, at fuel `n`. -/
def lift (ι : Names) (n : Nat) : {Γ : Nat} → Src Γ → (Fin Γ → Bool.L) → Bool.L
  | _, lit b, _ => .ofBool b
  | _, var x, env => env x
  | _, free k, _ => .hole (ι.id k)
  | _, pick k b bs, _ => bits (ι.id k) (b :: bs)
  | _, or k a b, env => .choice (ι.id k) [0, 0] fun
    | 0 => lift ι n a env
    | 1 => lift ι n b env
    | _ => .fail
  | _, bind e body, env => lift ι n body (push (lift ι n e env) env)
  | _, test e t f, env => REP31.test (lift ι n t env) (lift ι n f env) n (lift ι n e env)
  | _, eq g a b, env => unify (ι.site g) (lift ι n a env) (lift ι n b env)
  | _, post a b, env => ensure.L n (lift ι n a env) (lift ι n b env)

/-- The draws of the text, with their numbers of alternatives. -/
def draws : {Γ : Nat} → Src Γ → List (Nat × Nat)
  | _, lit _ | _, var _ => []
  | _, free k => [(k, 2)]
  | _, pick k _ bs => [(k, bs.length + 1)]
  | _, or k a b => [(k, 2)] ++ (draws a ++ draws b)
  | _, bind e body => draws e ++ draws body
  | _, test e t f => draws e ++ (draws t ++ draws f)
  | _, eq _ a b | _, post a b => draws a ++ draws b

def worldOf (ι : Names) (l : List (Nat × Nat)) : World := l.map fun d => (ι.id d.1, d.2)

/-- **The world of a program**: its draws. -/
def world (ι : Names) {Γ : Nat} (p : Src Γ) : World := worldOf ι p.draws

/-- **Freshness**: no label is used for two draws. -/
def Fresh {Γ : Nat} (p : Src Γ) : Prop := (p.draws.map Prod.fst).Nodup

instance {Γ : Nat} (p : Src Γ) : Decidable (Fresh p) := inferInstanceAs (Decidable (List.Nodup _))

/-! ## The premises of the count -/

section Premises

variable {ι : Names}

theorem worldOf_ids (l : List (Nat × Nat)) : (worldOf ι l).map Prod.fst = (l.map Prod.fst).map ι.id := by
  unfold worldOf; rw [List.map_map, List.map_map]; rfl

theorem worldOf_append (l l' : List (Nat × Nat)) : worldOf ι (l ++ l') = worldOf ι l ++ worldOf ι l' := List.map_append

/-- Freshness gives the world one entry for each ID. -/
theorem worldOf_nodup {l : List (Nat × Nat)} (h : (l.map Prod.fst).Nodup) : ((worldOf ι l).map Prod.fst).Nodup := by
  rw [worldOf_ids]; exact List.pairwise_map.mpr (h.imp fun h e => h (ι.id_inj e))

theorem world_nodup {Γ : Nat} {p : Src Γ} (h : Fresh p) : ((world ι p).map Prod.fst).Nodup := worldOf_nodup h

theorem world_roots {Γ : Nat} (p : Src Γ) : Roots (world ι p) := fun _ he =>
  let ⟨_, _, e⟩ := List.mem_map.mp he
  ⟨_, (congrArg Prod.fst e).symm⟩

/-- Every draw has an alternative: the language can't write an empty one. -/
theorem world_pos {Γ : Nat} (p : Src Γ) : ∀ e ∈ world ι p, 0 < e.2 := by
  have : ∀ d ∈ p.draws, 0 < d.2 := by
    have two : ∀ {l l' : List (Nat × Nat)}, (∀ d ∈ l, 0 < d.2) → (∀ d ∈ l', 0 < d.2) → ∀ d ∈ l ++ l', 0 < d.2 :=
      fun h h' d hd => (List.mem_append.mp hd).elim (h d) (h' d)
    have one : ∀ k m : Nat, ∀ d ∈ [(k, m + 1)], 0 < d.2 := fun _ _ d hd => List.mem_singleton.mp hd ▸ Nat.succ_pos _
    induction p with
    | lit | var => exact fun _ h => nomatch h
    | free k => exact one k 1
    | pick k _ bs => exact one k _
    | or k _ _ iha ihb => exact two (one k 1) (two iha ihb)
    | bind _ _ iha ihb => exact two iha ihb
    | test _ _ _ ihe iht ihf => exact two ihe (two iht ihf)
    | eq _ _ _ iha ihb => exact two iha ihb
    | post _ _ iha ihb => exact two iha ihb
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact this d hd

theorem ofBool_within (W : World) : ∀ b, Within W (.ofBool b)
  | true => .true
  | false => .false

/-- **The translation stays within the world that holds the program's draws**, at every fuel. -/
theorem lift_within {W : World} (n : Nat) {Γ : Nat} (p : Src Γ) : (∀ e ∈ world ι p, e ∈ W) → ∀ {env : Fin Γ → Bool.L},
    (∀ x, Within W (env x)) → Within W (p.lift ι n env) := by
  have left : ∀ {l l' : List (Nat × Nat)}, (∀ e ∈ worldOf ι (l ++ l'), e ∈ W) → ∀ e ∈ worldOf ι l, e ∈ W :=
    fun h e he => h e (by rw [worldOf_append]; exact List.mem_append_left _ he)
  have right : ∀ {l l' : List (Nat × Nat)}, (∀ e ∈ worldOf ι (l ++ l'), e ∈ W) → ∀ e ∈ worldOf ι l', e ∈ W :=
    fun h e he => h e (by rw [worldOf_append]; exact List.mem_append_right _ he)
  induction p with
  | lit b => exact fun _ _ _ => ofBool_within W b
  | var x => exact fun _ _ h => h x
  | free k => exact fun hW _ _ => .hole (hW _ (List.mem_singleton_self _))
  | pick k b bs =>
    refine fun hW _ _ => .choice (hW _ (List.mem_singleton_self _)) fun q _ => ?_
    split
    · exact ofBool_within W _
    · exact .fail
  | or k a b iha ihb =>
    intro hW env h
    refine .choice (n := 2) (left hW _ (List.mem_singleton_self _)) fun q hq => ?_
    match q, hq with
    | 0, _ => exact iha (left (right hW)) h
    | 1, _ => exact ihb (right (right hW)) h
  | bind e body ihe ihb => exact fun hW _ h => ihb (right hW) (push_all (ihe (left hW) h) h)
  | test e t f ihe iht ihf =>
    exact fun hW _ h => test_within (iht (left (right hW)) h) (ihf (right (right hW)) h) n (ihe (left hW) h)
  | eq g a b iha ihb => exact fun hW _ h => unify_within (iha (left hW) h) (ihb (right hW) h) _
  | post a b iha ihb => exact fun hW _ h => ensure_within (iha (left hW) h) (ihb (right hW) h) n

/-- **REP28's premise for every program of the language, uniformly in the fuel.** The world may have more draws than the
program. Neither freshness nor a budget is assumed, only that `W` has one entry for each ID. -/
theorem lift_linked {W : World} (hW : (W.map Prod.fst).Nodup) (hR : Roots W) (p : Src 0) (hp : ∀ e ∈ world ι p, e ∈ W)
    (n : Nat) : LinkedTree W (p.lift ι n nobody) :=
  linkedTree_of_within hW hR (lift_within n p hp fun x => nomatch x)

/-- With the program's own world, freshness is enough. -/
theorem lift_linked_fresh {p : Src 0} (h : Fresh p) (n : Nat) : LinkedTree (world ι p) (p.lift ι n nobody) :=
  lift_linked (world_nodup h) (world_roots p) p (fun _ he => he) n

theorem inScope (Γ : Scope) (k : Nat) : InScope Γ (ι.id k) := trivial

theorem ofBool_good (Γ : Scope) : ∀ b, Bool.L.Good Γ (.ofBool b)
  | true => .true
  | false => .false

/-- **Goodness**, for every program and fuel, fresh or not. -/
theorem lift_good (n : Nat) {Γ : Nat} (p : Src Γ) : ∀ {env : Fin Γ → Bool.L}, (∀ x Δ, Bool.L.Good Δ (env x)) →
    ∀ Δ, Bool.L.Good Δ (p.lift ι n env) := by
  induction p with
  | lit b => exact fun _ Δ => ofBool_good Δ b
  | var x => exact fun h => h x
  | free k => exact fun _ Δ => .hole (inScope Δ k)
  | pick k b bs =>
    refine fun _ Δ => .choice (inScope Δ k) fun q _ _ => ?_
    split
    · exact ofBool_good _ _
    · exact .fail
  | or k a b iha ihb =>
    intro env h Δ
    refine .choice (inScope Δ k) fun q _ hq => ?_
    match q, hq with
    | 0, _ => exact iha h _
    | 1, _ => exact ihb h _
  | bind e body ihe ihb => exact fun h => ihb (push_all (P := fun t => ∀ Δ, Bool.L.Good Δ t) (ihe h) h)
  | test e t f ihe iht ihf => exact fun h Δ => test_good (iht h) (ihf h) n (ihe h Δ)
  | eq g a b iha ihb => exact fun h Δ => Bool.L.unify_good _ (iha h Δ) (ihb h Δ)
  | post a b iha ihb =>
    intro env h Δ
    show Bool.L.Good Δ (ensure.L n _ _)
    rw [ensure_eq]
    exact test_good (ihb h) (fun _ => .fail) n (iha h Δ)

/-- Whether the result can't be an unread unknown, given the same for the variables. -/
def settledIn : {Γ : Nat} → Src Γ → (Fin Γ → Bool) → Bool
  | _, lit _, _ | _, pick .., _ | _, eq .., _ => true
  | _, var x, env => env x
  | _, free _, _ => false
  | _, or _ a b, env => settledIn a env && settledIn b env
  | _, bind e body, env => settledIn body (push (settledIn e env) env)
  | _, test _ t f, env => settledIn t env && settledIn f env
  | _, post _ b, env => settledIn b env

/-- **The source's reader check.** -/
def settled (p : Src 0) : Bool := settledIn p nobody

theorem ofBool_settled : ∀ b, Settled (.ofBool b)
  | true => .true
  | false => .false

theorem lift_settledIn (n : Nat) {Γ : Nat} (p : Src Γ) : ∀ {env : Fin Γ → Bool.L} {s : Fin Γ → Bool},
    (∀ x, s x = true → Settled (env x)) → p.settledIn s = true → Settled (p.lift ι n env) := by
  induction p with
  | lit b => exact fun _ _ => ofBool_settled b
  | var x => exact fun h => h x
  | free => exact fun _ h => nomatch h
  | pick k b bs =>
    refine fun _ _ => .choice fun q => ?_
    split
    · exact ofBool_settled _
    · exact .fail
  | or k a b iha ihb =>
    intro env s h hs
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ ▸ (show (settledIn a s && settledIn b s) = true from hs)
    exact .choice fun
      | 0 => iha h h₁
      | 1 => ihb h h₂
      | _ + 2 => .fail
  | bind e body ihe ihb =>
    intro env s h hs
    exact ihb (s := push (e.settledIn s) s) (fun
      | ⟨0, _⟩, h' => ihe h h'
      | ⟨_ + 1, _⟩, h' => h _ h') hs
  | test e t f ihe iht ihf =>
    intro env s h hs
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ ▸ (show (settledIn t s && settledIn f s) = true from hs)
    exact test_settled (iht h h₁) (ihf h h₂) n _
  | eq g a b => exact fun _ _ => unify_settled _ _ _
  | post a b _ ihb => exact fun h hs => ensure_settled (ihb h hs) n _

theorem lift_settled {p : Src 0} (h : p.settled = true) (n : Nat) : Settled (p.lift ι n nobody) :=
  lift_settledIn n p (fun x => nomatch x) h

end Premises

/-- The program that the runtime searches. -/
def run (p : Src 0) : Program Bool.L := fun n s => p.lift (.at s) n nobody

/-- **REP28's count with its premises discharged**, at any fuel and in any world that holds the draws. What is left is stated
apart: one entry for each ID, the reader and the budget. -/
theorem count_at {W : World} (hW : (W.map Prod.fst).Nodup) (hR : Roots W) (hpos : ∀ e ∈ W, 0 < e.2) (p : Src 0)
    (hp : ∀ e ∈ world .top p, e ∈ W) {n budget : Nat} {g : Answer Bool.L → Bool} (hg : Reads g (searchAt p.run n budget).answers)
    (hq : (searchAt p.run n budget).flags.budgetCut = false) (v : Bool) :
    valued W (p.lift .top n nobody) v = shares W (occurrences g v (searchAt p.run n budget).answers) :=
  searchAt_guarded hW hpos (P := p.run) (lift_linked hW hR p hp n) (lift_good n p (fun x => nomatch x) []) hq hg v

/-- The reader premise of the runtime's round. -/
theorem run_reads {p : Src 0} (h : p.settled = true) (n budget : Nat) : Reads bit (searchAt p.run n budget).answers := by
  rw [(searchAt_round p.run n budget).1]
  exact fun a ha => reads_of_settled (lift_settled h n) budget a (List.mem_reverse.mp ha)

/-! ## The meaning of the source -/

/-- The result when the draw `k` takes the alternative `ρ k`; `none` is a failure. An unused `let` can't fail. -/
def eval (ρ : Nat → Nat) : {Γ : Nat} → Src Γ → (Fin Γ → Option Bool) → Option Bool
  | _, lit b, _ => some b
  | _, var x, env => env x
  | _, free k, _ => some (Nat.beq (ρ k) 1)
  | _, pick k b bs, _ => nth (b :: bs) (ρ k)
  | _, or k a b, env => bif Nat.beq (ρ k) 0 then eval ρ a env else eval ρ b env
  | _, bind e body, env => eval ρ body (push (eval ρ e env) env)
  | _, test e t f, env => match eval ρ e env with
    | some true => eval ρ t env
    | some false => eval ρ f env
    | none => none
  | _, eq _ a b, env => match eval ρ a env, eval ρ b env with
    | some x, some y => bif x == y then some true else none
    | _, _ => none
  | _, post a b, env => match eval ρ a env with
    | some true => eval ρ b env
    | _ => none

/-- **All results of a program, one for each way to make its draws.** Each draw of the text is made on its own, whatever its
label, and also if the result doesn't use it. -/
def outcomes : {Γ : Nat} → Src Γ → (Fin Γ → Option Bool) → List (Option Bool)
  | _, lit b, _ => [some b]
  | _, var x, env => [env x]
  | _, free _, _ => [some false, some true]
  | _, pick _ b bs, _ => (b :: bs).map some
  | _, or _ a b, env => [true, false].flatMap fun first => (outcomes a env).flatMap fun x => (outcomes b env).map fun y =>
      bif first then x else y
  | _, bind e body, env => (outcomes e env).flatMap fun x => outcomes body (push x env)
  | _, test e t f, env => (outcomes e env).flatMap fun x => (outcomes t env).flatMap fun y => (outcomes f env).map fun z =>
      match x with
      | some true => y
      | some false => z
      | none => none
  | _, eq _ a b, env => (outcomes a env).flatMap fun x => (outcomes b env).map fun y => match x, y with
      | some x, some y => bif x == y then some true else none
      | _, _ => none
  | _, post a b, env => (outcomes a env).flatMap fun x => (outcomes b env).map fun y => match x with
      | some true => y
      | _ => none

/-- The number of ways in which a program gives `v`. -/
def ways (p : Src 0) (v : Bool) : Nat := (outcomes p nobody).countP fun x => decide (x = some v)

/-! ## The translation means what the source says -/

/-- A result, as the library writes it. -/
abbrev res (x : Option Bool) : Sem Bool := .ofOption x

/-- The meaning of a match. -/
def cond (s t f : Sem Bool) : Sem Bool := match s with
  | .value true => t
  | .value false => f
  | .fail => .fail
  | .cut => .cut

section Sem

variable {W : World} (hW : (W.map Prod.fst).Nodup) (ρ : Total W)

theorem choose_total {i : ID} {n : Nat} (hi : (i, n) ∈ W) (hW : (W.map Prod.fst).Nodup) :
    choose ρ.val i (List.replicate n 0) = some (ρ.pick W i) := by
  have : ∀ {n k : Nat}, k < n → nth (List.replicate n 0) k = some 0 := by
    intro n
    induction n with
    | zero => exact fun h => nomatch h
    | succ n ih => intro k h; cases k with
      | zero => rfl
      | succ k => exact ih (Nat.lt_of_succ_lt_succ h)
  exact choose_eq_some_iff.mpr ⟨rfl, this (ρ.pick_lt hW hi)⟩

/-- An unknown bit of the world has a value under every assignment. -/
theorem sem_hole {i : ID} (hi : (i, 2) ∈ W) (hW : (W.map Prod.fst).Nodup) :
    Bool.L.sem ρ.val (.hole i) = .value (Nat.beq (ρ.pick W i) 1) := by
  have := ρ.pick_lt hW hi
  show Sem.ofOption (Bool.L.decode (.app (ρ.pick W i) [])) = _
  match h : ρ.pick W i with
  | 0 | 1 => rfl
  | k + 2 => rw [h] at this; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ this)) (Nat.not_lt_zero _)

include hW

theorem sem_choice {i : ID} {n : Nat} (hi : (i, n) ∈ W) (alts : Nat → Bool.L) :
    Bool.L.sem ρ.val (.choice i (List.replicate n 0) alts) = Bool.L.sem ρ.val (alts (ρ.pick W i)) := by
  simp only [Bool.L.sem, choose_total ρ hi hW]

omit hW in
theorem sem_guard (g : ID) (c : Constraint) (x t f : Bool.L) :
    cond (Bool.L.sem ρ.val (.guard g c x)) (Bool.L.sem ρ.val t) (Bool.L.sem ρ.val f) =
      c.gate ρ.val (cond (Bool.L.sem ρ.val x) (Bool.L.sem ρ.val t) (Bool.L.sem ρ.val f)) := by
  cases c with
  | atom => rfl
  | bind bs => simp only [Bool.L.sem, Constraint.gate_bind]; split <;> rfl

theorem sem_testG {t f : Bool.L} {k : Bool.L → Bool.L} (h₀ : Bool.L.sem ρ.val (k .false) = Bool.L.sem ρ.val f)
    (h₁ : Bool.L.sem ρ.val (k .true) = Bool.L.sem ρ.val t) {x : Bool.L} (hx : Within W x) :
    Bool.L.sem ρ.val (test.G t f k x) = cond (Bool.L.sem ρ.val x) (Bool.L.sem ρ.val t) (Bool.L.sem ρ.val f) := by
  induction hx with
  | false | true | fail | cut => rfl
  | @choice i n alts hi _ ih =>
    exact (sem_choice hW ρ hi _).trans ((ih _ (ρ.pick_lt hW hi)).trans (by rw [sem_choice hW ρ hi]))
  | @hole i hi =>
    refine (sem_choice hW ρ (n := 2) hi _).trans ?_
    rw [sem_hole ρ hi hW]
    have := ρ.pick_lt hW hi
    match h : ρ.pick W i with
    | 0 => exact h₀
    | 1 => exact h₁
    | k + 2 => rw [h] at this; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ this)) (Nat.not_lt_zero _)
  | @guard g c x _ _ ih =>
    rw [sem_guard ρ]
    exact congrArg (c.gate ρ.val) ih

/-- **One unit of fuel is enough for a match on a bit.** -/
theorem sem_test (t f : Bool.L) (n : Nat) {x : Bool.L} (hx : Within W x) :
    Bool.L.sem ρ.val (REP31.test t f (n + 1) x) = cond (Bool.L.sem ρ.val x) (Bool.L.sem ρ.val t) (Bool.L.sem ρ.val f) := by
  have ends : ∀ n, Bool.L.sem ρ.val (REP31.test t f n .false) = Bool.L.sem ρ.val f ∧
      Bool.L.sem ρ.val (REP31.test t f n .true) = Bool.L.sem ρ.val t := fun n => by cases n <;> exact ⟨rfl, rfl⟩
  exact sem_testG hW ρ (ends n).1 (ends n).2 hx

theorem sem_ensure (b x : Bool.L) (n : Nat) (hb : Within W b) :
    Bool.L.sem ρ.val (ensure.L (n + 1) b x) = cond (Bool.L.sem ρ.val b) (Bool.L.sem ρ.val x) .fail := by
  rw [ensure_eq]; exact sem_test hW ρ x .fail n hb

/-- **`=:=` compares two bits.** -/
theorem sem_unify {a b : Bool.L} (ha : Within W a) (hb : Within W b) (s : Supply) :
    Bool.L.sem ρ.val (unify s a b) = cond (Bool.L.sem ρ.val a) (cond (Bool.L.sem ρ.val b) (.value true) .fail)
      (cond (Bool.L.sem ρ.val b) .fail (.value true)) := by
  have one : ∀ (i : ID) (d : Decision), Bool.L.sem ρ.val (unify.done s.id [(i, d)]) =
      if d.holds ρ.val i = true then .value true else .fail := fun i d => by
    show (Constraint.bind [(i, d)]).gate ρ.val (.value true) = _
    rw [Constraint.gate_bind]
    have : (Constraint.bind [(i, d)]).holds ρ.val = d.holds ρ.val i := Bool.and_true _
    rw [this]
  have low : ∀ {i : ID}, (i, 2) ∈ W → ρ.pick W i = 0 ∨ ρ.pick W i = 1 := fun hi => by
    have := ρ.pick_lt hW hi
    match h : ρ.pick W _, this with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr rfl
  have test' : ∀ {i : ID} {c : Nat}, Bool.L.sem ρ.val (unify.done s.id [(i, .ctor c 0)]) =
      if ρ.pick W i = c then .value true else .fail := fun {i c} => by
    rw [one]
    by_cases h : ρ.pick W i = c
    · rw [ite_eq_left ((ρ.holds_iff i c).mpr h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h ((ρ.holds_iff i c).mp h'), ite_eq_right h]
  have step : ∀ {γ : Type} (c : Constraint) (g : ID) (x : Bool.L) (F : Bool.L → Bool.L) (t f : Sem Bool) (_ : γ),
      Bool.L.sem ρ.val (F x) = cond (Bool.L.sem ρ.val x) t f →
      Bool.L.sem ρ.val (.guard g c (F x)) = cond (Bool.L.sem ρ.val (.guard g c x)) t f := by
    intro _ c g x F t f _ h
    simp only [Bool.L.sem]
    rw [h]
    cases c with
    | atom => rfl
    | bind bs => simp only [Constraint.gate_bind]; split <;> rfl
  have const₀ : Bool.L.sem ρ.val (Bool.L.unifyConst 0 b [] (unify.done s.id)) =
      cond (Bool.L.sem ρ.val b) .fail (.value true) := by
    induction hb with
    | false | true | fail | cut => rfl
    | choice hi _ ih => exact (sem_choice hW ρ hi _).trans ((ih _ (ρ.pick_lt hW hi)).trans (by rw [sem_choice hW ρ hi]))
    | hole hi =>
      refine test'.trans ?_
      rw [sem_hole ρ hi hW]
      rcases low hi with h | h <;> rw [h] <;> rfl
    | @guard g c x _ _ ih => exact step c g x (Bool.L.unifyConst 0 · [] (unify.done s.id)) _ _ () ih
  have const₁ : Bool.L.sem ρ.val (Bool.L.unifyConst 1 b [] (unify.done s.id)) =
      cond (Bool.L.sem ρ.val b) (.value true) .fail := by
    clear const₀
    induction hb with
    | false | true | fail | cut => rfl
    | choice hi _ ih => exact (sem_choice hW ρ hi _).trans ((ih _ (ρ.pick_lt hW hi)).trans (by rw [sem_choice hW ρ hi]))
    | hole hi =>
      refine test'.trans ?_
      rw [sem_hole ρ hi hW]
      rcases low hi with h | h <;> rw [h] <;> rfl
    | @guard g c x _ _ ih => exact step c g x (Bool.L.unifyConst 1 · [] (unify.done s.id)) _ _ () ih
  show Bool.L.sem ρ.val (Bool.L.unifyK a b [] (unify.done s.id)) = _
  induction ha with
  | false => exact const₀
  | true => exact const₁
  | fail | cut => rfl
  | choice hi _ ih => exact (sem_choice hW ρ hi _).trans ((ih _ (ρ.pick_lt hW hi)).trans (by rw [sem_choice hW ρ hi]))
  | @guard g c x _ _ ih => exact step c g x (Bool.L.unifyK · b [] (unify.done s.id)) _ _ () ih
  | @hole i hi =>
    show Bool.L.sem ρ.val (Bool.L.bindK i b [] (unify.done s.id)) = _
    have go : ∀ {u : Bool}, ρ.pick W i = u.toNat → Bool.L.sem ρ.val (Bool.L.bindK i b [] (unify.done s.id)) =
        cond (Bool.L.sem ρ.val b) (if u = true then .value true else .fail) (if u = true then .fail else .value true) := by
      intro u hu
      clear const₀ const₁
      induction hb with
      | false => refine test'.trans ?_; rw [hu]; cases u <;> rfl
      | true => refine test'.trans ?_; rw [hu]; cases u <;> rfl
      | fail | cut => rfl
      | choice hj _ ih => exact (sem_choice hW ρ hj _).trans ((ih _ (ρ.pick_lt hW hj)).trans (by rw [sem_choice hW ρ hj]))
      | @guard g c x _ _ ih => exact step c g x (Bool.L.bindK i · [] (unify.done s.id)) _ _ () ih
      | @hole j hj =>
        rw [sem_hole ρ hj hW]
        simp only [Bool.L.bindK]
        split
        · rename_i e
          subst e
          rw [hu]; cases u <;> rfl
        · rw [one]
          by_cases e : ρ.pick W i = ρ.pick W j
          · rw [ite_eq_left ((pick_eq_iff ρ i j).mpr e), ← e, hu]; cases u <;> rfl
          · rw [ite_eq_right fun h => e ((pick_eq_iff ρ i j).mp h)]
            rw [hu] at e
            rcases low hj with h | h <;> rw [h] at e ⊢ <;> cases u <;> first | rfl | exact absurd rfl e
    rw [sem_hole ρ hi hW]
    rcases low hi with h | h
    · rw [go (u := false) h, h]; rfl
    · rw [go (u := true) h, h]; rfl

/-- **The translation means what the source says**, for an assignment to a world that holds the draws, with one unit of fuel
or more. -/
theorem lift_sem {ι : Names} (n : Nat) {Γ : Nat} (p : Src Γ) : (∀ e ∈ world ι p, e ∈ W) → ∀ {env : Fin Γ → Bool.L}
    {env' : Fin Γ → Option Bool}, (∀ x, Within W (env x)) → (∀ x, Bool.L.sem ρ.val (env x) = res (env' x)) →
    Bool.L.sem ρ.val (p.lift ι (n + 1) env) = res (p.eval (fun k => ρ.pick W (ι.id k)) env') := by
  have left : ∀ {l l' : List (Nat × Nat)}, (∀ e ∈ worldOf ι (l ++ l'), e ∈ W) → ∀ e ∈ worldOf ι l, e ∈ W :=
    fun h e he => h e (by rw [worldOf_append]; exact List.mem_append_left _ he)
  have right : ∀ {l l' : List (Nat × Nat)}, (∀ e ∈ worldOf ι (l ++ l'), e ∈ W) → ∀ e ∈ worldOf ι l', e ∈ W :=
    fun h e he => h e (by rw [worldOf_append]; exact List.mem_append_right _ he)
  have lits : ∀ b, Bool.L.sem ρ.val (.ofBool b) = .value b := fun b => by cases b <;> rfl
  induction p with
  | lit b => exact fun _ _ _ _ _ => lits b
  | var x => exact fun _ _ _ _ h => h x
  | free k => exact fun hp _ _ _ _ => sem_hole ρ (hp _ (List.mem_singleton_self _)) hW
  | pick k b bs =>
    intro hp _ _ _ _
    refine (sem_choice hW ρ (n := (b :: bs).length) (hp _ (List.mem_singleton_self _)) _).trans ?_
    show _ = res (nth (b :: bs) _)
    cases nth (b :: bs) (ρ.pick W (ι.id k)) with
    | none => rfl
    | some b => exact lits b
  | or k a b iha ihb =>
    intro hp env env' h h'
    have hi : (ι.id k, 2) ∈ W := left hp _ (List.mem_singleton_self _)
    refine (sem_choice hW ρ (n := 2) hi _).trans ?_
    simp only [eval]
    have := ρ.pick_lt hW hi
    match hk : ρ.pick W (ι.id k) with
    | 0 => exact iha (left (right hp)) h h'
    | 1 => exact ihb (right (right hp)) h h'
    | q + 2 => rw [hk] at this; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ this)) (Nat.not_lt_zero _)
  | bind e body ihe ihb =>
    intro hp env env' h h'
    exact ihb (right hp) (push_all (lift_within (n + 1) e (left hp) h) h) fun
      | ⟨0, _⟩ => ihe (left hp) h h'
      | ⟨_ + 1, _⟩ => h' _
  | test e t f ihe iht ihf =>
    intro hp env env' h h'
    refine (sem_test hW ρ _ _ n (lift_within (n + 1) e (left hp) h)).trans ?_
    rw [ihe (left hp) h h', iht (left (right hp)) h h', ihf (right (right hp)) h h']
    simp only [eval]
    cases eval _ e env' with
    | none => rfl
    | some x => cases x <;> rfl
  | eq g a b iha ihb =>
    intro hp env env' h h'
    refine (sem_unify hW ρ (lift_within (n + 1) a (left hp) h) (lift_within (n + 1) b (right hp) h) _).trans ?_
    rw [iha (left hp) h h', ihb (right hp) h h']
    simp only [eval]
    cases eval _ a env' with
    | none => rfl
    | some x => cases eval _ b env' with
      | none => cases x <;> rfl
      | some y => cases x <;> cases y <;> rfl
  | post a b iha ihb =>
    intro hp env env' h h'
    refine (sem_ensure hW ρ _ _ n (lift_within (n + 1) a (left hp) h)).trans ?_
    rw [iha (left hp) h h', ihb (right hp) h h']
    simp only [eval]
    cases eval _ a env' with
    | none => rfl
    | some x => cases x <;> rfl

end Sem

/-! ## Freshness makes the draws independent -/

/-- The result depends only on the program's own labels. -/
theorem eval_congr {ρ ρ' : Nat → Nat} {Γ : Nat} (p : Src Γ) : (∀ k ∈ p.draws.map Prod.fst, ρ k = ρ' k) →
    ∀ env, p.eval ρ env = p.eval ρ' env := by
  have left : ∀ {l l' : List (Nat × Nat)}, (∀ k ∈ (l ++ l').map Prod.fst, ρ k = ρ' k) → ∀ k ∈ l.map Prod.fst, ρ k = ρ' k :=
    fun h k hk => h k (by rw [List.map_append]; exact List.mem_append_left _ hk)
  have right : ∀ {l l' : List (Nat × Nat)}, (∀ k ∈ (l ++ l').map Prod.fst, ρ k = ρ' k) → ∀ k ∈ l'.map Prod.fst, ρ k = ρ' k :=
    fun h k hk => h k (by rw [List.map_append]; exact List.mem_append_right _ hk)
  induction p with
  | lit | var => exact fun _ _ => rfl
  | free k => intro h _; simp only [eval]; rw [h k (List.mem_singleton_self _)]
  | pick k => intro h _; simp only [eval]; rw [h k (List.mem_singleton_self _)]
  | or k a b iha ihb =>
    intro h env
    simp only [eval]
    rw [left h k (List.mem_singleton_self _), iha (left (right h)), ihb (right (right h))]
  | bind e body ihe ihb => intro h env; simp only [eval]; rw [ihe (left h), ihb (right h)]
  | test e t f ihe iht ihf =>
    intro h env; simp only [eval]; rw [ihe (left h), iht (left (right h)), ihf (right (right h))]
  | eq g a b iha ihb => intro h env; simp only [eval]; rw [iha (left h), ihb (right h)]
  | post a b iha ihb => intro h env; simp only [eval]; rw [iha (left h), ihb (right h)]

theorem all_cons_map {ε : Type} {i : ID} {n : Nat} {W : World} (F : Total ((i, n) :: W) → ε) :
    (all ((i, n) :: W)).map F = (List.finRange n).flatMap fun q => (all W).map fun ρ => F (q, ρ) := by
  show List.map F (List.flatMap _ _) = _
  rw [List.map_flatMap]
  exact congrArg (fun f => List.flatMap f _) (funext fun q => List.map_map)

/-- The assignments of a world, as functions on labels. -/
def look (ι : Names) (l : List (Nat × Nat)) : List (Nat → Nat) := (all (worldOf ι l)).map fun ρ k => ρ.pick _ (ι.id k)

/-- **Two parts without a common label are assigned independently.** `G` reads the first part and `H x` the second. -/
theorem look_append {γ δ : Type} (ι : Names) (G : (Nat → Nat) → γ) (H : γ → (Nat → Nat) → δ) {l l' : List (Nat × Nat)}
    (hn : ((l ++ l').map Prod.fst).Nodup)
    (hG : ∀ ρ ρ' : Nat → Nat, (∀ k ∈ l.map Prod.fst, ρ k = ρ' k) → G ρ = G ρ')
    (hH : ∀ x, ∀ ρ ρ' : Nat → Nat, (∀ k ∈ l'.map Prod.fst, ρ k = ρ' k) → H x ρ = H x ρ') :
    (look ι (l ++ l')).map (fun ρ => H (G ρ) ρ) = ((look ι l).map G).flatMap fun x => (look ι l').map (H x) := by
  have key : ∀ {ε : Type} (l : List (Nat × Nat)) (F : (Nat → Nat) → ε), (look ι (l ++ l')).map F =
      (look ι l).flatMap fun ρ => (look ι l').map fun ρ' => F fun k => if k ∈ l.map Prod.fst then ρ k else ρ' k := by
    intro ε l
    induction l with
    | nil =>
      intro F
      show _ = [_].flatMap _
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    | cons d l ih =>
      intro F
      have cons : ∀ {ε : Type} (m : List (Nat × Nat)) (F : (Nat → Nat) → ε), (look ι (d :: m)).map F =
          (List.finRange d.2).flatMap fun q => (look ι m).map fun ρ => F fun k => if k = d.1 then q.val else ρ k := by
        intro ε m F
        refine List.map_map.trans ((all_cons_map (i := ι.id d.1) (W := worldOf ι m) _).trans ?_)
        refine congrArg (fun f => List.flatMap f _) (funext fun q => Eq.trans ?_ List.map_map.symm)
        refine List.map_congr_left fun ρ _ => congrArg F (funext fun k => ?_)
        show (if ι.id k = ι.id d.1 then _ else _) = _
        by_cases h : k = d.1
        · rw [ite_eq_left h, ite_eq_left (congrArg ι.id h)]
        · rw [ite_eq_right h, ite_eq_right fun e => h (ι.id_inj e)]; rfl
      rw [List.cons_append, cons]
      have : look ι (d :: l) = (look ι (d :: l)).map id := (List.map_id _).symm
      rw [this, cons, List.flatMap_assoc]
      refine congrArg (fun f => List.flatMap f _) (funext fun q => ?_)
      rw [ih, List.flatMap_map]
      refine congrArg (fun f => List.flatMap f _) (funext fun ρ => List.map_congr_left fun ρ' _ => ?_)
      refine congrArg F (funext fun k => ?_)
      by_cases h : k = d.1
      · subst h
        rw [ite_eq_left rfl]
        exact ((ite_eq_left (List.mem_cons_self (l := l.map Prod.fst))).trans (ite_eq_left rfl)).symm
      · rw [ite_eq_right h]
        by_cases h' : k ∈ l.map Prod.fst
        · refine (ite_eq_left h').trans (Eq.symm ?_)
          exact (ite_eq_left (List.mem_cons_of_mem d.1 h')).trans (ite_eq_right h)
        · refine (ite_eq_right h').trans (Eq.symm ?_)
          exact ite_eq_right fun h'' => (List.mem_cons.mp h'').elim h h'
  rw [key, List.flatMap_map]
  refine congrArg (fun f => List.flatMap f _) (funext fun ρ => List.map_congr_left fun ρ' _ => ?_)
  rw [List.map_append, List.nodup_append] at hn
  rw [hG _ ρ fun k hk => ite_eq_left hk]
  exact hH _ _ _ fun k hk => ite_eq_right fun h => hn.2.2 k h k hk rfl

theorem look_one (ι : Names) (k m : Nat) : (look ι [(k, m)]).map (fun ρ => ρ k) = below m := by
  refine List.map_map.trans ((all_cons_map (i := ι.id k) (W := []) _).trans ?_)
  show (List.finRange m).flatMap (fun q => [(if ι.id k = ι.id k then q.val else 0)]) = below m
  have : ∀ l : List (Fin m), l.flatMap (fun q => [(if ι.id k = ι.id k then q.val else 0)]) = l.map Fin.val := fun l => by
    induction l with
    | nil => rfl
    | cons q l ih => rw [List.flatMap_cons, ih, List.map_cons]; exact congrArg (· :: _) (ite_eq_left rfl)
  exact this _

theorem below_succ (n : Nat) : below (n + 1) = 0 :: (below n).map (· + 1) := by
  unfold below
  rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]; rfl

theorem below_nth : ∀ bs : List Bool, (below bs.length).map (nth bs) = bs.map some
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, below_succ, List.map_cons, List.map_map, List.map_cons, ← below_nth bs]; rfl

/-- **Fresh labels make the draws independent**: the assignments of the program's world give exactly the results that the
source lists, in the same order. -/
theorem outcomes_eq (ι : Names) {Γ : Nat} (p : Src Γ) : Fresh p → ∀ env,
    p.outcomes env = (look ι p.draws).map fun ρ => p.eval ρ env := by
  have parts : ∀ {l l' : List (Nat × Nat)}, ((l ++ l').map Prod.fst).Nodup →
      (l.map Prod.fst).Nodup ∧ (l'.map Prod.fst).Nodup := fun h => by
    rw [List.map_append, List.nodup_append] at h; exact ⟨h.1, h.2.1⟩
  induction p with
  | lit | var => exact fun _ _ => rfl
  | free k =>
    intro _ env
    have := congrArg (List.map fun q => some (Nat.beq q 1)) (look_one ι k 2)
    rw [List.map_map] at this
    exact this.symm
  | pick k b bs =>
    intro _ env
    have := congrArg (List.map (nth (b :: bs))) (look_one ι k (b :: bs).length)
    rw [List.map_map, below_nth] at this
    exact this.symm
  | or k a b iha ihb =>
    intro h env
    have h' := (parts h).2
    refine Eq.symm ((look_append ι (fun ρ => ρ k)
      (fun q ρ => bif Nat.beq q 0 then a.eval ρ env else b.eval ρ env) h
      (fun ρ ρ' e => e k (List.mem_singleton_self _)) fun q ρ ρ' e => ?_).trans ?_)
    · rw [eval_congr a fun k hk => e k (by rw [List.map_append]; exact List.mem_append_left _ hk),
        eval_congr b fun k hk => e k (by rw [List.map_append]; exact List.mem_append_right _ hk)]
    · rw [look_one]
      show [0, 1].flatMap _ = [true, false].flatMap _
      have both : ∀ q, (look ι (a.draws ++ b.draws)).map (fun ρ => bif Nat.beq q 0 then a.eval ρ env else b.eval ρ env) =
          (a.outcomes env).flatMap fun x => (b.outcomes env).map fun y => bif Nat.beq q 0 then x else y := fun q => by
        rw [iha (parts h').1, ihb (parts h').2]
        refine (look_append ι (fun ρ => a.eval ρ env) (fun x ρ => bif Nat.beq q 0 then x else b.eval ρ env) h'
          (fun _ _ e => eval_congr a e env) fun _ _ _ e => by rw [eval_congr b e env]).trans ?_
        exact congrArg (fun f => List.flatMap f _) (funext fun x => by rw [List.map_map]; rfl)
      rw [List.flatMap_cons, List.flatMap_cons, both, both]; rfl
  | bind e body ihe ihb =>
    intro h env
    refine Eq.symm ((look_append ι (fun ρ => e.eval ρ env) (fun x ρ => body.eval ρ (push x env)) h
      (fun _ _ e' => eval_congr e e' env) fun _ _ _ e' => eval_congr body e' _).trans ?_)
    rw [← ihe (parts h).1]
    exact congrArg (fun f => List.flatMap f _) (funext fun x => (ihb (parts h).2 _).symm)
  | test e t f ihe iht ihf =>
    intro h env
    have h' := (parts h).2
    refine Eq.symm ((look_append ι (fun ρ => e.eval ρ env) (fun x ρ => match x with
      | some true => t.eval ρ env
      | some false => f.eval ρ env
      | none => none) h (fun _ _ e' => eval_congr e e' env) fun x ρ ρ' e' => ?_).trans ?_)
    · rw [eval_congr t fun k hk => e' k (by rw [List.map_append]; exact List.mem_append_left _ hk),
        eval_congr f fun k hk => e' k (by rw [List.map_append]; exact List.mem_append_right _ hk)]
    · rw [← ihe (parts h).1]
      refine congrArg (fun g => List.flatMap g _) (funext fun x => ?_)
      rw [iht (parts h').1, ihf (parts h').2]
      refine (look_append ι (fun ρ => t.eval ρ env) (fun y ρ => match x with
        | some true => y
        | some false => f.eval ρ env
        | none => none) h' (fun _ _ e' => eval_congr t e' env) fun _ _ _ e' => by rw [eval_congr f e' env]).trans ?_
      exact congrArg (fun g => List.flatMap g _) (funext fun y => by rw [List.map_map]; rfl)
  | eq g a b iha ihb =>
    intro h env
    refine Eq.symm ((look_append ι (fun ρ => a.eval ρ env) (fun x ρ => match x, b.eval ρ env with
      | some x, some y => bif x == y then some true else none
      | _, _ => none) h (fun _ _ e' => eval_congr a e' env) fun _ _ _ e' => by rw [eval_congr b e' env]).trans ?_)
    rw [← iha (parts h).1]
    refine congrArg (fun g => List.flatMap g _) (funext fun x => ?_)
    rw [ihb (parts h).2, List.map_map]; rfl
  | post a b iha ihb =>
    intro h env
    refine Eq.symm ((look_append ι (fun ρ => a.eval ρ env) (fun x ρ => match x with
      | some true => b.eval ρ env
      | _ => none) h (fun _ _ e' => eval_congr a e' env) fun _ _ _ e' => by rw [eval_congr b e' env]).trans ?_)
    rw [← iha (parts h).1]
    refine congrArg (fun g => List.flatMap g _) (funext fun x => ?_)
    rw [ihb (parts h).2, List.map_map]; rfl

/-! ## The count of the source -/

/-- **The assignments under which the translation means `v` are the ways in which the source gives `v`.** -/
theorem ways_eq (ι : Names) {p : Src 0} (h : Fresh p) (n : Nat) (v : Bool) :
    ways p v = valued (world ι p) (p.lift ι (n + 1) nobody) v := by
  unfold ways valued
  rw [outcomes_eq ι p h, look, List.map_map, List.countP_map]
  refine List.countP_congr fun (ρ : Total (world ι p)) _ => ?_
  have hs : Bool.L.sem ρ.val (p.lift ι (n + 1) nobody) = res (p.eval (fun k => ρ.pick (world ι p) (ι.id k)) nobody) :=
    lift_sem (world_nodup h) ρ n p (fun _ he => he) (fun x => nomatch x) fun x => nomatch x
  refine decide_eq_true_iff.trans (Iff.trans ?_ decide_eq_true_iff.symm)
  exact Sem.ofOption_eq_value_iff.symm.trans (Eq.to_iff (congrArg (· = Sem.value v) hs.symm))

/-- **The count of the source by the runtime's search.** Fresh labels, a result that is read, one unit of fuel, and a node
budget that sufficed: the shares of the answers with the value `v` add up to the number of ways in which the source gives
`v`. Unread draws, equalities and fixed bits are counted. -/
theorem count_ways {p : Src 0} (hF : Fresh p) (hS : p.settled = true) {n budget : Nat}
    (hq : (searchAt p.run (n + 1) budget).flags.budgetCut = false) (v : Bool) :
    ways p v = shares (world .top p) (occurrences bit v (searchAt p.run (n + 1) budget).answers) :=
  (ways_eq .top hF n v).trans
    (count_at (world_nodup hF) (world_roots p) (world_pos p) p (fun _ he => he) (run_reads hS _ _) hq v)

end Src

end Cleap.REP31
