import Cleap.Bridge.REP37Runtime
import Cleap.Bridge.REP31Source

/-!
# Cleap.Bridge.REP37Source: a small language with unknowns of `none | two (a b : Bool)` (step REP37)

doc/TASK-LEAN-AFTER-654.md, "REP37"; doc/DESIGN.md D23, D24, Q22. A program declares its unknowns first, each a bit or a `Two`.
Its body matches on them, compares them and has `let`, tests, `=:=` and `&>` on bits.

* **The source's assignments** (`Inputs.all`) give each unknown one value of its type: two for a bit, five for a `Two`. They mention
  no ID and no search. `Src.eval` is the meaning, and `Src.ways p v` the number of assignments that give `v`.
* `Src.lift` is the translation. A match on a `Two` asks for the choice with the arities `[0, 2]`. In the second branch the two
  bits are the unknowns below it; in the first branch they can't be written.
* **`lift_sem`**: under any coherent valuation the translation means what the source says for the values at the places of the
  unknowns. What the valuation says of the bits of a `none` doesn't matter.
* **`count_ways`**: the shares of the answers `v` add up to `ways p v`. What is left as a premise: the result isn't an unread
  unknown (`settled`, computed), and the node budget sufficed.
-/

namespace Cleap.REP37

open KicsLean Cleap.REP24 Cleap.REP28
open Cleap.REP31 (Names push push_all nobody test Settled bit)

/-! ## Values of the source -/

/-- One constructor without arguments, and one with two bits. -/
inductive Two
  | none
  | two (a b : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- The type of an unknown. -/
inductive Kind
  | bit
  | two

/-- Its values. -/
abbrev Kind.Val : Kind → Type
  | .bit => Bool
  | .two => Two

/-- **All of them**, each once: two bits, and five values of `Two`. -/
def Kind.values : (κ : Kind) → List κ.Val
  | .bit => [false, true]
  | .two => [.none, .two false false, .two false true, .two true false, .two true true]

theorem Kind.values_all : ∀ (κ : Kind) (v : κ.Val), v ∈ κ.values
  | .bit, false | .bit, true => by decide
  | .two, .none | .two, .two false false | .two, .two false true | .two, .two true false | .two, .two true true => by decide

theorem Kind.values_nodup : ∀ κ : Kind, κ.values.Nodup
  | .bit | .two => by unfold Kind.values; decide

/-- The numbers of bits of its constructors. -/
def Kind.ars : Kind → List Nat
  | .bit => [0, 0]
  | .two => [0, 2]

def codeBit : Bool → GTerm
  | false => bitT 0
  | true => bitT 1

/-- A value as the library writes it. -/
def Kind.code : {κ : Kind} → κ.Val → GTerm
  | .bit, b => codeBit b
  | .two, .none => .app 0 []
  | .two, .two a b => .app 1 [codeBit a, codeBit b]

/-- The values of the choice in the world are those of the source type, in the same order. -/
theorem Kind.values_code : ∀ κ : Kind, vals κ.ars = κ.values.map Kind.code
  | .bit | .two => rfl

/-! ## Bits that aren't there -/

/-- **Dropping the bits that `none` doesn't have**, from a record with a tag and two bits. -/
def restrict : Bool × Bool × Bool → Two
  | (false, _, _) => .none
  | (true, a, b) => .two a b

/-- A record for each value. The bits of `none` have to be made up. -/
def pad : Two → Bool × Bool × Bool
  | .none => (false, false, false)
  | .two a b => (true, a, b)

theorem restrict_pad : ∀ v, restrict (pad v) = v
  | .none | .two _ _ => rfl

/-- The eight records. -/
def records : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun t => [false, true].flatMap fun a => [false, true].map fun b => (t, a, b)

/-- **The restriction isn't uniform**: `none` has four records, each other value one. So no common factor turns a count of
records into a count of values. -/
theorem restrict_fibres : records.length = 8 ∧ Kind.two.values.length = 5 ∧
    (Kind.two.values.map fun v => records.countP fun r => decide (restrict r = v)) = [4, 1, 1, 1, 1] := by decide

/-! ## Assignments of the source -/

/-- A value for each unknown. -/
inductive Inputs : List Kind → Type
  | nil : Inputs []
  | cons {Δ : List Kind} {κ : Kind} (v : κ.Val) (ρ : Inputs Δ) : Inputs (κ :: Δ)

/-- An unknown of the type `κ` among those that a program declares. -/
inductive Var : List Kind → Kind → Type
  | here {Δ : List Kind} {κ : Kind} : Var (κ :: Δ) κ
  | there {Δ : List Kind} {κ κ' : Kind} : Var Δ κ → Var (κ' :: Δ) κ

def Inputs.get : {Δ : List Kind} → {κ : Kind} → Inputs Δ → Var Δ κ → κ.Val
  | _, _, .cons v _, .here => v
  | _, _, .cons _ ρ, .there x => get ρ x

/-- The value of an unknown `Two`. -/
def Inputs.two {Δ : List Kind} (ρ : Inputs Δ) (x : Var Δ .two) : Two := ρ.get x

/-- **The assignments of the source.** -/
def Inputs.all : (Δ : List Kind) → List (Inputs Δ)
  | [] => [.nil]
  | κ :: Δ => κ.values.flatMap fun v => (all Δ).map (.cons v)

theorem Inputs.mem_all : ∀ {Δ : List Kind} (ρ : Inputs Δ), ρ ∈ all Δ
  | [], .nil => List.mem_singleton_self _
  | κ :: _, .cons v ρ => List.mem_flatMap.mpr ⟨v, κ.values_all v, List.mem_map_of_mem (mem_all ρ)⟩

/-- None is listed twice, so the length of the list is the number of assignments. -/
theorem Inputs.all_nodup : ∀ Δ : List Kind, (all Δ).Nodup
  | [] => List.pairwise_singleton _ _
  | κ :: Δ => by
    refine List.pairwise_flatMap.mpr ⟨fun v _ => ?_, κ.values_nodup.imp fun h x hx y hy e => ?_⟩
    · exact List.pairwise_map.mpr ((all_nodup Δ).imp fun h e => h (Inputs.cons.inj e).2)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact h (Inputs.cons.inj e).1

/-! ## The language -/

/-- Bodies over the unknowns `Δ`, with `Γ` variables for bits in scope. -/
inductive Src (Δ : List Kind) : Nat → Type
  /-- `true` or `false`. -/
  | lit {Γ : Nat} (b : Bool) : Src Δ Γ
  | var {Γ : Nat} (x : Fin Γ) : Src Δ Γ
  /-- An unknown bit. -/
  | unknown {Γ : Nat} (x : Var Δ .bit) : Src Δ Γ
  /-- `let x := e; body`. The body's variable 0 is `x`. -/
  | bind {Γ : Nat} (e : Src Δ Γ) (body : Src Δ (Γ + 1)) : Src Δ Γ
  /-- `match e with | true => t | false => f`. -/
  | test {Γ : Nat} (e t f : Src Δ Γ) : Src Δ Γ
  /-- `a =:= b` for bits. The label names the guard. -/
  | eq {Γ : Nat} (g : Nat) (a b : Src Δ Γ) : Src Δ Γ
  /-- `a &> b`. -/
  | post {Γ : Nat} (a b : Src Δ Γ) : Src Δ Γ
  /-- `match x with | none => n | two a b => body`. The body's variables 0 and 1 are `a` and `b`. -/
  | cases {Γ : Nat} (x : Var Δ .two) (n : Src Δ Γ) (body : Src Δ (Γ + 2)) : Src Δ Γ
  /-- `x =:= y` for two unknowns of the type `Two`. -/
  | same {Γ : Nat} (g : Nat) (x y : Var Δ .two) : Src Δ Γ

namespace Src

/-- `=:=` on two results. -/
def agree : Option Bool → Option Bool → Option Bool
  | some x, some y => if x = y then some true else none
  | _, _ => none

/-- **The meaning**: a result, or none if a guard failed. -/
def eval {Δ : List Kind} (ρ : Inputs Δ) : {Γ : Nat} → Src Δ Γ → (Fin Γ → Option Bool) → Option Bool
  | _, lit b, _ => some b
  | _, var x, env => env x
  | _, unknown x, _ => some (ρ.get x)
  | _, bind e body, env => eval ρ body (push (eval ρ e env) env)
  | _, test e t f, env => match eval ρ e env with
    | some true => eval ρ t env
    | some false => eval ρ f env
    | none => none
  | _, eq _ a b, env => agree (eval ρ a env) (eval ρ b env)
  | _, post a b, env => match eval ρ a env with
    | some true => eval ρ b env
    | _ => none
  | _, cases x n body, env => match ρ.two x with
    | .none => eval ρ n env
    | .two a b => eval ρ body (push (some a) (push (some b) env))
  | _, same _ x y, _ => if ρ.two x = ρ.two y then some true else none

/-- **How many assignments give the result `v`.** -/
def ways {Δ : List Kind} (p : Src Δ 0) (v : Bool) : Nat := (Inputs.all Δ).countP fun ρ => decide (eval ρ p nobody = some v)

end Src

/-! ## The translation -/

/-- The place of an unknown, if the first one is at `k`. -/
def Var.place (ι : Names) : {Δ : List Kind} → {κ : Kind} → Var Δ κ → Nat → Supply
  | _, _, .here, k => ι.site k
  | _, _, .there x, k => x.place ι (k + 1)

/-- **The world of a program**: its unknowns. -/
def world (ι : Names) : Nat → List Kind → World
  | _, [] => []
  | k, κ :: Δ => (ι.site k, κ.ars) :: world ι (k + 1) Δ

/-- `x =:= y` for two unknowns that nobody has read. -/
def sameT (g : ID) (i j : ID) : Bool.L := if i = j then .true else .guard g (.bind [(i, .alias j)]) .true

/-- `match` on an unknown `Two`. As the generator's match, it needs one unit of fuel. -/
def casesT (n : Nat) (i : ID) (t₀ t₁ : Bool.L) : Bool.L := .choice i [0, 2] fun q => match n, q with
  | 0, 0 | 0, 1 => .cut
  | _ + 1, 0 => t₀
  | _ + 1, 1 => t₁
  | _, _ + 2 => .fail

namespace Src

/-- **The translation**, at fuel `n`. The unknowns have the labels `0, 1, …`. -/
def lift {Δ : List Kind} (ι : Names) (n : Nat) : {Γ : Nat} → Src Δ Γ → (Fin Γ → Bool.L) → Bool.L
  | _, lit b, _ => .ofBool b
  | _, var x, env => env x
  | _, unknown x, _ => .hole (.prog (x.place ι 0))
  | _, bind e body, env => lift ι n body (push (lift ι n e env) env)
  | _, test e t f, env => REP31.test (lift ι n t env) (lift ι n f env) n (lift ι n e env)
  | _, eq g a b, env => unify (ι.site g) (lift ι n a env) (lift ι n b env)
  | _, post a b, env => ensure.L n (lift ι n a env) (lift ι n b env)
  | _, cases x t body, env => casesT n (.prog (x.place ι 0)) (lift ι n t env)
      (lift ι n body (push (.hole (.arg 0 (.prog (x.place ι 0)))) (push (.hole (.arg 1 (.prog (x.place ι 0)))) env)))
  | _, same g x y, _ => sameT (ι.site g).id (.prog (x.place ι 0)) (.prog (y.place ι 0))

/-- The program that the runtime searches. -/
def run {Δ : List Kind} (p : Src Δ 0) : Program Bool.L := fun n s => p.lift (.at s) n nobody

end Src

/-! ## The world and the assignments -/

theorem world_keys (ι : Names) : ∀ (Δ : List Kind) (k : Nat), ∀ p ∈ (world ι k Δ).map Prod.fst, ∃ m, k ≤ m ∧ p = ι.site m
  | [], _, _, h => nomatch h
  | _ :: Δ, k, _, h => (List.mem_cons.mp h).elim (fun e => ⟨k, Nat.le_refl k, e⟩) fun h =>
      have ⟨m, hm, e⟩ := world_keys ι Δ (k + 1) _ h
      ⟨m, Nat.le_of_succ_le hm, e⟩

theorem world_nodup (ι : Names) : ∀ (Δ : List Kind) (k : Nat), ((world ι k Δ).map Prod.fst).Nodup
  | [], _ => List.Pairwise.nil
  | _ :: Δ, k => List.nodup_cons.mpr ⟨fun h => by
      obtain ⟨m, hm, e⟩ := world_keys ι Δ (k + 1) _ h
      exact Nat.lt_irrefl _ (ι.inj e ▸ hm), world_nodup ι Δ (k + 1)⟩

theorem world_values (ι : Names) : ∀ (Δ : List Kind) (k : Nat), ∀ e ∈ world ι k Δ, e.2 ≠ []
  | [], _, _, h => nomatch h
  | κ :: Δ, k, e, h => (List.mem_cons.mp h).elim (fun e' => by subst e'; cases κ <;> exact fun h => nomatch h)
      (world_values ι Δ (k + 1) e)

theorem Var.mem (ι : Names) : ∀ {Δ : List Kind} {κ : Kind} (x : Var Δ κ) (k : Nat), (x.place ι k, κ.ars) ∈ world ι k Δ
  | _, _, .here, _ => List.mem_cons_self
  | _, _, .there x, k => List.mem_cons_of_mem _ (x.mem ι (k + 1))

/-- The assignment of the world for one of the source. -/
def assign (ι : Names) : (k : Nat) → {Δ : List Kind} → Inputs Δ → Assign
  | _, [], _ => fun _ => bitT 0
  | k, _ :: _, .cons v ρ => set (ι.site k) (Kind.code v) (assign ι (k + 1) ρ)

/-- **The two have the same assignments**, in the same order. -/
theorem all_world (ι : Names) : ∀ (Δ : List Kind) (k : Nat), all (world ι k Δ) = (Inputs.all Δ).map (assign ι k)
  | [], _ => rfl
  | κ :: Δ, k => by
    show (vals κ.ars).flatMap _ = (κ.values.flatMap _).map _
    rw [κ.values_code, List.flatMap_map, List.map_flatMap, all_world ι Δ (k + 1)]
    exact congrArg (fun f => List.flatMap f _) (funext fun v => by rw [List.map_map, List.map_map]; rfl)

/-- A valuation gives the unknowns the values of an assignment. -/
def Gives (ι : Names) (k : Nat) {Δ : List Kind} (σ : Valuation) (ρ : Inputs Δ) : Prop :=
  ∀ {κ : Kind} (x : Var Δ κ), σ (.prog (x.place ι k)) = Kind.code (ρ.get x)

theorem assign_gives (ι : Names) : ∀ (k : Nat) {Δ : List Kind} (ρ : Inputs Δ), Gives ι k (val (assign ι k ρ)) ρ
  | k, _, .cons v ρ, _, .here => set_same (ι.site k) (Kind.code v) (assign ι (k + 1) ρ)
  | k, _ :: Δ, .cons _ ρ, _, .there x => by
    refine (set_other (fun e => ?_) _ _).trans (assign_gives ι (k + 1) ρ x)
    obtain ⟨m, hm, e'⟩ := world_keys ι Δ (k + 1) _ (key_mem (x.mem ι (k + 1)))
    exact Nat.lt_irrefl _ (ι.inj (e.symm.trans e') ▸ hm)

/-! ## The translation means what the source says -/

/-- A result as a ground term, before it is decoded. -/
def gres : Option Bool → Sem GTerm
  | some b => .value (codeBit b)
  | none => .fail

/-- The meaning of a match on a bit. A value that is no bit has no branch. -/
def gcond (s t f : Sem GTerm) : Sem GTerm := match s with
  | .value g => match Bool.L.decode g with
    | some true => t
    | some false => f
    | none => .fail
  | .fail => .fail
  | .cut => .cut

section Sem

variable (σ : Valuation)

theorem choose_bit (i : ID) : (choose σ i [0, 0] = some 0 ∧ Bool.L.decode (σ i) = some false) ∨
    (choose σ i [0, 0] = some 1 ∧ Bool.L.decode (σ i) = some true) ∨
    (choose σ i [0, 0] = none ∧ Bool.L.decode (σ i) = none) := by
  unfold choose
  cases σ i with
  | app k l => match k, l with
    | 0, [] => exact .inl ⟨rfl, rfl⟩
    | 1, [] => exact .inr (.inl ⟨rfl, rfl⟩)
    | 0, _ :: _ | 1, _ :: _ => exact .inr (.inr ⟨rfl, rfl⟩)
    | _ + 2, _ => exact .inr (.inr ⟨rfl, rfl⟩)

theorem gsem_choice {i : ID} {ars : List Nat} {alts : Nat → Bool.L} {k : Nat} (h : choose σ i ars = some k) :
    Bool.L.gsem σ (.choice i ars alts) = Bool.L.gsem σ (alts k) := by simp only [Bool.L.gsem, h]

theorem gsem_testG {t f : Bool.L} {k : Bool.L → Bool.L} (h₀ : Bool.L.gsem σ (k .false) = Bool.L.gsem σ f)
    (h₁ : Bool.L.gsem σ (k .true) = Bool.L.gsem σ t) (x : Bool.L) :
    Bool.L.gsem σ (test.G t f k x) = gcond (Bool.L.gsem σ x) (Bool.L.gsem σ t) (Bool.L.gsem σ f) := by
  induction x with
  | false | true | fail | cut => rfl
  | choice i ars alts ih =>
    show Bool.L.gsem σ (.choice i ars fun q => test.G t f k (alts q)) = _
    simp only [Bool.L.gsem]
    split
    · exact ih _
    · rfl
  | hole i =>
    show Bool.L.gsem σ (Bool.L.narrow i k) = gcond (.value (σ i)) _ _
    change Bool.L.gsem σ (.choice i [0, 0] _) = _
    unfold gcond
    rcases choose_bit σ i with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [gsem_choice σ h]; simp only [h']; exact h₀
    · rw [gsem_choice σ h]; simp only [h']; exact h₁
    · simp only [Bool.L.gsem, h, h']
  | guard g c x ih =>
    show c.gate σ (Bool.L.gsem σ (test.G t f k x)) = gcond (c.gate σ (Bool.L.gsem σ x)) _ _
    rw [ih]
    cases c with
    | atom => rfl
    | bind bs => simp only [Constraint.gate_bind]; split <;> rfl

/-- **A match on a bit**, with a unit of fuel, under every valuation. -/
theorem gsem_test (t f : Bool.L) (n : Nat) (x : Bool.L) :
    Bool.L.gsem σ (REP31.test t f (n + 1) x) = gcond (Bool.L.gsem σ x) (Bool.L.gsem σ t) (Bool.L.gsem σ f) := by
  have ends : ∀ n, Bool.L.gsem σ (REP31.test t f n .false) = Bool.L.gsem σ f ∧
      Bool.L.gsem σ (REP31.test t f n .true) = Bool.L.gsem σ t := fun n => by cases n <;> exact ⟨rfl, rfl⟩
  exact gsem_testG σ (ends n).1 (ends n).2 x

/-- A term that returns no unknown means a bit, or has no value. -/
theorem gsem_settled {t : Bool.L} (h : Settled t) : ∀ g, Bool.L.gsem σ t = .value g → g = bitT 0 ∨ g = bitT 1 := by
  induction h with
  | false => intro g e; cases e; exact .inl rfl
  | true => intro g e; cases e; exact .inr rfl
  | choice _ ih =>
    intro g e
    simp only [Bool.L.gsem] at e
    split at e
    · exact ih _ g e
    · cases e
  | fail | cut => intro _ e; cases e
  | @guard _ c x _ ih =>
    intro g e
    change c.gate σ (Bool.L.gsem σ x) = _ at e
    cases c with
    | atom => cases e
    | bind bs =>
      rw [Constraint.gate_bind] at e
      split at e
      · exact ih g e
      · cases e

theorem code_inj {x y : Bool} : codeBit x = codeBit y ↔ x = y := by
  constructor
  · intro e; cases x <;> cases y <;> first | rfl | exact nomatch (GTerm.app.inj e).1
  · exact fun e => e ▸ rfl

/-- **`=:=` on bits** that have results. -/
theorem gsem_unify (s : Supply) {a b : Bool.L} {x y : Option Bool} (ha : Bool.L.gsem σ a = gres x) (hb : Bool.L.gsem σ b = gres y) :
    Bool.L.gsem σ (unify s a b) = gres (Src.agree x y) := by
  have hs := gsem_settled σ (REP31.unify_settled s a b)
  have he := Bool.L.sem_eq_gsem σ (unify s a b)
  -- What the library's meaning says of the result decides it.
  have yes : Bool.L.sem σ (unify s a b) = .value true → Bool.L.gsem σ (unify s a b) = gres (some true) := fun h => by
    rw [he] at h
    cases hg : Bool.L.gsem σ (unify s a b) with
    | value g => rcases hs g hg with rfl | rfl <;> rw [hg] at h <;> first | rfl | cases h
    | fail | cut => rw [hg] at h; cases h
  have no : Bool.L.sem σ (unify s a b) = .fail → Bool.L.gsem σ (unify s a b) = gres none := fun h => by
    rw [he] at h
    cases hg : Bool.L.gsem σ (unify s a b) with
    | value g => rcases hs g hg with rfl | rfl <;> rw [hg] at h <;> cases h
    | fail => rfl
    | cut => rw [hg] at h; cases h
  have open_ : (x = none ∨ y = none) → Bool.L.sem σ (unify s a b) = .fail := fun h => by
    cases hr : Bool.L.sem σ (unify s a b) with
    | fail => rfl
    | cut =>
      rcases Bool.L.unify_cut s a b hr with e | e
      · rw [ha] at e; cases x <;> cases e
      · rw [hb] at e; cases y <;> cases e
    | value v => cases v with
      | false => exact (Bool.L.unify_ne_false s a b hr).elim
      | true =>
        obtain ⟨g, e₁, e₂⟩ := (Bool.L.unify_true_iff s a b).mp hr
        rcases h with rfl | rfl
        · rw [ha] at e₁; cases e₁
        · rw [hb] at e₂; cases e₂
  match x, y with
  | none, _ => exact no (open_ (.inl rfl))
  | some _, none => exact no (open_ (.inr rfl))
  | some x, some y =>
    have h := Bool.L.unify_values s a b ha hb
    show _ = gres (if x = y then some true else none)
    by_cases e : x = y
    · rw [ite_eq_left (code_inj.mpr e)] at h; rw [ite_eq_left e]; exact yes h
    · rw [ite_eq_right fun e' => e (code_inj.mp e')] at h; rw [ite_eq_right e]; exact no h

theorem code_two_inj : ∀ {v w : Two}, Kind.code (κ := .two) v = Kind.code (κ := .two) w ↔ v = w
  | .none, .none => ⟨fun _ => rfl, fun _ => rfl⟩
  | .none, .two _ _ => ⟨fun e => (nomatch (GTerm.app.inj e).1), fun e => (nomatch e)⟩
  | .two _ _, .none => ⟨fun e => (nomatch (GTerm.app.inj e).1), fun e => (nomatch e)⟩
  | .two a b, .two a' b' => ⟨fun e => by
      have e := (GTerm.app.inj e).2
      rw [code_inj.mp (List.cons.inj e).1, code_inj.mp (List.cons.inj (List.cons.inj e).2).1], fun e => e ▸ rfl⟩

/-- **`=:=` on two unknowns** compares their values, whatever their type. -/
theorem gsem_sameT (g i j : ID) : Bool.L.gsem σ (sameT g i j) = if σ i = σ j then .value (bitT 1) else .fail := by
  unfold sameT
  by_cases e : i = j
  · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
  · rw [ite_eq_right e]
    show (Constraint.bind [(i, .alias j)]).gate σ _ = _
    rw [Constraint.gate_bind]
    have : (Constraint.bind [(i, .alias j)]).holds σ = (Decision.alias j).holds σ i := Bool.and_true _
    rw [this]
    by_cases h : σ i = σ j
    · rw [ite_eq_left (Decision.holds_alias_iff.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right fun h' => h (Decision.holds_alias_iff.mp h'), ite_eq_right h]

/-- **The translation means what the source says**, with one unit of fuel or more, under every coherent valuation with those
values at the places of the unknowns. So the bits that a valuation gives to a `none` don't matter. -/
theorem lift_gsem {ι : Names} {Δ : List Kind} (hσ : Coherent σ) {ρ : Inputs Δ} (hρ : Gives ι 0 σ ρ) (n : Nat) {Γ : Nat}
    (p : Src Δ Γ) : ∀ {env : Fin Γ → Bool.L} {env' : Fin Γ → Option Bool}, (∀ x, Bool.L.gsem σ (env x) = gres (env' x)) →
    Bool.L.gsem σ (p.lift ι (n + 1) env) = gres (p.eval ρ env') := by
  have pushed : ∀ {Γ : Nat} {env : Fin Γ → Bool.L} {env' : Fin Γ → Option Bool} {t : Bool.L} {x : Option Bool},
      Bool.L.gsem σ t = gres x → (∀ x, Bool.L.gsem σ (env x) = gres (env' x)) →
      ∀ y, Bool.L.gsem σ (push t env y) = gres (push x env' y) := fun h h' y => match y with
    | ⟨0, _⟩ => h
    | ⟨_ + 1, _⟩ => h' _
  have hcond : ∀ (x : Option Bool) (t f : Sem GTerm), gcond (gres x) t f = match x with
      | some true => t
      | some false => f
      | none => .fail := fun x t f => match x with
    | none | some true | some false => rfl
  induction p with
  | lit b => exact fun _ => by cases b <;> rfl
  | var x => exact fun h => h x
  | unknown x => exact fun _ => congrArg Sem.value (hρ x)
  | bind e body ihe ihb => exact fun h => ihb (pushed (ihe h) h)
  | test e t f ihe iht ihf =>
    intro env env' h
    refine (gsem_test σ _ _ n _).trans ?_
    rw [ihe h, iht h, ihf h, hcond]
    simp only [Src.eval]
    cases Src.eval ρ e env' with
    | none => rfl
    | some x => cases x <;> rfl
  | eq g a b iha ihb =>
    intro env env' h
    exact gsem_unify σ _ (iha h) (ihb h)
  | post a b iha ihb =>
    intro env env' h
    show Bool.L.gsem σ (ensure.L _ _ _) = _
    rw [REP31.ensure_eq]
    refine (gsem_test σ _ _ n _).trans ?_
    rw [iha h, ihb h, hcond]
    simp only [Src.eval]
    cases Src.eval ρ a env' with
    | none => rfl
    | some x => cases x <;> rfl
  | cases x t body iht ihb =>
    intro env env' h
    have hx := hρ x
    change Bool.L.gsem σ (.choice _ [0, 2] _) = _
    simp only [Src.eval]
    cases hv : ρ.two x with
    | none =>
      have hx : σ (.prog (x.place ι 0)) = .app 0 [] := hx.trans (congrArg (Kind.code (κ := .two)) hv)
      have : choose σ (.prog (x.place ι 0)) [0, 2] = some 0 := by unfold choose; rw [hx]; rfl
      rw [gsem_choice σ this]; exact iht h
    | two a b =>
      have hx : σ (.prog (x.place ι 0)) = .app 1 [codeBit a, codeBit b] := hx.trans (congrArg (Kind.code (κ := .two)) hv)
      have : choose σ (.prog (x.place ι 0)) [0, 2] = some 1 := by unfold choose; rw [hx]; rfl
      rw [gsem_choice σ this]
      have arg : ∀ (t : Nat) (c : Bool), nth [codeBit a, codeBit b] t = some (codeBit c) →
          Bool.L.gsem σ (.hole (.arg t (.prog (x.place ι 0)))) = gres (some c) := fun t c hc => by
        have ht : t < (σ (.prog (x.place ι 0))).arity := by
          rw [hx]
          match t, hc with
          | 0, _ => exact Nat.succ_pos 1
          | 1, _ => exact Nat.lt_succ_self 1
        have h₁ := hσ (.prog (x.place ι 0)) t ht
        have h₂ : nth (σ (.prog (x.place ι 0))).args t = some (codeBit c) := by rw [hx]; exact hc
        rw [nth_get ht, h₁] at h₂
        exact congrArg Sem.value (Option.some.inj h₂)
      exact ihb (pushed (arg 0 a rfl) (pushed (arg 1 b rfl) h))
  | same g x y =>
    intro _ _ _
    refine (gsem_sameT σ _ _ _).trans ?_
    rw [hρ x, hρ y]
    simp only [Src.eval]
    change (if Kind.code (κ := .two) (ρ.two x) = Kind.code (κ := .two) (ρ.two y) then _ else _) = _
    by_cases e : ρ.two x = ρ.two y
    · rw [ite_eq_left (code_two_inj.mpr e), ite_eq_left e]; rfl
    · rw [ite_eq_right fun h => e (code_two_inj.mp h), ite_eq_right e]; rfl

theorem lift_sem {ι : Names} {Δ : List Kind} (hσ : Coherent σ) {ρ : Inputs Δ} (hρ : Gives ι 0 σ ρ) (n : Nat) (p : Src Δ 0) :
    Bool.L.sem σ (p.lift ι (n + 1) nobody) = .ofOption (p.eval ρ nobody) := by
  rw [Bool.L.sem_eq_gsem, lift_gsem σ hσ hρ n p fun x => nomatch x]
  cases p.eval ρ nobody with
  | none => rfl
  | some b => cases b <;> rfl

end Sem

/-- **The assignments of the world give the result `v` as often as those of the source.** -/
theorem ways_eq (ι : Names) {Δ : List Kind} (p : Src Δ 0) (n : Nat) (v : Bool) :
    p.ways v = valued (world ι 0 Δ) (p.lift ι (n + 1) nobody) v := by
  unfold Src.ways valued
  rw [all_world, List.countP_map]
  refine List.countP_congr fun ρ _ => ?_
  have h : Semantics.sem (val (assign ι 0 ρ)) (p.lift ι (n + 1) nobody) = Sem.ofOption (p.eval ρ nobody) :=
    lift_sem _ (val_coherent _) (assign_gives ι 0 ρ) n p
  simp only [Function.comp, decide_eq_true_eq]
  rw [h]
  cases p.eval ρ nobody with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some b => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-! ## The premises of the count -/

section Premises

variable {ι : Names} {Δ : List Kind}

theorem at_two (x : Var Δ .two) : At (world ι 0 Δ) (.prog (x.place ι 0)) [0, 2] := .root (x.mem ι 0)

theorem test_within {W : World} {t f : Bool.L} (ht : Within W t) (hf : Within W f) : ∀ (n : Nat) {x : Bool.L}, Within W x →
    Within W (REP31.test t f n x) := by
  have body : ∀ {k : Bool.L → Bool.L}, Within W (k .false) → Within W (k .true) → ∀ {x : Bool.L}, Within W x →
      Within W (test.G t f k x) := by
    intro k h₀ h₁ x hx
    induction hx with
    | false => exact hf
    | true => exact ht
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi =>
      exact .choice hi fun q a hq => match q, hq with
        | 0, _ => h₀
        | 1, _ => h₁
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut
  intro n
  induction n with
  | zero => exact body .cut .cut
  | succ n ih => exact body (ih .false) (ih .true)

theorem unify_within {W : World} {a b : Bool.L} (ha : Within W a) (hb : Within W b) (s : Supply) : Within W (unify s a b) := by
  have done : ∀ {bs : Binds}, Linked W bs → Within W (unify.done s.id bs) := fun {bs} h => by
    cases bs with
    | nil => exact .true
    | cons e bs => exact .guard (fun _ e' => by cases e'; exact linked_reverse h) .true
  have one : ∀ {e : ID × Decision}, Fine W e → Linked W [e] := fun h => linked_cons h (linked_nil W)
  have const : ∀ {c : Nat}, nth [0, 0] c = some 0 → Within W (Bool.L.unifyConst c b [] (unify.done s.id)) := fun {c} hc => by
    induction hb with
    | false | true => simp only [Bool.L.unifyConst]; split <;> first | exact .true | exact .fail
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact done (one (fine_ctor hi hc))
    | guard hc' _ ih => exact .guard hc' ih
    | cut => exact .cut
  show Within W (Bool.L.unifyK a b [] (unify.done s.id))
  induction ha with
  | false => exact const (c := 0) rfl
  | true => exact const (c := 1) rfl
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | @hole i hi =>
    show Within W (Bool.L.bindK i b [] (unify.done s.id))
    clear const
    induction hb with
    | false => exact done (one (fine_ctor hi (k := 0) rfl))
    | true => exact done (one (fine_ctor hi (k := 1) rfl))
    | choice hj _ ih => exact .choice hj ih
    | fail => exact .fail
    | hole hj => simp only [Bool.L.bindK]; split <;> first | exact .true | exact done (one (fine_alias hi hj))
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut
  | guard hc _ ih => exact .guard hc ih
  | cut => exact .cut

/-- **The translation stays within the world of its unknowns**, at every fuel. -/
theorem lift_within (n : Nat) {Γ : Nat} (p : Src Δ Γ) : ∀ {env : Fin Γ → Bool.L}, (∀ x, Within (world ι 0 Δ) (env x)) →
    Within (world ι 0 Δ) (p.lift ι n env) := by
  induction p with
  | lit b => exact fun _ => match b with
    | false => .false
    | true => .true
  | var x => exact fun h => h x
  | unknown x => exact fun _ => .hole (.root (x.mem ι 0))
  | bind e body ihe ihb => exact fun h => ihb (push_all (ihe h) h)
  | test e t f ihe iht ihf => exact fun h => test_within (iht h) (ihf h) n (ihe h)
  | eq g a b iha ihb => exact fun h => unify_within (iha h) (ihb h) _
  | post a b iha ihb =>
    intro env h
    show Within _ (ensure.L n _ _)
    rw [REP31.ensure_eq]
    exact test_within (ihb h) .fail n (iha h)
  | cases x t body iht ihb =>
    intro env h
    have hx := at_two (ι := ι) x
    refine .choice hx fun q a hq => ?_
    match n, q, hq with
    | 0, 0, _ | 0, 1, _ => exact .cut
    | _ + 1, 0, _ => exact iht h
    | _ + 1, 1, _ =>
      exact ihb (push_all (.hole (hx.child (k := 1) rfl (Nat.succ_pos 1)))
        (push_all (.hole (hx.child (k := 1) rfl (Nat.lt_succ_self 1))) h))
  | same g x y =>
    intro _ _
    show Within _ (sameT _ _ _)
    unfold sameT
    split
    · exact .true
    · exact .guard (fun _ e => by cases e; exact linked_cons (fine_alias (at_two x) (at_two y)) (linked_nil _)) .true

/-- **The link, for every program and fuel.** -/
theorem lift_linked (p : Src Δ 0) (n : Nat) : LinkedTree (world ι 0 Δ) (p.lift ι n nobody) :=
  linkedTree_of_within (world_nodup ι Δ 0) (lift_within n p fun x => nomatch x)

theorem incl_cons (S : Scope) (e : ID × Nat) : Scope.Incl S (e :: S) := fun _ h => List.mem_cons_of_mem _ h

/-- A match of good terms is good. The branches may use bits that are in scope there. -/
theorem test_good {t f : Bool.L} : ∀ (n : Nat) {S : Scope} {x : Bool.L}, Bool.L.Good S t → Bool.L.Good S f → Bool.L.Good S x →
    Bool.L.Good S (REP31.test t f n x) := by
  have body : ∀ {k : Bool.L → Bool.L} {S : Scope}, (∀ S', Scope.Incl S S' → Bool.L.Good S' (k .false)) →
      (∀ S', Scope.Incl S S' → Bool.L.Good S' (k .true)) → Bool.L.Good S t → Bool.L.Good S f → ∀ {x : Bool.L}, Bool.L.Good S x →
      Bool.L.Good S (test.G t f k x) := by
    intro k S h₀ h₁ ht hf x hx
    induction hx with
    | false => exact hf
    | true => exact ht
    | @choice S i _ _ hi _ ih =>
      refine .choice hi fun q a hq => ?_
      have up := incl_cons S (i, a)
      exact ih q a hq (fun S' h => h₀ S' (up.trans h)) (fun S' h => h₁ S' (up.trans h)) (ht.mono up) (hf.mono up)
    | fail => exact .fail
    | @hole S i hi =>
      refine .choice hi fun q a hq => ?_
      have up := incl_cons S (i, a)
      match q, hq with
      | 0, _ => exact h₀ _ up
      | 1, _ => exact h₁ _ up
    | guard hc _ ih => exact .guard hc (ih h₀ h₁ ht hf)
    | cut => exact .cut
  intro n
  induction n with
  | zero => exact fun ht hf hx => body (fun _ _ => .cut) (fun _ _ => .cut) ht hf hx
  | succ n ih =>
    exact fun ht hf hx => body (fun _ h => ih (ht.mono h) (hf.mono h) .false) (fun _ h => ih (ht.mono h) (hf.mono h) .true) ht hf hx

/-- **Goodness**: a bit below an unknown is used only where its constructor was taken. -/
theorem lift_good (n : Nat) {Γ : Nat} (p : Src Δ Γ) : ∀ {S : Scope} {env : Fin Γ → Bool.L}, (∀ x, Bool.L.Good S (env x)) →
    Bool.L.Good S (p.lift ι n env) := by
  induction p with
  | lit b => exact fun _ => match b with
    | false => .false
    | true => .true
  | var x => exact fun h => h x
  | unknown x => exact fun _ => .hole trivial
  | bind e body ihe ihb => exact fun h => ihb (push_all (ihe h) h)
  | test e t f ihe iht ihf => exact fun h => test_good n (iht h) (ihf h) (ihe h)
  | eq g a b iha ihb => exact fun h => Bool.L.unify_good _ (iha h) (ihb h)
  | post a b iha ihb =>
    intro S env h
    show Bool.L.Good S (ensure.L n _ _)
    rw [REP31.ensure_eq]
    exact test_good n (ihb h) .fail (iha h)
  | cases x t body iht ihb =>
    intro S env h
    refine .choice trivial fun q a hq => ?_
    have h' : ∀ y, Bool.L.Good ((.prog (x.place ι 0), a) :: S) (env y) := fun y =>
      (h y).mono (incl_cons _ _)
    match n, q, hq with
    | 0, 0, _ | 0, 1, _ => exact .cut
    | _ + 1, 0, _ => exact iht h'
    | _ + 1, 1, hq =>
      cases hq
      exact ihb (push_all (.hole ⟨trivial, 2, List.mem_cons_self, Nat.succ_pos 1⟩)
        (push_all (.hole ⟨trivial, 2, List.mem_cons_self, Nat.lt_succ_self 1⟩) h'))
  | same g x y =>
    -- The guard is the one that `=:=` posts for two unknown bits. Its type doesn't appear in it.
    intro S _ _
    have h := Bool.L.unify_good (ι.site g) (Γ := S) (a := .hole (.prog (x.place ι 0))) (b := .hole (.prog (y.place ι 0)))
      (.hole trivial) (.hole trivial)
    have e : unify (ι.site g) (Bool.L.hole (.prog (x.place ι 0))) (.hole (.prog (y.place ι 0))) =
        sameT (ι.site g).id (.prog (x.place ι 0)) (.prog (y.place ι 0)) := by
      show Bool.L.bindK _ (.hole _) [] _ = _
      simp only [Bool.L.bindK]
      unfold sameT
      split <;> rfl
    rw [e] at h; exact h

/-- Whether the result can't be an unread unknown, given the same for the variables. -/
def Src.settledIn : {Γ : Nat} → Src Δ Γ → (Fin Γ → Bool) → Bool
  | _, .lit _, _ | _, .eq .., _ | _, .same .., _ => true
  | _, .var x, env => env x
  | _, .unknown _, _ => false
  | _, .bind e body, env => settledIn body (push (settledIn e env) env)
  | _, .test _ t f, env => settledIn t env && settledIn f env
  | _, .post _ b, env => settledIn b env
  | _, .cases _ n body, env => settledIn n env && settledIn body (push false (push false env))

/-- **The source's reader check.** -/
def Src.settled (p : Src Δ 0) : Bool := p.settledIn nobody

theorem lift_settledIn (n : Nat) {Γ : Nat} (p : Src Δ Γ) : ∀ {env : Fin Γ → Bool.L} {s : Fin Γ → Bool},
    (∀ x, s x = true → Settled (env x)) → p.settledIn s = true → Settled (p.lift ι n env) := by
  have pushed : ∀ {Γ : Nat} {env : Fin Γ → Bool.L} {s : Fin Γ → Bool} {t : Bool.L} {b : Bool}, (b = true → Settled t) →
      (∀ x, s x = true → Settled (env x)) → ∀ x, push b s x = true → Settled (push t env x) := fun h h' x => match x with
    | ⟨0, _⟩ => h
    | ⟨_ + 1, _⟩ => h' _
  induction p with
  | lit b => exact fun _ _ => REP31.Src.ofBool_settled b
  | var x => exact fun h => h x
  | unknown x => exact fun _ h => nomatch h
  | bind e body ihe ihb => exact fun {env s} h hs => ihb (s := push (e.settledIn s) s) (pushed (ihe h) h) hs
  | test e t f ihe iht ihf =>
    intro env s h hs
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ ▸ (show (t.settledIn s && f.settledIn s) = true from hs)
    exact REP31.test_settled (iht h h₁) (ihf h h₂) n _
  | eq g a b => exact fun _ _ => REP31.unify_settled _ _ _
  | post a b _ ihb => exact fun h hs => REP31.ensure_settled (ihb h hs) n _
  | cases x t body iht ihb =>
    intro env s h hs
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ ▸ (show (t.settledIn s && body.settledIn _) = true from hs)
    have no : ∀ t, false = true → Settled (.hole t) := fun _ h => (nomatch h)
    refine .choice fun q => ?_
    match n, q with
    | 0, 0 | 0, 1 => exact .cut
    | _ + 1, 0 => exact iht h h₁
    | _ + 1, 1 => exact ihb (pushed (no _) (pushed (no _) h)) h₂
    | 0, _ + 2 | _ + 1, _ + 2 => exact .fail
  | same g x y =>
    intro _ _ _ _
    show Settled (sameT _ _ _)
    unfold sameT
    split
    · exact .true
    · exact .guard .true

end Premises

/-- **The count at any fuel**, in the world of the program's unknowns. -/
theorem count_at {Δ : List Kind} {p : Src Δ 0} (hS : p.settled = true) {n budget : Nat}
    (hq : (searchAt p.run n budget).flags.budgetCut = false) (v : Bool) :
    valued (world .top 0 Δ) (p.lift .top n nobody) v =
      shares (world .top 0 Δ) (occurrences bit v (searchAt p.run n budget).answers) := by
  refine searchAt_count (world_nodup .top Δ 0) (world_values .top Δ 0) (P := p.run) (lift_linked p n)
    (lift_good n p fun x => nomatch x) hq ?_ v
  rw [(searchAt_round p.run n budget).1]
  exact fun a ha => REP31.reads_of_settled (lift_settledIn n p (fun x => nomatch x) hS) budget a (List.mem_reverse.mp ha)

/-- **The shares of the answers `v` add up to the source's assignments that give `v`.** Each unknown `Two` has five values, and a
path that read `none` is given one of them, not four. -/
theorem count_ways {Δ : List Kind} {p : Src Δ 0} (hS : p.settled = true) {n budget : Nat}
    (hq : (searchAt p.run (n + 1) budget).flags.budgetCut = false) (v : Bool) :
    p.ways v = shares (world .top 0 Δ) (occurrences bit v (searchAt p.run (n + 1) budget).answers) :=
  (ways_eq .top p n v).trans (count_at hS hq v)

end Cleap.REP37
