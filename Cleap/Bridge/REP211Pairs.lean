import Cleap.Bridge.REP200Read

/-!
# Cleap.Bridge.REP211Pairs: a recursive text that opens unknown pairs (step REP211)

doc/TASK-LEAN-AFTER-1635.md, "REP211"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP211.md. Step REP190's text has bits only. So
step REP200 refused a definition that draws a pair and gives it to another one. Here a text has variables for pairs too.

* `Text rec m Γ`: step REP190's text over the types `Γ`, with two rules more. **`draw`** takes one label for an unknown of any type, and costs no
  fuel. **`split`** opens a pair. An unknown one takes one unit, and its components are `arg 0` and `arg 1` of it.
* `run` is the generator's own term, so **`Follows`** is an equation between programs, at every fuel and for all trees.
* **`placed`**: a text of step REP178 at the place of its call. A pair written out there is opened at once. An unknown one is opened by each
  call that matches on it, and all find the same draw.
* `mean`: what the definition means, with no fuel in it. A component that is never used isn't asked for.
* **`open' F l`**: the recursion with a fuel of its own for each opened constructor of the number. **`open_says`**: it says what the definition
  means or is cut, and `Enough` says when it isn't. **`Follows.known`** and **`Follows.unknown`** are for the program.

`Cleap/Bridge/REP211Read.lean` reads the text and proves that the program follows it.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP211

open KicsLean Cleap.REP76
open Cleap.REP157 (Bit Gen Says drawn)
open Cleap.REP178 (Shape Var Env onBit onPair after)

/-! ## The text -/

/-- **A body over the types `Γ`**, with calls of itself if `rec`. -/
inductive Text (rec : Bool) (m : Nat) : List Shape → Type
  | lit {Γ : List Shape} (b : Bool) : Text rec m Γ
  | var {Γ : List Shape} (x : Var Γ .bit) : Text rec m Γ
  | free {Γ : List Shape} : Text rec m Γ
  /-- A level of a joined match: `match e with | true => t | false => f`. -/
  | test {Γ : List Shape} (e t f : Text rec m Γ) : Text rec m Γ
  /-- A level of a joined match: `match x with | (u, v) => q`. The components are the last two variables. -/
  | split {Γ : List Shape} {a b : Shape} (x : Var Γ (.pair a b)) (q : Text rec m (a :: b :: Γ)) : Text rec m Γ
  | bind {Γ : List Shape} (a : Text rec m Γ) (b : Text rec m (.bit :: Γ)) : Text rec m Γ
  /-- `let p : a := free; b`. -/
  | draw {Γ : List Shape} (a : Shape) (b : Text rec m (a :: Γ)) : Text rec m Γ
  | post {Γ : List Shape} (a b : Text rec m Γ) : Text rec m Γ
  /-- The body of another definition, at the place of its call and with all the fuel that is there. -/
  | inside {Γ : List Shape} (a : Text rec m Γ) : Text rec m Γ
  | self {Γ : List Shape} (h : rec = true) (f : Fin m → Var Γ .bit) : Text rec m Γ
  /-- A match of its own begins, with all the fuel that is there. -/
  | enter {Γ : List Shape} (q : Text rec m Γ) : Text rec m Γ
  /-- The match ends, and its branch has the caller's fuel. -/
  | leave {Γ : List Shape} (q : Text rec m Γ) : Text rec m Γ

/-- What a call of the definition itself gives. -/
abbrev Calls (m : Nat) (V : Type) := REP157.Text.Calls m V

/-- The types of `m` bits, and trees for them. -/
abbrev bits (m : Nat) : List Shape := List.replicate m .bit

def trees : (m : Nat) → (Fin m → Own) → Env (bits m)
  | 0, _ => .nil
  | m + 1, e => .cons (a := .bit) (e 0) (trees m fun i => e i.succ)

namespace Text

variable {rec : Bool} {m : Nat}

/-- The next free label. A pair takes one, whatever is in it. -/
def next : {Γ : List Shape} → Text rec m Γ → Nat → Nat
  | _, .lit _, k => k
  | _, .var _, k => k
  | _, .free, k => k + 1
  | _, .test e t f, k => t.next (f.next (e.next k))
  | _, .split _ q, k => q.next k
  | _, .bind a b, k => b.next (a.next k)
  | _, .draw _ b, k => b.next (k + 1)
  | _, .post a b, k => b.next (a.next k)
  | _, .inside a, k => k + min 1 (a.next 0)
  | _, .self _ _, k => k + 1
  | _, .enter q, k => q.next k
  | _, .leave q, k => q.next k

/-- **The generator's term**, with the fuel `n` for the joined match and `o` for its caller. -/
def run (self : Calls m Own) : {Γ : List Shape} → Text rec m Γ → Nat → Nat → Supply → Env Γ → Nat → Own
  | _, .lit b, _, _, _, _, _ => bif b then .true else .false
  | _, .var x, _, _, _, env, _ => env.get x
  | _, .free, _, _, s, _, k => .hole (Supply.idAt k s)
  | _, .test e t f, n, o, s, env, k =>
    onBit (f.run self n o s env (e.next k)) (t.run self n o s env (f.next (e.next k))) (after (f.run self · o s env (e.next k)) n)
      (after (t.run self · o s env (f.next (e.next k))) n) (e.run self n o s env k)
  | _, .split (a := a) (b := b) x q, n, o, s, env, k =>
    onPair (fun u v => q.run self n o s (.cons u (.cons v env)) k)
      (fun i => after (fun n => q.run self n o s (.cons (a.hole (.arg 0 i)) (.cons (b.hole (.arg 1 i)) env)) k) n) (env.get x)
  | _, .bind a b, n, o, s, env, k => b.run self n o s (.cons (a := .bit) (a.run self n o s env k) env) (a.next k)
  | _, .draw a b, n, o, s, env, k => b.run self n o s (.cons (a.hole (Supply.idAt k s)) env) (k + 1)
  | _, .post a b, n, o, s, env, k => ensure.L n (a.run self n o s env k).toRef (b.run self n o s env (a.next k))
  | _, .inside a, n, _, s, env, k => a.run self n n (Supply.site k s) env 0
  | _, .self _ f, _, _, s, env, k => self (Supply.site k s) fun i => env.get (f i)
  | _, .enter q, n, _, s, env, k => q.run self n n s env k
  | _, .leave q, _, o, s, env, k => q.run self o o s env k

/-- **The fuel that the matches of a body need**, for the joined match and for its caller. Each pair that isn't written out takes one unit. -/
def costs : {Γ : List Shape} → Text rec m Γ → Nat × Nat
  | _, .lit _ => (0, 0)
  | _, .var _ => (0, 0)
  | _, .free => (0, 0)
  | _, .test e t f => (max e.costs.1 (max t.costs.1 f.costs.1 + 1), max e.costs.2 (max t.costs.2 f.costs.2))
  | _, .split _ q => (q.costs.1 + 1, q.costs.2)
  | _, .bind a b => (max a.costs.1 b.costs.1, max a.costs.2 b.costs.2)
  | _, .draw _ b => b.costs
  | _, .post a b => (max 1 (max a.costs.1 b.costs.1), max a.costs.2 b.costs.2)
  | _, .inside a => (max a.costs.1 a.costs.2, 0)
  | _, .self _ _ => (0, 0)
  | _, .enter q => (max q.costs.1 q.costs.2, 0)
  | _, .leave q => (0, max q.costs.1 q.costs.2)

def cost {Γ : List Shape} (q : Text rec m Γ) : Nat := max q.costs.1 q.costs.2

end Text

/-! ## A call -/

/-- Where the caller has an argument: one of its variables, or a pair that is written out. -/
inductive Arg (Δ : List Shape) : Shape → Type
  | var {a : Shape} (x : Var Δ a) : Arg Δ a
  | pair {a b : Shape} (u : Arg Δ a) (v : Arg Δ b) : Arg Δ (.pair a b)

/-- The arguments of a call. -/
inductive Args (Δ : List Shape) : List Shape → Type
  | nil : Args Δ []
  | cons {a : Shape} {Γ : List Shape} (u : Arg Δ a) (f : Args Δ Γ) : Args Δ (a :: Γ)

/-- The argument under one variable more. -/
def Arg.up {Δ : List Shape} {c : Shape} : {a : Shape} → Arg Δ a → Arg (c :: Δ) a
  | _, .var x => .var (.s x)
  | _, .pair u v => .pair u.up v.up

def Arg.tree {Δ : List Shape} (e : Env Δ) : {a : Shape} → Arg Δ a → a.Val
  | _, .var x => e.get x
  | _, .pair u v => .mk (u.tree e) (v.tree e)

theorem Arg.up_tree {Δ : List Shape} {c : Shape} (e : Env Δ) (w : c.Val) : ∀ {a : Shape} (u : Arg Δ a), u.up.tree (.cons w e) = u.tree e
  | _, .var _ => rfl
  | _, .pair u v => by unfold Arg.up Arg.tree; rw [up_tree e w u, up_tree e w v]

namespace Args

def get {Δ : List Shape} : {Γ : List Shape} → {a : Shape} → Args Δ Γ → Var Γ a → Arg Δ a
  | _, _, .cons u _, .z => u
  | _, _, .cons _ f, .s x => f.get x

def up {Δ : List Shape} {c : Shape} : {Γ : List Shape} → Args Δ Γ → Args (c :: Δ) Γ
  | _, .nil => .nil
  | _, .cons u f => .cons u.up f.up

/-- The trees of the arguments. -/
def env {Δ : List Shape} (e : Env Δ) : {Γ : List Shape} → Args Δ Γ → Env Γ
  | _, .nil => .nil
  | _, .cons u f => .cons (u.tree e) (f.env e)

theorem up_env {Δ : List Shape} {c : Shape} (e : Env Δ) (w : c.Val) : ∀ {Γ : List Shape} (f : Args Δ Γ), f.up.env (.cons w e) = f.env e
  | _, .nil => rfl
  | _, .cons u f => by unfold up env; rw [Arg.up_tree, up_env e w f]

theorem env_get {Δ : List Shape} (e : Env Δ) : ∀ {Γ : List Shape} {a : Shape} (f : Args Δ Γ) (x : Var Γ a), (f.env e).get x = (f.get x).tree e
  | _, _, .cons _ _, .z => rfl
  | _, _, .cons _ f, .s x => env_get e f x

end Args

namespace Text

variable {rec : Bool} {m : Nat}

/-- **A text of step REP178 at the place of a call.** A pair that is written out is opened at once. A variable stays to be opened. -/
def placed : {Γ Δ : List Shape} → REP178.Text Γ → Args Δ Γ → Text rec m Δ
  | _, _, .lit b, _ => .lit b
  | _, _, .var x, f => match f.get x with | .var y => .var y
  | _, _, .test x t e, f => match f.get x with | .var y => .test (.var y) (placed t f) (placed e f)
  | _, _, .split x q, f => match f.get x with
    | .pair u v => placed q (.cons u (.cons v f))
    | .var y => .split y (placed q (.cons (.var .z) (.cons (.var (.s .z)) f.up.up)))
  | _, _, .enter q, f => .enter (placed q f)
  | _, _, .leave q, f => .leave (placed q f)

/-- **It runs as the called definition does**, at both fuels, for known and unknown arguments. It takes no label. -/
theorem placed_run (self : Calls m Own) : ∀ {Γ Δ : List Shape} (q : REP178.Text Γ) (f : Args Δ Γ) (e : Env Δ) (n o : Nat)
    (s : Supply) (k : Nat), q.run n o (f.env e) = (placed (rec := rec) q f).run self n o s e k
  | _, _, .lit b, _, _, _, _, _, _ => rfl
  | _, _, .var x, f, e, _, _, _, _ => by
    show (f.env e).get x = _
    rw [Args.env_get]; unfold placed
    match f.get x with
    | .var y => rfl
  | _, _, .test x t u, f, e, n, o, s, k => by
    show onBit _ _ _ _ ((f.env e).get x) = _
    rw [Args.env_get]; unfold placed
    match f.get x with
    | .var y =>
      show onBit (u.run n o (f.env e)) (t.run n o (f.env e)) (after (u.run · o (f.env e)) n) (after (t.run · o (f.env e)) n) (e.get y) =
        onBit _ _ (after _ n) (after _ n) (e.get y)
      rw [placed_run self u f e n o s, placed_run self t f e n o s, funext fun n => placed_run self u f e n o s _,
        funext fun n => placed_run self t f e n o s _]
  | _, _, .split (a := a) (b := b) x q, f, e, n, o, s, k => by
    show onPair _ _ ((f.env e).get x) = _
    rw [Args.env_get]; unfold placed
    match f.get x with
    | .pair u v => exact placed_run self q (.cons u (.cons v f)) e n o s k
    | .var y =>
      have opened : ∀ n (u : a.Val) (v : b.Val), q.run n o (.cons u (.cons v (f.env e))) =
          (placed (rec := rec) q (.cons (.var .z) (.cons (.var (.s .z)) f.up.up))).run self n o s (.cons u (.cons v e)) k := fun n u v => by
        rw [← placed_run self q]
        show _ = q.run n o (.cons u (.cons v (f.up.up.env (.cons u (.cons v e)))))
        rw [Args.up_env, Args.up_env]
      show onPair _ (fun i => after _ n) (e.get y) = onPair _ (fun i => after _ n) (e.get y)
      rw [funext fun u => funext fun v => opened n u v, funext fun i => congrArg (after · n) (funext fun n => opened n _ _)]
  | _, _, .enter q, f, e, n, _, s, k => placed_run self q f e n n s k
  | _, _, .leave q, f, e, _, o, s, k => placed_run self q f e o o s k

end Text

/-! ## The recursion -/

/-- A definition that calls itself on the predecessor of a number, with `m` bits besides. -/
structure Rec (m : Nat) where
  base : Text false m (bits m)
  step : Text true m (bits m)

namespace Rec

variable {m : Nat} (r : Rec m)

/-- One level, with the fuels `F` for the matches and their callers. `below` is the definition after one more opened constructor. -/
def level (F : Nat × Nat) (below : Cleap.Std.N.L → Calls m Own) : Cleap.Std.N.L → Calls m Own
  | .zero => fun s e => r.base.run (fun _ _ => .fail) F.1 F.2 s (trees m e) 0
  | .succ x => fun s e => r.step.run (level F below x) F.1 F.2 s (trees m e) (r.base.next 0)
  | .choice i ars alts => fun s e => .choice i ars fun q => level F below (alts q) s e
  | .hole i => fun s e => .choice i [0, 1] fun
    | 0 => below .zero s e
    | 1 => below (.succ (.hole (.arg 0 i))) s e
    | _ + 2 => .fail
  | .guard g c x => fun s e => .guard g c (level F below x s e)
  | .fail => fun _ _ => .fail
  | .cut => fun _ _ => .cut

/-- **The recursion with its fuels apart.** `l` constructors of an unknown number can be opened. `F j` has the fuels of the matches where `j` more
can be. -/
def open' (F : Nat → Nat × Nat) : Nat → Cleap.Std.N.L → Calls m Own
  | 0 => r.level (F 0) fun _ _ _ => .cut
  | l + 1 => r.level (F (l + 1)) (open' F l)

/-- **The generated program has one fuel for all.** -/
def run (n : Nat) : Cleap.Std.N.L → Calls m Own := r.open' (fun j => (j, j)) n

/-- The fuel that a number needs which is there, and an unknown one, as in step REP190. -/
def there : Nat → Nat
  | 0 => r.base.cost
  | d + 1 => max r.step.cost (there d)

def found : Nat → Nat
  | 0 => 1 + r.base.cost
  | d + 1 => 1 + max r.step.cost (found d)

end Rec

/-- **The generated program is the text**, at every fuel and place, for all trees as arguments. -/
def Follows {m : Nat} (q : Gen m) (r : Rec m) : Prop :=
  ∀ (n : Nat) (s : Supply) (x : Cleap.Std.N.L) (e : Fin m → Own), q n s x e = r.run n x s e

/-! ## Agreement -/

/-- **A generated expression is the text `a`**, with its labels from `k` on, in a body with the fuel `n`. -/
def Writes (n : Nat) {rec : Bool} {m : Nat} {Γ : List Shape} (self : Calls m Own) (s : Supply) (env : Env Γ) (a : Text rec m Γ)
    (t : Own) (k : Nat) : Prop := t = a.run self n n s env k

/-- The generated tree of a reference tree. -/
def back : Bit → Own
  | .false => .false
  | .true => .true
  | .choice i ars alts => .choice i ars fun j => back (alts j)
  | .fail => .fail
  | .hole i => .hole i
  | .guard g c x => .guard g c (back x)
  | .cut => .cut

theorem back_ref (t : Own) : back t.toRef = t := by
  induction t with
  | false | true | fail | hole | cut => rfl
  | choice i ars alts ih => exact congrArg (_root_.Bool.L.choice i ars) (funext ih)
  | guard g c x ih => exact congrArg (_root_.Bool.L.guard g c) ih

/-- So a tree is known by its reference tree. -/
theorem ref_inj {t u : Own} (e : t.toRef = u.toRef) : t = u := (back_ref t).symm.trans ((congrArg back e).trans (back_ref u))

/-- A level on a bit, as a reference tree. -/
theorem onBit_ref {f t f' t' : Own} {k : Bit → Bit} (h₀ : f'.toRef = k .false) (h₁ : t'.toRef = k .true) :
    ∀ x : Own, (onBit f t f' t' x).toRef = REP31.test.G t.toRef f.toRef k x.toRef := by
  intro x
  induction x with
  | false | true | fail | cut => rfl
  | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
  | hole i => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun | 0 => h₀ | 1 => h₁ | _ + 2 => rfl)
  | guard g c x ih => exact congrArg (KicsLean.Bool.L.guard g c) ih

namespace Writes

variable {n : Nat} {rec : Bool} {m : Nat} {Γ : List Shape} {c : Calls m Own} {s : Supply} {env : Env Γ} {k : Nat}

theorem lit (b : Bool) : Writes n c s env (.lit b : Text rec m Γ) (bif b then .true else .false) k := rfl
theorem var (x : Var Γ .bit) {t : Own} (h : t = env.get x) : Writes n c s env (.var x : Text rec m Γ) t k := h
theorem free : Writes n c s env (.free : Text rec m Γ) (.hole (Supply.idAt k s)) k := rfl

theorem bind {a : Text rec m Γ} {b : Text rec m (.bit :: Γ)} {e : Own} {body : Own → Own} (he : Writes n c s env a e k)
    (hb : ∀ x : Own, Writes n c s (.cons (a := .bit) x env) b (body x) (a.next k)) : Writes n c s env (.bind a b) (body e) k := by
  unfold Writes at *; rw [hb e, he]; rfl

/-- **An unknown that gets a name**, such as a pair. -/
theorem draw {a : Shape} {b : Text rec m (a :: Γ)} {v : a.Val} {body : a.Val → Own} (hv : v = a.hole (Supply.idAt k s))
    (hb : Writes n c s (.cons v env) b (body v) (k + 1)) : Writes n c s env (.draw a b) (body v) k := by
  subst hv; exact hb

theorem post {a b : Text rec m Γ} {e t : Own} (he : Writes n c s env a e k) (hb : Writes n c s env b t (a.next k)) :
    Writes n c s env (.post a b) (ensure.L n e.toRef t) k := by
  unfold Writes at *; rw [hb, he]; rfl

theorem inside {a : Text rec m Γ} {t : Own} (h : Writes n c (Supply.site k s) env a t 0) : Writes n c s env (.inside a) t k := h

theorem self {q : Supply → (Fin m → Own) → Own} (hq : ∀ s e, q s e = c s e) (h : rec = true) (f : Fin m → Var Γ .bit) (e : Fin m → Own)
    (he : ∀ i, e i = env.get (f i)) : Writes n c s env (.self h f) (q (Supply.site k s) e) k := by
  unfold Writes; rw [hq, show e = fun i => env.get (f i) from funext he]; rfl

/-- **A match in the definition itself.** Its branches have the fuel of the definition. -/
theorem match' {M : Match} (hM : IsTest M) {a t f : Text rec m Γ} {e : Own} {t' f' : Unit → Own}
    (he : Writes n c s env a e k) (hf : Writes n c s env f (f' ()) (a.next k))
    (ht : Writes n c s env t (t' ()) (f.next (a.next k))) : Writes n c s env (.enter (.test a (.leave t) (.leave f))) (M n f' t' e) k := by
  unfold Writes at *
  refine ref_inj ((hM n f' t' e).trans ?_)
  rw [he, hf, ht, ← REP190.Text.opened_const _ _ n]
  refine (onBit_ref (k := REP190.opened (fun _ => (f.run c n n s env (a.next k)).toRef)
    (fun _ => (t.run c n n s env (f.next (a.next k))).toRef) n) ?_ ?_ _).symm <;> cases n <;> rfl

/-- **A call of a definition that step REP178 reads.** An argument may be an unknown pair. -/
theorem fused {Δ : List Shape} (q : REP178.Text Δ) (f : Args Γ Δ) {p : Own} (hp : p = q.run n n (f.env env)) :
    Writes n c s env (.inside (.placed q f) : Text rec m Γ) p k := hp.trans (Text.placed_run c q f env n n (Supply.site k s) 0)

end Writes

/-- **Agreement at each fuel, 0 included**, by the generator's equations, as in step REP190. -/
theorem Rec.follows {m : Nat} {q : Gen m} {r : Rec m}
    (G : (Supply → Cleap.Std.N.L → (Fin m → Own) → Own) → Gen m)
    (h₀ : ∀ s x e, q 0 s x e = G (fun _ _ _ => .cut) 0 s x e)
    (h₁ : ∀ n s x e, q (n + 1) s x e = G (q n) (n + 1) s x e)
    (hc : ∀ k n s i ars alts e, G k n s (.choice i ars alts) e = .choice i ars fun j => G k n s (alts j) e)
    (hx : ∀ k n s e, G k n s .fail e = .fail) (hz : ∀ k n s e, G k n s .cut e = .cut)
    (hg : ∀ k n s g c x e, G k n s (.guard g c x) e = .guard g c (G k n s x e))
    (hh : ∀ k n s i e, G k n s (.hole i) e = .choice i [0, 1] fun
      | 0 => k s .zero e
      | 1 => k s (.succ (.hole (.arg 0 i))) e
      | _ + 2 => .fail)
    (base : ∀ k n s e, Writes n (fun _ _ => .fail) s (trees m e) r.base (G k n s .zero e) 0)
    (step : ∀ k n s x e self, (∀ s e, G k n s x e = self s e) →
      Writes n self s (trees m e) r.step (G k n s (.succ x) e) (r.base.next 0)) : Follows q r := by
  have body : ∀ (k k' : Supply → Cleap.Std.N.L → (Fin m → Own) → Own) (n : Nat), (∀ s x e, k s x e = k' s x e) →
      ∀ x s e, G k n s x e = r.level (n, n) (fun x s e => k' s x e) x s e := by
    intro k k' n hk x
    induction x with
    | zero => exact fun s e => base k n s e
    | succ x ih => exact fun s e => step k n s x e _ ih
    | choice i ars alts ih =>
      intro s e; rw [hc]; exact congrArg (_root_.Bool.L.choice i ars) (funext fun j => ih j s e)
    | fail => intro s e; rw [hx]; rfl
    | hole i =>
      intro s e; rw [hh]
      exact congrArg (_root_.Bool.L.choice i [0, 1]) (funext fun | 0 => hk s .zero e | 1 => hk s (.succ (.hole (.arg 0 i))) e | _ + 2 => rfl)
    | guard g c x ih => intro s e; rw [hg]; exact congrArg (_root_.Bool.L.guard g c) (ih s e)
    | cut => intro s e; rw [hz]; rfl
  intro n
  induction n with
  | zero => intro s x e; rw [h₀]; exact body _ (fun _ _ _ => .cut) 0 (fun _ _ _ => rfl) x s e
  | succ n ih => intro s x e; rw [h₁]; exact body _ (fun s x e => r.run n x s e) (n + 1) ih x s e

/-! ## Meaning -/

/-- **What an expression of a type means.** A pair fails as a whole, or has two components that may fail each. -/
def Out : Shape → Type
  | .bit => Option Bool
  | .pair a b => Option (Out a × Out b)

/-- What the variables mean. -/
abbrev Outs (Γ : List Shape) := (a : Shape) → Var Γ a → Out a

def Outs.cons {Γ : List Shape} {a : Shape} (o : Out a) (v : Outs Γ) : Outs (a :: Γ)
  | _, .z => o
  | _, .s x => v _ x

def outs : (m : Nat) → (Fin m → Option Bool) → Outs (bits m)
  | 0, _ => fun _ x => nomatch x
  | m + 1, v => Outs.cons (a := .bit) (v 0) (outs m fun i => v i.succ)

/-- **What the draw `i` is**, if it has the type `a`. The components of a pair are at the places `arg 0` and `arg 1`. -/
def drawnAs (σ : Valuation) : (a : Shape) → ID → Out a
  | .bit, i => drawn σ i
  | .pair a b, i => if choose σ i [2] = some 0 then some (drawnAs σ a (.arg 0 i), drawnAs σ b (.arg 1 i)) else none

/-- **What the body means**, with no fuel in it. -/
def Text.mean {rec : Bool} {m : Nat} (σ : Valuation) (self : Calls m (Option Bool)) :
    {Γ : List Shape} → Text rec m Γ → Supply → Outs Γ → Nat → Option Bool
  | _, .lit b, _, _, _ => some b
  | _, .var x, _, v, _ => v _ x
  | _, .free, s, _, k => drawn σ (Supply.idAt k s)
  | _, .test e t f, s, v, k => (e.mean σ self s v k).bind fun b =>
      bif b then t.mean σ self s v (f.next (e.next k)) else f.mean σ self s v (e.next k)
  | _, .split (a := a) (b := b) x q, s, v, k => Option.bind (α := Out a × Out b) (v _ x) fun p => q.mean σ self s (.cons p.1 (.cons p.2 v)) k
  | _, .bind a b, s, v, k => b.mean σ self s (.cons (a := .bit) (a.mean σ self s v k) v) (a.next k)
  | _, .draw a b, s, v, k => b.mean σ self s (.cons (drawnAs σ a (Supply.idAt k s)) v) (k + 1)
  | _, .post a b, s, v, k => (a.mean σ self s v k).bind fun c => bif c then b.mean σ self s v (a.next k) else none
  | _, .inside a, s, v, k => a.mean σ self (Supply.site k s) v 0
  | _, .self _ f, s, v, k => self (Supply.site k s) fun i => v _ (f i)
  | _, .enter q, s, v, k => q.mean σ self s v k
  | _, .leave q, s, v, k => q.mean σ self s v k

/-- **What the definition means** for a number. -/
def Rec.mean {m : Nat} (r : Rec m) (σ : Valuation) : Nat → Calls m (Option Bool)
  | 0 => fun s v => r.base.mean σ (fun _ _ => none) s (outs m v) 0
  | d + 1 => fun s v => r.step.mean σ (mean r σ d) s (outs m v) (r.base.next 0)

section Meaning

variable {σ : Valuation} {live : Prop}

/-- **A tree says what it means.** A pair among the variables is always an unknown one, since a pair that is written out is opened at once. -/
def Speaks (σ : Valuation) (live : Prop) : (a : Shape) → a.Val → Out a → Prop
  | .bit, t, o => Says live (Bool.L.sem σ (_root_.Bool.L.toRef t)) o
  | .pair a b, t, o => ∃ i, t = .hole i ∧ o = drawnAs σ (.pair a b) i

theorem speaks_drawn : ∀ (a : Shape) (i : ID), Speaks σ live a (a.hole i) (drawnAs σ a i)
  | .bit, _ => .inl rfl
  | .pair _ _, i => ⟨i, rfl, rfl⟩

/-- All variables do. -/
def Speak (σ : Valuation) (live : Prop) {Γ : List Shape} (e : Env Γ) (v : Outs Γ) : Prop :=
  ∀ a (x : Var Γ a), Speaks σ live a (e.get x) (v a x)

theorem Speak.cons {Γ : List Shape} {a : Shape} {t : a.Val} {o : Out a} {e : Env Γ} {v : Outs Γ} (h : Speaks σ live a t o)
    (h' : Speak σ live e v) : Speak σ live (.cons t e) (.cons o v)
  | _, .z => h
  | _, .s x => h' _ x

theorem speak_bits : ∀ {m : Nat} {e : Fin m → Own} {v : Fin m → Option Bool}, (∀ i, Says live (Bool.L.sem σ (e i).toRef) (v i)) →
    Speak σ live (trees m e) (outs m v)
  | 0, _, _, _ => fun _ x => nomatch x
  | _ + 1, _, _, h => .cons (a := .bit) (h 0) (speak_bits fun i => h i.succ)

/-- **A level on an unknown pair** means what its branch means, if it is opened with enough fuel. -/
theorem says_split {a b : Shape} {q : a.Val → b.Val → Own} {h : ID → Own} {o : Out a × Out b → Option Bool}
    (hh : ∀ i, Says live (Bool.L.sem σ (h i).toRef) (o (drawnAs σ a (.arg 0 i), drawnAs σ b (.arg 1 i)))) {t : (Shape.pair a b).Val}
    {p : Out (.pair a b)} (ht : Speaks σ live (.pair a b) t p) :
    Says live (Bool.L.sem σ (onPair q h t).toRef) (Option.bind (α := Out a × Out b) p o) := by
  obtain ⟨i, rfl, rfl⟩ := ht
  show Says live (Bool.L.sem σ (.choice i [2] _)) (Option.bind (ite _ _ _) o)
  rw [Bool.L.sem]
  cases hc : choose σ i [2] with
  | none => exact .inl rfl
  | some j => match j with
    | 0 => exact hh i
    | j + 1 => exact .inl rfl

theorem says_after {f : Nat → Own} {c n : Nat} {o : Option Bool} (hn : live → c < n)
    (h : ∀ n, (live → c ≤ n) → Says live (Bool.L.sem σ (f n).toRef) o) : Says live (Bool.L.sem σ (after f n).toRef) o :=
  match n, hn with
  | 0, hn => .inr ⟨fun l => Nat.not_lt_zero _ (hn l), rfl⟩
  | n + 1, hn => h n fun l => Nat.le_of_lt_succ (hn l)

/-- **A body means what its text means**, if the calls of the definition itself do and the fuels are enough. -/
theorem Text.says {rec : Bool} {m : Nat} {self : Calls m Own} {self' : Calls m (Option Bool)}
    (hs : ∀ s e v, (∀ i, Says live (Bool.L.sem σ (e i).toRef) (v i)) → Says live (Bool.L.sem σ (self s e).toRef) (self' s v)) :
    ∀ {Γ : List Shape} (a : Text rec m Γ) (n o : Nat), (live → a.costs.1 ≤ n) → (live → a.costs.2 ≤ o) →
      ∀ (s : Supply) (env : Env Γ) (v : Outs Γ) (k : Nat), Speak σ live env v →
        Says live (Bool.L.sem σ (a.run self n o s env k).toRef) (a.mean σ self' s v k)
  | _, .lit b, _, _, _, _, _, _, _, _, _ => .inl (by cases b <;> rfl)
  | _, .var x, _, _, _, _, _, _, _, _, h => h _ x
  | _, .free, _, _, _, _, _, _, _, _, _ => .inl rfl
  | _, .test e t f, n, o, hn, ho, s, env, v, k, h => by
    have h₁ : live → t.costs.1 < n ∧ f.costs.1 < n ∧ e.costs.1 ≤ n := fun l => by
      have : max e.costs.1 (max t.costs.1 f.costs.1 + 1) ≤ n := hn l
      exact ⟨by omega, by omega, by omega⟩
    have h₂ : live → t.costs.2 ≤ o ∧ f.costs.2 ≤ o ∧ e.costs.2 ≤ o := fun l => by
      have : max e.costs.2 (max t.costs.2 f.costs.2) ≤ o := ho l
      exact ⟨by omega, by omega, by omega⟩
    have st := fun n hn => t.says hs n o hn (fun l => (h₂ l).1) s env v (f.next (e.next k)) h
    have sf := fun n hn => f.says hs n o hn (fun l => (h₂ l).2.1) s env v (e.next k) h
    show Says live (Bool.L.sem σ (onBit _ _ _ _ _).toRef) _
    rw [onBit_ref (k := fun b => match b with
      | .true => (after (t.run self · o s env (f.next (e.next k))) n).toRef
      | _ => (after (f.run self · o s env (e.next k)) n).toRef) rfl rfl]
    exact REP190.says_level (st n fun l => Nat.le_of_lt (h₁ l).1) (sf n fun l => Nat.le_of_lt (h₁ l).2.1)
      (says_after (fun l => (h₁ l).1) st) (says_after (fun l => (h₁ l).2.1) sf) _ _
      (e.says hs n o (fun l => (h₁ l).2.2) (fun l => (h₂ l).2.2) s env v k h)
  | _, .split x q, n, o, hn, ho, s, env, v, k, h =>
    says_split (fun i => says_after (c := q.costs.1) hn fun n hn => q.says hs n o hn ho s _ _ k
      (.cons (speaks_drawn _ _) (.cons (speaks_drawn _ _) h))) (h _ x)
  | _, .bind a b, n, o, hn, ho, s, env, v, k, h =>
    b.says hs n o (fun l => Nat.le_trans (Nat.le_max_right _ _) (hn l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (ho l)) s _ _ _
      (.cons (a := .bit) (a.says hs n o (fun l => Nat.le_trans (Nat.le_max_left _ _) (hn l))
        (fun l => Nat.le_trans (Nat.le_max_left _ _) (ho l)) s env v k h) h)
  | _, .draw _ b, n, o, hn, ho, s, _, _, _, h => b.says hs n o hn ho s _ _ _ (.cons (speaks_drawn _ _) h)
  | _, .post a b, n, o, hn, ho, s, env, v, k, h => by
    have h₁ : live → 0 < n ∧ a.costs.1 ≤ n ∧ b.costs.1 ≤ n := fun l => by
      have : max 1 (max a.costs.1 b.costs.1) ≤ n := hn l
      exact ⟨by omega, by omega, by omega⟩
    simp only [Text.run, Text.mean]
    rw [ensure_ref, REP31.ensure_eq]
    exact .test (fun l => (h₁ l).1)
      (a.says hs n o (fun l => (h₁ l).2.1) (fun l => Nat.le_trans (Nat.le_max_left _ _) (ho l)) s env v k h)
      (b.says hs n o (fun l => (h₁ l).2.2) (fun l => Nat.le_trans (Nat.le_max_right _ _) (ho l)) s env v _ h) (.inl rfl)
  | _, .inside a, n, _, hn, _, s, env, v, _, h =>
    a.says hs n n (fun l => Nat.le_trans (Nat.le_max_left _ _) (hn l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (hn l)) _ env v 0 h
  | _, .self _ f, _, _, _, _, _, _, _, _, h => hs _ _ _ fun i => h _ (f i)
  | _, .enter q, n, _, hn, _, s, env, v, k, h =>
    q.says hs n n (fun l => Nat.le_trans (Nat.le_max_left _ _) (hn l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (hn l)) s env v k h
  | _, .leave q, _, o, _, ho, s, env, v, k, h =>
    q.says hs o o (fun l => Nat.le_trans (Nat.le_max_left _ _) (ho l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (ho l)) s env v k h

variable {m : Nat} (r : Rec m) (F : Nat → Nat × Nat)

/-- The matches of a body have what they cost. -/
def Paid {rec : Bool} {Γ : List Shape} (a : Text rec m Γ) (F : Nat × Nat) : Prop := a.costs.1 ≤ F.1 ∧ a.costs.2 ≤ F.2

/-- **What is enough for the unknown number `d`**: one unit for each opened constructor, and at each the cost of its body. -/
def Opens : Nat → Nat → Prop
  | 0, _ => False
  | l + 1, 0 => Paid r.base (F l)
  | l + 1, d + 1 => Paid r.step (F l) ∧ Opens l d

/-- The same for a number tree. A constructor that is there costs no unit. -/
def Enough (σ : Valuation) (l : Nat) : Cleap.Std.N.L → Prop
  | .zero => Paid r.base (F l)
  | .succ x => Paid r.step (F l) ∧ Enough σ l x
  | .choice i ars alts => match choose σ i ars with
    | some k => Enough σ l (alts k)
    | none => True
  | .hole i => match KicsLean.N.L.decode (σ i) with
    | some d => Opens r F l d
    | none => True
  | .guard _ _ x => Enough σ l x
  | .fail => True
  | .cut => True

variable {r F}

/-- **The recursion says what the definition means, or is cut**, whichever fuel is short. -/
theorem Rec.open_says (hσ : Coherent σ) : ∀ (l : Nat) (x : Cleap.Std.N.L) (d : Nat), KicsLean.N.L.sem σ x.toRef = .value d →
    (live → Enough r F σ l x) → ∀ (s : Supply) (e : Fin m → Own) (v : Fin m → Option Bool),
    (∀ i, Says live (Bool.L.sem σ (e i).toRef) (v i)) → Says live (Bool.L.sem σ (r.open' F l x s e).toRef) (r.mean σ d s v) := by
  have body : ∀ (below : Cleap.Std.N.L → Calls m Own) (l : Nat),
      (∀ i d, KicsLean.N.L.decode (σ i) = some d → (live → Opens r F l d) → ∀ (s : Supply) (e : Fin m → Own) (v : Fin m → Option Bool),
        (∀ i, Says live (Bool.L.sem σ (e i).toRef) (v i)) →
        Says live (Bool.L.sem σ (r.level (F l) below (.hole i) s e).toRef) (r.mean σ d s v)) →
      ∀ (x : Cleap.Std.N.L) (d : Nat), KicsLean.N.L.sem σ x.toRef = .value d → (live → Enough r F σ l x) →
        ∀ (s : Supply) (e : Fin m → Own) (v : Fin m → Option Bool), (∀ i, Says live (Bool.L.sem σ (e i).toRef) (v i)) →
        Says live (Bool.L.sem σ (r.level (F l) below x s e).toRef) (r.mean σ d s v) := by
    intro below l hole x
    induction x with
    | zero =>
      intro d hd hl s e v h
      cases hd
      exact r.base.says (fun _ _ _ _ => .inl rfl) _ _ (fun l => (hl l).1) (fun l => (hl l).2) s _ _ 0 (speak_bits h)
    | succ x ih =>
      intro d hd hl s e v h
      change (KicsLean.N.L.sem σ x.toRef).map _ = _ at hd
      cases hx : KicsLean.N.L.sem σ x.toRef with
      | value d' =>
        have : d = d' + 1 := by rw [hx] at hd; cases hd; rfl
        subst this
        exact r.step.says (fun s e v h => ih d' hx (fun l => (hl l).2) s e v h) _ _ (fun l => (hl l).1.1) (fun l => (hl l).1.2) s _ _ _
          (speak_bits h)
      | fail => rw [hx] at hd; cases hd
      | cut => rw [hx] at hd; cases hd
    | choice i ars alts ih =>
      intro d hd hl s e v h
      change KicsLean.N.L.sem σ (.choice i ars fun q => (alts q).toRef) = _ at hd
      show Says live (Bool.L.sem σ (.choice i ars _)) _
      simp only [KicsLean.N.L.sem, Enough, Bool.L.sem] at hd hl ⊢
      cases hc : choose σ i ars with
      | none => rw [hc] at hd; cases hd
      | some j => rw [hc] at hd hl; exact ih j d hd hl s e v h
    | hole i =>
      intro d hd hl
      change KicsLean.N.L.sem σ (.hole i) = _ at hd
      simp only [KicsLean.N.L.sem, Enough] at hd hl
      cases hc : KicsLean.N.L.decode (σ i) with
      | none => rw [hc] at hd; cases hd
      | some d' => rw [hc] at hd hl; cases hd; exact hole i d hc hl
    | guard g c x ih =>
      intro d hd hl s e v h
      have g := Constraint.gate_value (show c.gate σ (KicsLean.N.L.sem σ x.toRef) = _ from hd)
      show Says live (c.gate σ (Bool.L.sem σ (r.level (F l) below x s e).toRef)) _
      rw [Constraint.gate_eq_of_holds g.1]
      exact ih d g.2 hl s e v h
    | fail => exact fun _ h => nomatch h
    | cut => exact fun _ h => nomatch h
  intro l
  induction l with
  | zero =>
    refine body _ 0 fun i d hd hl s e v _ => .inr ⟨hl, ?_⟩
    obtain ⟨j, hj, h2⟩ := REP157.known_choice hd
    show Bool.L.sem σ (.choice i [0, 1] _) = .cut
    rw [Bool.L.sem, hj]
    match j, h2 with
    | 0, _ => rfl
    | 1, _ => rfl
  | succ l ih =>
    refine body _ (l + 1) fun i d hd hl s e v h => ?_
    show Says live (Bool.L.sem σ (.choice i [0, 1] _)) _
    cases d with
    | zero =>
      rw [Bool.L.sem, REP157.known_zero hd]
      exact ih .zero 0 rfl hl s e v h
    | succ d =>
      obtain ⟨hc, ha⟩ := REP157.known_succ hσ hd
      rw [Bool.L.sem, hc]
      refine ih (.succ (.hole (.arg 0 i))) (d + 1) ?_ (fun l => ⟨(hl l).1, ?_⟩) s e v h
      · show (KicsLean.N.L.sem σ (.hole (.arg 0 i))).map _ = _
        simp only [KicsLean.N.L.sem, ha]; rfl
      · simp only [Enough, ha]; exact (hl l).2

theorem paid {rec : Bool} {Γ : List Shape} {a : Text rec m Γ} {n : Nat} (h : a.cost ≤ n) : Paid a (n, n) :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) h, Nat.le_trans (Nat.le_max_right _ _) h⟩

/-- **With one fuel, `found d` is enough for an unknown number.** -/
theorem opens_found : ∀ {n d : Nat}, r.found d ≤ n → Opens r (fun j => (j, j)) n d
  | 0, 0, h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) h)
  | 0, _ + 1, h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right 1 _) h)
  | n + 1, 0, h => paid (Nat.le_of_add_le_add_left (Nat.add_comm n 1 ▸ h))
  | n + 1, d + 1, h => by
    have h : max r.step.cost (r.found d) ≤ n := Nat.le_of_add_le_add_left (Nat.add_comm n 1 ▸ h)
    exact ⟨paid (Nat.le_trans (Nat.le_max_left _ _) h), opens_found (Nat.le_trans (Nat.le_max_right _ _) h)⟩

/-- **An unknown number.** -/
theorem Follows.unknown {q : Gen m} {r : Rec m} (h : Follows q r) (hσ : Coherent σ) {i : ID} {d : Nat}
    (hd : KicsLean.N.L.decode (σ i) = some d) (n : Nat) (s : Supply) {e : Fin m → Own} {v : Fin m → Option Bool}
    (he : ∀ j, Bool.L.sem σ (e j).toRef = .ofOption (v j)) :
    Says (r.found d ≤ n) (Bool.L.sem σ (q n s (.hole i) e).toRef) (r.mean σ d s v) := by
  rw [h]
  refine Rec.open_says hσ n (.hole i) d ?_ (fun l => ?_) s e v fun j => .inl (he j)
  · show KicsLean.N.L.sem σ (.hole i) = _
    simp only [KicsLean.N.L.sem, hd]; rfl
  · simp only [Enough, hd]; exact opens_found l

/-- **A number that is there** costs no unit itself. -/
theorem Follows.known {q : Gen m} {r : Rec m} (h : Follows q r) (hσ : Coherent σ) (d n : Nat) (s : Supply)
    {e : Fin m → Own} {v : Fin m → Option Bool} (he : ∀ j, Bool.L.sem σ (e j).toRef = .ofOption (v j)) :
    Says (r.there d ≤ n) (Bool.L.sem σ (q n s (REP157.numeral d) e).toRef) (r.mean σ d s v) := by
  have hv : ∀ d, KicsLean.N.L.sem σ (REP157.numeral d).toRef = .value d := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => show (KicsLean.N.L.sem σ (REP157.numeral d).toRef).map _ = _; rw [ih]; rfl
  have hn : ∀ d, r.there d ≤ n → Enough r (fun j => (j, j)) σ n (REP157.numeral d) := fun d => by
    induction d with
    | zero => exact paid
    | succ d ih => exact fun h => ⟨paid (Nat.le_trans (Nat.le_max_left _ _) h), ih (Nat.le_trans (Nat.le_max_right _ _) h)⟩
  rw [h]
  exact Rec.open_says hσ n _ d (hv d) (hn d) s e v fun j => .inl (he j)

end Meaning

end Cleap.REP211
