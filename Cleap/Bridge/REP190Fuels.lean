import Cleap.Bridge.REP178Joined

/-!
# Cleap.Bridge.REP190Fuels: a recursive text with two fuels (step REP190, first part, an experiment)

doc/TASK-LEAN-AFTER-1508.md, "REP190"; doc/DESIGN.md D3, D12, D23, D24, Q22; doc/reports/REPORT-REP190.md. Step REP157 writes a
call out as the called body, with one fuel for all its matches. Step REP178 found that a definition which begins with a match on a
parameter runs its branches on the rest of the fuel. So a call of one with a match in a branch had no right text. Here the
recursive text has both fuels.

* `Text rec m Γ`: step REP157's text, with `enter` and `leave` of step REP178. `run n o` has the fuel `n` of the joined match and `o` of
  its caller. `test` is a level of a joined match, so an unknown that it opens leaves one unit less.
* **`old_run`**: each text of step REP157 is one here, with the same program. There every match is one of its own.
* **`called`**, `called_run`: each text of step REP178 on bits is one here, with the same program and any arguments.
  So **`Writes.call`** is the call rule without its former premise that the branches use no fuel.
* **`Rec.follows`**: a generated recursion that has the generator's equations is `Rec.run` at every fuel.
* `fuel`, **`Rec.run_says`**: the fuel from which on nothing is cut, and what the program says then and before. **`Follows.known`**
  and **`Follows.unknown`** compare a number that is there with one that the search opens.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP190

open KicsLean Cleap.REP76
open Cleap.REP31 (push)
open Cleap.REP157 (Bit Num Gen refs Says drawn)

/-! ## The text -/

/-- **A body over `Γ` bits**, as in step REP157, with the fuel of each match in it. -/
inductive Text (rec : Bool) (m : Nat) : Nat → Type
  | lit {Γ : Nat} (b : Bool) : Text rec m Γ
  | var {Γ : Nat} (x : Fin Γ) : Text rec m Γ
  | free {Γ : Nat} : Text rec m Γ
  /-- A level of a joined match: `match e with | true => t | false => f`. -/
  | test {Γ : Nat} (e t f : Text rec m Γ) : Text rec m Γ
  | bind {Γ : Nat} (a : Text rec m Γ) (b : Text rec m (Γ + 1)) : Text rec m Γ
  | post {Γ : Nat} (a b : Text rec m Γ) : Text rec m Γ
  /-- The body of another definition, at the place of its call and with all the fuel that is there. -/
  | inside {Γ : Nat} (a : Text rec m Γ) : Text rec m Γ
  | self {Γ : Nat} (h : rec = true) (f : Fin m → Fin Γ) : Text rec m Γ
  /-- A match of its own begins, with all the fuel that is there. -/
  | enter {Γ : Nat} (q : Text rec m Γ) : Text rec m Γ
  /-- The match ends, and its branch has the caller's fuel. -/
  | leave {Γ : Nat} (q : Text rec m Γ) : Text rec m Γ

/-- An opened bit goes on with one unit of fuel less, or is cut. -/
def opened (f t : Nat → Bit) : Nat → Bit → Bit
  | 0, _ => .cut
  | n + 1, .true => t n
  | n + 1, _ => f n

/-- What a call of the definition itself gives. -/
abbrev Calls (m : Nat) (V : Type) := REP157.Text.Calls m V

namespace Text

variable {rec : Bool} {m : Nat}

/-- The next free label, as in step REP157. -/
def next : {Γ : Nat} → Text rec m Γ → Nat → Nat
  | _, .lit _, k => k
  | _, .var _, k => k
  | _, .free, k => k + 1
  | _, .test e t f, k => t.next (f.next (e.next k))
  | _, .bind a b, k => b.next (a.next k)
  | _, .post a b, k => b.next (a.next k)
  | _, .inside a, k => k + min 1 (a.next 0)
  | _, .self _ _, k => k + 1
  | _, .enter q, k => q.next k
  | _, .leave q, k => q.next k

/-- **The generator's term**, with the fuel `n` for the joined match and `o` for its caller. A call of the definition itself has the
fuel of the whole body, which `self` holds. -/
def run (self : Calls m Bit) : {Γ : Nat} → Text rec m Γ → Nat → Nat → Supply → (Fin Γ → Bit) → Nat → Bit
  | _, .lit b, _, _, _, _, _ => bif b then .true else .false
  | _, .var x, _, _, _, env, _ => env x
  | _, .free, _, _, s, _, k => .hole (Supply.idAt k s)
  | _, .test e t f, n, o, s, env, k =>
    REP31.test.G (t.run self n o s env (f.next (e.next k))) (f.run self n o s env (e.next k))
      (opened (f.run self · o s env (e.next k)) (t.run self · o s env (f.next (e.next k))) n) (e.run self n o s env k)
  | _, .bind a b, n, o, s, env, k => b.run self n o s (push (a.run self n o s env k) env) (a.next k)
  | _, .post a b, n, o, s, env, k => ensure.L n (a.run self n o s env k) (b.run self n o s env (a.next k))
  | _, .inside a, n, _, s, env, k => a.run self n n (Supply.site k s) env 0
  | _, .self _ f, _, _, s, env, k => self (Supply.site k s) fun i => env (f i)
  | _, .enter q, n, _, s, env, k => q.run self n n s env k
  | _, .leave q, _, o, s, env, k => q.run self o o s env k

/-- **What the body means**, with no fuel in it. -/
def mean (draw : ID → Option Bool) (self : Calls m (Option Bool)) :
    {Γ : Nat} → Text rec m Γ → Supply → (Fin Γ → Option Bool) → Nat → Option Bool
  | _, .lit b, _, _, _ => some b
  | _, .var x, _, env, _ => env x
  | _, .free, s, _, k => draw (Supply.idAt k s)
  | _, .test e t f, s, env, k => (e.mean draw self s env k).bind fun v =>
      bif v then t.mean draw self s env (f.next (e.next k)) else f.mean draw self s env (e.next k)
  | _, .bind a b, s, env, k => b.mean draw self s (push (a.mean draw self s env k) env) (a.next k)
  | _, .post a b, s, env, k => (a.mean draw self s env k).bind fun v => bif v then b.mean draw self s env (a.next k) else none
  | _, .inside a, s, env, k => a.mean draw self (Supply.site k s) env 0
  | _, .self _ f, s, env, k => self (Supply.site k s) fun i => env (f i)
  | _, .enter q, s, env, k => q.mean draw self s env k
  | _, .leave q, s, env, k => q.mean draw self s env k

/-- The fuel that the matches of a body need, for the joined match and for its caller. -/
def costs : {Γ : Nat} → Text rec m Γ → Nat × Nat
  | _, .lit _ => (0, 0)
  | _, .var _ => (0, 0)
  | _, .free => (0, 0)
  | _, .test e t f => (max e.costs.1 (max t.costs.1 f.costs.1 + 1), max e.costs.2 (max t.costs.2 f.costs.2))
  | _, .bind a b => (max a.costs.1 b.costs.1, max a.costs.2 b.costs.2)
  | _, .post a b => (max 1 (max a.costs.1 b.costs.1), max a.costs.2 b.costs.2)
  | _, .inside a => (max a.costs.1 a.costs.2, 0)
  | _, .self _ _ => (0, 0)
  | _, .enter q => (max q.costs.1 q.costs.2, 0)
  | _, .leave q => (0, max q.costs.1 q.costs.2)

def cost {Γ : Nat} (q : Text rec m Γ) : Nat := max q.costs.1 q.costs.2

/-! ## The older texts -/

/-- **A text of step REP157.** Each match is one of its own. -/
def old : {Γ : Nat} → REP157.Text rec m Γ → Text rec m Γ
  | _, .lit b => .lit b
  | _, .var x => .var x
  | _, .free => .free
  | _, .test e t f => .enter (.test (old e) (.leave (old t)) (.leave (old f)))
  | _, .bind a b => .bind (old a) (old b)
  | _, .post a b => .post (old a) (old b)
  | _, .inside a => .inside (old a)
  | _, .self h f => .self h f

theorem old_next : ∀ {Γ : Nat} (a : REP157.Text rec m Γ) (k : Nat), (old a).next k = a.next k
  | _, .lit _, _ | _, .var _, _ | _, .free, _ | _, .self _ _, _ => rfl
  | _, .test e t f, k => by
    show (old t).next ((old f).next ((old e).next k)) = _
    rw [old_next e, old_next f, old_next t]; rfl
  | _, .bind a b, k | _, .post a b, k => by
    show (old b).next ((old a).next k) = _
    rw [old_next a, old_next b]; rfl
  | _, .inside a, k => congrArg (fun x => k + min 1 x) (old_next a 0)

/-- A match whose branches have the caller's fuel is step REP31's. -/
theorem opened_const (f t : Bit) (n : Nat) (b : Bit) : REP31.test.G t f (opened (fun _ => f) (fun _ => t) n) b = REP31.test t f n b := by
  have body : ∀ (k k' : Bit → Bit), k .false = k' .false → k .true = k' .true → REP31.test.G t f k b = REP31.test.G t f k' b := by
    intro k k' h₀ h₁
    induction b with
    | false | true | fail | cut => rfl
    | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | hole i => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun | 0 => h₀ | 1 => h₁ | _ + 2 => rfl)
    | guard g c b ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
  cases n with
  | zero => exact body _ _ rfl rfl
  | succ n => exact body _ _ (by cases n <;> rfl) (by cases n <;> rfl)

/-- **The new text runs as the old one**, whatever the caller's fuel. -/
theorem old_run (self : Calls m Bit) : ∀ {Γ : Nat} (a : REP157.Text rec m Γ) (n o : Nat) (s : Supply) (env : Fin Γ → Bit) (k : Nat),
    (old a).run self n o s env k = a.run n self s env k
  | _, .lit _, _, _, _, _, _ | _, .var _, _, _, _, _, _ | _, .free, _, _, _, _, _ | _, .self _ _, _, _, _, _, _ => rfl
  | _, .test e t f, n, o, s, env, k => by
    show REP31.test.G ((old t).run self n n s env ((old f).next ((old e).next k))) ((old f).run self n n s env ((old e).next k))
      (opened (fun _ => (old f).run self n n s env ((old e).next k))
        (fun _ => (old t).run self n n s env ((old f).next ((old e).next k))) n) ((old e).run self n n s env k) = _
    rw [opened_const, old_next, old_next, old_run self e, old_run self t, old_run self f]; rfl
  | _, .bind a b, n, o, s, env, k => by
    show (old b).run self n o s (push ((old a).run self n o s env k) env) ((old a).next k) = _
    rw [old_run self a, old_next, old_run self b]; rfl
  | _, .post a b, n, o, s, env, k => by
    show ensure.L n ((old a).run self n o s env k) ((old b).run self n o s env ((old a).next k)) = _
    rw [old_run self a, old_next, old_run self b]; rfl
  | _, .inside a, n, _, s, env, k => old_run self a n n (Supply.site k s) env 0

/-- A parameter of a text of step REP178 that is a bit. -/
abbrev Place (Γ : List REP178.Shape) (Δ : Nat) := REP178.Var Γ .bit → Fin Δ

/-- **A text of step REP178**, with a variable for each of its bits. There is no rule for a pair. -/
def called : {Γ : List REP178.Shape} → {Δ : Nat} → REP178.Text Γ → Place Γ Δ → Option (Text rec m Δ)
  | _, _, .lit b, _ => some (.lit b)
  | _, _, .var x, f => some (.var (f x))
  | _, _, .test x t e, f => (called t f).bind fun t => (called e f).map (.test (.var (f x)) t)
  | _, _, .split _ _, _ => none
  | _, _, .enter q, f => (called q f).map .enter
  | _, _, .leave q, f => (called q f).map .leave

/-- **It runs as the called definition does**, at both fuels, and takes no label. -/
theorem called_run (self : Calls m Bit) : ∀ {Γ : List REP178.Shape} {Δ : Nat} (q : REP178.Text Γ) (f : Place Γ Δ)
    (a : Text rec m Δ), called q f = some a → ∀ (e : REP178.Env Γ) (env : Fin Δ → Bit),
      (∀ x : REP178.Var Γ .bit, (e.get x).toRef = env (f x)) →
      ∀ (n o : Nat) (s : Supply) (k : Nat), (q.run n o e).toRef = a.run self n o s env k
  | _, _, .lit b, _, _, h, _, _, _, _, _, _, _ => by cases h; cases b <;> rfl
  | _, _, .var x, _, _, h, _, _, he, _, _, _, _ => by cases h; exact he x
  | _, _, .test x t e, f, a, h, v, env, he, n, o, s, k => by
    simp only [called] at h
    cases ht : called (rec := rec) (m := m) t f with
    | none => rw [ht] at h; cases h
    | some t' =>
      cases hf : called (rec := rec) (m := m) e f with
      | none => rw [ht, hf] at h; cases h
      | some f' =>
        rw [ht, hf] at h; cases h
        have iht := called_run self t f t' ht v env he
        have ihf := called_run self e f f' hf v env he
        show (REP178.onBit _ _ _ _ (v.get x)).toRef = REP31.test.G _ _ _ (env (f x))
        rw [← he x]
        induction v.get x with
        | false => exact ihf n o s _
        | true => exact iht n o s _
        | fail | cut => rfl
        | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
        | hole i =>
          refine congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun | 0 => ?_ | 1 => ?_ | _ + 2 => rfl)
          · cases n with
            | zero => rfl
            | succ n => exact ihf n o s _
          · cases n with
            | zero => rfl
            | succ n => exact iht n o s _
        | guard g c y ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
  | _, _, .split _ _, _, _, h, _, _, _, _, _, _, _ => by cases h
  | _, _, .enter q, f, a, h, v, env, he, n, o, s, k => by
    simp only [called] at h
    cases hq : called (rec := rec) (m := m) q f with
    | none => rw [hq] at h; cases h
    | some q' => rw [hq] at h; cases h; exact called_run self q f q' hq v env he n n s k
  | _, _, .leave q, f, a, h, v, env, he, n, o, s, k => by
    simp only [called] at h
    cases hq : called (rec := rec) (m := m) q f with
    | none => rw [hq] at h; cases h
    | some q' => rw [hq] at h; cases h; exact called_run self q f q' hq v env he o o s k

end Text

/-! ## The recursion -/

/-- A definition that calls itself on the predecessor of a number, as in step REP157. -/
structure Rec (m : Nat) where
  base : Text false m m
  step : Text true m m

namespace Rec

variable {m : Nat} (r : Rec m)

/-- One unit of fuel. `below` is the definition at the fuel below, and it is used for an unknown number only. -/
def level (n : Nat) (below : Num → Calls m Bit) : Num → Calls m Bit
  | .zero => fun s env => r.base.run REP157.Rec.none n n s env 0
  | .succ x => fun s env => r.step.run (level n below x) n n s env (r.base.next 0)
  | .choice i ars alts => fun s env => .choice i ars fun q => level n below (alts q) s env
  | .hole i => fun s env => .choice i [0, 1] fun
    | 0 => below .zero s env
    | 1 => below (.succ (.hole (.arg 0 i))) s env
    | _ + 2 => .fail
  | .guard g c x => fun s env => .guard g c (level n below x s env)
  | .fail => fun _ _ => .fail
  | .cut => fun _ _ => .cut

/-- **The text at the fuel `n`.** Without fuel an unknown number is cut. -/
def run : Nat → Num → Calls m Bit
  | 0 => r.level 0 fun _ _ _ => .cut
  | n + 1 => r.level (n + 1) (run n)

/-- **What the definition means** for a number, with no fuel in it. -/
def mean (draw : ID → Option Bool) : Nat → Calls m (Option Bool)
  | 0 => fun s env => r.base.mean draw (fun _ _ => Option.none) s env 0
  | d + 1 => fun s env => r.step.mean draw (mean draw d) s env (r.base.next 0)

/-- The fuel that a number needs which is there: only what the matches of the bodies take. -/
def there : Nat → Nat
  | 0 => r.base.cost
  | d + 1 => max r.step.cost (there d)

/-- **The fuel that an unknown number needs**: one unit for each constructor that has to be found, and what the matches take then. -/
def found : Nat → Nat
  | 0 => 1 + r.base.cost
  | d + 1 => 1 + max r.step.cost (found d)

/-- The fuel that a number tree needs. -/
def fuel (σ : Valuation) : Num → Nat
  | .zero => r.base.cost
  | .succ x => max r.step.cost (fuel σ x)
  | .choice i ars alts => match choose σ i ars with
    | some k => fuel σ (alts k)
    | none => 0
  | .hole i => match KicsLean.N.L.decode (σ i) with
    | some d => r.found d
    | none => 0
  | .guard _ _ x => fuel σ x
  | .fail => 0
  | .cut => 0

/-- A recursion of step REP157. -/
def old (r : REP157.Rec m) : Rec m := ⟨.old r.base, .old r.step⟩

/-- **It is the same program**, at every fuel. -/
theorem old_run (r : REP157.Rec m) : ∀ (n : Nat) (x : Num) (s : Supply) (e : Fin m → Bit), (old r).run n x s e = r.run n x s e := by
  have body : ∀ (n : Nat) (k k' : Num → Calls m Bit), (∀ x s e, k x s e = k' x s e) →
      ∀ x s e, (old r).level n k x s e = r.level n k' x s e := by
    intro n k k' hk x
    induction x with
    | zero => exact fun s e => Text.old_run _ r.base n n s e 0
    | succ x ih =>
      intro s e
      show (Text.old r.step).run ((old r).level n k x) n n s e ((Text.old r.base).next 0) = _
      rw [Text.old_next, Text.old_run, show (old r).level n k x = r.level n k' x from funext fun s => funext (ih s)]; rfl
    | choice i ars alts ih => exact fun s e => congrArg (KicsLean.Bool.L.choice i ars) (funext fun j => ih j s e)
    | hole i => exact fun s e => congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun | 0 => hk _ _ _ | 1 => hk _ _ _ | _ + 2 => rfl)
    | guard g c x ih => exact fun s e => congrArg (KicsLean.Bool.L.guard g c) (ih s e)
    | fail | cut => exact fun _ _ => rfl
  intro n
  induction n with
  | zero => exact body 0 _ _ fun _ _ _ => rfl
  | succ n ih => exact body (n + 1) _ _ ih

end Rec

/-! ## Agreement -/

/-- **A generated expression is the text `a`**, with its labels from `k` on, in a body with the fuel `n`. -/
def Writes (n : Nat) {rec : Bool} {m Γ : Nat} (self : Calls m Bit) (s : Supply) (env : Fin Γ → Bit) (a : Text rec m Γ)
    (t : Own) (k : Nat) : Prop := t.toRef = a.run self n n s env k

namespace Writes

variable {n : Nat} {rec : Bool} {m Γ : Nat} {c : Calls m Bit} {s : Supply} {env : Fin Γ → Bit} {k : Nat}

/-- **The rules of step REP157 go on to hold.** -/
theorem old {a : REP157.Text rec m Γ} {t : Own} (h : REP157.Writes n c s env a t k) : Writes n c s env (.old a) t k :=
  h.trans (Text.old_run c a n n s env k).symm

theorem lit (b : Bool) : Writes n c s env (.lit b : Text rec m Γ) (bif b then .true else .false) k := by cases b <;> rfl
theorem var (x : Fin Γ) {t : Own} (h : t.toRef = env x) : Writes n c s env (.var x : Text rec m Γ) t k := h
theorem free : Writes n c s env (.free : Text rec m Γ) (.hole (Supply.idAt k s)) k := rfl

theorem bind {a : Text rec m Γ} {b : Text rec m (Γ + 1)} {e : Own} {body : Own → Own} (he : Writes n c s env a e k)
    (hb : ∀ x : Own, Writes n c s (push x.toRef env) b (body x) (a.next k)) :
    Writes n c s env (.bind a b) (body e) k := by
  unfold Writes at *; rw [hb e, he]; rfl

theorem post {a b : Text rec m Γ} {e t : Own} (he : Writes n c s env a e k) (hb : Writes n c s env b t (a.next k)) :
    Writes n c s env (.post a b) (ensure.L n e.toRef t) k := by
  unfold Writes at *; rw [ensure_ref, he, hb]; rfl

theorem inside {a : Text rec m Γ} {t : Own} (h : Writes n c (Supply.site k s) env a t 0) :
    Writes n c s env (.inside a) t k := h

theorem self {q : Supply → (Fin m → Own) → Own} (hq : ∀ s e, (q s e).toRef = c s (refs e)) (h : rec = true)
    (f : Fin m → Fin Γ) (e : Fin m → Own) (he : ∀ i, (e i).toRef = env (f i)) :
    Writes n c s env (.self h f) (q (Supply.site k s) e) k := by
  unfold Writes; rw [hq, show refs e = fun i => env (f i) from funext he]; rfl

/-- **The call rule.** The called definition has a text of step REP178 on bits, with matches nested to any depth. No premise says
what its branches do with their fuel. -/
theorem call {Δ : List REP178.Shape} {q : REP178.Text Δ} {f : Text.Place Δ Γ} {a : Text rec m Γ} (ha : Text.called q f = some a)
    {e : REP178.Env Δ} (he : ∀ x : REP178.Var Δ .bit, (e.get x).toRef = env (f x)) {p : Own} (hp : p = q.run n n e) :
    Writes n c s env (.inside a) p k := by
  unfold Writes; rw [hp]; exact Text.called_run c q f a ha e env he n n (Supply.site k s) 0

end Writes

/-- **The generated program is the text**, at every fuel and place, for all trees as arguments. -/
def Follows {m : Nat} (q : Gen m) (r : Rec m) : Prop :=
  ∀ (n : Nat) (s : Supply) (x : Cleap.Std.N.L) (e : Fin m → Own), (q n s x e).toRef = r.run n x.toRef s (refs e)

/-- What followed step REP157's text follows the new one. -/
theorem Follows.old {m : Nat} {q : Gen m} {r : REP157.Rec m} (h : REP157.Follows q r) : Follows q (.old r) := fun n s x e =>
  (h n s x e).trans (Rec.old_run r n x.toRef s (refs e)).symm

/-- **Agreement at each fuel, 0 included**, by the generator's equations, as in step REP157. -/
theorem Rec.follows {m : Nat} {q : Gen m} {r : Rec m}
    (G : (Supply → Cleap.Std.N.L → (Fin m → Own) → Own) → Gen m)
    (h₀ : ∀ s x e, q 0 s x e = G (fun _ _ _ => .cut) 0 s x e)
    (h₁ : ∀ n s x e, q (n + 1) s x e = G (q n) (n + 1) s x e)
    (hc : ∀ k n s i ars alts e, G k n s (.choice i ars alts) e = .choice i ars fun j => G k n s (alts j) e)
    (hx : ∀ k n s e, G k n s .fail e = .fail) (hz : ∀ k n s e, G k n s .cut e = .cut)
    (hg : ∀ k n s g c x e, G k n s (.guard g c x) e = .guard g c (G k n s x e))
    (hh : ∀ k n s i e, (G k n s (.hole i) e).toRef = .choice i [0, 1] fun
      | 0 => (k s .zero e).toRef
      | 1 => (k s (.succ (.hole (.arg 0 i))) e).toRef
      | _ + 2 => .fail)
    (base : ∀ k n s e, Writes n REP157.Rec.none s (refs e) r.base (G k n s .zero e) 0)
    (step : ∀ k n s x e self, (∀ s e, (G k n s x e).toRef = self s (refs e)) →
      Writes n self s (refs e) r.step (G k n s (.succ x) e) (r.base.next 0)) : Follows q r := by
  have body : ∀ (k : Supply → Cleap.Std.N.L → (Fin m → Own) → Own) (k' : Num → Calls m Bit) (n : Nat),
      (∀ s x e, (k s x e).toRef = k' x.toRef s (refs e)) →
      ∀ x s e, (G k n s x e).toRef = r.level n k' x.toRef s (refs e) := by
    intro k k' n hk x
    induction x with
    | zero => exact fun s e => base k n s e
    | succ x ih => exact fun s e => step k n s x e _ ih
    | choice i ars alts ih =>
      intro s e; rw [hc]; exact congrArg (KicsLean.Bool.L.choice i ars) (funext fun j => ih j s e)
    | fail => intro s e; rw [hx]; rfl
    | hole i =>
      intro s e; rw [hh]
      exact congrArg (KicsLean.Bool.L.choice i [0, 1]) (funext fun
        | 0 => hk s .zero e
        | 1 => hk s (.succ (.hole (.arg 0 i))) e
        | _ + 2 => rfl)
    | guard g c x ih => intro s e; rw [hg]; exact congrArg (KicsLean.Bool.L.guard g c) (ih s e)
    | cut => intro s e; rw [hz]; rfl
  intro n
  induction n with
  | zero => intro s x e; rw [h₀]; exact body _ _ 0 (fun _ _ _ => rfl) x s e
  | succ n ih => intro s x e; rw [h₁]; exact body _ _ (n + 1) ih x s e

/-! ## Meaning -/

section Meaning

variable {σ : Valuation} {live : Prop}

/-- **A level means what its text means**, if its branches do, and those of an opened bit. -/
theorem says_level {t f : Bit} {k : Bit → Bit} {t' f' : Option Bool} (ht : Says live (Bool.L.sem σ t) t')
    (hf : Says live (Bool.L.sem σ f) f') (kt : Says live (Bool.L.sem σ (k .true)) t') (kf : Says live (Bool.L.sem σ (k .false)) f') :
    ∀ (b : Bit) (e : Option Bool), Says live (Bool.L.sem σ b) e →
      Says live (Bool.L.sem σ (REP31.test.G t f k b)) (e.bind fun v => bif v then t' else f') := by
  intro b
  induction b with
  | false => exact fun e he => match e, he with | some false, _ => hf | some true, .inl h | none, .inl h => nomatch h
  | true => exact fun e he => match e, he with | some true, _ => ht | some false, .inl h | none, .inl h => nomatch h
  | fail => exact fun e he => match e, he with | none, _ => .inl rfl | some _, .inl h => nomatch h
  | cut => exact fun e he => match e, he with | _, .inr h => .inr h | none, .inl h | some _, .inl h => nomatch h
  | choice i ars alts ih =>
    intro e he
    simp only [REP31.test.G, Bool.L.sem] at he ⊢
    cases hc : choose σ i ars with
    | none => rw [hc] at he; exact match e, he with | none, _ => .inl rfl | some _, .inl h => nomatch h
    | some j => rw [hc] at he; exact ih j e he
  | guard g c b ih =>
    intro e he
    have none' : Says live .fail e → Says live .fail (e.bind fun v => bif v then t' else f') := fun he =>
      match e, he with | none, _ => .inl rfl | some _, .inl h => nomatch h
    simp only [REP31.test.G, Bool.L.sem] at he ⊢
    cases c with
    | atom a =>
      simp only [Constraint.gate_atom] at he ⊢
      exact match e, he with | _, .inr h => .inr h | none, .inl h | some _, .inl h => nomatch h
    | bind bs =>
      simp only [Constraint.gate_bind] at he ⊢
      split at he
      · rename_i h; rw [ite_eq_left h]; exact ih e he
      · rename_i h; rw [ite_eq_right h]; exact none' he
  | hole i =>
    intro e he
    have none' : Says live .fail e → Says live .fail (e.bind fun v => bif v then t' else f') := fun he =>
      match e, he with | none, _ => .inl rfl | some _, .inl h => nomatch h
    change Says live (.ofOption (Bool.L.decode (σ i))) e at he
    show Says live (Bool.L.sem σ (.choice i [0, 0] _)) _
    simp only [Bool.L.sem, choose]
    generalize σ i = g at he
    match g, he with
    | .app 0 [], he => exact match e, he with | some false, _ => kf | some true, .inl h | none, .inl h => nomatch h
    | .app 1 [], he => exact match e, he with | some true, _ => kt | some false, .inl h | none, .inl h => nomatch h
    | .app 0 (_ :: _), he => exact none' he
    | .app 1 (_ :: _), he => exact none' he
    | .app (_ + 2) _, he => exact none' he

/-- **A body means what its text means**, if the calls of the definition itself do and the fuels are enough. -/
theorem Text.says {rec : Bool} {m : Nat} {self : Calls m Bit} {self' : Calls m (Option Bool)}
    (hs : ∀ s e v, (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) → Says live (Bool.L.sem σ (self s e)) (self' s v)) :
    ∀ {Γ : Nat} (a : Text rec m Γ) (n o : Nat), (live → a.costs.1 ≤ n) → (live → a.costs.2 ≤ o) →
      ∀ (s : Supply) (env : Fin Γ → Bit) (v : Fin Γ → Option Bool) (k : Nat),
      (∀ x, Says live (Bool.L.sem σ (env x)) (v x)) →
        Says live (Bool.L.sem σ (a.run self n o s env k)) (a.mean (drawn σ) self' s v k)
  | _, .lit b, _, _, _, _, _, _, _, _, _ => .inl (by cases b <;> rfl)
  | _, .var x, _, _, _, _, _, _, _, _, h => h x
  | _, .free, _, _, _, _, _, _, _, _, _ => .inl rfl
  | _, .test e t f, n, o, hn, ho, s, env, v, k, h => by
    have h₁ : live → t.costs.1 < n ∧ f.costs.1 < n ∧ e.costs.1 ≤ n := fun l => by
      have : max e.costs.1 (max t.costs.1 f.costs.1 + 1) ≤ n := hn l
      exact ⟨by omega, by omega, by omega⟩
    have h₂ : live → t.costs.2 ≤ o ∧ f.costs.2 ≤ o ∧ e.costs.2 ≤ o := fun l => by
      have : max e.costs.2 (max t.costs.2 f.costs.2) ≤ o := ho l
      exact ⟨by omega, by omega, by omega⟩
    refine says_level (t.says hs n o (fun l => Nat.le_of_lt (h₁ l).1) (fun l => (h₂ l).1) s env v _ h)
      (f.says hs n o (fun l => Nat.le_of_lt (h₁ l).2.1) (fun l => (h₂ l).2.1) s env v _ h) ?_ ?_ _ _
      (e.says hs n o (fun l => (h₁ l).2.2) (fun l => (h₂ l).2.2) s env v k h)
    · cases n with
      | zero => exact .inr ⟨fun l => Nat.not_lt_zero _ (h₁ l).1, rfl⟩
      | succ n => exact t.says hs n o (fun l => Nat.le_of_lt_succ (h₁ l).1) (fun l => (h₂ l).1) s env v _ h
    · cases n with
      | zero => exact .inr ⟨fun l => Nat.not_lt_zero _ (h₁ l).1, rfl⟩
      | succ n => exact f.says hs n o (fun l => Nat.le_of_lt_succ (h₁ l).2.1) (fun l => (h₂ l).2.1) s env v _ h
  | _, .bind a b, n, o, hn, ho, s, env, v, k, h =>
    b.says hs n o (fun l => Nat.le_trans (Nat.le_max_right _ _) (hn l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (ho l)) s _ _ _ (fun
      | ⟨0, _⟩ => a.says hs n o (fun l => Nat.le_trans (Nat.le_max_left _ _) (hn l))
          (fun l => Nat.le_trans (Nat.le_max_left _ _) (ho l)) s env v k h
      | ⟨_ + 1, hx⟩ => h ⟨_, Nat.lt_of_succ_lt_succ hx⟩)
  | _, .post a b, n, o, hn, ho, s, env, v, k, h => by
    have h₁ : live → 0 < n ∧ a.costs.1 ≤ n ∧ b.costs.1 ≤ n := fun l => by
      have : max 1 (max a.costs.1 b.costs.1) ≤ n := hn l
      exact ⟨by omega, by omega, by omega⟩
    simp only [Text.run, Text.mean]
    rw [REP31.ensure_eq]
    exact .test (fun l => (h₁ l).1)
      (a.says hs n o (fun l => (h₁ l).2.1) (fun l => Nat.le_trans (Nat.le_max_left _ _) (ho l)) s env v k h)
      (b.says hs n o (fun l => (h₁ l).2.2) (fun l => Nat.le_trans (Nat.le_max_right _ _) (ho l)) s env v _ h) (.inl rfl)
  | _, .inside a, n, _, hn, _, s, env, v, _, h =>
    a.says hs n n (fun l => Nat.le_trans (Nat.le_max_left _ _) (hn l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (hn l)) _ env v 0 h
  | _, .self _ f, _, _, _, _, s, _, _, _, h => hs _ _ _ fun i => h (f i)
  | _, .enter q, n, _, hn, _, s, env, v, k, h =>
    q.says hs n n (fun l => Nat.le_trans (Nat.le_max_left _ _) (hn l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (hn l)) s env v k h
  | _, .leave q, _, o, _, ho, s, env, v, k, h =>
    q.says hs o o (fun l => Nat.le_trans (Nat.le_max_left _ _) (ho l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (ho l)) s env v k h

/-- **The recursion with fuel means what the definition means.** From `fuel` on nothing is cut, and with less fuel the program says the
meaning or is cut. -/
theorem Rec.run_says {m : Nat} (r : Rec m) (hσ : Coherent σ) : ∀ (n : Nat) (x : Num) (d : Nat), KicsLean.N.L.sem σ x = .value d →
    (live → r.fuel σ x ≤ n) → ∀ (s : Supply) (e : Fin m → Bit) (v : Fin m → Option Bool),
    (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) → Says live (Bool.L.sem σ (r.run n x s e)) (r.mean (drawn σ) d s v) := by
  have body : ∀ (k : Num → Calls m Bit) (n : Nat),
      (∀ i d, KicsLean.N.L.decode (σ i) = some d → (live → r.found d ≤ n) →
        ∀ (s : Supply) (e : Fin m → Bit) (v : Fin m → Option Bool), (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) →
        Says live (Bool.L.sem σ (r.level n k (.hole i) s e)) (r.mean (drawn σ) d s v)) →
      ∀ (x : Num) (d : Nat), KicsLean.N.L.sem σ x = .value d → (live → r.fuel σ x ≤ n) →
        ∀ (s : Supply) (e : Fin m → Bit) (v : Fin m → Option Bool), (∀ i, Says live (Bool.L.sem σ (e i)) (v i)) →
        Says live (Bool.L.sem σ (r.level n k x s e)) (r.mean (drawn σ) d s v) := by
    intro k n hole x
    induction x with
    | zero =>
      intro d hd hl s e v h
      cases hd
      exact r.base.says (fun _ _ _ _ => .inl rfl) n n (fun l => Nat.le_trans (Nat.le_max_left _ _) (hl l))
        (fun l => Nat.le_trans (Nat.le_max_right _ _) (hl l)) s e v 0 h
    | succ x ih =>
      intro d hd hl s e v h
      cases hx : KicsLean.N.L.sem σ x with
      | value d' =>
        have : d = d' + 1 := by rw [KicsLean.N.L.sem, hx] at hd; cases hd; rfl
        subst this
        have hc : live → r.step.cost ≤ n := fun l => Nat.le_trans (Nat.le_max_left _ _) (hl l)
        exact r.step.says (fun s e v h => ih d' hx (fun l => Nat.le_trans (Nat.le_max_right _ _) (hl l)) s e v h) n n
          (fun l => Nat.le_trans (Nat.le_max_left _ _) (hc l)) (fun l => Nat.le_trans (Nat.le_max_right _ _) (hc l)) s e v _ h
      | fail => rw [KicsLean.N.L.sem, hx] at hd; cases hd
      | cut => rw [KicsLean.N.L.sem, hx] at hd; cases hd
    | choice i ars alts ih =>
      intro d hd hl s e v h
      simp only [KicsLean.N.L.sem, fuel, Rec.level, Bool.L.sem] at hd hl ⊢
      cases hc : choose σ i ars with
      | none => rw [hc] at hd; cases hd
      | some j => rw [hc] at hd hl; exact ih j d hd hl s e v h
    | hole i =>
      intro d hd hl
      simp only [KicsLean.N.L.sem, fuel] at hd hl
      cases hc : KicsLean.N.L.decode (σ i) with
      | none => rw [hc] at hd; cases hd
      | some d' => rw [hc] at hd hl; cases hd; exact hole i d hc hl
    | guard g c x ih =>
      intro d hd hl s e v h
      have g := Constraint.gate_value hd
      show Says live (c.gate σ (Bool.L.sem σ (r.level n k x s e))) _
      rw [Constraint.gate_eq_of_holds g.1]
      exact ih d g.2 hl s e v h
    | fail => exact fun _ h => nomatch h
    | cut => exact fun _ h => nomatch h
  intro n
  induction n with
  | zero =>
    refine body _ 0 fun i d hd hl s e v _ => .inr ⟨fun l => absurd (hl l) (by cases d <;> simp only [found] <;> omega), ?_⟩
    obtain ⟨j, hj, h2⟩ := REP157.known_choice hd
    show Bool.L.sem σ (.choice i [0, 1] _) = .cut
    rw [Bool.L.sem, hj]
    match j, h2 with
    | 0, _ => rfl
    | 1, _ => rfl
  | succ n ih =>
    refine body _ (n + 1) fun i d hd hl s e v h => ?_
    show Says live (Bool.L.sem σ (.choice i [0, 1] _)) _
    cases d with
    | zero =>
      rw [Bool.L.sem, (REP157.known_zero hd)]
      exact ih .zero 0 rfl (fun l => by have : 1 + r.base.cost ≤ n + 1 := hl l; show r.base.cost ≤ n; omega) s e v h
    | succ d =>
      obtain ⟨hc, ha⟩ := REP157.known_succ hσ hd
      rw [Bool.L.sem, hc]
      refine ih (.succ (.hole (.arg 0 i))) (d + 1) ?_ (fun l => ?_) s e v h
      · simp only [KicsLean.N.L.sem, ha]; rfl
      · have : 1 + max r.step.cost (r.found d) ≤ n + 1 := hl l
        simp only [fuel, ha]; omega

/-- **An unknown number.** The search opens it, one constructor for each unit of fuel. -/
theorem Follows.unknown {m : Nat} {q : Gen m} {r : Rec m} (h : Follows q r) (hσ : Coherent σ) {i : ID} {d : Nat}
    (hd : KicsLean.N.L.decode (σ i) = some d) (n : Nat) (s : Supply) {e : Fin m → Own} {v : Fin m → Option Bool}
    (he : ∀ j, Bool.L.sem σ (e j).toRef = .ofOption (v j)) :
    Says (r.found d ≤ n) (Bool.L.sem σ (q n s (.hole i) e).toRef) (r.mean (drawn σ) d s v) := by
  rw [h]
  refine r.run_says hσ n (.hole i) d ?_ (fun l => ?_) s _ v fun j => .inl (he j)
  · simp only [KicsLean.N.L.sem, hd]; rfl
  · simp only [Rec.fuel, hd]; exact l

/-- **A number that is there** costs nothing, and only the matches of the body take fuel. -/
theorem Follows.known {m : Nat} {q : Gen m} {r : Rec m} (h : Follows q r) (hσ : Coherent σ) (d n : Nat) (s : Supply)
    {e : Fin m → Own} {v : Fin m → Option Bool} (he : ∀ j, Bool.L.sem σ (e j).toRef = .ofOption (v j)) :
    Says (r.there d ≤ n) (Bool.L.sem σ (q n s (REP157.numeral d) e).toRef) (r.mean (drawn σ) d s v) := by
  have hv : ∀ d, KicsLean.N.L.sem σ (REP157.numeral d).toRef = .value d := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => show (KicsLean.N.L.sem σ (REP157.numeral d).toRef).map _ = _; rw [ih]; rfl
  have hn : ∀ d, r.fuel σ (REP157.numeral d).toRef = r.there d := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => show max _ (r.fuel σ (REP157.numeral d).toRef) = _; rw [ih]; rfl
  rw [h]
  exact r.run_says hσ n _ d (hv d) (fun l => hn d ▸ l) s _ v fun j => .inl (he j)

end Meaning

end Cleap.REP190
