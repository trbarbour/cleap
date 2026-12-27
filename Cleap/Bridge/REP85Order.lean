import Cleap.Bridge.REP13Rename
import Cleap.Bridge.REP35Fresh

/-!
# Cleap.Bridge.REP85Order: labels in the generator's order (step REP85, an experiment)

doc/TASK-LEAN-AFTER-928.md, "REP85"; doc/DESIGN.md D23, D24, Q22; doc/reports/REPORT-REP85.md. Step REP35 gives labels in the
order of the text: an operator before its operands, and the branch for `true` before that for `false`. `@[logic]` numbers the
operands before the operator, and the branch for `false` first. The difference shows only in the labels.

* `Raw.late` gives out the generator's labels, and `Raw.lateTrans` is the translation in one pass with them.
* **`Raw.move`**: the bijection from the old labels to the new ones, with its inverse. It is put together from two moves: two
  blocks side by side (`Perm.both`), and two adjacent blocks exchanged (`Perm.swap`).
* **`late_move`**: moving the old labels gives the new ones, and nothing else in the program changes.
* **`late_search`**: the search of the new program is that of the old one, with the names of the draws moved: the same answers in
  the same order, the same nodes and flags. This holds at every fuel and every budget, cut or not.
* **`late_world`, `late_shares`**: the world moves in the same way, and each value keeps its share.
  `Cleap/Bridge/REP85Count.lean` has the count that follows.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP85

open KicsLean Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35
open Cleap.REP13 (Renaming ren renD renE renM renC ren_inj renE_back ren_back)

/-! ## Moves of a block of numbers -/

/-- A bijection of the numbers that moves only those below `n`. -/
structure Perm (n : Nat) where
  to : Nat → Nat
  inv : Nat → Nat
  left : ∀ x, inv (to x) = x
  right : ∀ x, to (inv x) = x
  beyond : ∀ x, n ≤ x → to x = x

namespace Perm

variable {m n : Nat}

theorem inj (a : Perm n) {x y : Nat} (h : a.to x = a.to y) : x = y := by rw [← a.left x, h, a.left]

/-- What is below `n` stays below `n`. -/
theorem bound (a : Perm n) {x : Nat} (h : x < n) : a.to x < n := by
  rcases Nat.lt_or_ge (a.to x) n with h' | h'
  · exact h'
  · have := a.inj (a.beyond _ h'); omega

theorem inv_beyond (a : Perm n) {x : Nat} (h : n ≤ x) : a.inv x = x := (congrArg a.inv (a.beyond x h)).symm.trans (a.left x)

def symm (a : Perm n) : Perm n := ⟨a.inv, a.to, a.right, a.left, fun _ h => a.inv_beyond h⟩

/-- Nothing moves. -/
def stay (n : Nat) : Perm n := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- First `a`, then `b`. -/
def comp (a b : Perm n) : Perm n where
  to x := b.to (a.to x)
  inv x := a.inv (b.inv x)
  left x := by rw [b.left, a.left]
  right x := by rw [a.right, b.right]
  beyond x h := by rw [a.beyond x h, b.beyond x h]

def cast (h : m = n) (a : Perm m) : Perm n := ⟨a.to, a.inv, a.left, a.right, fun x hx => a.beyond x (h ▸ hx)⟩

def side (m : Nat) (f g : Nat → Nat) (x : Nat) : Nat := if x < m then f x else m + g (x - m)

theorem side_side {m : Nat} {f f' g g' : Nat → Nat} (hf : ∀ x, x < m → f x < m) (h : ∀ x, f' (f x) = x) (h' : ∀ x, g' (g x) = x)
    (x : Nat) : side m f' g' (side m f g x) = x := by
  unfold side
  by_cases hx : x < m
  · rw [ite_eq_left hx, ite_eq_left (hf x hx), h]
  · rw [ite_eq_right hx, ite_eq_right (by omega), Nat.add_sub_cancel_left, h']; omega

/-- **Two blocks side by side**, each with its own move. -/
def both (a : Perm m) (b : Perm n) : Perm (m + n) where
  to := side m a.to b.to
  inv := side m a.inv b.inv
  left := side_side (fun _ => a.bound) a.left b.left
  right := side_side (fun _ => a.symm.bound) a.right b.right
  beyond x h := by
    unfold side
    rw [ite_eq_right (by omega), b.beyond _ (by omega)]; omega

def across (m n x : Nat) : Nat := if x < m then n + x else if x < m + n then x - m else x

theorem across_across (m n x : Nat) : across n m (across m n x) = x := by
  unfold across
  by_cases h : x < m
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right h]
    by_cases h' : x < m + n
    · rw [ite_eq_left h', ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h', ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Two adjacent blocks exchanged**, each kept in its order. -/
def swap (m n : Nat) : Perm (m + n) where
  to := across m n
  inv := across n m
  left := across_across m n
  right := across_across n m
  beyond x h := by unfold across; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end Perm

/-! ## The generator's order -/

/-- Other labels, and nothing else. -/
def relabel (f : Nat → Nat) : {Γ : Nat} → Src Γ → Src Γ
  | _, .lit b => .lit b
  | _, .var x => .var x
  | _, .free k => .free (f k)
  | _, .pick k b bs => .pick (f k) b bs
  | _, .or k a b => .or (f k) (relabel f a) (relabel f b)
  | _, .bind e body => .bind (relabel f e) (relabel f body)
  | _, .test e t g => .test (relabel f e) (relabel f t) (relabel f g)
  | _, .eq k a b => .eq (f k) (relabel f a) (relabel f b)
  | _, .post a b => .post (relabel f a) (relabel f b)

theorem erase_relabel (f : Nat → Nat) {Γ : Nat} (p : Src Γ) : erase (relabel f p) = erase p := by
  induction p <;> simp only [relabel, erase, *]

/-- **Labels from `k` on, in the generator's order**: operands before the operator, and the branch for `false` before that for
`true`. The second component is the next free label. -/
def _root_.Cleap.REP35.Raw.late : {Γ : Nat} → Raw Γ → Nat → Src Γ × Nat
  | _, .lit b, k => (.lit b, k)
  | _, .var x, k => (.var x, k)
  | _, .free, k => (.free k, k + 1)
  | _, .pick b bs, k => (.pick k b bs, k + 1)
  | _, .or a b, k =>
    let a' := a.late k
    let b' := b.late a'.2
    (.or b'.2 a'.1 b'.1, b'.2 + 1)
  | _, .bind e body, k =>
    let e' := e.late k
    let body' := body.late e'.2
    (.bind e'.1 body'.1, body'.2)
  | _, .test e t f, k =>
    let e' := e.late k
    let f' := f.late e'.2
    let t' := t.late f'.2
    (.test e'.1 t'.1 f'.1, t'.2)
  | _, .eq a b, k =>
    let a' := a.late k
    let b' := b.late a'.2
    (.eq b'.2 a'.1 b'.1, b'.2 + 1)
  | _, .post a b, k =>
    let a' := a.late k
    let b' := b.late a'.2
    (.post a'.1 b'.1, b'.2)

/-- **The translation in one pass**, at fuel `n`, with the generator's labels from `k` on. -/
def _root_.Cleap.REP35.Raw.lateTrans (ι : Names) (n : Nat) : {Γ : Nat} → Raw Γ → (Fin Γ → Bool.L) → Nat → Bool.L × Nat
  | _, .lit b, _, k => (.ofBool b, k)
  | _, .var x, env, k => (env x, k)
  | _, .free, _, k => (.hole (ι.id k), k + 1)
  | _, .pick b bs, _, k => (bits (ι.id k) (b :: bs), k + 1)
  | _, .or a b, env, k =>
    let a' := a.lateTrans ι n env k
    let b' := b.lateTrans ι n env a'.2
    (.choice (ι.id b'.2) [0, 0] fun
      | 0 => a'.1
      | 1 => b'.1
      | _ => .fail, b'.2 + 1)
  | _, .bind e body, env, k =>
    let e' := e.lateTrans ι n env k
    body.lateTrans ι n (push e'.1 env) e'.2
  | _, .test e t f, env, k =>
    let e' := e.lateTrans ι n env k
    let f' := f.lateTrans ι n env e'.2
    let t' := t.lateTrans ι n env f'.2
    (REP31.test t'.1 f'.1 n e'.1, t'.2)
  | _, .eq a b, env, k =>
    let a' := a.lateTrans ι n env k
    let b' := b.lateTrans ι n env a'.2
    (unify (ι.site b'.2) a'.1 b'.1, b'.2 + 1)
  | _, .post a b, env, k =>
    let a' := a.lateTrans ι n env k
    let b' := b.lateTrans ι n env a'.2
    (ensure.L n a'.1 b'.1, b'.2)

theorem lateTrans_eq (ι : Names) (n : Nat) {Γ : Nat} (r : Raw Γ) : ∀ (env : Fin Γ → Bool.L) (k : Nat),
    r.lateTrans ι n env k = ((r.late k).1.lift ι n env, (r.late k).2) := by
  induction r with
  | lit | var | free | pick => exact fun _ _ => rfl
  | or a b iha ihb => intro env k; simp only [Raw.lateTrans, Raw.late, Src.lift, iha, ihb]; rfl
  | eq a b iha ihb | post a b iha ihb => intro env k; simp only [Raw.lateTrans, Raw.late, Src.lift, iha, ihb]
  | bind e body ihe ihb => intro env k; simp only [Raw.lateTrans, Raw.late, Src.lift, ihe, ihb]
  | test e t f ihe iht ihf => intro env k; simp only [Raw.lateTrans, Raw.late, Src.lift, ihe, iht, ihf]

/-- **The bijection**: where the generator puts the label that is at `x` in the order of the text. -/
def _root_.Cleap.REP35.Raw.move : {Γ : Nat} → (r : Raw Γ) → Perm r.size
  | _, .lit _ | _, .var _ => .stay 0
  | _, .free | _, .pick .. => .stay 1
  -- The operator's label goes behind the operands.
  | _, .or a b | _, .eq a b =>
    (((Perm.stay 1).both (a.move.both b.move)).comp (.swap 1 (a.size + b.size))).cast (Nat.add_comm ..)
  | _, .bind e body => e.move.both body.move
  -- The branch for `true` goes behind that for `false`.
  | _, .test e t f => e.move.both ((t.move.both f.move).comp ((Perm.swap t.size f.size)))
  | _, .post a b => a.move.both b.move

/-- **Moving the labels gives the generator's labels.** The program starts at `j` in the old order and at `k` in the new one. -/
theorem late_at {Γ : Nat} (r : Raw Γ) : ∀ (j k : Nat) (f : Nat → Nat), (∀ x, x < r.size → f (j + x) = k + r.move.to x) →
    r.late k = (relabel f (r.alloc j).1, k + r.size) := by
  have parts : ∀ {m n j k : Nat} {f : Nat → Nat} {a : Perm m} {b : Perm n},
      (∀ x, x < m + n → f (j + x) = k + (a.both b).to x) →
      (∀ x, x < m → f (j + x) = k + a.to x) ∧ ∀ x, x < n → f (j + m + x) = k + m + b.to x := by
    intro m n j k f a b h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [h x (by omega)]; exact congrArg (k + ·) (ite_eq_left hx)
    · rw [Nat.add_assoc, h (m + x) (by omega)]
      show k + (if m + x < m then _ else m + b.to (m + x - m)) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_assoc]
  have last : ∀ {m n j k : Nat} {f : Nat → Nat} {a : Perm m} {b : Perm n},
      (∀ x, x < m + n + 1 → f (j + x) = k + (((Perm.stay 1).both (a.both b)).comp (.swap 1 (m + n))).to x) →
      f j = k + (m + n) ∧ ∀ x, x < m + n → f (j + 1 + x) = k + (a.both b).to x := by
    intro m n j k f a b h
    refine ⟨h 0 (by omega), fun x hx => ?_⟩
    rw [Nat.add_assoc, h (1 + x) (by omega)]
    have hb := (a.both b).bound hx
    show k + Perm.across 1 (m + n) (if 1 + x < 1 then _ else 1 + (a.both b).to (1 + x - 1)) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    unfold Perm.across
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  induction r with
  | lit | var => exact fun _ _ _ _ => rfl
  | free => intro j k f h; have : f j = k := h 0 Nat.one_pos; simp only [Raw.late, Raw.alloc, relabel, this, Raw.size]
  | pick => intro j k f h; have : f j = k := h 0 Nat.one_pos; simp only [Raw.late, Raw.alloc, relabel, this, Raw.size]
  | or a b iha ihb | eq a b iha ihb =>
    intro j k f h
    obtain ⟨h₀, h⟩ := last h
    obtain ⟨h₁, h₂⟩ := parts h
    simp only [Raw.late, Raw.alloc, relabel, iha _ _ f h₁, (a.alloc_sites (j + 1)).2, ihb _ _ f h₂, h₀, Raw.size, Nat.add_assoc]
  | bind a b iha ihb | post a b iha ihb =>
    intro j k f h
    obtain ⟨h₁, h₂⟩ := parts h
    simp only [Raw.late, Raw.alloc, relabel, iha _ _ f h₁, (a.alloc_sites j).2, ihb _ _ f h₂, Raw.size, Nat.add_assoc]
  | test e t g ihe iht ihg =>
    intro j k f h
    obtain ⟨h₁, h⟩ := parts h
    have h₂ : ∀ x, x < t.size → f (j + e.size + x) = k + e.size + g.size + t.move.to x := fun x hx => by
      rw [h x (by omega)]
      show _ + Perm.across t.size g.size (if x < t.size then _ else _) = _
      rw [ite_eq_left hx]; unfold Perm.across
      rw [ite_eq_left (t.move.bound hx), ← Nat.add_assoc]
    have h₃ : ∀ x, x < g.size → f (j + e.size + t.size + x) = k + e.size + g.move.to x := fun x hx => by
      rw [Nat.add_assoc _ t.size, h (t.size + x) (by omega)]
      have := g.move.bound hx
      show _ + Perm.across t.size g.size (if t.size + x < t.size then _ else t.size + g.move.to (t.size + x - t.size)) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; unfold Perm.across
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    simp only [Raw.late, Raw.alloc, relabel, ihe _ _ f h₁, (e.alloc_sites j).2, (t.alloc_sites _).2, ihg _ _ f h₃, iht _ _ f h₂,
      Raw.size]
    refine Prod.ext rfl ?_
    show _ = _; omega

/-- **The generator's labels are the moved ones.** -/
theorem late_move (r : Raw 0) : (r.late 0).1 = relabel r.move.to r.label :=
  congrArg Prod.fst (late_at r 0 0 _ fun x _ => by rw [Nat.zero_add, Nat.zero_add])

/-! ## Moving the names in a term -/

section Rename

variable (ρ : Renaming)

/-- Every name in a term, moved. -/
def renL : Bool.L → Bool.L
  | .false => .false
  | .true => .true
  | .choice i ars alts => .choice (ren ρ i) ars fun k => renL (alts k)
  | .fail => .fail
  | .hole i => .hole (ren ρ i)
  | .guard g c x => .guard (ren ρ g) (renC ρ c) (renL x)
  | .cut => .cut

variable {ρ}

theorem ofBool_ren : ∀ b, renL ρ (.ofBool b) = .ofBool b
  | true => rfl
  | false => rfl

theorem test_ren (t f : Bool.L) : ∀ (n : Nat) (b : Bool.L), renL ρ (test t f n b) = test (renL ρ t) (renL ρ f) n (renL ρ b) := by
  have body : ∀ (k k' : Bool.L → Bool.L), (∀ b, renL ρ (k b) = k' (renL ρ b)) → ∀ b,
      renL ρ (test.G t f k b) = test.G (renL ρ t) (renL ρ f) k' (renL ρ b) := by
    intro k k' h b
    induction b with
    | false | true | fail | cut => rfl
    | choice i ars alts ih => exact congrArg (Bool.L.choice _ ars) (funext ih)
    | hole i =>
      show Bool.L.choice _ [0, 0] _ = Bool.L.choice _ [0, 0] _
      refine congrArg (Bool.L.choice _ [0, 0]) (funext fun
        | 0 => h _
        | 1 => h _
        | _ + 2 => rfl)
    | guard g c b ih => exact congrArg (Bool.L.guard _ _) ih
  intro n
  induction n with
  | zero => exact body _ _ fun _ => rfl
  | succ n ih => exact body _ _ ih

theorem ensure_ren (n : Nat) (b x : Bool.L) : renL ρ (ensure.L n b x) = ensure.L n (renL ρ b) (renL ρ x) := by
  rw [ensure_eq, ensure_eq, test_ren]; rfl

theorem unify_ren (s : Supply) (a b : Bool.L) : renL ρ (unify s a b) = unify (ρ.to s) (renL ρ a) (renL ρ b) := by
  -- What a unification does with its bindings commutes too.
  have consts : ∀ {k k' : UnifyK}, (∀ bs, renL ρ (k bs) = k' (renM ρ bs)) → ∀ (c : Nat) (b : Bool.L) (bs : Binds),
      renL ρ (Bool.L.unifyConst c b bs k) = Bool.L.unifyConst c (renL ρ b) (renM ρ bs) k' := by
    intro k k' h c b bs
    induction b with
    | false | true => simp only [renL, Bool.L.unifyConst_false, Bool.L.unifyConst_true]; split; exact h bs; rfl
    | fail | cut => rfl
    | hole j => exact h _
    | choice i ars alts ih => exact congrArg (Bool.L.choice _ ars) (funext ih)
    | guard g c b ih => exact congrArg (Bool.L.guard _ _) ih
  have binds : ∀ {k k' : UnifyK}, (∀ bs, renL ρ (k bs) = k' (renM ρ bs)) → ∀ (i : ID) (b : Bool.L) (bs : Binds),
      renL ρ (Bool.L.bindK i b bs k) = Bool.L.bindK (ren ρ i) (renL ρ b) (renM ρ bs) k' := by
    intro k k' h i b bs
    induction b with
    | false | true => exact h _
    | fail | cut => rfl
    | hole j =>
      show renL ρ (if i = j then _ else _) = if ren ρ i = ren ρ j then _ else _
      by_cases e : i = j
      · rw [ite_eq_left e, ite_eq_left (congrArg _ e)]; exact h bs
      · rw [ite_eq_right e, ite_eq_right fun e' => e ((ren_inj ρ).mp e')]; exact h _
    | choice i ars alts ih => exact congrArg (Bool.L.choice _ ars) (funext ih)
    | guard g c b ih => exact congrArg (Bool.L.guard _ _) ih
  have go : ∀ {k k' : UnifyK}, (∀ bs, renL ρ (k bs) = k' (renM ρ bs)) → ∀ (a : Bool.L) (bs : Binds),
      renL ρ (Bool.L.unifyK a b bs k) = Bool.L.unifyK (renL ρ a) (renL ρ b) (renM ρ bs) k' := by
    intro k k' h a bs
    induction a with
    | false => exact consts h 0 b bs
    | true => exact consts h 1 b bs
    | fail | cut => rfl
    | hole i => exact binds h i b bs
    | choice i ars alts ih => exact congrArg (Bool.L.choice _ ars) (funext ih)
    | guard g c a ih => exact congrArg (Bool.L.guard _ _) ih
  refine go (fun bs => ?_) a []
  cases bs with
  | nil => rfl
  | cons e bs =>
    show Bool.L.guard _ (.bind (renM ρ (e :: bs).reverse)) .true = .guard _ (.bind (renM ρ (e :: bs)).reverse) .true
    unfold renM; rw [List.map_reverse]; rfl

/-- **Other labels in the source are other names in the term**, at every fuel. -/
theorem relabel_lift {ι ι' : Names} {f : Nat → Nat} (h : ∀ k, ρ.to (ι.site k) = ι'.site (f k)) (n : Nat) {Γ : Nat} (p : Src Γ) :
    ∀ env : Fin Γ → Bool.L, (relabel f p).lift ι' n (fun x => renL ρ (env x)) = renL ρ (p.lift ι n env) := by
  have hi : ∀ k, ren ρ (ι.id k) = ι'.id (f k) := fun k => congrArg ID.prog (h k)
  induction p with
  | lit b => exact fun _ => (ofBool_ren b).symm
  | var x => exact fun _ => rfl
  | free k => exact fun _ => congrArg Bool.L.hole (hi k).symm
  | pick k b bs =>
    intro env
    show bits _ _ = Bool.L.choice _ _ _
    rw [hi]; unfold bits
    refine congrArg (Bool.L.choice _ _) (funext fun q => ?_)
    show _ = renL ρ (match nth (b :: bs) q with
      | some b => .ofBool b
      | none => .fail)
    cases nth (b :: bs) q with
    | none => rfl
    | some b => exact (ofBool_ren b).symm
  | or k a b iha ihb =>
    intro env
    show Bool.L.choice _ [0, 0] _ = Bool.L.choice _ [0, 0] _
    rw [hi]
    exact congrArg (Bool.L.choice _ [0, 0]) (funext fun
      | 0 => iha env
      | 1 => ihb env
      | _ + 2 => rfl)
  | bind e body ihe ihb =>
    intro env
    show (relabel f body).lift ι' n (push ((relabel f e).lift ι' n _) _) = renL ρ (body.lift ι n (push _ env))
    rw [ihe, ← ihb]
    exact congrArg _ (funext fun
      | ⟨0, _⟩ => rfl
      | ⟨_ + 1, _⟩ => rfl)
  | test e t g ihe iht ihg =>
    intro env; simp only [relabel, Src.lift, ihe, iht, ihg]; exact (test_ren _ _ n _).symm
  | eq k a b iha ihb =>
    intro env; simp only [relabel, Src.lift, iha, ihb]; rw [← h]; exact (unify_ren _ _ _).symm
  | post a b iha ihb =>
    intro env; simp only [relabel, Src.lift, iha, ihb]; exact (ensure_ren n _ _).symm

/-! ## The search with moved names -/

variable (ρ) in
def renP : Probe Bool.L → Probe Bool.L
  | .value v => .value (renL ρ v)
  | .need i ars => .need (ren ρ i) ars
  | .assume i D => .assume (ren ρ i) (renM ρ D)
  | .fail => .fail
  | .cut => .cut

theorem probe_ren (D : DecisionMap) (t : Bool.L) : Bool.L.probe (renM ρ D) (renL ρ t) = renP ρ (Bool.L.probe D t) := by
  induction t with
  | false | true | fail | cut => rfl
  | choice i ars alts ih =>
    simp only [renL, Bool.L.probe, REP13.canon_ren, REP13.lookup_ren]
    cases D.lookup (D.canon i) with
    | none => rfl
    | some d =>
      have hp : (renD ρ d).pick ars = d.pick ars := by cases d <;> rfl
      simp only [Option.map_some, hp]
      cases d.pick ars with
      | none => rfl
      | some k => exact ih k
  | hole i =>
    simp only [renL, Bool.L.probe, Bool.L.resolve, REP13.canon_ren, REP13.lookup_ren]
    cases D.lookup (D.canon i) with
    | none => rfl
    | some d => cases d with
      | alias => rfl
      | ctor k a => match k, a with
        | 0, 0 | 1, 0 | 0, _ + 1 | 1, _ + 1 | _ + 2, _ => rfl
  | guard g c x ih =>
    simp only [renL, Bool.L.probe]
    cases c with
    | atom => rfl
    | bind bs =>
      show (match checkConstraint (renM ρ D) (.bind (renM ρ bs)) with
        | .ok => Bool.L.probe (renM ρ D) (renL ρ x)
        | .bad => .fail
        | .atom => .cut
        | .missing j D' => .assume j D') = _
      rw [REP13.check_ren]
      cases checkConstraint D (.bind bs) with
      | ok => exact ih
      | _ => rfl

variable (ρ)

def renAnswer (a : Answer Bool.L) : Answer Bool.L := ⟨renL ρ a.value, renM ρ a.map⟩

/-- **A reply with the names moved.** The order, the flags and the number of nodes stay. -/
def renResult (r : Result Bool.L) : Result Bool.L := ⟨r.answers.map (renAnswer ρ), r.flags, r.nodes⟩

variable {ρ}

theorem visit_ren (t : Bool.L) (D : DecisionMap) (r : Result Bool.L) :
    visit (renL ρ t) (renM ρ D) (renResult ρ r) = ((visit t D r).1.map (renM ρ), renResult ρ (visit t D r).2) := by
  have p : Normalize.probe (renM ρ D) (renL ρ t) = renP ρ (Normalize.probe D t) := probe_ren D t
  have maps : ∀ (i : ID) (ars : List Nat) (k : Nat),
      branchMaps (ren ρ i) (renM ρ D) k ars = (branchMaps i D k ars).map (renM ρ) := by
    intro i ars
    induction ars with
    | nil => exact fun _ => rfl
    | cons a ars ih => exact fun k => congrArg (_ :: ·) (ih (k + 1))
  unfold visit
  rw [p]
  cases Normalize.probe D t with
  | need i ars => exact Prod.ext (maps i ars 0) rfl
  | _ => rfl

theorem bfs_ren (t : Bool.L) : ∀ (b : Nat) (F B : List DecisionMap) (r : Result Bool.L),
    bfs (renL ρ t) b (F.map (renM ρ)) (B.map (renM ρ)) (renResult ρ r) = renResult ρ (bfs t b F B r)
  | 0, F, B, r => by cases F <;> cases B <;> rfl
  | b + 1, D :: F, B, r => by
    simp only [List.map_cons, bfs, visit_ren]
    rw [← List.map_reverse, ← List.map_append]
    exact bfs_ren t b _ _ _
  | b + 1, [], B, r => by
    simp only [List.map_nil, bfs, ← List.map_reverse]
    cases B.reverse with
    | nil => rfl
    | cons D F =>
      simp only [List.map_cons, visit_ren, ← List.map_reverse]
      exact bfs_ren t b F _ _

/-- **The search doesn't see which names the draws have**: at every fuel and budget the reply is the same, with moved names. -/
theorem searchAt_ren {P Q : Program Bool.L} {n : Nat} (h : Q n Supply.root = renL ρ (P n Supply.root)) (budget : Nat) :
    searchAt Q n budget = renResult ρ (searchAt P n budget) := by
  unfold searchAt
  rw [h]
  have := bfs_ren (ρ := ρ) (P n Supply.root) budget [[]] [] ⟨[], Flags.none, 0⟩
  simp only [List.map_cons, List.map_nil] at this
  rw [show renM ρ [] = [] from rfl, show renResult ρ ⟨[], Flags.none, 0⟩ = ⟨[], Flags.none, 0⟩ from rfl] at this
  rw [this]
  exact congrArg (fun l => Result.mk l _ _) List.map_reverse.symm

/-! ## Shares -/

variable (ρ) in
def renW (W : World) : World := W.map fun e => (ren ρ e.1, e.2)

theorem share_ren (D : DecisionMap) : ∀ W : World, share (renW ρ W) (renM ρ D) = share W D
  | [] => rfl
  | (i, n) :: W => by
    show (if (DecisionMap.lookup (renM ρ D) (ren ρ i)).isSome then 1 else n) * share (renW ρ W) (renM ρ D) = _
    rw [REP13.lookup_ren, share_ren D W, Option.isSome_map]; rfl

theorem bit_ren (a : Answer Bool.L) : bit (renAnswer ρ a) = bit a := by
  obtain ⟨v, D⟩ := a; cases v <;> rfl

/-- **Moved answers in a moved world have the old shares**, for each value. -/
theorem shares_ren (W : World) (v : Bool) (l : List (Answer Bool.L)) :
    shares (renW ρ W) (occurrences bit v (l.map (renAnswer ρ))) = shares W (occurrences bit v l) := by
  unfold shares occurrences
  rw [List.filter_map, List.map_map]
  simp only [Function.comp_def, bit_ren]
  exact congrArg List.sum (List.map_congr_left fun a _ => share_ren a.map W)

end Rename

/-! ## The generator's order and the order of the text -/

/-- A bijection of the numbers moves the sites of the supply `s`, and no other name. -/
def sites {n : Nat} (s : Supply) (a : Perm n) : Renaming :=
  let go (f : Nat → Nat) : Supply → Supply
    | [] => []
    | k :: t => if t = s then f k :: t else k :: t
  have back {f g : Nat → Nat} (h : ∀ x, g (f x) = x) : ∀ r, go g (go f r) = r
    | [] => rfl
    | k :: t => by
      by_cases e : t = s
      · simp only [go, ite_eq_left e, h]
      · simp only [go, ite_eq_right e]
  ⟨go a.to, go a.inv, back a.left, back a.right⟩

theorem sites_at {n : Nat} (s : Supply) (a : Perm n) (k : Nat) :
    (sites s a).to ((Names.at s).site k) = (Names.at s).site (a.to k) :=
  ite_eq_left rfl

/-- The program that the runtime searches, with the generator's labels. -/
def _root_.Cleap.REP35.Raw.lateRun (r : Raw 0) : Program Bool.L := fun n s => (r.lateTrans (.at s) n nobody 0).1
/-- Its world. -/
def _root_.Cleap.REP35.Raw.lateWorld (ι : Names) (r : Raw 0) : World := (r.late 0).1.world ι

/-- **The two translations differ only in the names**, at every fuel and supply. -/
theorem late_trans (r : Raw 0) (n : Nat) (s : Supply) : r.lateRun n s = renL (sites s r.move) (r.run n s) := by
  show (r.lateTrans _ n nobody 0).1 = renL _ (r.trans _ n nobody 0).1
  rw [lateTrans_eq, Raw.trans_eq]
  show (r.late 0).1.lift _ n nobody = renL _ (r.label.lift _ n nobody)
  rw [late_move, ← relabel_lift (sites_at s r.move) n r.label nobody]
  exact congrArg _ (funext fun x => nomatch x)

/-- **The search**: the same reply with moved names, at every fuel and budget, for a program started at any place `s`. -/
theorem late_search (r : Raw 0) (s : Supply) (n budget : Nat) :
    searchAt (fun n _ => r.lateRun n s) n budget = renResult (sites s r.move) (searchAt (fun n _ => r.run n s) n budget) :=
  searchAt_ren (late_trans r n s) budget

/-- **What a client sees without the names** is equal: the values in their order, the flags and the number of nodes. -/
theorem late_visible (r : Raw 0) (s : Supply) (n budget : Nat) :
    let new := searchAt (fun n _ => r.lateRun n s) n budget
    let old := searchAt (fun n _ => r.run n s) n budget
    new.answers.map bit = old.answers.map bit ∧ new.flags = old.flags ∧ new.nodes = old.nodes := by
  dsimp only
  rw [late_search]
  refine ⟨?_, rfl, rfl⟩
  show (List.map _ _).map _ = _
  rw [List.map_map]; exact List.map_congr_left fun a _ => bit_ren a

theorem relabel_draws (f : Nat → Nat) {Γ : Nat} (p : Src Γ) : (relabel f p).draws = p.draws.map fun d => (f d.1, d.2) := by
  induction p <;> simp only [relabel, Src.draws, List.map_append, List.map_cons, List.map_nil, *]

/-- **The world**: the same draws with moved names. -/
theorem late_world (r : Raw 0) (s : Supply) : r.lateWorld (.at s) = renW (sites s r.move) (r.world (.at s)) := by
  unfold Raw.lateWorld Raw.world Src.world Src.worldOf renW
  rw [late_move, relabel_draws, List.map_map, List.map_map]
  exact List.map_congr_left fun d _ => Prod.ext (congrArg ID.prog (sites_at s r.move d.1).symm) rfl

/-- **Each value keeps its share**, at every fuel and budget, whether the search was cut or not, and whether anything reads the
result or not. -/
theorem late_shares (r : Raw 0) (s : Supply) (n budget : Nat) (v : Bool) :
    shares (r.lateWorld (.at s)) (occurrences bit v (searchAt (fun n _ => r.lateRun n s) n budget).answers) =
      shares (r.world (.at s)) (occurrences bit v (searchAt (fun n _ => r.run n s) n budget).answers) := by
  rw [late_search, late_world]; exact shares_ren _ v _

/-- **The generator's labels are fresh too.** -/
theorem late_fresh (r : Raw 0) : (r.late 0).1.Fresh := by
  unfold Src.Fresh
  rw [late_move, relabel_draws, List.map_map]
  have : (r.label.draws.map Prod.fst).Nodup := r.alloc_fresh 0
  rw [show (Prod.fst ∘ fun d : Nat × Nat => (r.move.to d.1, d.2)) = r.move.to ∘ Prod.fst from rfl, ← List.map_map]
  exact List.pairwise_map.mpr (this.imp fun h e => h (r.move.inj e))

end Cleap.REP85
