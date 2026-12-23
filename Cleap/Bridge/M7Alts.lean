import Cleap.Source.Checked
import Cleap.Source.Recursion
import Cleap.Source.Renaming
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.M7Alts: the alternatives of a term, each with its own guards (step M7.3)

doc/TASK-M7.md X7 to X9, H3. An alternative of a term is a term again, one without the choices: the same
unknowns, the guards met on its path, and its result. So everything that reads a guarded sum reads an
alternative, and the guards belong to the alternative.

* `alts`: the list, computed from the term, with the path of decisions of each entry. `alts_iff` (H3): a
  term derives a value exactly when one of its alternatives does. For every term: a choice below a
  construct that `alts` doesn't enter stays in the entry, which readers then refuse.
* A **shared** choice (`let c := A <|> B; e`) is decided once: its entries are `let c := A; e'` and
  `let c := B; e'`, so every read of `c` in one entry is of one side (X8). The path has one decision for it.
* `elim`: such a `let` of a number, a variable or a successor of these is substituted, so that an entry has
  the form `unknowns; guards; sum`. `elim_iff`: this changes no derivation, for undefined values too.
* `lines`: the alternatives in that form.
-/

namespace Cleap.Bridge.Alts

open Cleap.Source

/-! ## The alternatives -/

/-- **The alternatives of a term**, each with its path: for every choice met, in order, `false` for the
left side and `true` for the right. -/
def alts : {Γ : Ctx} → {a : Ty} → Tm Γ a → List (List Bool × Tm Γ a)
  | _, _, .choice e₁ e₂ => (alts e₁).map (fun p => (false :: p.1, p.2)) ++ (alts e₂).map (fun p => (true :: p.1, p.2))
  | _, _, .guard c e => (alts e).map fun p => (p.1, .guard c p.2)
  | _, _, .let_ e₁ e₂ => (alts e₁).flatMap fun p => (alts e₂).map fun q => (p.1 ++ q.1, .let_ p.2 q.2)
  | _, _, .succ e => (alts e).map fun p => (p.1, .succ p.2)
  | _, _, e => [([], e)]

/-- **H3.** A term derives a value exactly when one of its alternatives does. -/
theorem alts_iff {Γ : Ctx} {a : Ty} (e : Tm Γ a) :
    ∀ {ρ : Env Γ} {v : Val a}, Derives ρ e v ↔ ∃ p ∈ alts e, Derives ρ p.2 v := by
  induction e with
  | choice e₁ e₂ ih₁ ih₂ =>
    intro ρ v
    rw [Derives.choice_iff, ih₁, ih₂]
    constructor
    · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), h⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), h⟩
    · rintro ⟨_, hp, h⟩
      rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      · exact .inl ⟨p, hp', h⟩
      · exact .inr ⟨p, hp', h⟩
  | guard c e _ ih =>
    intro ρ v
    constructor
    · intro h
      cases h with
      | bot =>
        obtain ⟨p, hp, -⟩ := (ih (ρ := ρ)).mp .bot
        exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, .bot⟩
      | guard hc he =>
        obtain ⟨p, hp, h⟩ := ih.mp he
        exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, .guard hc h⟩
    · rintro ⟨_, hp, h⟩
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      cases h with
      | bot => exact .bot
      | guard hc he => exact .guard hc (ih.mpr ⟨p, hp', he⟩)
  | let_ e₁ e₂ ih₁ ih₂ =>
    intro ρ v
    rw [Derives.let_iff]
    constructor
    · rintro ⟨u, h₁, h₂⟩
      obtain ⟨p, hp, h₁⟩ := ih₁.mp h₁
      obtain ⟨q, hq, h₂⟩ := ih₂.mp h₂
      exact ⟨_, List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩, .let_ h₁ h₂⟩
    · rintro ⟨_, hp, h⟩
      obtain ⟨p, hp₁, hq⟩ := List.mem_flatMap.mp hp
      obtain ⟨q, hq₂, rfl⟩ := List.mem_map.mp hq
      obtain ⟨u, h₁, h₂⟩ := Derives.let_iff.mp h
      exact ⟨u, ih₁.mpr ⟨p, hp₁, h₁⟩, ih₂.mpr ⟨q, hq₂, h₂⟩⟩
  | succ e ih =>
    intro ρ v
    constructor
    · intro h
      cases h with
      | bot =>
        obtain ⟨p, hp, -⟩ := (ih (ρ := ρ)).mp .bot
        exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, .bot⟩
      | succ he =>
        obtain ⟨p, hp, h⟩ := ih.mp he
        exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, .succ h⟩
    · rintro ⟨_, hp, h⟩
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      cases h with
      | bot => exact .bot
      | succ he => exact .succ (ih.mpr ⟨p, hp', he⟩)
  | _ => intro ρ v; exact ⟨fun h => ⟨_, .head _, h⟩, fun ⟨_, hp, h⟩ => by cases hp with
      | head => exact h
      | tail _ hp => cases hp⟩

/-! ## A bound number substituted -/

/-- What a variable stands for: a variable, or a number `k` more than a variable or than zero. -/
inductive Im (Δ : Ctx) : Ty → Type where
  | var {a : Ty} (x : Var Δ a) : Im Δ a
  | up (k : Nat) (x : Option (Var Δ .nat)) : Im Δ .nat

/-- `k` successors of a term. -/
def ups {Δ : Ctx} : Nat → Tm Δ .nat → Tm Δ .nat
  | 0, e => e
  | k + 1, e => .succ (ups k e)

def Val.ups : Nat → Val .nat → Val .nat
  | 0, v => v
  | k + 1, v => .succ (Val.ups k v)

def Im.tm {Δ : Ctx} : {a : Ty} → Im Δ a → Tm Δ a
  | _, .var x => .var x
  | _, .up k (some x) => ups k (.var x)
  | _, .up k none => ups k .nzero

def Im.val {Δ : Ctx} (σ : Env Δ) : {a : Ty} → Im Δ a → Val a
  | _, .var x => σ.get x
  | _, .up k (some x) => Val.ups k (σ.get x)
  | _, .up k none => Val.ups k .nzero

def Im.succ {Δ : Ctx} : Im Δ .nat → Im Δ .nat
  | .var x => .up 1 (some x)
  | .up k x => .up (k + 1) x

def Im.skip {Δ : Ctx} {b : Ty} : {a : Ty} → Im Δ a → Im (b :: Δ) a
  | _, .var x => .var (.there x)
  | _, .up k x => .up k (x.map .there)

theorem Im.succ_val {Δ : Ctx} {σ : Env Δ} (i : Im Δ .nat) : i.succ.val σ = .succ (i.val σ) := by
  cases i with
  | var x => rfl
  | up k x => cases x <;> rfl

theorem Im.skip_val {Δ : Ctx} {σ : Env Δ} {a b : Ty} (u : Val b) (i : Im Δ a) :
    i.skip.val (.cons u σ) = i.val σ := by
  cases i with
  | var x => rfl
  | up k x => cases x <;> rfl

theorem ups_iff {Δ : Ctx} {σ : Env Δ} {e : Tm Δ .nat} {w : Val .nat}
    (h : ∀ v, Derives σ e v ↔ v ⊑ w) : ∀ (k : Nat) (v : Val .nat), Derives σ (ups k e) v ↔ v ⊑ Val.ups k w
  | 0, v => h v
  | k + 1, v => by
    show Derives σ (.succ _) v ↔ v ⊑ .succ _
    rw [Derives.succ_iff]
    simp only [ups_iff h k]
    constructor
    · rintro (rfl | ⟨u, rfl, h⟩)
      · exact .bot
      · exact .succ h
    · intro h
      cases h with
      | bot => exact .inl rfl
      | succ h => exact .inr ⟨_, rfl, h⟩

theorem Im.tm_iff {Δ : Ctx} {σ : Env Δ} {a : Ty} (i : Im Δ a) (v : Val a) :
    Derives σ i.tm v ↔ v ⊑ i.val σ := by
  have hz : ∀ v, Derives σ (.nzero : Tm Δ .nat) v ↔ v ⊑ .nzero := fun _ => Derives.nzero_iff
  cases i with
  | var x => exact Derives.var_iff
  | up k x =>
    cases x with
    | none => exact ups_iff hz k v
    | some x => exact ups_iff (fun _ => Derives.var_iff) k v

/-- A number term that is a variable or a constant, or a successor of one. -/
def image? {Δ : Ctx} : {a : Ty} → Tm Δ a → Option (Im Δ a)
  | _, .var x => some (.var x)
  | _, .nzero => some (.up 0 none)
  | _, .succ e => (image? e).map Im.succ
  | _, _ => none

theorem image?_iff {Δ : Ctx} {σ : Env Δ} {a : Ty} {e : Tm Δ a} {i : Im Δ a} (h : image? e = some i)
    (v : Val a) : Derives σ e v ↔ v ⊑ i.val σ := by
  induction e with
  | var x => cases h; exact Derives.var_iff
  | nzero => cases h; exact Im.tm_iff (.up 0 none) v
  | succ e ih =>
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Im.succ_val]
    exact ups_iff (ih hj) 1 v
  | _ => cases h

/-- A substitution of images for variables. -/
abbrev Sb (Γ Δ : Ctx) : Type := (a : Ty) → Var Γ a → Im Δ a

/-- One more binding on both sides. -/
def Sb.lift {Γ Δ : Ctx} {b : Ty} (s : Sb Γ Δ) : Sb (b :: Γ) (b :: Δ)
  | _, .here => .var .here
  | a, .there x => (s a x).skip

/-- A binding replaced by an image. -/
def Sb.bind {Γ Δ : Ctx} {b : Ty} (s : Sb Γ Δ) (i : Im Δ b) : Sb (b :: Γ) Δ
  | _, .here => i
  | a, .there x => s a x

/-- The environments agree along a substitution. -/
def Agree {Γ Δ : Ctx} (s : Sb Γ Δ) (ρ : Env Γ) (σ : Env Δ) : Prop :=
  ∀ (a : Ty) (x : Var Γ a), ρ.get x = (s a x).val σ

theorem Agree.lift {Γ Δ : Ctx} {b : Ty} {s : Sb Γ Δ} {ρ : Env Γ} {σ : Env Δ} (h : Agree s ρ σ)
    (u : Val b) : Agree s.lift (.cons u ρ) (.cons u σ) := by
  intro a x
  cases x with
  | here => rfl
  | there x => exact (h a x).trans (Im.skip_val u _).symm

theorem Agree.bind {Γ Δ : Ctx} {b : Ty} {s : Sb Γ Δ} {ρ : Env Γ} {σ : Env Δ} (h : Agree s ρ σ)
    (i : Im Δ b) : Agree (s.bind i) (.cons (i.val σ) ρ) σ := by
  intro a x
  cases x with
  | here => rfl
  | there x => exact h a x

/-- A term of an atom, as terms over the images' variables and a constant. -/
def Im.lin {Δ : Ctx} (c : Int) : Im Δ .nat → List (Int × Var Δ .nat) × Int
  | .var x => ([(c, x)], 0)
  | .up k (some x) => ([(c, x)], c * k)
  | .up k none => ([], c * k)

/-- An atom's terms under a substitution. -/
def linSb {Γ Δ : Ctx} (s : Sb Γ Δ) : List (Int × Var Γ .nat) → List (Int × Var Δ .nat) × Int
  | [] => ([], 0)
  | (c, x) :: ts => (((s _ x).lin c).1 ++ (linSb s ts).1, ((s _ x).lin c).2 + (linSb s ts).2)

theorem num?_ups (k : Nat) (v : Val .nat) : (Val.ups k v).num? = v.num?.map (· + k) := by
  induction k with
  | zero => show v.num? = _; cases v.num? <;> rfl
  | succ k ih =>
    show (Val.ups k v).num?.map (· + 1) = _
    rw [ih]; cases v.num? <;> rfl

theorem linSb_val {Γ Δ : Ctx} {s : Sb Γ Δ} {ρ : Env Γ} {σ : Env Δ} (h : Agree s ρ σ) :
    ∀ ts, linVal ρ ts = (linVal σ (linSb s ts).1).map (· + (linSb s ts).2)
  | [] => rfl
  | (c, x) :: ts => by
    have hx : (ρ.get x).num? = ((s _ x).val σ).num? := by rw [h]
    simp only [linVal, linSb, hx, linSb_val h ts]
    generalize s _ x = i
    cases i with
    | var y =>
      simp only [Im.lin, Im.val, List.cons_append, List.nil_append, linVal]
      cases (σ.get y).num? <;> cases linVal σ (linSb s ts).1 <;> simp only [Option.map_some, Option.map_none]
      rw [Int.zero_add, Int.add_assoc]
    | up k y =>
      cases y with
      | none =>
        have : (Val.ups k .nzero).num? = some k := by rw [num?_ups]; simp only [Val.num?, Option.map_some, Nat.zero_add]
        simp only [Im.lin, Im.val, this, List.nil_append]
        cases linVal σ (linSb s ts).1 <;> simp only [Option.map_some, Option.map_none]
        congr 1; omega
      | some y =>
        simp only [Im.lin, Im.val, num?_ups, List.cons_append, List.nil_append, linVal]
        cases (σ.get y).num? <;> cases linVal σ (linSb s ts).1 <;> simp only [Option.map_some, Option.map_none]
        rename_i n t
        congr 1
        have : c * ((n + k : Nat) : Int) = c * n + c * k := by rw [Int.natCast_add, Int.mul_add]
        omega

/-- **The bound numbers of a term substituted**: on unknowns, guards and sums; `none` elsewhere. -/
def elim : {Γ Δ : Ctx} → {a : Ty} → Sb Γ Δ → Tm Γ a → Option (Tm Δ a)
  | _, _, _, s, .var x => some (s _ x).tm
  | _, _, _, _, .nzero => some .nzero
  | _, _, _, s, .succ e => (elim s e).map .succ
  | _, _, _, s, .recNat e z (.succ (.var .here)) =>
    match elim s e, elim s z with
    | some e', some z' => some (.recNat e' z' (.succ (.var .here)))
    | _, _ => none
  | _, _, _, s, .guard (.atom rel ts k) e => (elim s e).map (.guard (.atom rel (linSb s ts).1 ((linSb s ts).2 + k)))
  | _, _, _, s, .let_ .free t => (elim s.lift t).map (.let_ .free)
  | _, _, _, s, .let_ e₁ t =>
    match elim s e₁ with
    | some e₁' => match image? e₁' with
      | some i => elim (s.bind i) t
      | none => none
    | none => none
  | _, _, _, _, _ => none

/-- **Substitution changes no derivation**, for undefined values too. -/
theorem elim_iff {Γ Δ : Ctx} {a : Ty} {s : Sb Γ Δ} {e : Tm Γ a} :
    ∀ {e' : Tm Δ a}, elim s e = some e' → ∀ {ρ : Env Γ} {σ : Env Δ}, Agree s ρ σ →
      ∀ v, Derives ρ e v ↔ Derives σ e' v := by
  fun_induction elim s e with
  | case1 => intro e' h ρ σ hs v; cases h; rw [Im.tm_iff, Derives.var_iff, hs]
  | case2 => intro e' h ρ σ hs v; cases h; rw [Derives.nzero_iff, Derives.nzero_iff]
  | case3 _ _ _ ih =>
    intro e' h ρ σ hs v
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Derives.succ_iff, ih ht hs]
  | case4 =>
    rename_i z _ _ z' hz he ihe ihz
    intro e' h ρ σ hs v
    cases h
    have hi : ∀ (n v : Val .nat), Iter ρ z (.succ (.var .here)) n v ↔ Iter σ z' (.succ (.var .here)) n v := by
      intro n v
      constructor
      · intro hh
        induction hh with
        | bot => exact .bot
        | zero h => exact .zero ((ihz hz hs _).mp h)
        | succ _ hf ih => exact .succ ih (by simpa only [Derives.succ_iff, Derives.var_iff, Env.get] using hf)
      · intro hh
        induction hh with
        | bot => exact .bot
        | zero h => exact .zero ((ihz hz hs _).mpr h)
        | succ _ hf ih => exact .succ ih (by simpa only [Derives.succ_iff, Derives.var_iff, Env.get] using hf)
    simp only [Derives.recNat_iff, ihe he hs, hi]
  | case6 =>
    rename_i ih
    intro e' h ρ σ hs v
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Derives.guard_iff, Derives.guard_iff, Derives.atom_one_iff, Derives.atom_one_iff, ih ht hs, linSb_val hs]
    refine or_congr_right (and_congr_left fun _ => ?_)
    constructor
    · rintro ⟨_, h, ht⟩
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨w, hw, by rw [← Int.add_assoc]; exact ht⟩
    · rintro ⟨w, hw, ht⟩
      exact ⟨_, by rw [hw]; rfl, by rw [Int.add_assoc]; exact ht⟩
  | case7 =>
    rename_i ih
    intro e' h ρ σ hs v
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Derives.let_iff, Derives.let_iff]
    exact exists_congr fun u => and_congr ⟨fun _ => .free, fun _ => .free⟩ (ih ht (hs.lift u) v)
  | case8 =>
    rename_i h1 i hi ih₁ ih₂
    intro e' h ρ σ hs v
    rw [Derives.let_iff]
    constructor
    · rintro ⟨u, hu, ht⟩
      have hu := (image?_iff hi u).mp ((ih₁ h1 hs u).mp hu)
      refine (ih₂ h (hs.bind i) v).mp (ht.env_mono fun a x => ?_)
      cases x with
      | here => exact hu
      | there x => exact Le.refl _
    · intro ht
      exact ⟨_, (ih₁ h1 hs _).mpr ((image?_iff hi _).mpr (Le.refl _)), (ih₂ h (hs.bind i) v).mpr ht⟩
  | _ => intro e' h; cases h

/-- The substitution that changes nothing. -/
def Sb.id {Γ : Ctx} : Sb Γ Γ := fun _ x => .var x

/-- An alternative with its bound numbers substituted, or as it is where `elim` doesn't read it. -/
def line {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := (elim Sb.id e).getD e

theorem line_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} (e : Tm Γ a) (v : Val a) :
    Derives ρ e v ↔ Derives ρ (line e) v := by
  unfold line
  cases h : elim Sb.id e with
  | none => exact Iff.rfl
  | some e' => exact elim_iff h (fun _ _ => rfl) v

/-- **The lines of a term** (X7, X9): its alternatives, each with its path, as `unknowns; guards; result`. -/
def lines {Γ : Ctx} {a : Ty} (e : Tm Γ a) : List (List Bool × Tm Γ a) :=
  (alts e).map fun p => (p.1, line p.2)

/-- **H3 for the lines.** -/
theorem lines_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} (e : Tm Γ a) (v : Val a) :
    Derives ρ e v ↔ ∃ p ∈ lines e, Derives ρ p.2 v := by
  rw [alts_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, (line_iff _ v).mp h⟩
  · rintro ⟨_, hp, h⟩
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact ⟨p, hp', (line_iff _ v).mpr h⟩

end Cleap.Bridge.Alts

