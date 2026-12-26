import Cleap.Bridge.REP41Types

/-!
# Cleap.Bridge.REP41Shared: observations whose fields share an unknown (step REP41)

doc/TASK-LEAN-AFTER-692.md, "REP41"; doc/DESIGN.md D24, Q22. `REP41Types` multiplies over the fields of a constructor that was
read. That needs fields that are independent. Here two fields may be the same unknown, at any two places and depths.

* `Pat Γ t`: what is known of a value, with a **name** at each unread place. `Γ` gives the types of the names. `Env Γ` gives each
  name a value, and `p.inst σ` is the value that results. `p.agrees v`: some environment gives `v`.
* **`count_pat`: the number of values is the product over the names that occur, each taken once** (`share`), however often and
  wherever a name occurs.
* **`count_pair`**: for two fields, the count times the sizes of the names that they share is the product of the two counts. So
  the product counts each shared name once too often.
* **`independent_iff`: what prevents the multiplication.** The values of the two fields can be combined freely exactly if every
  name that they share has a type with one value.
* `count_family`: patterns that exclude each other add up. This is how an alias to a field that may not exist is counted: one
  pattern for each constructor.
* `erase`: forgetting the names gives an observation of `REP41Types`, whose count can only be larger (`count_erase`).
-/

namespace Cleap.REP41

/-! ## Comparing values and listings -/

/-- Whether two values are the same. -/
def same : {k : Kind} → {t : Ty k} → Val t → Val t → Bool
  | _, _, .con v, .con v' => same v v'
  | _, _, .here v, .here v' => same v v'
  | _, _, .here _, .there _ => false
  | _, _, .there _, .here _ => false
  | _, _, .there v, .there v' => same v v'
  | _, _, .unit, .unit => true
  | _, _, .pair v w, .pair v' w' => same v v' && same w w'

theorem same_refl : ∀ {k : Kind} {t : Ty k} (v : Val t), same v v = true
  | _, _, .con v => same_refl v
  | _, _, .here v => same_refl v
  | _, _, .there v => same_refl v
  | _, _, .unit => rfl
  | _, _, .pair v w => by simp only [same, same_refl v, same_refl w, Bool.and_self]

theorem eq_of_same : ∀ {k : Kind} {t : Ty k} (v v' : Val t), same v v' = true → v = v'
  | _, _, .con v, .con v', h => congrArg _ (eq_of_same v v' h)
  | _, _, .here v, .here v', h => congrArg _ (eq_of_same v v' h)
  | _, _, .there v, .there v', h => congrArg _ (eq_of_same v v' h)
  | _, _, .unit, .unit, _ => rfl
  | _, _, .pair v w, .pair v' w', h => by
    have h := (Bool.and_eq_true _ _).mp h
    rw [eq_of_same v v' h.1, eq_of_same w w' h.2]

theorem same_iff {k : Kind} {t : Ty k} (v v' : Val t) : same v v' = true ↔ v = v' :=
  ⟨eq_of_same v v', fun h => h ▸ same_refl v⟩

/-- A listing without repetitions is no longer than one that contains it. -/
theorem length_le_of_mem {α : Type} : ∀ {l l' : List α}, l.Nodup → (∀ x ∈ l, x ∈ l') → l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, l', hn, h => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (h x List.mem_cons_self)
    have hn := List.nodup_cons.mp hn
    have := length_le_of_mem (l := l) (l' := a ++ b) hn.2 fun y hy => by
      rcases List.mem_append.mp (h y (List.mem_cons_of_mem _ hy)) with hm | hm
      · exact List.mem_append_left _ hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact (hn.1 hy).elim
        · exact List.mem_append_right _ hm
    simp only [List.length_append, List.length_cons] at this ⊢; omega

/-! ## Names and environments -/

/-- A name of the context, with its type. -/
inductive Var : List (Ty .type) → Ty .type → Type
  | z {Γ : List (Ty .type)} {t : Ty .type} : Var (t :: Γ) t
  | s {Γ : List (Ty .type)} {t t' : Ty .type} : Var Γ t → Var (t' :: Γ) t

/-- The place of a name in the context. -/
def Var.idx : {Γ : List (Ty .type)} → {t : Ty .type} → Var Γ t → Nat
  | _, _, .z => 0
  | _, _, .s x => x.idx + 1

/-- A value for each name. -/
inductive Env : List (Ty .type) → Type
  | nil : Env []
  | cons {t : Ty .type} {Γ : List (Ty .type)} : Val t → Env Γ → Env (t :: Γ)

def Env.get : {Γ : List (Ty .type)} → {t : Ty .type} → Env Γ → Var Γ t → Val t
  | _, _, .cons v _, .z => v
  | _, _, .cons _ σ, .s x => σ.get x

/-- A set of names, by their places. -/
abbrev Names := Nat → Bool

def Names.tail (u : Names) : Names := fun i => u (i + 1)

/-- The names of both sets. -/
def Names.inter (u w : Names) : Names := fun i => u i && w i

/-- The names of either set. -/
def Names.union (u w : Names) : Names := fun i => u i || w i

/-- Two environments give the same values to a set of names. -/
def Agree {Γ : List (Ty .type)} (u : Names) (σ τ : Env Γ) : Prop :=
  ∀ {t : Ty .type} (x : Var Γ t), u x.idx = true → σ.get x = τ.get x

/-- **The product of the sizes of a set of names**, each taken once. -/
def share : List (Ty .type) → Names → Nat
  | [], _ => 1
  | t :: Γ, u => (if u 0 then t.size else 1) * share Γ u.tail

/-- Every name outside the set has a value. -/
def Filled : List (Ty .type) → Names → Prop
  | [], _ => True
  | t :: Γ, u => (u 0 = false → 0 < t.size) ∧ Filled Γ u.tail

instance decFilled : (Γ : List (Ty .type)) → (u : Names) → Decidable (Filled Γ u)
  | [], _ => .isTrue trivial
  | _ :: Γ, u => @instDecidableAnd _ _ inferInstance (decFilled Γ u.tail)

/-- The environments that vary on a set of names. Every other name keeps its first value. -/
def envs : (Γ : List (Ty .type)) → Names → List (Env Γ)
  | [], _ => [.nil]
  | t :: Γ, u => (if u 0 then all t else (all t).take 1).flatMap fun v => (envs Γ u.tail).map (.cons v)

theorem take_one_length {α : Type} : ∀ {l : List α}, 0 < l.length → (l.take 1).length = 1
  | _ :: _, _ => rfl

theorem envs_length : ∀ {Γ : List (Ty .type)} {u : Names}, Filled Γ u → (envs Γ u).length = share Γ u
  | [], _, _ => rfl
  | t :: Γ, u, h => by
    simp only [envs, share, List.length_flatMap, List.length_map, REP24.sum_const, envs_length h.2]
    cases hu : u 0 with
    | true => exact congrArg (· * _) (all_length t)
    | false => exact congrArg (· * _) (take_one_length (by rw [all_length]; exact h.1 hu))

/-- An environment, moved to the listed one that agrees with it on the set. -/
theorem envs_cover : ∀ {Γ : List (Ty .type)} {u : Names}, Filled Γ u → ∀ σ : Env Γ, ∃ τ ∈ envs Γ u, Agree u τ σ
  | [], _, _, .nil => ⟨.nil, List.mem_cons_self, fun x => nomatch x⟩
  | t :: Γ, u, h, .cons v σ => by
    obtain ⟨τ, hτ, ha⟩ := envs_cover h.2 σ
    have : ∃ w ∈ (if u 0 then all t else (all t).take 1), u 0 = true → w = v := by
      cases hu : u 0 with
      | true => exact ⟨v, mem_all v, fun _ => rfl⟩
      | false =>
        have hp : 0 < (all t).length := by rw [all_length]; exact h.1 hu
        cases hl : all t with
        | nil => rw [hl] at hp; exact (Nat.lt_irrefl 0 hp).elim
        | cons w _ => exact ⟨w, List.mem_cons_self, fun h => nomatch h⟩
    obtain ⟨w, hw, he⟩ := this
    refine ⟨.cons w τ, List.mem_flatMap.mpr ⟨w, hw, List.mem_map_of_mem hτ⟩, fun x hx => ?_⟩
    cases x with
    | z => exact he hx
    | s x => exact ha x hx

theorem take_one_eq {α : Type} {x y : α} : ∀ {l : List α}, x ∈ l.take 1 → y ∈ l.take 1 → x = y
  | _ :: _, hx, hy => (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm

/-- Two listed environments that agree on the set are the same. -/
theorem envs_inj : ∀ {Γ : List (Ty .type)} {u : Names} {σ τ : Env Γ},
    σ ∈ envs Γ u → τ ∈ envs Γ u → Agree u σ τ → σ = τ
  | [], _, .nil, .nil, _, _, _ => rfl
  | t :: Γ, u, σ, τ, hσ, hτ, h => by
    obtain ⟨v, hv, hσ⟩ := List.mem_flatMap.mp hσ
    obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hσ
    obtain ⟨w, hw, hτ⟩ := List.mem_flatMap.mp hτ
    obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hτ
    have ht : σ' = τ' := envs_inj hσ' hτ' fun x hx => h (.s x) hx
    have : v = w := by
      cases hu : u 0 with
      | true => exact h .z hu
      | false => rw [hu] at hv hw; exact take_one_eq hv hw
    rw [this, ht]

theorem envs_nodup : ∀ (Γ : List (Ty .type)) (u : Names), (envs Γ u).Nodup
  | [], _ => List.pairwise_singleton _ _
  | t :: Γ, u => by
    refine List.pairwise_flatMap.mpr ⟨fun v _ => nodup_map (fun _ _ h => by cases h; rfl) (envs_nodup Γ u.tail), ?_⟩
    have : (if u 0 then all t else (all t).take 1).Nodup := by
      cases u 0 with
      | true => exact all_nodup t
      | false => exact (all_nodup t).sublist (List.take_sublist 1 _)
    refine this.imp fun hn a ha b hb h => hn ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases h; rfl

/-! ## Patterns -/

/-- **An observation with a name at each unread place.** A name that occurs twice is an alias. -/
inductive Pat (Γ : List (Ty .type)) : {k : Kind} → Ty k → Type
  | var {t : Ty .type} : Var Γ t → Pat Γ t
  | con {cs : Ty .alts} : Pat Γ cs → Pat Γ (.data cs)
  | here {fs : Ty .fields} {cs : Ty .alts} : Pat Γ fs → Pat Γ (.alt fs cs)
  | there {fs : Ty .fields} {cs : Ty .alts} : Pat Γ cs → Pat Γ (.alt fs cs)
  | unit : Pat Γ .nil
  | pair {t : Ty .type} {fs : Ty .fields} : Pat Γ t → Pat Γ fs → Pat Γ (.field t fs)

variable {Γ : List (Ty .type)}

namespace Pat

/-- The value that an environment gives. -/
def inst (σ : Env Γ) : {k : Kind} → {t : Ty k} → Pat Γ t → Val t
  | _, _, .var x => σ.get x
  | _, _, .con p => .con (p.inst σ)
  | _, _, .here p => .here (p.inst σ)
  | _, _, .there p => .there (p.inst σ)
  | _, _, .unit => .unit
  | _, _, .pair p q => .pair (p.inst σ) (q.inst σ)

/-- The names that occur. -/
def uses : {k : Kind} → {t : Ty k} → Pat Γ t → Names
  | _, _, .var x => fun i => i == x.idx
  | _, _, .con p => p.uses
  | _, _, .here p => p.uses
  | _, _, .there p => p.uses
  | _, _, .unit => fun _ => false
  | _, _, .pair p q => p.uses.union q.uses

/-- Whether some environment gives the value, by trying them all. -/
def agrees {k : Kind} {t : Ty k} (p : Pat Γ t) (v : Val t) : Bool := (envs Γ fun _ => true).any fun σ => same (p.inst σ) v

/-- The observation without the names. -/
def erase : {k : Kind} → {t : Ty k} → Pat Γ t → Obs t
  | _, .data _, .var _ => .any
  | _, _, .con p => .con p.erase
  | _, _, .here p => .here p.erase
  | _, _, .there p => .there p.erase
  | _, _, .unit => .unit
  | _, _, .pair p q => .pair p.erase q.erase

end Pat

theorem idx_inj : ∀ {Γ : List (Ty .type)} {t t' : Ty .type} (x : Var Γ t) (y : Var Γ t'), x.idx = y.idx →
    ∃ h : t = t', h ▸ x = y
  | _, _, _, .z, .z, _ => ⟨rfl, rfl⟩
  | _, _, _, .s x, .s y, h => by
    obtain ⟨rfl, h⟩ := idx_inj x y (Nat.succ.inj h)
    cases h
    exact ⟨rfl, rfl⟩

theorem mem_every (σ : Env Γ) : σ ∈ envs Γ fun _ => true := by
  have hi : ∀ Γ : List (Ty .type), Filled Γ fun _ => true := by
    intro Γ
    induction Γ with
    | nil => trivial
    | cons _ _ ih => exact ⟨(nomatch ·), ih⟩
  have hx : ∀ {Γ : List (Ty .type)} (σ τ : Env Γ), Agree (fun _ => true) σ τ → σ = τ := by
    intro Γ σ
    induction σ with
    | nil => intro τ _; cases τ; rfl
    | cons v σ ih =>
      intro τ h
      cases τ with
      | cons w τ =>
        have h₀ : v = w := h .z rfl
        rw [h₀, ih τ fun x _ => h (.s x) rfl]
  obtain ⟨τ, hτ, h⟩ := envs_cover (hi Γ) σ
  exact hx τ σ h ▸ hτ

theorem agrees_iff {k : Kind} {t : Ty k} (p : Pat Γ t) (v : Val t) : p.agrees v = true ↔ ∃ σ, p.inst σ = v := by
  unfold Pat.agrees
  rw [List.any_eq_true]
  exact ⟨fun ⟨σ, _, h⟩ => ⟨σ, eq_of_same _ _ h⟩, fun ⟨σ, h⟩ => ⟨σ, mem_every σ, (same_iff _ _).mpr h⟩⟩

/-- **A pattern gives the same value exactly if the names that occur have the same values.** -/
theorem inst_eq_iff (σ τ : Env Γ) {k : Kind} {t : Ty k} (p : Pat Γ t) : p.inst σ = p.inst τ ↔ Agree p.uses σ τ := by
  induction p with
  | var x =>
    refine ⟨fun h _ y hy => ?_, fun h => h x (Nat.beq_refl x.idx)⟩
    obtain ⟨rfl, h'⟩ := idx_inj y x (eq_of_beq hy)
    cases h'; exact h
  | con p ih => exact ⟨fun h => ih.mp (by injection h), fun h => congrArg _ (ih.mpr h)⟩
  | here p ih => exact ⟨fun h => ih.mp (by injection h), fun h => congrArg _ (ih.mpr h)⟩
  | there p ih => exact ⟨fun h => ih.mp (by injection h), fun h => congrArg _ (ih.mpr h)⟩
  | unit => exact ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩
  | pair p q ihp ihq =>
    constructor
    · intro h _ x hx
      injection h with _ _ h₁ h₂
      exact ((Bool.or_eq_true _ _).mp hx).elim (ihp.mp h₁ x) (ihq.mp h₂ x)
    · intro h
      show Val.pair _ _ = Val.pair _ _
      rw [ihp.mpr fun x hx => h x ((Bool.or_eq_true _ _).mpr (.inl hx)),
        ihq.mpr fun x hx => h x ((Bool.or_eq_true _ _).mpr (.inr hx))]

/-! ## The count -/

/-- **The number of values that agree with a pattern is the product over the names that occur, each taken once.** -/
theorem count_pat {k : Kind} {t : Ty k} (p : Pat Γ t) (hΓ : Filled Γ p.uses) :
    (all t).countP p.agrees = share Γ p.uses := by
  rw [← envs_length hΓ, List.countP_eq_length_filter, ← List.length_map (f := fun σ => p.inst σ)]
  have hn : ((envs Γ p.uses).map fun σ => p.inst σ).Nodup := by
    refine List.pairwise_map.mpr ((envs_nodup Γ p.uses).imp_of_mem fun ha hb h he => h ?_)
    exact envs_inj ha hb ((inst_eq_iff _ _ p).mp he)
  refine Nat.le_antisymm (length_le_of_mem ((all_nodup t).sublist List.filter_sublist) fun v hv => ?_)
    (length_le_of_mem hn fun v hv => ?_)
  · obtain ⟨σ, rfl⟩ := (agrees_iff p v).mp (List.mem_filter.mp hv).2
    obtain ⟨τ, hτ, h⟩ := envs_cover hΓ σ
    exact List.mem_map.mpr ⟨τ, hτ, (inst_eq_iff τ σ p).mpr h⟩
  · obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hv
    exact List.mem_filter.mpr ⟨mem_all _, (agrees_iff p _).mpr ⟨σ, rfl⟩⟩

theorem share_union_inter : ∀ (Γ : List (Ty .type)) (u w : Names),
    share Γ (u.union w) * share Γ (u.inter w) = share Γ u * share Γ w
  | [], _, _ => rfl
  | t :: Γ, u, w => by
    have h := share_union_inter Γ u.tail w.tail
    have e₁ : (u.union w).tail = u.tail.union w.tail := rfl
    have e₂ : (u.inter w).tail = u.tail.inter w.tail := rfl
    simp only [share, e₁, e₂]
    rw [Nat.mul_mul_mul_comm, h, Nat.mul_mul_mul_comm (if u 0 then t.size else 1)]
    refine congrArg (· * _) ?_
    simp only [Names.union, Names.inter]
    have (a b : Bool) (n : Nat) : (if (a || b) = true then n else 1) * (if (a && b) = true then n else 1)
        = (if a = true then n else 1) * (if b = true then n else 1) := by
      cases a with
      | true => cases b <;> rfl
      | false => cases b with
        | true => exact Nat.mul_comm n 1
        | false => rfl
    exact this (u 0) (w 0) t.size

/-- What two fields count for together, times the sizes of the names that they share, is the product of the two counts. -/
theorem count_pair {t : Ty .type} {fs : Ty .fields} (p : Pat Γ t) (q : Pat Γ fs) (hp : Filled Γ p.uses)
    (hq : Filled Γ q.uses) (hpq : Filled Γ (p.uses.union q.uses)) :
    (all (.field t fs)).countP (Pat.pair p q).agrees * share Γ (p.uses.inter q.uses)
      = (all t).countP p.agrees * (all fs).countP q.agrees := by
  rw [count_pat _ hpq, count_pat p hp, count_pat q hq]; exact share_union_inter Γ p.uses q.uses

/-! ## What prevents the multiplication -/

/-- The values of two fields can be combined freely. -/
def Independent {t : Ty .type} {fs : Ty .fields} (p : Pat Γ t) (q : Pat Γ fs) : Prop :=
  ∀ v w, p.agrees v = true → q.agrees w = true → (Pat.pair p q).agrees (.pair v w) = true

/-- Every name of the set has a type with at most one value. -/
def Trivial (Γ : List (Ty .type)) (u : Names) : Prop := ∀ {t : Ty .type} (x : Var Γ t), u x.idx = true → t.size ≤ 1

/-- Values of the first environment on the set, and of the second elsewhere. -/
def Env.mix : {Γ : List (Ty .type)} → Names → Env Γ → Env Γ → Env Γ
  | _, _, .nil, .nil => .nil
  | _, u, .cons v σ, .cons w τ => .cons (if u 0 then v else w) (σ.mix u.tail τ)

theorem get_mix : ∀ {Γ : List (Ty .type)} {t : Ty .type} (u : Names) (σ τ : Env Γ) (x : Var Γ t),
    (σ.mix u τ).get x = if u x.idx then σ.get x else τ.get x
  | _, _, _, .cons _ _, .cons _ _, .z => rfl
  | _, _, u, .cons _ σ, .cons _ τ, .s x => get_mix u.tail σ τ x

theorem eq_of_size_le_one {k : Kind} {t : Ty k} (h : t.size ≤ 1) (v w : Val t) : v = w := by
  rw [← all_length] at h
  have hv := mem_all v
  have hw := mem_all w
  match hl : all t with
  | [] => rw [hl] at hv; exact nomatch hv
  | [_] =>
    rw [hl] at hv hw
    exact (List.mem_singleton.mp hv).trans (List.mem_singleton.mp hw).symm
  | _ :: _ :: _ => rw [hl] at h; exact absurd h (by simp only [List.length_cons]; omega)

/-- **What prevents the multiplication**: two fields can be combined freely exactly if every name that they share has a type with
at most one value. -/
theorem independent_iff {t : Ty .type} {fs : Ty .fields} (p : Pat Γ t) (q : Pat Γ fs) (hΓ : ∀ t ∈ Γ, 0 < t.size) :
    Independent p q ↔ Trivial Γ (p.uses.inter q.uses) := by
  constructor
  · intro h t₀ x hx
    refine Nat.le_of_not_lt fun hs => ?_
    have ⟨hxp, hxq⟩ := (Bool.and_eq_true _ _).mp hx
    have hex : ∀ {Γ : List (Ty .type)}, (∀ t ∈ Γ, 0 < t.size) → Nonempty (Env Γ) := by
      intro Γ
      induction Γ with
      | nil => exact fun _ => ⟨.nil⟩
      | cons t Γ ih =>
        intro h
        obtain ⟨σ⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
        have hp := h t List.mem_cons_self
        rw [← all_length] at hp
        exact ⟨.cons ((all t)[0]'hp) σ⟩
    have hset : ∀ {Γ : List (Ty .type)} {t : Ty .type} (x : Var Γ t) (v : Val t), Env Γ → ∃ σ : Env Γ, σ.get x = v := by
      intro Γ t x v
      induction x with
      | z => exact fun | .cons _ σ => ⟨.cons v σ, rfl⟩
      | s x ih => exact fun | .cons w σ => have ⟨τ, h⟩ := ih v σ; ⟨.cons w τ, h⟩
    obtain ⟨σ₀⟩ := hex hΓ
    rw [← all_length] at hs
    have hne : (all t₀)[0] ≠ (all t₀)[1] :=
      (List.pairwise_iff_getElem.mp (all_nodup t₀)) 0 1 (Nat.lt_of_succ_lt hs) hs Nat.one_pos
    obtain ⟨σ, hσ⟩ := hset x (all t₀)[0] σ₀
    obtain ⟨τ, hτ⟩ := hset x (all t₀)[1] σ₀
    obtain ⟨ρ, hρ⟩ := (agrees_iff _ _).mp (h _ _ ((agrees_iff p _).mpr ⟨σ, rfl⟩) ((agrees_iff q _).mpr ⟨τ, rfl⟩))
    injection hρ with _ _ h₁ h₂
    refine hne ?_
    rw [← hσ, ← hτ, ← (inst_eq_iff ρ σ p).mp h₁ x hxp, (inst_eq_iff ρ τ q).mp h₂ x hxq]
  · intro h v w hv hw
    obtain ⟨σ, rfl⟩ := (agrees_iff p v).mp hv
    obtain ⟨τ, rfl⟩ := (agrees_iff q w).mp hw
    refine (agrees_iff _ _).mpr ⟨σ.mix p.uses τ, ?_⟩
    show Val.pair _ _ = Val.pair _ _
    rw [(inst_eq_iff _ σ p).mpr fun x hx => by rw [get_mix, hx]; rfl,
      (inst_eq_iff _ τ q).mpr fun x hx => by
        rw [get_mix]
        cases hp : p.uses x.idx with
        | false => rfl
        | true => exact eq_of_size_le_one (h x ((Bool.and_eq_true _ _).mpr ⟨hp, hx⟩)) _ _]

/-- **If two fields share no name, their counts multiply.** -/
theorem count_disjoint {t : Ty .type} {fs : Ty .fields} (p : Pat Γ t) (q : Pat Γ fs) (hΓ : ∀ t ∈ Γ, 0 < t.size)
    (h : Trivial Γ (p.uses.inter q.uses)) :
    (all (.field t fs)).countP (Pat.pair p q).agrees = (all t).countP p.agrees * (all fs).countP q.agrees := by
  refine countP_apart _ _ _ fun v w => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  refine ⟨fun hv => ?_, fun hv => (independent_iff p q hΓ).mpr h v w hv.1 hv.2⟩
  obtain ⟨σ, hσ⟩ := (agrees_iff _ _).mp hv
  injection hσ with _ _ h₁ h₂
  exact ⟨(agrees_iff p v).mpr ⟨σ, h₁⟩, (agrees_iff q w).mpr ⟨σ, h₂⟩⟩

/-! ## Several patterns, and patterns without their names -/

/-- **Patterns that exclude each other add up.** -/
theorem count_family {k : Kind} {t : Ty k} : ∀ {ps : List (Pat Γ t)},
    ps.Pairwise (fun p q => ∀ v, p.agrees v = true → q.agrees v = true → False) → (∀ p ∈ ps, Filled Γ p.uses) →
    (all t).countP (fun v => ps.any fun p => p.agrees v) = (ps.map fun p => share Γ p.uses).sum
  | [], _, _ => countP_none _
  | p :: ps, h, hi => by
    have h := List.pairwise_cons.mp h
    rw [List.map_cons, List.sum_cons, ← count_pat p (hi p List.mem_cons_self),
      ← count_family h.2 fun q hq => hi q (List.mem_cons_of_mem _ hq)]
    simp only [List.any_cons, REP24.countP_sum]
    rw [← REP24.sum_add]
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    cases hv : p.agrees v with
    | false => exact (Nat.zero_add _).symm
    | true =>
      cases hq : ps.any fun q => q.agrees v with
      | false => rfl
      | true =>
        obtain ⟨q, hq, hv'⟩ := List.any_eq_true.mp hq
        exact (h.1 q hq v hv hv').elim

theorem fits_erase (σ : Env Γ) : ∀ {k : Kind} {t : Ty k} (p : Pat Γ t), p.erase.fits (p.inst σ) = true
  | _, .data _, .var _ => rfl
  | _, _, .con p => fits_erase σ p
  | _, _, .here p => fits_erase σ p
  | _, _, .there p => fits_erase σ p
  | _, _, .unit => rfl
  | _, _, .pair p q => (Bool.and_eq_true _ _).mpr ⟨fits_erase σ p, fits_erase σ q⟩

/-- Without the names the count can only be larger. -/
theorem count_erase {k : Kind} {t : Ty k} (p : Pat Γ t) : (all t).countP p.agrees ≤ p.erase.count := by
  rw [← count_obs]
  refine List.countP_mono_left fun v _ h => ?_
  obtain ⟨σ, rfl⟩ := (agrees_iff p v).mp h
  exact fits_erase σ p

end Cleap.REP41
