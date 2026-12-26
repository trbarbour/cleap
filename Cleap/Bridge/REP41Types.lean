import Cleap.Bridge.REP28Guard

/-!
# Cleap.Bridge.REP41Types: nested finite types, and what completes an observation (step REP41)

doc/TASK-LEAN-AFTER-692.md, "REP41"; doc/DESIGN.md D24, Q22. Step REP28 counts the assignments of a finite list of choices. There
an alternative has no arguments. Here a type is a finite list of constructors, a constructor is a finite list of fields, and a
field has a type again, to any finite depth. Nothing in this module mentions a search.

* `Ty`: the types. `Val`: their values. A field of a constructor that wasn't taken **doesn't exist** in a value, so no count can
  include it. `all`: every value, listed once (`mem_all`, `all_nodup`).
* `size` (`all_length`): alternatives are added, and the fields of one constructor are multiplied.
* `Obs`: what is known of a value after reading some of its constructors, from the outside in. `count` adds the alternatives of
  each unread position and multiplies over the fields of the constructors that were read. **`count_obs`: this is the number of
  values that agree with the observation**, by listing.
* `Obs.meet`: two observations together. It is refused exactly if no value agrees with both (`meet_some`, `meet_none`,
  `meet_none_iff`).
* `countP_alt`, `countP_field`: for **any** condition the alternatives add up. The fields give a sum over the first one, and this
  is a product if the condition treats each field on its own (`countP_apart`).
* `toTotal`, `all_flat`: the worlds of REP24 and REP28 are the records of fields without arguments.
* `tree`: a recursive type cut at depth `n`. Its size passes every bound (`tree_grows`).
-/

namespace Cleap.REP41

open Cleap.REP24 (sum_const countP_zero)

/-! ## Types and values -/

/-- What a description describes: a type, a list of constructors, or the fields of one constructor. -/
inductive Kind
  | type
  | alts
  | fields

/-- **A finite type of finite depth.** -/
inductive Ty : Kind → Type
  /-- A type, by its constructors. -/
  | data : Ty .alts → Ty .type
  /-- No more constructors. -/
  | none : Ty .alts
  /-- A constructor with its fields, before the others. -/
  | alt : Ty .fields → Ty .alts → Ty .alts
  /-- No more fields. -/
  | nil : Ty .fields
  /-- A field, before the others. -/
  | field : Ty .type → Ty .fields → Ty .fields

/-- **The values.** A value of a list of constructors is one of them, with its fields only. -/
inductive Val : {k : Kind} → Ty k → Type
  | con {cs : Ty .alts} : Val cs → Val (.data cs)
  | here {fs : Ty .fields} {cs : Ty .alts} : Val fs → Val (.alt fs cs)
  | there {fs : Ty .fields} {cs : Ty .alts} : Val cs → Val (.alt fs cs)
  | unit : Val .nil
  | pair {t : Ty .type} {fs : Ty .fields} : Val t → Val fs → Val (.field t fs)

namespace Ty

/-- How deep the fields are nested. A type whose constructors have no fields has depth 0. -/
def depth : {k : Kind} → Ty k → Nat
  | _, .data cs => cs.depth
  | _, .none => 0
  | _, .alt fs cs => max fs.depth cs.depth
  | _, .nil => 0
  | _, .field t fs => max (t.depth + 1) fs.depth

/-- **The number of values**: a sum over the constructors, of products over their fields. -/
def size : {k : Kind} → Ty k → Nat
  | _, .data cs => cs.size
  | _, .none => 0
  | _, .alt fs cs => fs.size + cs.size
  | _, .nil => 1
  | _, .field t fs => t.size * fs.size

end Ty

/-- Every value, by listing. -/
def all : {k : Kind} → (t : Ty k) → List (Val t)
  | _, .data cs => (all cs).map .con
  | _, .none => []
  | _, .alt fs cs => (all fs).map .here ++ (all cs).map .there
  | _, .nil => [.unit]
  | _, .field t fs => (all t).flatMap fun v => (all fs).map (.pair v)

theorem mem_all : ∀ {k : Kind} {t : Ty k} (v : Val t), v ∈ all t
  | _, _, .con v => List.mem_map_of_mem (mem_all v)
  | _, _, .here v => List.mem_append_left _ (List.mem_map_of_mem (mem_all v))
  | _, _, .there v => List.mem_append_right _ (List.mem_map_of_mem (mem_all v))
  | _, _, .unit => List.mem_cons_self
  | _, _, .pair v w => List.mem_flatMap.mpr ⟨v, mem_all v, List.mem_map_of_mem (mem_all w)⟩

theorem nodup_map {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun hn he => hn (hf _ _ he))

theorem all_nodup : ∀ {k : Kind} (t : Ty k), (all t).Nodup
  | _, .data cs => nodup_map (fun _ _ h => by cases h; rfl) (all_nodup cs)
  | _, .none => List.nodup_nil
  | _, .alt fs cs => by
    refine List.nodup_append.mpr ⟨nodup_map (fun _ _ h => by cases h; rfl) (all_nodup fs),
      nodup_map (fun _ _ h => by cases h; rfl) (all_nodup cs), ?_⟩
    intro a ha b hb h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases h
  | _, .nil => List.pairwise_singleton _ _
  | _, .field t fs => by
    refine List.pairwise_flatMap.mpr ⟨fun v _ => nodup_map (fun _ _ h => by cases h; rfl) (all_nodup fs),
      (all_nodup t).imp fun hn a ha b hb h => hn ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    cases h; rfl

/-! ## Counting under any condition -/

/-- **Alternatives add up**, for any condition. -/
theorem countP_alt {fs : Ty .fields} {cs : Ty .alts} (G : Val (.alt fs cs) → Bool) :
    (all (.alt fs cs)).countP G = ((all fs).countP fun v => G (.here v)) + (all cs).countP fun v => G (.there v) := by
  simp only [all, List.countP_append, List.countP_map]; rfl

/-- **Fields give a sum over the values of the first one**, for any condition. The rest may depend on this value. -/
theorem countP_field {t : Ty .type} {fs : Ty .fields} (G : Val (.field t fs) → Bool) :
    (all (.field t fs)).countP G = ((all t).map fun v => (all fs).countP fun w => G (.pair v w)).sum := by
  simp only [all, List.countP_flatMap]
  exact congrArg List.sum (List.map_congr_left fun _ _ => List.countP_map ..)

theorem countP_and_left {γ : Type} (b : Bool) (p : γ → Bool) (l : List γ) :
    (l.countP fun x => b && p x) = b.toNat * l.countP p := by
  cases b with
  | true => simp only [Bool.true_and, Bool.toNat_true, Nat.one_mul]
  | false =>
    rw [Bool.toNat_false, Nat.zero_mul]
    exact countP_zero fun _ _ h => Bool.false_ne_true (by simpa only [Bool.false_and] using h)

theorem sum_mul_right {γ : Type} (f : γ → Nat) (n : Nat) : ∀ l : List γ, (l.map fun x => f x * n).sum = (l.map f).sum * n
  | [] => (Nat.zero_mul n).symm
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_mul_right f n l, Nat.add_mul]

/-- **The sum is a product if the condition treats each field on its own.** -/
theorem countP_apart {t : Ty .type} {fs : Ty .fields} (p : Val t → Bool) (q : Val fs → Bool) (G : Val (.field t fs) → Bool)
    (hG : ∀ v w, G (.pair v w) = (p v && q w)) : (all (.field t fs)).countP G = (all t).countP p * (all fs).countP q := by
  rw [countP_field, REP24.countP_sum p, ← sum_mul_right]
  exact congrArg List.sum (List.map_congr_left fun v _ => by simp only [hG]; exact countP_and_left (p v) q _)

theorem countP_true {γ : Type} (l : List γ) : (l.countP fun _ => true) = l.length := List.countP_eq_length.mpr fun _ _ => rfl

theorem all_length : ∀ {k : Kind} (t : Ty k), (all t).length = t.size
  | _, .data cs => (List.length_map _).trans (all_length cs)
  | _, .none => rfl
  | _, .alt fs cs => by simp only [all, Ty.size, List.length_append, List.length_map, all_length fs, all_length cs]
  | _, .nil => rfl
  | _, .field t fs => by
    rw [← countP_true, countP_apart (fun _ => true) (fun _ => true) _ fun _ _ => rfl, countP_true, countP_true, all_length t,
      all_length fs]; rfl

/-! ## Partial observations -/

/-- **What is known of a value** after reading some constructors. A type is unread (`any`) or its constructor is known, and only
then is anything known of the fields. -/
inductive Obs : {k : Kind} → Ty k → Type
  | any {cs : Ty .alts} : Obs (.data cs)
  | con {cs : Ty .alts} : Obs cs → Obs (.data cs)
  | here {fs : Ty .fields} {cs : Ty .alts} : Obs fs → Obs (.alt fs cs)
  | there {fs : Ty .fields} {cs : Ty .alts} : Obs cs → Obs (.alt fs cs)
  | unit : Obs .nil
  | pair {t : Ty .type} {fs : Ty .fields} : Obs t → Obs fs → Obs (.field t fs)

namespace Obs

/-- Whether a value agrees with an observation. -/
def fits : {k : Kind} → {t : Ty k} → Obs t → Val t → Bool
  | _, _, .any, _ => true
  | _, _, .con o, .con v => o.fits v
  | _, _, .here o, .here v => o.fits v
  | _, _, .here _, .there _ => false
  | _, _, .there _, .here _ => false
  | _, _, .there o, .there v => o.fits v
  | _, _, .unit, .unit => true
  | _, _, .pair o o', .pair v w => o.fits v && o'.fits w

/-- **The count.** An unread type adds its alternatives (`Ty.size`). A constructor that was read multiplies over its fields. The
other constructors don't occur. -/
def count : {k : Kind} → {t : Ty k} → Obs t → Nat
  | _, .data cs, .any => cs.size
  | _, _, .con o => o.count
  | _, _, .here o => o.count
  | _, _, .there o => o.count
  | _, _, .unit => 1
  | _, _, .pair o o' => o.count * o'.count

end Obs

theorem countP_none {γ : Type} (l : List γ) : (l.countP fun _ => false) = 0 := countP_zero fun _ _ h => Bool.false_ne_true h

/-- **The count is the number of values that agree with the observation.** -/
theorem count_obs : ∀ {k : Kind} {t : Ty k} (o : Obs t), (all t).countP o.fits = o.count
  | _, _, .any => (countP_true _).trans (all_length _)
  | _, _, .con o => (List.countP_map ..).trans (count_obs o)
  | _, _, .here o => by
    rw [countP_alt]; exact (congrArg (_ + ·) (countP_none _)).trans (count_obs o)
  | _, _, .there o => by
    rw [countP_alt]; exact (congrArg (· + _) (countP_none _)).trans ((Nat.zero_add _).trans (count_obs o))
  | _, _, .unit => rfl
  | _, _, .pair o o' => by
    rw [countP_apart o.fits o'.fits _ fun _ _ => rfl, count_obs o, count_obs o']; rfl

/-! ## Observations together -/

namespace Obs

/-- Two observations of the same value together, or nothing if they name different constructors at one place. -/
def meet : {k : Kind} → {t : Ty k} → Obs t → Obs t → Option (Obs t)
  | _, _, .any, o' => some o'
  | _, _, .con o, .any => some (.con o)
  | _, _, .con o, .con o' => (o.meet o').map .con
  | _, _, .here o, .here o' => (o.meet o').map .here
  | _, _, .here _, .there _ => none
  | _, _, .there _, .here _ => none
  | _, _, .there o, .there o' => (o.meet o').map .there
  | _, _, .unit, .unit => some .unit
  | _, _, .pair o₁ o₂, .pair o₁' o₂' => (o₁.meet o₁').bind fun m => (o₂.meet o₂').map (.pair m)

/-- Whether a value agrees with an observation that may have been refused. -/
def fitsO {k : Kind} {t : Ty k} : Option (Obs t) → Val t → Bool
  | none, _ => false
  | some o, v => o.fits v

/-- **A value agrees with two observations together exactly if it agrees with both.** -/
theorem meet_fits : ∀ {k : Kind} {t : Ty k} (o o' : Obs t) (v : Val t), fitsO (o.meet o') v = (o.fits v && o'.fits v)
  | _, _, .any, _, _ => (Bool.true_and _).symm
  | _, _, .con _, .any, .con _ => (Bool.and_true _).symm
  | _, _, .con o, .con o', .con v => by
    have h := meet_fits o o' v
    simp only [meet, fits]; rw [← h]; cases o.meet o' <;> rfl
  | _, _, .here o, .here o', .here v => by
    have h := meet_fits o o' v
    simp only [meet, fits]; rw [← h]; cases o.meet o' <;> rfl
  | _, _, .here o, .here o', .there v => by simp only [meet, fits]; cases o.meet o' <;> rfl
  | _, _, .here _, .there _, .here _ => (Bool.and_false _).symm
  | _, _, .here _, .there _, .there _ => rfl
  | _, _, .there _, .here _, .here _ => rfl
  | _, _, .there _, .here _, .there _ => (Bool.and_false _).symm
  | _, _, .there o, .there o', .here v => by simp only [meet, fits]; cases o.meet o' <;> rfl
  | _, _, .there o, .there o', .there v => by
    have h := meet_fits o o' v
    simp only [meet, fits]; rw [← h]; cases o.meet o' <;> rfl
  | _, _, .unit, .unit, .unit => rfl
  | _, _, .pair o₁ o₂, .pair o₁' o₂', .pair v w => by
    have h₁ := meet_fits o₁ o₁' v
    have h₂ := meet_fits o₂ o₂' w
    have e : (fits (.pair o₁ o₂) (.pair v w) && fits (.pair o₁' o₂') (.pair v w))
        = ((o₁.fits v && o₁'.fits v) && (o₂.fits w && o₂'.fits w)) := by
      simp only [fits]; cases o₁.fits v <;> cases o₂.fits w <;> cases o₁'.fits v <;> cases o₂'.fits w <;> rfl
    rw [e, ← h₁, ← h₂]
    simp only [meet]
    cases o₁.meet o₁' with
    | none => rfl
    | some m => cases o₂.meet o₂' with
      | none => exact (Bool.and_false _).symm
      | some m' => rfl

end Obs

/-- The count of two observations together. -/
theorem count_meet {k : Kind} {t : Ty k} {o o' m : Obs t} (h : o.meet o' = some m) :
    ((all t).countP fun v => o.fits v && o'.fits v) = m.count := by
  rw [← count_obs m]
  exact List.countP_congr fun v _ => by rw [← Obs.meet_fits, h]; exact Iff.rfl

/-- **No value agrees with two observations that are refused together.** -/
theorem meet_none {k : Kind} {t : Ty k} {o o' : Obs t} (h : o.meet o' = none) (v : Val t) : (o.fits v && o'.fits v) = false := by
  rw [← Obs.meet_fits, h]; rfl

namespace Ty

/-- Every type inside has a value. -/
def Solid : {k : Kind} → Ty k → Prop
  | _, .data cs => 0 < cs.size ∧ cs.Solid
  | _, .none => True
  | _, .alt fs cs => fs.Solid ∧ cs.Solid
  | _, .nil => True
  | _, .field t fs => t.Solid ∧ fs.Solid

instance decSolid : {k : Kind} → (t : Ty k) → Decidable t.Solid
  | _, .data cs => @instDecidableAnd _ _ _ (decSolid cs)
  | _, .none => .isTrue trivial
  | _, .alt fs cs => @instDecidableAnd _ _ (decSolid fs) (decSolid cs)
  | _, .nil => .isTrue trivial
  | _, .field t fs => @instDecidableAnd _ _ (decSolid t) (decSolid fs)

end Ty

/-- An observation of a type without empty parts has a completion. -/
theorem count_pos : ∀ {k : Kind} {t : Ty k} (o : Obs t), t.Solid → 0 < o.count
  | _, _, .any, h => h.1
  | _, _, .con o, h => count_pos o h.2
  | _, _, .here o, h => count_pos o h.1
  | _, _, .there o, h => count_pos o h.2
  | _, _, .unit, _ => Nat.one_pos
  | _, _, .pair o o', h => Nat.mul_pos (count_pos o h.1) (count_pos o' h.2)

/-- **Two observations are refused exactly if no value agrees with both.** -/
theorem meet_none_iff {k : Kind} {t : Ty k} (ht : t.Solid) (o o' : Obs t) :
    o.meet o' = none ↔ ∀ v, (o.fits v && o'.fits v) = false := by
  refine ⟨meet_none, fun h => ?_⟩
  cases hm : o.meet o' with
  | none => rfl
  | some m =>
    have hp := count_pos m ht
    rw [← count_meet hm, countP_zero fun v _ hv => Bool.false_ne_true ((h v).symm.trans hv)] at hp
    exact (Nat.lt_irrefl 0 hp).elim

/-! ## The worlds of REP24 and REP28 -/

/-- `n` constructors without fields. -/
def flatAlts : Nat → Ty .alts
  | 0 => .none
  | n + 1 => .alt .nil (flatAlts n)

/-- A choice with `n` alternatives. -/
def flat (n : Nat) : Ty .type := .data (flatAlts n)

/-- The record of the choices of a world. -/
def row : REP24.World → Ty .fields
  | [] => .nil
  | (_, n) :: W => .field (flat n) (row W)

def altNo : {n : Nat} → Val (flatAlts n) → Fin n
  | _ + 1, .here _ => 0
  | _ + 1, .there v => (altNo v).succ

/-- A value of the record, as an assignment of the world. -/
def toTotal : {W : REP24.World} → Val (row W) → REP24.Total W
  | [], _ => ()
  | (_, _) :: _, .pair (.con v) w => (altNo v, toTotal w)

theorem all_flatAlts : ∀ n, (all (flatAlts n)).map altNo = List.finRange n
  | 0 => rfl
  | n + 1 => by
    rw [List.finRange_succ, ← all_flatAlts n]
    refine (List.map_append (l₁ := [Val.here .unit]) ..).trans (congrArg (0 :: ·) ?_)
    exact (List.map_map ..).trans (List.map_map (l := all (flatAlts n)) (f := altNo) (g := Fin.succ)).symm

/-- **The worlds of REP24 and REP28 are the records of choices without arguments**: the two listings agree, in order. -/
theorem all_flat : ∀ W : REP24.World, (all (row W)).map toTotal = REP24.all W
  | [] => rfl
  | (_, n) :: W => by
    simp only [REP24.all, ← all_flat W, ← all_flatAlts n, List.flatMap_map, List.map_map]
    refine (List.map_flatMap (l := all (flat n)) ..).trans ((List.flatMap_map (l := all (flatAlts n)) ..).trans ?_)
    exact congrArg (List.flatMap · _) (funext fun _ => List.map_map ..)

/-- So REP28's count of the assignments under a guard is a count of values under a condition. -/
theorem satisfying_flat (W : REP24.World) (G : REP24.Total W → Bool) :
    REP28.satisfying W G = (all (row W)).countP fun v => G (toTotal v) := by
  unfold REP28.satisfying
  rw [← all_flat, List.countP_map]; rfl

/-- And its number of assignments is the size of the record. -/
theorem size_flat (W : REP24.World) : REP24.size W = (row W).size := by
  rw [← REP24.all_length, ← all_flat, List.length_map, all_length]

/-! ## A recursive type, cut at a depth -/

/-- Binary trees of height at most `n`: a leaf, or a node with two trees of height less than `n`. -/
def tree : Nat → Ty .type
  | 0 => .data (.alt .nil .none)
  | n + 1 => .data (.alt .nil (.alt (.field (tree n) (.field (tree n) .nil)) .none))

theorem tree_size (n : Nat) : (tree (n + 1)).size = 1 + (tree n).size * (tree n).size := by
  simp only [tree, Ty.size, Nat.mul_one, Nat.add_zero]

/-- **The cut matters**: the number of trees passes every bound, so the unread recursive type has no count. -/
theorem tree_grows : ∀ n, n < (tree n).size
  | 0 => Nat.one_pos
  | n + 1 => by
    rw [tree_size]
    have h := tree_grows n
    have := Nat.mul_le_mul_left (tree n).size (Nat.lt_of_le_of_lt (Nat.zero_le n) h)
    omega

end Cleap.REP41
