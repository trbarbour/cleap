import Cleap.Bridge.REP51Read

/-!
# Cleap.Bridge.REP51Bits: the paths of step REP37 as patterns of step REP41 (step REP51)

doc/TASK-LEAN-AFTER-726.md, "REP51": the existing fragment. In step REP37 a choice has constructors with a number of bits each.
`choiceTy` gives such a choice its type of step REP41, and `nest` does this for a world.

* `linked_nest`: what REP37 calls linked is linked here, if the path is well-scoped.
* `all_nest`: the assignments are the same, in the same order, so `region_nest`: the numbers of satisfying assignments are too.
* **`share_nest`**: the runtime's share of REP37 is the product over the unread places.
* **`share_pattern`**: so it is the count of the pattern that is read off the path.
* `region_share_any`: REP37's product formula follows once more, and it doesn't need its premise that each choice has a value.
-/

namespace Cleap.REP51

open KicsLean
open Cleap.REP41 (Ty Val Pat)
open Cleap.REP37 (val bitT At openBits factor vals valsFrom bitLists)

/-! ## The types -/

/-- One of two constants. -/
def bitTy : Ty .type := .data (.alt .nil (.alt .nil .none))

/-- `a` bits. -/
def bitFields : Nat → Ty .fields
  | 0 => .nil
  | a + 1 => .field bitTy (bitFields a)

/-- Constructors with these numbers of bits. -/
def bitAlts : List Nat → Ty .alts
  | [] => .none
  | a :: ars => .alt (bitFields a) (bitAlts ars)

/-- **The type of a choice of step REP37.** The arities `[0, 2]` give `none | two (a b : Bool)`. -/
def choiceTy (ars : List Nat) : Ty .type := .data (bitAlts ars)

/-- A world of step REP37, with types. -/
def nest (W : REP37.World) : World := W.map fun e => (e.1, choiceTy e.2)

theorem nest_keys (W : REP37.World) : (nest W).map Prod.fst = W.map Prod.fst := by
  unfold nest; rw [List.map_map]; rfl

theorem altAt_bits : ∀ {ars : List Nat} {k a : Nat}, nth ars k = some a → altAt (bitAlts ars) k = some (bitFields a)
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: ars, _ + 1, _, h => altAt_bits (ars := ars) h

theorem fieldAt_bits : ∀ {a q : Nat}, q < a → fieldAt (bitFields a) q = some bitTy
  | _ + 1, 0, _ => rfl
  | a + 1, _ + 1, h => fieldAt_bits (a := a) (Nat.lt_of_succ_lt_succ h)

theorem len_bits : ∀ a, len (bitFields a) = a
  | 0 => rfl
  | a + 1 => congrArg (· + 1) (len_bits a)

/-! ## The links -/

section Link

variable {W : REP37.World} (hW : (W.map Prod.fst).Nodup) {D : DecisionMap}
include hW

theorem ctor_at (hl : REP37.Linked W D) {i : ID} {ars : List Nat} {k a : Nat} (hi : At W i ars) (h : (i, Decision.ctor k a) ∈ D) :
    nth ars k = some a := by
  obtain ⟨ars', hi', ⟨_, _, e, hk⟩ | ⟨_, e, _⟩⟩ := hl _ h
  · cases e; cases hi.unique hW hi'; exact hk
  · cases e

/-- An ID of the world in the path's scope has the type of its arities. -/
theorem typeAt_nest (hD : (D.map Prod.fst).Nodup) (hl : REP37.Linked W D) {i : ID} {ars : List Nat} (hi : At W i ars)
    (hs : D.ScopedIn i) : typeAt (nest W) D i = some (choiceTy ars) := by
  have hr : ∀ {p : Supply} {ars : List Nat}, (p, ars) ∈ W → typeAt (nest W) D (.prog p) = some (choiceTy ars) := fun h =>
    root_of_mem (by rw [nest_keys]; exact hW) (List.mem_map_of_mem (f := fun e : Supply × List Nat => (e.1, choiceTy e.2)) h)
  cases hi with
  | root h => exact hr h
  | @field p ars t _ _ h _ _ =>
    obtain ⟨_, k, a, hm, ht⟩ := hs
    have hk := ctor_at hW hl (.root h) hm
    exact typeAt_field (hr h) (DecisionMap.lookup_of_mem hD hm) (altAt_bits hk) (fieldAt_bits ht)

/-- **A linked path of step REP37 is linked here.** -/
theorem linked_nest (hD : D.WellScoped) (hl : REP37.Linked W D) : Linked (nest W) D := fun ⟨i, d⟩ he => by
  obtain ⟨ars, hi, h⟩ := hl _ he
  have ht := typeAt_nest hW hD.nodup hl hi (hD.keys _ he)
  dsimp only at h
  rcases h with ⟨k, a, rfl, hk⟩ | ⟨j, rfl, hj⟩
  · simp only [fitsB, ht]
    refine decide_eq_true ?_
    show (altAt (bitAlts ars) k).map _ = _
    rw [altAt_bits hk]; exact congrArg some (len_bits a)
  · simp only [fitsB, ht]
    exact decide_eq_true (typeAt_nest hW hD.nodup hl hj (hD.targets _ _ he))

end Link

/-! ## The same assignments -/

theorem all_bits : ∀ a, (REP41.all (bitFields a)).map code = bitLists a
  | 0 => rfl
  | a + 1 => by
    have h : ∀ v : Val bitTy, ((REP41.all (bitFields a)).map (Val.pair v)).map code = (bitLists a).map (code v :: ·) :=
        fun v => by
      rw [← all_bits a, List.map_map, List.map_map]; rfl
    show (((REP41.all (bitFields a)).map (Val.pair (.con (.here .unit))) ++
      ((REP41.all (bitFields a)).map (Val.pair (.con (.there (.here .unit)))) ++ [])).map code) = _
    rw [List.append_nil, List.map_append]; exact congr (congrArg _ (h _)) (h _)

theorem all_alt (fs : Ty .fields) (cs : Ty .alts) (k : Nat) :
    ((REP41.all (.alt fs cs)).map fun v : Val (.alt fs cs) => GTerm.app (k + (code v).1) (code v).2) =
      ((REP41.all fs).map fun v => GTerm.app k (code v)) ++
        (REP41.all cs).map fun v : Val cs => GTerm.app (k + 1 + (code v).1) (code v).2 := by
  simp only [REP41.all, List.map_append, List.map_map]
  exact congrArg (_ ++ ·) (List.map_congr_left fun v _ => congrArg (GTerm.app · _) (by
    show k + ((code v).1 + 1) = k + 1 + (code v).1
    omega))

theorem all_alts : ∀ (ars : List Nat) (k : Nat),
    ((REP41.all (bitAlts ars)).map fun v : Val (bitAlts ars) => GTerm.app (k + (code v).1) (code v).2) = valsFrom k ars
  | [], _ => rfl
  | a :: ars, k => by
    refine (all_alt (bitFields a) (bitAlts ars) k).trans ?_
    rw [all_alts ars (k + 1)]
    show _ = (bitLists a).map (GTerm.app k) ++ _
    rw [← all_bits a, List.map_map]; rfl

/-- **The values are the same**, in the same order. -/
theorem all_choiceTy (ars : List Nat) : (REP41.all (choiceTy ars)).map code = vals ars := by
  show ((REP41.all (bitAlts ars)).map Val.con).map code = valsFrom 0 ars
  rw [List.map_map, ← all_alts ars 0]
  exact List.map_congr_left fun v _ => congrArg (GTerm.app · _) (Nat.zero_add _).symm

/-- **The assignments are the same**, in the same order. -/
theorem all_nest : ∀ W : REP37.World, (REP41.all (record (nest W))).map assign = REP37.all W
  | [] => rfl
  | (p, ars) :: W => by
    show (((REP41.all (choiceTy ars)).flatMap fun v => (REP41.all (record (nest W))).map (Val.pair v)).map (assign (W :=
        nest ((p, ars) :: W)))) = _
    refine List.map_flatMap.trans ?_
    show _ = (vals ars).flatMap fun g => (REP37.all W).map (REP37.set p g)
    rw [← all_choiceTy ars, List.flatMap_map, ← all_nest W]
    refine congrArg (List.flatMap · _) (funext fun v => ?_)
    refine List.map_map.trans ?_
    rw [List.map_map]; rfl

theorem region_nest (W : REP37.World) (D : DecisionMap) : region (nest W) D = REP37.region W D := by
  unfold REP37.region region
  rw [← all_nest, List.countP_map]; rfl

/-! ## The same shares -/

theorem sizes_append : ∀ Γ Δ : List (Ty .type), sizes (Γ ++ Δ) = sizes Γ * sizes Δ
  | [], _ => (Nat.one_mul _).symm
  | t :: Γ, Δ => by show t.size * sizes (Γ ++ Δ) = t.size * sizes Γ * sizes Δ; rw [sizes_append Γ Δ, Nat.mul_assoc]

theorem size_bits : ∀ a, (bitFields a).size = 2 ^ a
  | 0 => rfl
  | a + 1 => by show 2 * (bitFields a).size = _; rw [size_bits a, Nat.pow_succ, Nat.mul_comm]

theorem size_choiceTy (ars : List Nat) : (choiceTy ars).size = REP37.size ars := by
  show (bitAlts ars).size = _
  induction ars with
  | nil => rfl
  | cons a ars ih => show (bitFields a).size + (bitAlts ars).size = 2 ^ a + _; rw [size_bits, ih]

section Shares

variable {W : REP37.World} (hW : (W.map Prod.fst).Nodup) {D : DecisionMap} (hl : REP37.Linked W D)
include hW hl

/-- The factor of one bit. -/
theorem size_bit {p : Supply} {ars : List Nat} (hp : (p, ars) ∈ W) {k a t : Nat} (hk : nth ars k = some a) (ht : t < a) :
    sizes (types (leavesAt D bitTy (.arg t (.prog p)))) = if (D.lookup (.arg t (.prog p))).isSome then 1 else 2 := by
  unfold bitTy
  simp only [leavesAt]
  cases hd : D.lookup (.arg t (.prog p)) with
  | none => rfl
  | some d => cases d with
    | alias j => rfl
    | ctor j b =>
      have := ctor_at hW hl (.field hp hk ht) (DecisionMap.lookup_mem hd)
      match j, this with
      | 0, _ | 1, _ => rfl

/-- The bits of a constructor from the `n`th on. -/
theorem size_fields {p : Supply} {ars : List Nat} (hp : (p, ars) ∈ W) {k a : Nat} (hk : nth ars k = some a) : ∀ m n, n + m ≤ a →
    openBits D p n * sizes (types (leavesAt D (bitFields m) (.prog p, n))) = openBits D p (n + m)
  | 0, n, _ => Nat.mul_one _
  | m + 1, n, h => by
    have hn : n < a := by omega
    show openBits D p n * sizes (types (leavesAt D bitTy (.arg n (.prog p)) ++ leavesAt D (bitFields m) (.prog p, n + 1))) = _
    have ih := size_fields hp hk m (n + 1) (by omega)
    rw [types, List.map_append, sizes_append, ← Nat.mul_assoc]
    show openBits D p n * sizes (types (leavesAt D bitTy (.arg n (.prog p)))) * _ = _
    rw [size_bit hW hl hp hk hn, show n + (m + 1) = n + 1 + m by omega, ← ih]
    rfl

/-- **The factor of a choice is the product over the places that are unread in it.** -/
theorem factor_leaves {p : Supply} {ars : List Nat} (hp : (p, ars) ∈ W) :
    sizes (types (leavesAt D (choiceTy ars) (.prog p))) = factor D p ars := by
  unfold choiceTy factor
  simp only [leavesAt]
  cases hd : D.lookup (.prog p) with
  | none => show (choiceTy ars).size * 1 = _; rw [Nat.mul_one]; exact size_choiceTy ars
  | some d => cases d with
    | alias j => rfl
    | ctor k a =>
      have hk := ctor_at hW hl (.root hp) (DecisionMap.lookup_mem hd)
      have go : ∀ {cs : List Nat} {k : Nat}, nth cs k = some a →
          leavesAt D (bitAlts cs) (.prog p, k) = leavesAt D (bitFields a) (.prog p, 0) := by
        intro cs
        induction cs with
        | nil => exact fun h => nomatch h
        | cons c cs ih => exact fun {k} h => match k, h with
          | 0, h => by cases h; rfl
          | _ + 1, h => ih h
      show sizes (types (leavesAt D (bitAlts ars) (.prog p, k))) = openBits D p a
      have := size_fields hW hl hp hk a 0 (by omega)
      rw [go hk]
      rw [Nat.zero_add] at this
      exact (Nat.one_mul _).symm.trans this

/-- **The runtime's share is the product over the unread places.** -/
theorem share_nest : REP37.share W D = size (nest W) D := by
  have go : ∀ V : REP37.World, (∀ e ∈ V, e ∈ W) → REP37.share V D = size (nest V) D := by
    intro V
    induction V with
    | nil => exact fun _ => rfl
    | cons e V ih =>
      intro h
      show factor D e.1 e.2 * REP37.share V D = sizes (types (leavesAt D (choiceTy e.2) (.prog e.1) ++ leaves D (nest V)))
      rw [types, List.map_append, sizes_append, ih fun e he => h e (List.mem_cons_of_mem _ he)]
      exact congrArg (· * _) (factor_leaves hW hl (h e List.mem_cons_self)).symm
  exact go W fun _ h => h

end Shares

/-- **The runtime's share of a path of step REP37 is the count of its pattern in step REP41.** The pattern exists, an assignment
satisfies the path exactly if its values agree with the pattern, and the names of the pattern are the unread places. -/
theorem share_pattern {W : REP37.World} (hW : (W.map Prod.fst).Nodup) {D : DecisionMap} (hD : D.WellScoped)
    (hl : REP37.Linked W D) : ∃ f P, pattern (nest W) D f = some P ∧
      (∀ v, satB (val (assign v)) D = true ↔ P.agrees v = true) ∧
      REP37.share W D = (REP41.all (record (nest W))).countP P.agrees ∧
      REP37.share W D = REP41.share (types (leaves D (nest W))) P.uses := by
  have hW' : ((nest W).map Prod.fst).Nodup := by rw [nest_keys]; exact hW
  have hl' := linked_nest hW hD hl
  obtain ⟨f, P, hP⟩ := pattern_total hW' hD hl'
  obtain ⟨_, h₂, h₃⟩ := region_eq hW' hD.nodup hl' hP
  have h := (share_nest hW hl).trans h₃.symm
  exact ⟨f, P, hP, sat_iff hW' hD.nodup hl' hP, h.trans h₂.symm, h⟩

/-- **Step REP37's product formula without its premise that each choice has a value.** A choice without constructors makes both
sides 0, or the path isn't linked. -/
theorem region_share_any {W : REP37.World} (hW : (W.map Prod.fst).Nodup) {D : DecisionMap} (hD : D.WellScoped)
    (hl : REP37.Linked W D) : REP37.region W D = REP37.share W D := by
  rw [← region_nest, share_nest hW hl]
  exact region_size (by rw [nest_keys]; exact hW) hD (linked_nest hW hD hl)

end Cleap.REP51
