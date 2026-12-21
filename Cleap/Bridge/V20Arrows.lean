import Cleap.Bridge.Regions

/-!
# Cleap.Bridge.V20Arrows: instantiation indexed by the arrows that remain (step V20.3)

doc/TASK-V20.md W9, H4, T5. Step V13.5's instantiation (`Cleap.Bridge.Regions.instantiate`) binds a
supplied summary at a parameter's delegation, arrow `0`, and knows no arrows: since step V19 it
refuses a delegation to a later arrow (`Callee.value ⟨.param k, j⟩`) rather than bind the summary at
the wrong one (V19Tests, P6). Here a function value's summary is indexed by arrow:

* **`ArrowSum`**: one summary per arrow of a function value, each relative to the supply that
  arrow is handed (D27: one supply per arrow). A lifted lambda of two arrows draws its body's sites
  from its last supply, so its summary is `[[], body]` (Fable's ruling P6 on V19).
* **`instUseA`/`instantiateA`**: a delegation to arrow `j` of parameter `k` (arrow `0` is the
  plain parameter delegation, `Callee.param k`; a later one `Callee.value ⟨.param k, j⟩`) is
  followed by arrow `j`'s summary, placed below the delegated region; a missing arrow is refused
  by name, and so is an arrow summary that delegates to a callee with no summary here
  (`closedKind`, as `instUse` refuses one). Then the identity check, as `instantiate`.
* **H4, composition** (`armOf_drop`, `instUseA_forward`): applying a
  function value to fewer supplies than its arrows (`c` of them), and returning it (a callee past its group of
  `c` arrows), leave the value's remaining arrows: its summary is `A.drop c`, and arrow `j` of the
  result is arrow `c + j` of the original. Forwarding keeps the value's identity (the parameter it
  is), its captured environment (the same `ArrowSum`, no copy) and its consumed prefix (`c`), and
  allocates no lambda (the forwarded summary adds no use of its own).
-/

namespace Cleap.Bridge.V20Arrows

open Cleap.Bridge.Regions

/-- A function value's summary per arrow, each relative to the supply handed at that arrow. -/
abbrev ArrowSum := List Summary

/-- The summaries supplied for parameters, by arrow. -/
abbrev ArrowEnv := List (String × ArrowSum)

/-- The parameter and arrow a delegation hands its supply to, if it is a parameter's. -/
def paramArrow : UseKind → Option (String × Nat)
  | .delegate (.param k) => some (k, 0)
  | .delegate (.value ⟨.param k, j⟩) => some (k, j)
  | _ => none

/-- The summary supplied for parameter `k` (decided by `String`'s decidable equality, so no lemma
about `==` on strings is needed). -/
def lookupArrows (env : ArrowEnv) (k : String) : Option ArrowSum :=
  (env.find? fun p => decide (p.1 = k)).map (·.2)

theorem lookupArrows_cons (env : ArrowEnv) (k : String) (A : ArrowSum) :
    lookupArrows ((k, A) :: env) k = some A := by
  simp only [lookupArrows, List.find?_cons]
  rfl

/-- Arrow `j` of a value's summary. -/
def armOf (A : ArrowSum) (j : Nat) : Option Summary := A[j]?

/-- An entry a supplied arrow summary may hold: an allocation, or a delegation already resolved.
Any other delegation (to the value itself, to a named callee, to a parameter or another function
value) names a callee whose uses the supplied summary does not account for, and there is no
summary here to follow it with (as `Regions.calleeKnown` refuses one, for `instUse`). -/
def closedKind : UseKind → Bool
  | .alloc | .delegate (.resolved _) => true
  | _ => false

/-- A delegation to arrow `j` of parameter `k`, instantiated: arrow `j`'s summary must exist and
be closed (`closedKind`: an unaccounted callee inside it is refused by name, as `instUse` refuses
one); its entries, relative to the supply handed at that arrow, are placed below the delegated
region and extend the delegation's identity (as a named callee's are, `instUse`). -/
def armStep (env : ArrowEnv) (u : Use) (k : String) (j : Nat) : Except String Summary :=
  match lookupArrows env k with
  | none => .error s!"no summary is supplied for the higher-order callee `{k}`"
  | some A =>
    match armOf A j with
    | none => .error s!"the summary supplied for `{k}` has no arrow {j}"
    | some cs =>
      match cs.find? (fun v => !closedKind v.kind) with
      | some v => .error s!"the summary supplied for arrow {j} of `{k}` delegates {v.path} to a \
          callee with no summary here ({repr v.kind})"
      | none =>
        .ok ({ u with kind := .delegate (.resolved k) } ::
          cs.map fun v => { ident := u.ident ++ v.ident, path := v.path ++ u.path, kind := v.kind })

/-- **One entry, instantiated by arrow.** An allocation, or a delegation to the level or to a
resolved callee, is kept; a delegation to arrow `j` of parameter `k` is `armStep`. Anything else (a
named callee, a value with no parameter) is refused here. -/
def instUseA (env : ArrowEnv) (u : Use) : Except String Summary :=
  match u.kind with
  | .alloc | .delegate .self | .delegate (.resolved _) => .ok [u]
  | kind =>
    match paramArrow kind with
    | none => .error s!"the use at {u.path} is handed to {repr kind}, which has no arrow summary here"
    | some (k, j) => armStep env u k j

theorem instUseA_param {env : ArrowEnv} {u : Use} {k : String} {j : Nat}
    (h : paramArrow u.kind = some (k, j)) : instUseA env u = armStep env u k j := by
  obtain ⟨i, p, kind⟩ := u
  cases kind with
  | alloc => cases h
  | delegate c =>
    cases c with
    | self => cases h
    | fn _ => cases h
    | resolved _ => cases h
    | param k₀ => simp only [paramArrow, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | value r =>
      obtain ⟨b, a⟩ := r
      cases b with
      | param k₀ =>
        simp only [paramArrow, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
      | lam _ => cases h
      | ret _ => cases h
      | contract _ => cases h
      | choice _ _ _ => cases h

/-- **Instantiation by arrow**: each entry instantiated, then the identity check. -/
def instantiateA (env : ArrowEnv) (sum : Summary) : Except String Summary := do
  let parts ← sum.mapM (instUseA env)
  let flat := parts.flatten
  identCheck flat
  return flat

/-! ## H4: composition through under-application and return -/

/-- A value applied to `c` supplies, or returned past a group of `c` arrows, keeps its remaining
arrows: arrow `j` of the result is arrow `c + j` of the value. -/
theorem armOf_drop (A : ArrowSum) (c j : Nat) : armOf (A.drop c) j = armOf A (c + j) := by
  simp [armOf, List.getElem?_drop]

/-- The use that hands its supply to arrow `j` of parameter `k`. -/
def toArrow (u : Use) (k : String) (j : Nat) : Use :=
  { u with kind := if j = 0 then .delegate (.param k) else .delegate (.value ⟨.param k, j⟩) }

theorem paramArrow_toArrow (u : Use) (k : String) (j : Nat) :
    paramArrow (toArrow u k j).kind = some (k, j) := by
  unfold toArrow; split
  · subst_vars; rfl
  · rfl

/-- **H4 for one use.** Forwarding a parameter `k`, applied to `c` supplies, as a parameter `k'`
whose summary is the remaining arrows: arrow `j` of `k'` instantiates exactly as arrow `c + j` of
`k` (the same entries, in the same places, below the resolved delegation, which names the value it
resolves), and one succeeds exactly when the other does. -/
theorem instUseA_forward (env : ArrowEnv) (k k' : String) (A : ArrowSum) (c j : Nat) (u : Use) :
    (instUseA ((k', A.drop c) :: env) (toArrow u k' j)).toOption.map List.tail =
      (instUseA ((k, A) :: env) (toArrow u k (c + j))).toOption.map List.tail := by
  rw [instUseA_param (paramArrow_toArrow u k' j), instUseA_param (paramArrow_toArrow u k (c + j))]
  simp only [armStep, lookupArrows_cons, armOf_drop]
  have hp : (toArrow u k' j).path = (toArrow u k (c + j)).path := rfl
  have hi : (toArrow u k' j).ident = (toArrow u k (c + j)).ident := rfl
  rw [hp, hi]
  cases armOf A (c + j) with
  | none => rfl
  | some cs =>
    dsimp only
    cases cs.find? (fun v => !closedKind v.kind) with
    | none => rfl
    | some v => simp only [Except.toOption, Option.map_none]

end Cleap.Bridge.V20Arrows
