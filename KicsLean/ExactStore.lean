import KicsLean.Constrained
import KicsLean.Sorts
import KicsLean.Equality
theorem CleapLibraryModule.KicsLean.ExactStore.runtime : True := trivial

/-!
# The exact store of an answer's Peano part (step C1b, C1b.2)

doc/TASK-C1b.md W5–W7, X1–X4; doc/DESIGN.md D36.

The relaxed store of step C1 (`storeOf`) keeps the atoms, `x ≥ 0`, and `x = n` only where the
map fixes a whole numeral. The **exact store** compiles the Peano part of the map reachable from
the listed variables:

* **Interning.** From each listed variable, the raw chain through the map is a single path: an
  alias has one successor, a successor decision `ctor 1 1` has its child `arg 0 u`, and zero or no
  entry stops it (`chainF`, fuel `D.length + 1`). The interned IDs are the listed variables
  followed by those chains. Each ID gets the column of its first occurrence (`idxIn`), so the
  listed variables keep columns `0 … n − 1` (they must be distinct) and the other columns are
  private. Sharing is by ID: one column per interned ID, with an equality for each alias.
  (W5 asks for one column per canonical ID; a column per ID with alias equalities has the same
  models, and needs no canonicalisation. Recorded in doc/reports/REPORT-C1b.md.)
* **Closure is validated, not proved.** The store is built only if the listed variables are
  distinct and scoped, and every interned ID's entry is `none`, `ctor 0 0`, `ctor 1 1` whose child
  is interned, or an alias whose target is interned (`entryOK`). Anything else (another
  constructor, or fuel too small to close the chains) gives `none`: the answer is classified from
  the relaxed store (W7).
* **Atoms.** For every interned `u`: `u ≥ 0`; an alias `u = v`; zero `u = 0`; a successor
  `u = v + 1`.

**X1** (`exactStore_sound`): a coherent valuation satisfying the map, with natural values on the
listed variables, gives a model of the exact store (it reads every interned ID as a natural), and
on the listed columns that model is the valuation's own environment.
-/

namespace KicsLean.Linear

section Store

variable {S : TypingCtx}

/-! ## Interning -/

/-- The raw chain from `u` through `D`, with fuel. -/
def chainF (D : DecisionMap) : Nat → ID → List ID
  | 0, _ => []
  | f + 1, u => u :: match lookupDec u D with
    | some (.alias j) => chainF D f j
    | some (.ctor 1 1) => chainF D f (.arg 0 u)
    | _ => []

/-- The elements of a list not in `seen`, each once, in order of first occurrence. -/
def dedupAux : List ID → List ID → List ID
  | _, [] => []
  | seen, v :: vs => if seen.contains v then dedupAux seen vs else v :: dedupAux (v :: seen) vs

theorem mem_dedupAux : ∀ {seen L : List ID} {u : ID}, u ∈ dedupAux seen L → u ∈ L ∧ u ∉ seen
  | _, [], _, h => by simp [dedupAux] at h
  | seen, v :: vs, u, h => by
    simp only [dedupAux] at h
    split at h
    · obtain ⟨h1, h2⟩ := mem_dedupAux h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rename_i hc
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, fun hm => hc (List.contains_iff_mem.mpr hm)⟩
      · obtain ⟨h1, h2⟩ := mem_dedupAux h
        exact ⟨List.mem_cons_of_mem _ h1, fun hm => h2 (List.mem_cons_of_mem _ hm)⟩

/-- The interned IDs: the listed variables, then the IDs of the chains from them that are new,
each once (so the store's width is the number of distinct IDs plus repeated listed variables). -/
def interned (D : DecisionMap) (vars : List ID) : List ID :=
  vars ++ dedupAux vars (vars.flatMap (chainF D (D.length + 1)))

/-- The column of `u`: the position of its first occurrence. -/
def idxIn : List ID → ID → Nat
  | [], _ => 0
  | v :: vs, u => if v = u then 0 else idxIn vs u + 1

theorem getElem?_idxIn : ∀ {U : List ID} {u : ID}, u ∈ U → U[idxIn U u]? = some u
  | v :: vs, u, h => by
    simp only [idxIn]
    by_cases e : v = u
    · rw [if_pos e]; simp [e]
    · rw [if_neg e]
      have : u ∈ vs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      simpa using getElem?_idxIn this

theorem idxIn_append_nodup : ∀ {vs : List ID} (R : List ID), vs.Nodup → ∀ {k : Nat}
    (hk : k < vs.length), idxIn (vs ++ R) vs[k] = k
  | v :: vs, R, hn, k, hk => by
    have hn' := List.nodup_cons.mp hn
    match k, hk with
    | 0, _ => simp [idxIn]
    | k + 1, hk =>
      have hk' : k < vs.length := by simpa using hk
      have hne : v ≠ vs[k] := fun e => hn'.1 (e ▸ List.getElem_mem hk')
      simp only [List.cons_append, idxIn, List.getElem_cons_succ]
      rw [if_neg hne, idxIn_append_nodup R hn'.2 hk']

/-! ## The store -/

/-- Each ID once, keeping the last occurrence. -/
def nubID : List ID → List ID
  | [] => []
  | v :: vs => if vs.contains v then nubID vs else v :: nubID vs

theorem mem_nubID : ∀ {L : List ID} {u : ID}, u ∈ nubID L ↔ u ∈ L
  | [], _ => Iff.rfl
  | v :: vs, u => by
    simp only [nubID]
    split
    · rename_i hc
      have hv : v ∈ vs := by simpa using hc
      rw [mem_nubID]
      constructor
      · exact List.mem_cons_of_mem _
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact hv
        · exact h
    · rw [List.mem_cons, List.mem_cons, mem_nubID]

theorem nodup_nubID : ∀ (L : List ID), (nubID L).Nodup
  | [] => List.nodup_nil
  | v :: vs => by
    simp only [nubID]
    split
    · exact nodup_nubID vs
    · rename_i hc
      refine List.nodup_cons.mpr ⟨fun h => hc ?_, nodup_nubID vs⟩
      simpa using mem_nubID.mp h


/-- The entry of an interned ID is in the Peano part and stays inside the interned IDs. -/
def entryOK (D : DecisionMap) (U : List ID) (u : ID) : Bool :=
  match lookupDec u D with
  | none => true
  | some (.alias j) => U.contains j
  | some (.ctor 0 0) => true
  | some (.ctor 1 1) => U.contains (.arg 0 u)
  | some _ => false

/-- The atoms of one interned ID. -/
def entryAtoms (D : DecisionMap) (U : List ID) (u : ID) : List Atom :=
  nonneg (idxIn U u) :: match lookupDec u D with
  | some (.alias j) => [.eq ((Lin.var (idxIn U u)).sub (Lin.var (idxIn U j)))]
  | some (.ctor 0 0) => [.eq (Lin.var (idxIn U u))]
  | some (.ctor 1 1) =>
    [.eq (((Lin.var (idxIn U u)).sub (Lin.var (idxIn U (.arg 0 u)))).sub (Lin.const' 1))]
  | _ => []

/-- An exact store: its columns (column `c` is the ID `cols[c]`) and its atoms. -/
structure ExactStore where
  cols : List ID
  atoms : List Atom

/-- The checks under which the exact store is built (W7): the listed variables are distinct and
scoped, every interned ID has the type code of numbers in the context `S`, and every interned entry is
in the Peano part. The type-code check is not used by the laws; it keeps a pair-typed or untyped ID
out of the store, so that no witness gives it a number (W7, L14). -/
def exactOK (S : TypingCtx) (D : DecisionMap) (vars : List ID) : Bool :=
  decide vars.Nodup && vars.all D.scopedInB &&
    (interned D vars).all (fun u => typeCodeOf S u == some .nat) &&
    (interned D vars).all (entryOK D (interned D vars))

/-- **W5.** The exact store, or `none` outside the Peano part (W7). -/
def exactStore (S : TypingCtx) (D : DecisionMap) (vars : List ID) : Option ExactStore :=
  if exactOK S D vars then
    some ⟨interned D vars, (nubID (interned D vars)).flatMap (entryAtoms D (interned D vars))⟩
  else none

theorem exactStore_spec {D : DecisionMap} {vars : List ID} {E : ExactStore}
    (h : exactStore S D vars = some E) :
    exactOK S D vars = true ∧ E.cols = interned D vars ∧
      E.atoms = (nubID (interned D vars)).flatMap (entryAtoms D (interned D vars)) := by
  unfold exactStore at h
  split at h
  · rename_i hok
    cases h
    exact ⟨hok, rfl, rfl⟩
  · cases h

theorem models_flatMap {ρ : Nat → Int} {U : List ID} {f : ID → List Atom} :
    Models ρ (U.flatMap f) ↔ ∀ u ∈ U, Models ρ (f u) := by
  constructor
  · intro h u hu a ha
    exact h a (List.mem_flatMap.mpr ⟨u, hu, ha⟩)
  · intro h a ha
    obtain ⟨u, hu, ha⟩ := List.mem_flatMap.mp ha
    exact h u hu a ha

/-! ## X1: a valuation gives a model -/

section Sound

variable {σ : Valuation} {D : DecisionMap}

/-- A natural whose term is decided zero reads `0`. -/
theorem decode_zero {g : GTerm} (h : g.ctorIs 0 0 = true) : N.L.decode g = some 0 := by
  obtain ⟨as, rfl, hl⟩ := GTerm.ctorIs_iff.mp h
  match as, hl with
  | [], _ => rfl

/-- Natural values propagate along a chain. -/
theorem chain_nat (hσ : Coherent σ) (hD : σ ⊨ D) :
    ∀ (f : Nat) (u : ID), (N.L.decode (σ u)).isSome = true →
      ∀ w ∈ chainF D f u, (N.L.decode (σ w)).isSome = true
  | 0, _, _, _, hw => by simp [chainF] at hw
  | f + 1, u, hu, w, hw => by
    simp only [chainF, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · split at hw
      · rename_i j hl
        have he := lookupDec_sound D hD hl
        simp only [Decision.holds, decide_eq_true_eq] at he
        exact chain_nat hσ hD f j (he ▸ hu) w hw
      · rename_i hl
        have he := lookupDec_sound D hD hl
        obtain ⟨y, hy⟩ : ∃ y, σ (ID.child 0 u) = y := ⟨_, rfl⟩
        have hs := (holds_ctor_one σ hσ u 1 y).mp ⟨he, hy⟩
        refine chain_nat hσ hD f (.arg 0 u) ?_ w hw
        rw [hs] at hu
        have : σ (.arg 0 u) = y := hy
        rw [this]
        simp only [N.L.decode] at hu
        cases hd : N.L.decode y with
        | none => rw [hd] at hu; cases hu
        | some _ => rfl
      · simp at hw

/-- Every interned ID reads a natural. -/
theorem interned_nat (hσ : Coherent σ) (hD : σ ⊨ D) {vars : List ID} (hN : NatAt σ vars) :
    NatAt σ (interned D vars) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hN u hu
  · obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp (mem_dedupAux hu).1
    exact chain_nat hσ hD _ v (hN v hv) u hw

/-- The environment at an interned ID's column is its natural. -/
theorem envAt_idxIn {U : List ID} {u : ID} (hu : u ∈ U) :
    envAt σ U (idxIn U u) = ((N.L.decode (σ u)).getD 0 : Nat) := by
  simp only [envAt, nth_eq, getElem?_idxIn hu, Option.bind_some]

theorem natCast_inj' {a b : Nat} (h : (a : Int) = (b : Int)) : a = b := Int.ofNat.inj h

/-- The atoms of each interned ID hold in the valuation's environment. -/
theorem entryAtoms_models (hσ : Coherent σ) (hD : σ ⊨ D) {U : List ID} (hN : NatAt σ U)
    (hok : U.all (entryOK D U) = true) {u : ID} (hu : u ∈ U) :
    Models (envAt σ U) (entryAtoms D U u) := by
  have hoku : entryOK D U u = true := List.all_eq_true.mp hok u hu
  simp only [entryAtoms]
  refine Models.cons.mpr ⟨?_, ?_⟩
  · simp only [nonneg, Atom.holds, Lin.eval_sub, Lin.eval_const', Lin.eval_var]
    have : (0 : Int) ≤ envAt σ U (idxIn U u) := by rw [envAt_idxIn hu]; exact Int.natCast_nonneg _
    omega
  · simp only [entryOK] at hoku
    split
    · rename_i j hl
      rw [hl] at hoku
      have hj : j ∈ U := by simpa using hoku
      have he := lookupDec_sound D hD hl
      simp only [Decision.holds, decide_eq_true_eq] at he
      refine Models.singleton.mpr ?_
      simp only [Atom.holds, Lin.eval_sub, Lin.eval_var, envAt_idxIn hu, envAt_idxIn hj, he]
      omega
    · rename_i hl
      have he := lookupDec_sound D hD hl
      refine Models.singleton.mpr ?_
      simp only [Atom.holds, Lin.eval_var, envAt_idxIn hu, decode_zero he]
      rfl
    · rename_i hl
      rw [hl] at hoku
      have hc : ID.arg 0 u ∈ U := by simpa using hoku
      have he := lookupDec_sound D hD hl
      have hs := (holds_ctor_one σ hσ u 1 (σ (.arg 0 u))).mp ⟨he, rfl⟩
      refine Models.singleton.mpr ?_
      simp only [Atom.holds, Lin.eval_sub, Lin.eval_var, Lin.eval_const', envAt_idxIn hu,
        envAt_idxIn hc, hs, N.L.decode]
      cases hd : N.L.decode (σ (.arg 0 u)) with
      | none =>
        have := hN _ hc; rw [hd] at this; cases this
      | some n => simp only [Option.map_some, Option.getD_some]; omega
    · exact Models.nil _

/-- **X1 (`exactStore_sound`).** A coherent valuation that satisfies the map and reads the listed
variables as naturals gives a model of the exact store, and that model agrees with the valuation's
environment on the listed columns. -/
theorem exactStore_sound (hσ : Coherent σ) (hD : σ ⊨ D) {vars : List ID} (hN : NatAt σ vars)
    {E : ExactStore} (h : exactStore S D vars = some E) :
    Models (envAt σ E.cols) E.atoms ∧ ∀ k, k < vars.length → envAt σ E.cols k = envAt σ vars k := by
  obtain ⟨hok, hc, ha⟩ := exactStore_spec h
  simp only [exactOK, Bool.and_eq_true] at hok
  rw [hc, ha]
  refine ⟨models_flatMap.mpr fun u hu =>
    entryAtoms_models hσ hD (interned_nat hσ hD hN) hok.2 (mem_nubID.mp hu), fun k hk => ?_⟩
  simp only [envAt, nth_eq, interned, List.getElem?_append_left hk]

end Sound

/-! ## X2: a model gives a valuation

Pin every interned ID that the map leaves undecided to its column's number (`numBinds`). Each
pinned ID is scoped and undecided, so every binding of its chain lands on a fresh hole and is
added as it is (`addBinds_chain`); pinning one ID leaves the others scoped and undecided. The
pinned map is well-scoped, so it has a coherent model (`exists_model`), which satisfies the map and
the pins; by the store's equations it reads every interned ID as its column's number
(`pinned_decode`). -/

section Complete

open DecisionMap

theorem lookupDec_eq : ∀ (D : DecisionMap) (i : ID), lookupDec i D = D.lookup i
  | [], _ => rfl
  | (j, d) :: D, i => by
    simp only [lookupDec, DecisionMap.lookup, List.lookup]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h]
      have : (i == j) = false := by
        show decide (i = j) = false
        exact decide_eq_false (fun e => h e.symm)
      rw [this]
      try exact lookupDec_eq D i

theorem arg_ne_self : ∀ (t : Nat) (u : ID), ID.arg t u ≠ u
  | _, .prog _, h => by cases h
  | _, .arg _ _, h => by
    cases h

/-- A binding of a constructor at a scoped, undecided ID is added as it is. -/
theorem addBind_fresh {D : DecisionMap} (hD : D.WellScoped) {u : ID} (hs : D.ScopedIn u)
    (hn : D.lookup u = none) (k a : Nat) : D.addBind (u, .ctor k a) = some ((u, .ctor k a) :: D) := by
  have hc : D.canon u = u := canon_fix hD hs (fun j h => by rw [hn] at h; cases h)
  simp only [addBind, hc, hn]

/-- A scoped, undecided ID's argument holes have no entry. -/
theorem lookup_arg_undecided {D : DecisionMap} (hD : D.WellScoped) {u : ID} (hn : D.lookup u = none)
    (t : Nat) : D.lookup (.arg t u) = none := by
  cases h : D.lookup (.arg t u) with
  | none => rfl
  | some d => exact absurd (hD.keys _ (lookup_mem h)) (ScopedIn.not_arg_of_undecided hD hn)

theorem lookup_cons_ne {D : DecisionMap} {u w : ID} {d : Decision} (h : w ≠ u) :
    DecisionMap.lookup ((u, d) :: D) w = D.lookup w := by
  simp only [DecisionMap.lookup, List.lookup]
  have : (w == u) = false := decide_eq_false h
  rw [this]

/-- **One chain of pins.** At a scoped, undecided ID the chain `numBinds u n` is well-scoped
along the maps it builds and is added; the result extends the map, is well-scoped, and leaves the
entries of the other scoped IDs alone. -/
theorem addBinds_chain : ∀ (n : Nat) {D : DecisionMap} {u : ID}, D.WellScoped → D.ScopedIn u →
    D.lookup u = none →
    BindsWS' D (numBinds u n) ∧ ∃ D', D.addBinds (numBinds u n) = some D' ∧ D'.WellScoped ∧
      (∀ e ∈ D, e ∈ D') ∧ ∀ w, D.ScopedIn w → w ≠ u → D'.lookup w = D.lookup w
  | 0, D, u, hD, hs, hn => by
    have hb := addBind_fresh hD hs hn 0 0
    have hws : BindsWS' D (numBinds u 0) :=
      ⟨⟨ScopedIn.reach hD hs, fun _ h => nomatch h⟩, fun _ _ => trivial⟩
    refine ⟨hws, (u, .ctor 0 0) :: D, by simp only [numBinds, addBinds, hb], ?_, fun e he => List.mem_cons_of_mem _ he,
      fun w _ hw => lookup_cons_ne hw⟩
    exact addBinds_wellScoped hD hws (by simp only [numBinds, addBinds, hb])
  | n + 1, D, u, hD, hs, hn => by
    have hb := addBind_fresh hD hs hn 1 1
    let D₁ : DecisionMap := (u, Decision.ctor 1 1) :: D
    have hws₁ : BindsWS' D [(u, .ctor 1 1)] :=
      ⟨⟨ScopedIn.reach hD hs, fun _ h => nomatch h⟩, fun _ _ => trivial⟩
    have hD₁ : D₁.WellScoped := addBinds_wellScoped hD hws₁ (by simp only [addBinds, hb]; rfl)
    have hsub : ∀ e ∈ D, e ∈ D₁ := fun e he => List.mem_cons_of_mem _ he
    have hs₁ : D₁.ScopedIn (.arg 0 u) := ⟨ScopedIn.mono hsub hs, 1, 1, List.mem_cons_self, by decide⟩
    have hn₁ : D₁.lookup (.arg 0 u) = none := by
      rw [lookup_cons_ne (arg_ne_self 0 u)]; exact lookup_arg_undecided hD hn 0
    obtain ⟨hwsR, D', hadd, hD', hsub', hframe⟩ := addBinds_chain n hD₁ hs₁ hn₁
    refine ⟨⟨⟨ScopedIn.reach hD hs, fun _ h => nomatch h⟩, fun D₂ h₂ => ?_⟩, D', ?_, hD', ?_, ?_⟩
    · rw [hb] at h₂; cases h₂; exact hwsR
    · simp only [numBinds, addBinds, hb]; exact hadd
    · exact fun e he => hsub' e (hsub e he)
    · intro w hw hne
      have hne' : w ≠ .arg 0 u := by
        rintro rfl; exact ScopedIn.not_arg_of_undecided hD hn hw
      rw [hframe w (ScopedIn.mono hsub hw) hne', lookup_cons_ne hne]

theorem addBinds_append : ∀ (D : DecisionMap) (a b : Binds),
    D.addBinds (a ++ b) = (D.addBinds a).bind (fun D' => D'.addBinds b)
  | D, [], b => rfl
  | D, x :: a, b => by
    simp only [List.cons_append, addBinds]
    split
    · exact addBinds_append _ a b
    · rfl

theorem bindsWS'_append : ∀ (D : DecisionMap) (a b : Binds), BindsWS' D a →
    (∀ D', D.addBinds a = some D' → BindsWS' D' b) → BindsWS' D (a ++ b)
  | D, [], b, _, h => h D rfl
  | D, x :: a, b, ⟨hok, hrest⟩, h => by
    refine ⟨hok, fun D₁ h₁ => bindsWS'_append D₁ a b (hrest D₁ h₁) (fun D' h' => h D' ?_)⟩
    simp only [addBinds, h₁]; exact h'

/-- **All the pins.** For distinct IDs that are scoped and undecided, the concatenated chains are
well-scoped along the maps they build and are added, giving a well-scoped extension. -/
theorem addBinds_pins (f : ID → Nat) : ∀ (P : List ID) {D : DecisionMap}, D.WellScoped →
    P.Nodup → (∀ u ∈ P, D.ScopedIn u ∧ D.lookup u = none) →
    BindsWS' D (P.flatMap fun u => numBinds u (f u)) ∧
      ∃ D', D.addBinds (P.flatMap fun u => numBinds u (f u)) = some D' ∧ D'.WellScoped
  | [], D, hD, _, _ => ⟨trivial, D, rfl, hD⟩
  | u :: P, D, hD, hnd, hP => by
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨hs, hn⟩ := hP u List.mem_cons_self
    obtain ⟨hws, D₁, h₁, hD₁, hsub, hframe⟩ := addBinds_chain (f u) hD hs hn
    have hP₁ : ∀ w ∈ P, D₁.ScopedIn w ∧ D₁.lookup w = none := by
      intro w hw
      obtain ⟨hsw, hnw⟩ := hP w (List.mem_cons_of_mem _ hw)
      have hne : w ≠ u := fun e => hnd'.1 (e ▸ hw)
      exact ⟨ScopedIn.mono hsub hsw, by rw [hframe w hsw hne]; exact hnw⟩
    obtain ⟨hwsR, D', h', hD'⟩ := addBinds_pins f P hD₁ hnd'.2 hP₁
    simp only [List.flatMap_cons]
    refine ⟨bindsWS'_append D _ _ hws (fun D₂ h₂ => ?_), D', ?_, hD'⟩
    · rw [h₁] at h₂; cases h₂; exact hwsR
    · rw [addBinds_append, h₁]; exact h'

/-- A satisfied chain of pins reads its number. -/
theorem numBinds_decode {σ : Valuation} (hσ : Coherent σ) :
    ∀ (n : Nat) (i : ID), (σ ⊨ numBinds i n) → N.L.decode (σ i) = some n
  | 0, i, h => decode_zero ((sat_cons σ _ _).mp h).1
  | n + 1, i, h => by
    obtain ⟨h1, h2⟩ := (sat_cons σ _ _).mp h
    have hs := (holds_ctor_one σ hσ i 1 (σ (.arg 0 i))).mp ⟨h1, rfl⟩
    rw [hs]
    simp only [N.L.decode, numBinds_decode hσ n (.arg 0 i) h2, Option.map_some]

theorem lookupDec_mem {D : DecisionMap} {i : ID} {d : Decision} (h : lookupDec i D = some d) :
    (i, d) ∈ D := lookup_mem (by rw [← lookupDec_eq]; exact h)

/-- The interned IDs that the map leaves undecided, each once. -/
def undecidedIn (D : DecisionMap) (U : List ID) : List ID :=
  (nubID U).filter fun u => (lookupDec u D).isNone

/-- The pins: each undecided interned ID gets its column's number. -/
def pinsOf (D : DecisionMap) (U : List ID) (ρ : Nat → Int) : Binds :=
  (undecidedIn D U).flatMap fun u => numBinds u (ρ (idxIn U u)).toNat

theorem sat_flatMap {σ : Valuation} {L : List ID} {g : ID → Binds} (h : σ ⊨ L.flatMap g) {u : ID}
    (hu : u ∈ L) : σ ⊨ g u :=
  fun e he => h e (List.mem_flatMap.mpr ⟨u, hu, he⟩)

/-- Chains stay in scope. -/
theorem chain_scoped {D : DecisionMap} (hD : D.WellScoped) :
    ∀ (f : Nat) (u : ID), D.ScopedIn u → ∀ w ∈ chainF D f u, D.ScopedIn w
  | 0, _, _, _, hw => by simp [chainF] at hw
  | f + 1, u, hu, w, hw => by
    simp only [chainF, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · split at hw
      · rename_i j hl
        exact chain_scoped hD f j (hD.targets u j (lookupDec_mem hl)) w hw
      · rename_i hl
        exact chain_scoped hD f (.arg 0 u)
          (show D.ScopedIn (.arg 0 u) from ⟨hu, 1, 1, lookupDec_mem hl, by decide⟩) w hw
      · simp at hw

theorem interned_scoped {D : DecisionMap} (hD : D.WellScoped) {vars : List ID}
    (hv : ∀ v ∈ vars, D.ScopedIn v) : ∀ u ∈ interned D vars, D.ScopedIn u := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hv u hu
  · obtain ⟨v, hvm, hw⟩ := List.mem_flatMap.mp (mem_dedupAux hu).1
    exact chain_scoped hD _ v (hv v hvm) u hw

/-- **The pinned valuation reads every interned ID as its column's number**, by the store's
equations, by induction on a rank of the map. -/
theorem pinned_decode {D : DecisionMap} {U : List ID} {ρ : Nat → Int} {σ : Valuation}
    (hσ : Coherent σ) (hsD : σ ⊨ D) (hsP : σ ⊨ pinsOf D U ρ)
    (hm : ∀ u ∈ U, Models ρ (entryAtoms D U u)) (hok : U.all (entryOK D U) = true)
    {r : ID → Nat} (hr : (∀ i j, (i, Decision.alias j) ∈ D → r j < r i) ∧
      (∀ i k a, (i, Decision.ctor k a) ∈ D → ∀ t, t < a → r (.arg t i) < r i)) :
    ∀ n, ∀ u ∈ U, r u < n → N.L.decode (σ u) = some (ρ (idxIn U u)).toNat
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, u, hu, hn => by
    have hoku : entryOK D U u = true := List.all_eq_true.mp hok u hu
    have hA := hm u hu
    simp only [entryOK] at hoku
    simp only [entryAtoms] at hA
    obtain ⟨_, hA⟩ := Models.cons.mp hA
    split at hoku
    · rename_i hl
      have hP : u ∈ undecidedIn D U := by
        simp only [undecidedIn, List.mem_filter, mem_nubID, hl, Option.isNone_none, and_true]
        exact hu
      exact numBinds_decode hσ _ u (sat_flatMap hsP hP)
    · rename_i j hl
      rw [hl] at hA
      have hj : j ∈ U := by simpa using hoku
      have he := lookupDec_sound D hsD hl
      simp only [Decision.holds, decide_eq_true_eq] at he
      have ih := pinned_decode hσ hsD hsP hm hok hr n j hj
        (Nat.lt_of_lt_of_le (hr.1 u j (lookupDec_mem hl)) (Nat.le_of_lt_succ hn))
      have hq := Models.singleton.mp hA
      simp only [Atom.holds, Lin.eval_sub, Lin.eval_var] at hq
      rw [he, ih]
      congr 2
      omega
    · rename_i hl
      rw [hl] at hA
      have hq := Models.singleton.mp hA
      simp only [Atom.holds, Lin.eval_var] at hq
      rw [decode_zero (lookupDec_sound D hsD hl), hq]
      rfl
    · rename_i hl
      rw [hl] at hA
      have hc : ID.arg 0 u ∈ U := by simpa using hoku
      have hs := (holds_ctor_one σ hσ u 1 (σ (.arg 0 u))).mp ⟨lookupDec_sound D hsD hl, rfl⟩
      have ih := pinned_decode hσ hsD hsP hm hok hr n _ hc
        (Nat.lt_of_lt_of_le (hr.2 u 1 1 (lookupDec_mem hl) 0 (by decide)) (Nat.le_of_lt_succ hn))
      have hq := Models.singleton.mp hA
      simp only [Atom.holds, Lin.eval_sub, Lin.eval_var, Lin.eval_const'] at hq
      have hnn := (Models.cons.mp (hm _ hc)).1
      simp only [nonneg, Atom.holds, Lin.eval_sub, Lin.eval_const', Lin.eval_var] at hnn
      rw [hs]
      simp only [N.L.decode, ih, Option.map_some]
      congr 1
      omega
    · cases hoku

theorem exactOK_parts {D : DecisionMap} (hD : D.WellScoped) {vars : List ID}
    (hok : exactOK S D vars = true) :
    vars.Nodup ∧ (interned D vars).all (entryOK D (interned D vars)) = true ∧
      ∀ u ∈ undecidedIn D (interned D vars), D.ScopedIn u ∧ D.lookup u = none := by
  simp only [exactOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hnd, hvs⟩, _⟩, hent⟩ := hok
  have hvs : ∀ v ∈ vars, D.ScopedIn v := fun v hv =>
    scopedInB_sound D v (List.all_eq_true.mp hvs v hv)
  refine ⟨of_decide_eq_true hnd, hent, fun u hu => ?_⟩
  simp only [undecidedIn, List.mem_filter, mem_nubID] at hu
  refine ⟨interned_scoped hD hvs u hu.1, ?_⟩
  rw [← lookupDec_eq]
  cases e : lookupDec u D with
  | none => rfl
  | some d => rw [e] at hu; cases hu.2

/-- **X3a (`exact_pins_add`).** On a well-scoped map whose exact store is built, the pins of any
numbers are well-scoped along the maps they build and are added: lifting never fails at the map
level. -/
theorem exact_pins_add {D : DecisionMap} (hD : D.WellScoped) {vars : List ID} {E : ExactStore}
    (h : exactStore S D vars = some E) (ρ : Nat → Int) :
    BindsWS' D (pinsOf D E.cols ρ) ∧ ∃ D', D.addBinds (pinsOf D E.cols ρ) = some D' ∧
      D'.WellScoped := by
  obtain ⟨hok, hc, _⟩ := exactStore_spec h
  obtain ⟨_, _, hP⟩ := exactOK_parts hD hok
  rw [hc]
  exact addBinds_pins (fun u => (ρ (idxIn (interned D vars) u)).toNat) _ hD
    (List.Nodup.sublist List.filter_sublist (nodup_nubID _)) hP

/-- A valuation that satisfies the map and the pins of a model of the exact store reads each listed
variable as the model's value. -/
theorem pinned_env {D : DecisionMap} (hD : D.WellScoped) {vars : List ID} {E : ExactStore}
    (h : exactStore S D vars = some E) {ρ : Nat → Int} (hm : Models ρ E.atoms) {σ : Valuation}
    (hσ : Coherent σ) (hsD : σ ⊨ D) (hsP : σ ⊨ pinsOf D E.cols ρ) :
    NatAt σ vars ∧ ∀ k, k < vars.length → envAt σ vars k = ρ k := by
  obtain ⟨hok, hc, ha⟩ := exactStore_spec h
  obtain ⟨hnd, hent, _⟩ := exactOK_parts hD hok
  rw [ha] at hm
  rw [hc] at hsP
  have hm' : ∀ u ∈ interned D vars, Models ρ (entryAtoms D (interned D vars) u) :=
    fun u hu => models_flatMap.mp hm u (mem_nubID.mpr hu)
  obtain ⟨r, hr⟩ := hD.acyclic
  have hdec : ∀ u ∈ interned D vars, N.L.decode (σ u) = some (ρ (idxIn (interned D vars) u)).toNat := fun u hu =>
    pinned_decode hσ hsD hsP hm' hent hr (r u + 1) u hu (Nat.lt_succ_self _)
  refine ⟨fun v hv => ?_, fun k hk => ?_⟩
  · rw [hdec v (List.mem_append_left _ hv)]; rfl
  · have hvk : vars[k] ∈ interned D vars := List.mem_append_left _ (List.getElem_mem hk)
    have hidx : idxIn (interned D vars) vars[k] = k := idxIn_append_nodup _ hnd hk
    have hnn := (Models.cons.mp (hm' _ hvk)).1
    simp only [nonneg, Atom.holds, Lin.eval_sub, Lin.eval_const', Lin.eval_var] at hnn
    simp only [envAt, nth_eq, List.getElem?_eq_getElem hk, Option.bind_some, hdec _ hvk,
      Option.getD_some]
    have e1 : ρ (idxIn (interned D vars) vars[k]) = ρ k := congrArg ρ hidx
    omega

/-- **X2 (`exactStore_complete`).** For a well-scoped map, a model of the exact store gives one
coherent valuation that satisfies the map and reads each listed variable as its column's value. -/
theorem exactStore_complete {D : DecisionMap} (hD : D.WellScoped) {vars : List ID} {E : ExactStore}
    (h : exactStore S D vars = some E) {ρ : Nat → Int} (hm : Models ρ E.atoms) :
    ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ NatAt σ vars ∧ ∀ k, k < vars.length → envAt σ vars k = ρ k := by
  obtain ⟨hws, D', hadd, hD'⟩ := exact_pins_add hD h ρ
  obtain ⟨σ, hσ, hs'⟩ := exists_model hD'
  obtain ⟨hsD, hsP⟩ := (addBinds_sat_iff hD hws hadd hσ).mp hs'
  exact ⟨σ, hσ, hsD, pinned_env hD h hm hσ hsD hsP⟩

end Complete

/-! ## W6: the law with the query's atoms

The query's atoms may mention only the listed columns (W9, `atomsWithin`); then they don't see the
private columns, and the two directions combine. -/

/-- Every atom mentions only columns below `n`. -/
def atomsWithin (n : Nat) (Γ : List Atom) : Bool := Γ.all fun a => decide (a.lin.coeffs.length ≤ n)

theorem dot_congr : ∀ (cs : List Int) {ρ ρ' : Nat → Int}, (∀ k, k < cs.length → ρ k = ρ' k) →
    dot cs ρ = dot cs ρ'
  | [], _, _, _ => rfl
  | c :: cs, ρ, ρ', h => by
    simp only [dot]
    rw [h 0 (by simp), dot_congr cs (ρ := fun i => ρ (i + 1)) (ρ' := fun i => ρ' (i + 1))
      (fun k hk => h (k + 1) (by simp; omega))]

theorem models_congr {n : Nat} {Γ : List Atom} (hw : atomsWithin n Γ = true) {ρ ρ' : Nat → Int}
    (h : ∀ k, k < n → ρ k = ρ' k) : Models ρ Γ ↔ Models ρ' Γ := by
  have key : ∀ a ∈ Γ, (a.holds ρ ↔ a.holds ρ') := by
    intro a ha
    have hl : a.lin.coeffs.length ≤ n := of_decide_eq_true (List.all_eq_true.mp hw a ha)
    have he : ∀ p : Lin, p.coeffs.length ≤ n → p.eval ρ = p.eval ρ' := fun p hp => by
      simp only [Lin.eval]
      rw [dot_congr p.coeffs (fun k hk => h k (by omega))]
    cases a with
    | le p => simp only [Atom.holds]; rw [he p hl]
    | eq p => simp only [Atom.holds]; rw [he p hl]
  exact ⟨fun hm a ha => (key a ha).mp (hm a ha), fun hm a ha => (key a ha).mpr (hm a ha)⟩

/-- **W6, both directions.** For a well-scoped map whose exact store is built, and atoms over the
listed columns: the exact store and the atoms have a model iff one coherent valuation satisfies
the map, reads the listed variables as naturals, and satisfies the atoms. -/
theorem exactStore_law {D : DecisionMap} (hD : D.WellScoped) {vars : List ID} {E : ExactStore}
    (h : exactStore S D vars = some E) {Γ : List Atom} (hw : atomsWithin vars.length Γ = true) :
    (∃ ρ, Models ρ (E.atoms ++ Γ)) ↔
      ∃ σ, Coherent σ ∧ (σ ⊨ D) ∧ NatAt σ vars ∧ Models (envAt σ vars) Γ := by
  constructor
  · rintro ⟨ρ, hm⟩
    obtain ⟨hE, hΓ⟩ := models_append.mp hm
    obtain ⟨σ, hσ, hsD, hN, henv⟩ := exactStore_complete hD h hE
    exact ⟨σ, hσ, hsD, hN, (models_congr hw henv).mpr hΓ⟩
  · rintro ⟨σ, hσ, hsD, hN, hΓ⟩
    obtain ⟨hE, hagree⟩ := exactStore_sound hσ hsD hN h
    exact ⟨envAt σ E.cols, models_append.mpr ⟨hE, (models_congr hw hagree).mpr hΓ⟩⟩

end Store

/-! ## The bridge on the exact store

`bridgeX` classifies an answer on its exact store when that is built, and on the relaxed store
otherwise (W7). On the exact path a closed store drops the answer (sound by X1), a model is pinned
into the map (`labelExact`; the pins always add, X3a) and the answer is witnessed when the program
then has a value. `constrained` refuses a query whose atoms mention a column outside the listed
variables (W9). -/

/-- Why a constrained query was refused. -/
inductive Refusal where
  /-- The atom at this position mentions a column outside the listed variables. -/
  | atomOutOfRange (pos : Nat)
  deriving DecidableEq, Repr

section BridgeX

variable {α : Type} [Normalize α] (S : TypingCtx) (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID)
  (Γ : List Atom) (t : α)

/-- Label an exact-store model: pin it into the map; witnessed when the program has a value. -/
def labelExact (D : DecisionMap) (U : List ID) (m : List Int) : Label :=
  match D.addBinds (pinsOf D U (envOf m)) with
  | some D' => if hasValue D' t then .witnessed m D' else .storeModel m
  | none => .storeModel m

/-- A label at most a store model (W7). -/
def capLabel : Label → Label
  | .witnessed m _ => .storeModel m
  | l => l

/-- Classify one answer, on its exact store where that is built. Otherwise the answer is classified
on the relaxed store and labelled at most a store model (W7): outside the numeric context a model
must not be lifted into a witness. -/
def classifyX (a : Answer α) : Option (CAnswer α) :=
  match exactStore S a.map vars with
  | none => (classify solver fuel vars Γ t a).map fun c => ⟨c.answer, capLabel c.label⟩
  | some E =>
    let ls := solve solver fuel (E.atoms ++ Γ)
    if ls.all Leaf.isClosed then none
    else match ls.findSome? Leaf.modelOf with
      | some m => some ⟨a, labelExact t a.map E.cols m⟩
      | none => some ⟨a, .unresolved⟩

/-- **The bridge on the exact store.** `undecided` is set when some kept answer is not witnessed. -/
def bridgeX (r : SearchResult α) : CResult α :=
  let as := r.answers.filterMap (classifyX S solver fuel vars Γ t)
  ⟨vars, Γ, as, { r.flags with undecided := r.flags.undecided || as.any (!·.label.isWitnessed) }⟩

/-- **W9.** A constrained query: refused if an atom mentions a column outside the listed
variables. -/
def constrained (r : SearchResult α) : Except Refusal (CResult α) :=
  if atomsWithin vars.length Γ then .ok (bridgeX S solver fuel vars Γ t r)
  else .error (.atomOutOfRange (Γ.findIdx fun a => !decide (a.lin.coeffs.length ≤ vars.length)))

theorem constrained_ok {r : SearchResult α} {c : CResult α}
    (h : constrained S solver fuel vars Γ t r = .ok c) :
    atomsWithin vars.length Γ = true ∧ c = bridgeX S solver fuel vars Γ t r := by
  unfold constrained at h
  split at h
  · rename_i hw; cases h; exact ⟨hw, rfl⟩
  · cases h

theorem classifyX_answer {a : Answer α} {c : CAnswer α} (h : classifyX S solver fuel vars Γ t a = some c) :
    c.answer = a := by
  simp only [classifyX] at h
  split at h
  · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
    exact (classify_answer solver fuel vars Γ t hc' : c'.answer = a)
  · split at h
    · cases h
    · split at h <;> (simp only [Option.some.injEq] at h; subst h; rfl)

theorem mem_bridgeX {r : SearchResult α} {c : CAnswer α}
    (hc : c ∈ (bridgeX S solver fuel vars Γ t r).answers) : c.answer ∈ r.answers := by
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  rw [classifyX_answer S solver fuel vars Γ t hac]; exact ha

/-- **The exact bridge drops nothing that has a constrained instance**, for every solver and fuel. -/
theorem bridgeX_keeps (hw : atomsWithin vars.length Γ = true) {r : SearchResult α} {a : Answer α}
    (ha : a ∈ r.answers) {σ : Valuation} (hσ : Coherent σ) (hD : σ ⊨ a.map) (hN : NatAt σ vars)
    (hΓ : Models (envAt σ vars) Γ) :
    ∃ c ∈ (bridgeX S solver fuel vars Γ t r).answers, c.answer = a := by
  suffices h : ∃ c, classifyX S solver fuel vars Γ t a = some c by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, List.mem_filterMap.mpr ⟨a, ha, hc⟩, classifyX_answer S solver fuel vars Γ t hc⟩
  simp only [classifyX]
  split
  · obtain ⟨c, hc⟩ := classify_keeps solver fuel vars Γ t hσ hD hN hΓ
    rw [hc]; exact ⟨_, rfl⟩
  · rename_i E hE
    obtain ⟨hm, hagree⟩ := exactStore_sound hσ hD hN hE
    have hmod : Models (envAt σ E.cols) (E.atoms ++ Γ) :=
      models_append.mpr ⟨hm, (models_congr hw hagree).mpr hΓ⟩
    split
    · rename_i hall; exact absurd hmod (solve_all_closed solver hall _)
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- **Coverage with atoms is exact**, for every solver and solver fuel. -/
theorem coversC_bridgeX_iff (hw : atomsWithin vars.length Γ = true) {β : Type} [Semantics α β]
    (r : SearchResult α) (v : β) :
    CoversC vars Γ (bridgeX S solver fuel vars Γ t r).plain v ↔ CoversC vars Γ r.answers v := by
  constructor
  · rintro ⟨a, ha, σ, h⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact ⟨c.answer, mem_bridgeX S solver fuel vars Γ t hc, σ, h⟩
  · rintro ⟨a, ha, σ, hσ, hD, hI, hN, hΓ⟩
    obtain ⟨c, hc, rfl⟩ := bridgeX_keeps S solver fuel vars Γ t hw ha hσ hD hN hΓ
    exact ⟨c.answer, List.mem_map.mpr ⟨c, hc, rfl⟩, σ, hσ, hD, hI, hN, hΓ⟩

/-- An exhaustive exact-bridge result has an exhaustive search under it and only witnessed answers. -/
theorem bridgeX_exhaustive {r : SearchResult α}
    (h : (bridgeX S solver fuel vars Γ t r).flags.exhaustive = true) :
    r.flags.exhaustive = true ∧
      ∀ c ∈ (bridgeX S solver fuel vars Γ t r).answers, c.label.isWitnessed = true := by
  simp only [bridgeX, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.any_eq_false] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨by simp [Flags.exhaustive, h1, h2, h3], fun c hc => ?_⟩
  have := h4 c hc
  simpa using this

end BridgeX

section WitnessX

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α]
  [LawfulProbe α]

/-- **R1 on the exact store (`witnessedX_sound`).** Every answer that the exact bridge labels
witnessed has an instance under one coherent valuation that satisfies its map, reads the listed
variables as naturals and satisfies the atoms. -/
theorem Refining.witnessedX_sound (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (S : TypingCtx) (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom)
    (hw : atomsWithin vars.length Γ = true) {c : CAnswer α}
    (hc : c ∈ (bridgeX S solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).answers)
    {m : List Int} {D' : DecisionMap} (hl : c.label = .witnessed m D') :
    ∃ v : β, CoversC vars Γ [c.answer] v := by
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  simp only [classifyX] at hac
  split at hac
  · -- The relaxed fallback is capped at a store model (W7): never witnessed.
    obtain ⟨c', _, rfl⟩ := Option.map_eq_some_iff.mp hac
    cases hl' : c'.label <;> rw [hl'] at hl <;> cases hl
  · rename_i E hE
    split at hac
    · cases hac
    · split at hac
      · rename_i m' hm
        simp only [Option.some.injEq] at hac
        subst hac
        obtain ⟨Δ, hΔ⟩ := findSome_modelOf _ hm
        have hmod := solve_model_sound solver fuel _ _ Δ hΔ
        obtain ⟨hmE, hmΓ⟩ := models_append.mp hmod
        have hws := Refining.search_wellScoped P hG k budget _ ha
        obtain ⟨hbs, _⟩ := exact_pins_add hws hE (envOf m')
        simp only [labelExact] at hl
        split at hl
        · rename_i D₁ hadd
          split at hl
          · rename_i hval
            have hws' := DecisionMap.addBinds_wellScoped hws hbs hadd
            simp only [hasValue] at hval
            split at hval
            · rename_i a' hp
              obtain ⟨σ, v, hσ, hsD, hI⟩ := Completes.has_instance (hG k) hws' hp
              have hsat := (DecisionMap.addBinds_sat_iff hws hbs hadd hσ).mp hsD
              have hgood := Completes.good_scoped (hG k)
              have e1 := Agrees.agree hws' hσ hsD hgood ((eval_value_iff _ _ _).mpr hp)
              have e2 := Agrees.agree hws hσ hsat.1 hgood (Refining.search_eval_top P k budget _ ha)
              have hI' : Instance σ a.value v := by
                show Semantics.sem σ a.value = _
                rw [← e2, e1]; exact hI
              obtain ⟨hN, henv⟩ := pinned_env hws hE hmE hσ hsat.1 hsat.2
              exact ⟨v, a, List.mem_singleton_self _, σ, hσ, hsat.1, hI', hN,
                (models_congr hw henv).mpr hmΓ⟩
            · cases hval
          · cases hl
        · cases hl
      · simp only [Option.some.injEq] at hac; subst hac; cases hl

/-- **R2 on the exact store.** An exhaustive exact-bridge result has only witnessed answers, each
with a constrained instance. -/
theorem Refining.bridgeX_exhaustive' (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (S : TypingCtx) (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom)
    (hw : atomsWithin vars.length Γ = true)
    (h : (bridgeX S solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).flags.exhaustive = true) :
    ∀ c ∈ (bridgeX S solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).answers,
      c.label.isWitnessed = true ∧ ∃ v : β, CoversC vars Γ [c.answer] v := by
  intro c hc
  have hwit := (bridgeX_exhaustive S solver fuel vars Γ _ h).2 c hc
  refine ⟨hwit, ?_⟩
  cases hl : c.label with
  | witnessed m D' => exact Refining.witnessedX_sound P hG k budget S solver fuel vars Γ hw hc hl
  | storeModel m => rw [hl] at hwit; cases hwit
  | unresolved => rw [hl] at hwit; cases hwit

/-- **Completeness with atoms on the exact store.** -/
theorem Refining.bridgeX_complete (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (hex : (P.search k budget).flags.exhaustive = true)
    (S : TypingCtx) (solver : List Atom → Verdict) (fuel : Nat) (vars : List ID) (Γ : List Atom)
    (hw : atomsWithin vars.length Γ = true) :
    ∃ n, ∀ m, n ≤ m → ∀ (σ : Valuation) (v : β), Coherent σ →
      Semantics.sem σ (P.run m Supply.root) = .value v → NatAt σ vars →
      Models (envAt σ vars) Γ →
      CoversC vars Γ (bridgeX S solver fuel vars Γ (P.run k Supply.root) (P.search k budget)).plain v := by
  obtain ⟨n, _, hn⟩ := Refining.search_complete P hG k budget hex
  refine ⟨n, fun m hm σ v hσ hv hN hΓ => ?_⟩
  obtain ⟨a, ha, hD, hI⟩ := hn m hm σ v hσ hv
  exact (coversC_bridgeX_iff S solver fuel vars Γ (P.run k Supply.root) hw _ v).mpr
    ⟨a, ha, σ, hσ, hD, hI, hN, hΓ⟩

end WitnessX

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Linear.exactStore_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactStore_sound
/-- info: 'KicsLean.Linear.exactStore_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactStore_complete
/-- info: 'KicsLean.Linear.exactStore_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactStore_law
/-- info: 'KicsLean.Linear.exact_pins_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exact_pins_add
/-- info: 'KicsLean.Linear.coversC_bridgeX_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversC_bridgeX_iff
/-- info: 'KicsLean.Linear.Refining.witnessedX_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.witnessedX_sound
/-- info: 'KicsLean.Linear.Refining.bridgeX_exhaustive'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.bridgeX_exhaustive'
/-- info: 'KicsLean.Linear.Refining.bridgeX_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.bridgeX_complete
/-- info: 'KicsLean.Linear.exactStore' does not depend on any axioms -/
#guard_msgs in #print axioms exactStore

end KicsLean.Linear
