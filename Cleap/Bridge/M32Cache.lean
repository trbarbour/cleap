import Cleap.Bridge.M28Reuse

/-!
# Cleap.Bridge.M32Cache: keeping checked rules for later requests (step M32, an experiment)

doc/TASK-LEAN-AFTER-562.md M32; doc/reports/REPORT-M32.md. Step M28 says for which values the rules of one derivation can be used again. Here such
rules are kept, up to a fixed number, and later requests ask them first. **No rule and no table reads this module.**

* `Key`: the rows of the guards, the equation of the result and the format of the rules. An entry is used only where its key is that of the
  request, so a changed guard, another order of the unknowns or another result is a miss.
* `Entry`: the rules with the set of step M28, or without one where its period would be too large. Then the rules are worked out for each value.
  Its last field is a proof, so an entry that wasn't checked can't be made.
* `Answer`: a value is excluded, with the proof about this request, or it is open, with the reason. There is no answer "it is a result":
  a value outside a set is only open.
* `serve`: a request with the entries that are kept, and those for the next one. `licensed`: behind each hit is a derivation from the rows of the
  request itself that M23's `check` accepts. `serve_direct`: whatever is excluded without a cache is excluded with any cache.
* `grow`: a period that is large enough, from the divisions that fail, with a limit. `scripts/m32` finds it equal to M28's least period.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M32Cache

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M28Reuse

/-! ## Keys -/

/-- The version of `Graph` and `Reach`, for entries that are stored outside a run. -/
def currentFormat : Nat := 1

/-- **What an entry depends on.** The order of the unknowns is that of the coefficients, and the rules name guards by their place. -/
structure Key where
  format : Nat
  unknowns : Nat
  guards : List Con
  result : Option (List Int × Int)
  deriving DecidableEq, Repr

def keyOf {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) : Key :=
  let s := system (numIx ρ) 0 e
  ⟨currentFormat, s.1, s.2, equation? ρ e⟩

/-- The rows of the request for one value. -/
def Key.rows (K : Key) (v : Nat) : List Con := K.guards ++ valueRows v K.result

/-- The rules used again for the rows of a key. -/
def Key.again (K : Key) (g : Graph) (v : Nat) : Option Refused := M28Reuse.again K.unknowns (K.rows v) g

section Rows

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {v : Nat}

theorem keyOf_again {g : Graph} : (keyOf ρ e).again g v = againAt ρ e g v := (againAt_eq v).symm

theorem keyOf_check {D : Derivation} : check (keyOf ρ e).unknowns ((keyOf ρ e).rows v) D = checkValue ρ e (.ofNat v) D := by
  unfold checkValue valueSystem
  dsimp only
  rw [valueCons_eq]
  rfl

end Rows

/-! ## A period with a limit -/

/-- **From 1 on, a division that leaves a remainder in the step of the constant multiplies the period** by what is missing. There is at most one
such step for each rule. Nothing where the period would pass the limit, or where the rules don't fit. -/
def grow {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (limit : Nat) : (fuel P : Nat) → Option Reach
  | 0, _ => none
  | fuel + 1, P =>
    let s := system (numIx ρ) 0 e
    if 0 < P ∧ P ≤ limit then
      match lastRow s.1 s.2 (equation? ρ e) g P 0 with
      | .ok _ => (reach ρ e g P).toOption
      | .error (.line i (.remainder 0 c)) => match g.rules[i]? with
        | some (.div d _) => grow ρ e g limit fuel (P * (d / Nat.gcd d c.natAbs))
        | _ => none
      | .error _ => none
    else none

/-- The set of step M28, if its period is at most `limit`. -/
def reachWithin {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (limit : Nat) : Option Reach := grow ρ e g limit (g.rules.length + 1) 1

theorem grow_reach {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {g : Graph} {limit : Nat} {R : Reach} : ∀ {fuel P : Nat},
    grow ρ e g limit fuel P = some R → ∃ Q, 0 < Q ∧ Q ≤ limit ∧ reach ρ e g Q = .ok R
  | 0, _, h => nomatch h
  | fuel + 1, P, h => by
    unfold grow at h
    dsimp only at h
    split at h
    · rename_i hP
      split at h
      · exact ⟨P, hP.1, hP.2, toOption_some h⟩
      · split at h
        · exact grow_reach h
        · cases h
      · cases h
    · cases h

/-! ## Entries -/

/-- **Rules that were checked for a key.** The set may be missing. -/
structure Entry where
  key : Key
  graph : Graph
  set : Option Reach
  ok : ∀ R, set = some R → ∀ v, R.has v = true → key.again graph v = none

/-- Whether the entry excludes a value: its set tells, or else the rules are worked out. -/
def Entry.covers (E : Entry) (v : Nat) : Bool := match E.set with
  | some R => R.has v
  | none => (E.key.again E.graph v).isNone

theorem Entry.covers_ok {E : Entry} {v : Nat} (h : E.covers v = true) : E.key.again E.graph v = none := by
  unfold Entry.covers at h
  split at h
  · rename_i R hR; exact E.ok R hR v h
  · exact Option.isNone_iff_eq_none.mp h

/-- The entry for a request, with a set if the period stays within the limit. -/
def Entry.of {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (g : Graph) (limit : Nat) : Entry where
  key := keyOf ρ e
  graph := g
  set := reachWithin ρ e g limit
  ok R h v hv := by
    obtain ⟨Q, h0, -, hQ⟩ := grow_reach h
    exact keyOf_again.trans ((reach_has h0 hQ v).mp hv)

/-! ## Answers -/

/-- Why a request is open. None of these says that the value is a result. -/
inductive Open where
  /-- The search has no derivation. -/
  | notFound
  /-- It has one that the check refuses. -/
  | refused (why : Refused)
  deriving DecidableEq, Repr

/-- **An answer for one request and one value.** -/
inductive Answer {Γ : Ctx} (ρ : Env Γ) (e : Tm Γ .nat) (v : Nat) where
  | excluded (proof : ¬ Derives ρ e (.ofNat v))
  | open_ (why : Open)

def Answer.isExcluded {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {v : Nat} : Answer ρ e v → Bool
  | .excluded _ => true
  | .open_ _ => false

/-- A search for a derivation. It isn't trusted. -/
abbrev Finder : Type := Key → Nat → Option Derivation

section Serve

variable {Γ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {v : Nat}

/-- The entry answers this request. -/
def Entry.answers (K : Key) (v : Nat) (E : Entry) : Bool := decide (E.key = K) && E.covers v

/-- **Each hit is licensed by the premises of the request**: from its own rows some derivation with these rules is accepted by M23's `check`. -/
theorem licensed {E : Entry} (h : E.answers (keyOf ρ e) v = true) : ∃ D, graphOf D = E.graph ∧ checkValue ρ e (.ofNat v) D = none := by
  have h := Bool.and_eq_true_iff.mp h
  have hk : E.key = keyOf ρ e := of_decide_eq_true h.1
  have := E.covers_ok h.2
  rw [hk, keyOf_again] at this
  exact againAt_iff.mp this

theorem answers_excl {E : Entry} (h : E.answers (keyOf ρ e) v = true) : ¬ Derives ρ e (.ofNat v) := by
  obtain ⟨D, -, hD⟩ := licensed h
  exact value_excl hD (Total.ofNat v)

/-- Without a cache: the search and M23's check. -/
def direct (find : Finder) (ρ : Env Γ) (e : Tm Γ .nat) (v : Nat) : Answer ρ e v :=
  match find (keyOf ρ e) v with
  | none => .open_ .notFound
  | some D => match h : checkValue ρ e (.ofNat v) D with
    | none => .excluded (value_excl h (Total.ofNat v))
    | some w => .open_ (.refused w)

/-! ## The cache -/

/-- **At most `cap` entries**, the one that was used last in front. -/
structure Cache (cap : Nat) where
  entries : List Entry
  bounded : entries.length ≤ cap

def Cache.empty (cap : Nat) : Cache cap := ⟨[], Nat.zero_le _⟩

/-- A new entry in front. The last one goes where there are too many. -/
def Cache.insert {cap : Nat} (c : Cache cap) (E : Entry) : Cache cap := ⟨(E :: c.entries).take cap, List.length_take_le ..⟩

/-- An entry that is used goes to the front. -/
def front (p : Entry → Bool) (es : List Entry) : List Entry := match es.find? p with
  | some E => E :: es.eraseP p
  | none => es

theorem front_length {p : Entry → Bool} {es : List Entry} : (front p es).length = es.length := by
  unfold front
  split
  · rename_i E h
    have hm := List.mem_of_find?_eq_some h
    rw [List.length_cons, List.length_eraseP_of_mem hm (List.find?_some h)]
    have := List.length_pos_of_mem hm
    omega
  · rfl

/-- **One request with a cache.** A hit is answered from its entry. On a miss the search and the check run as without a cache, and an accepted
derivation is kept. -/
def serve {cap : Nat} (find : Finder) (limit : Nat) (c : Cache cap) (ρ : Env Γ) (e : Tm Γ .nat) (v : Nat) : Answer ρ e v × Cache cap :=
  let K := keyOf ρ e
  match h : c.entries.find? (Entry.answers K v) with
  | some _ => (.excluded (answers_excl (List.find?_some h)), ⟨front (Entry.answers K v) c.entries, by rw [front_length]; exact c.bounded⟩)
  | none => match find K v with
    | none => (.open_ .notFound, c)
    | some D => match h : checkValue ρ e (.ofNat v) D with
      | none => (.excluded (value_excl h (Total.ofNat v)), c.insert (Entry.of ρ e (graphOf D) limit))
      | some w => (.open_ (.refused w), c)

/-- **Nothing is lost**: what is excluded without a cache is excluded with every cache, whatever it keeps. -/
theorem serve_direct {cap : Nat} {find : Finder} {limit : Nat} (c : Cache cap) (h : (direct find ρ e v).isExcluded = true) :
    (serve find limit c ρ e v).1.isExcluded = true := by
  unfold serve
  dsimp only
  split
  · rfl
  · unfold direct at h
    split at h
    · cases h
    · rename_i D hD
      split at h
      · rename_i hc
        rfl
      · cases h

/-- **And what a cache adds comes from an entry with the key of the request.** -/
theorem serve_hit {cap : Nat} {find : Finder} {limit : Nat} {c : Cache cap} (h : (serve find limit c ρ e v).1.isExcluded = true) :
    (∃ E ∈ c.entries, E.key = keyOf ρ e ∧ E.covers v = true) ∨ (direct find ρ e v).isExcluded = true := by
  unfold serve at h
  dsimp only at h
  split at h
  · rename_i E hE
    have hp := Bool.and_eq_true_iff.mp (show Entry.answers (keyOf ρ e) v E = true from List.find?_some hE)
    exact .inl ⟨E, List.mem_of_find?_eq_some hE, of_decide_eq_true hp.1, hp.2⟩
  · right
    split at h
    · cases h
    · rename_i D hD
      split at h
      · rename_i hc
        unfold direct
        split
        · rename_i hn; rw [hD] at hn; cases hn
        · rename_i D' hD'
          cases hD.symm.trans hD'
          split
          · rfl
          · rename_i w hw; rw [hc] at hw; cases hw
      · cases h

end Serve

/-! ## In the kernel -/

/-- **A set that was checked for one request serves every request with the same key**, for example another term with the same rows. -/
theorem shared_excl {Γ Δ : Ctx} {ρ : Env Γ} {e : Tm Γ .nat} {σ : Env Δ} {f : Tm Δ .nat} {g : Graph} {R : Reach}
    (h : checkReach ρ e g R = true) (hk : keyOf σ f = keyOf ρ e) {v : Nat} (hv : R.has v = true) : ¬ Derives σ f (.ofNat v) := by
  have hr := checkReach_ok h
  have := (reach_has hr.1 hr.2 v).mp hv
  rw [← keyOf_again, ← hk, keyOf_again] at this
  obtain ⟨D, -, hD⟩ := againAt_iff.mp this
  exact value_excl hD (Total.ofNat v)

end Cleap.Bridge.M32Cache
