import Cleap.Bridge.REP29Fields
library_module bridge

/-!
# Cleap.Bridge.REP29Decide: whether two pieces are the same for every client, computed (step REP29)

doc/TASK-LEAN-AFTER-588.md; doc/DESIGN.md D24, D33, Q22. A run reads a list of alternatives. This module reads all
lists at once: `Shape` is the finite tree of the choices that a reading waits for, with its results at the leaves.

* `demands_run`: the tree of an order says what every run of it says.
* `like_iff`: two trees are compared once, node by node, and that decides the test. No bound on the runs is assumed.
* **`everywhere_iff`**: so whether two pieces agree for every client in a fixed environment is computed
  (`everywhere`), from the orders of `Cleap/Bridge/REP29Fields.lean`.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean

/-- All runs of a reading: the results, below the choices that it waits for. -/
inductive Shape (β : Type) where
  | ok (y : β) (D : DecisionMap)
  | need (i : ID) (s₀ s₁ : Shape β)
  | bad

namespace Shape

variable {β γ : Type}

/-- The run for a list of alternatives. -/
def run : Shape β → List Bool → Walk β
  | .ok y D, ks => .ok y D ks
  | .need i _ _, [] => .need i
  | .need _ s₀ _, false :: ks => s₀.run ks
  | .need _ _ s₁, true :: ks => s₁.run ks
  | .bad, _ => .bad

/-- One reading after another. -/
def bind : Shape β → (β → DecisionMap → Shape γ) → Shape γ
  | .ok y D, f => f y D
  | .need i s₀ s₁, f => .need i (s₀.bind f) (s₁.bind f)
  | .bad, _ => .bad

theorem run_bind (f : β → DecisionMap → Shape γ) : ∀ (s : Shape β) (ks : List Bool),
    (s.bind f).run ks = (s.run ks).bind fun y D ks => (f y D).run ks
  | .ok _ _, _ => rfl
  | .need _ _ _, [] => rfl
  | .need _ s₀ _, false :: ks => run_bind f s₀ ks
  | .need _ _ s₁, true :: ks => run_bind f s₁ ks
  | .bad, _ => rfl

/-- A choice, as `Trace.atChoice` reads it. -/
def atChoice (i : ID) (ars : List Nat) (D : DecisionMap) (go : Nat → DecisionMap → Shape β) : Shape β :=
  match D.lookup i with
  | some d => match d.pick ars with
    | some k => go k D
    | none => .bad
  | none => match isTwo ars with
    | false => .bad
    | true => .need i (go 0 ((i, dec false) :: D)) (go 1 ((i, dec true) :: D))

theorem atChoice_run {i : ID} {ars : List Nat} {D : DecisionMap} {go : Nat → DecisionMap → Shape β}
    {go' : Nat → DecisionMap → List Bool → Walk β} (h : ∀ k D ks, go' k D ks = (go k D).run ks) (ks : List Bool) :
    Trace.atChoice i ars D ks go' = (atChoice i ars D go).run ks := by
  unfold Trace.atChoice atChoice
  cases D.lookup i with
  | some d =>
    dsimp only
    cases d.pick ars with
    | some k => exact h k D ks
    | none => rfl
  | none =>
    dsimp only
    cases isTwo ars with
    | false => rfl
    | true =>
      match ks with
      | [] => rfl
      | false :: ks => exact h ..
      | true :: ks => exact h ..

/-- The map at a leaf is `D` and the choices on the way there, no more. -/
def Honest : DecisionMap → Shape β → Prop
  | D, .ok _ E => E = D
  | D, .need i s₀ s₁ => Honest ((i, dec false) :: D) s₀ ∧ Honest ((i, dec true) :: D) s₁
  | _, .bad => True

theorem Honest.bind {f : β → DecisionMap → Shape γ} (hf : ∀ y E, Honest E (f y E)) :
    ∀ {s : Shape β} {D : DecisionMap}, Honest D s → Honest D (s.bind f)
  | .ok y _, _, h => by cases h; exact hf y _
  | .need _ _ _, _, ⟨h₀, h₁⟩ => ⟨h₀.bind hf, h₁.bind hf⟩
  | .bad, _, _ => trivial

theorem Honest.atChoice {i : ID} {ars : List Nat} {go : Nat → DecisionMap → Shape β} (h : ∀ k D, Honest D (go k D))
    (D : DecisionMap) : Honest D (atChoice i ars D go) := by
  unfold Shape.atChoice
  cases D.lookup i with
  | some d =>
    dsimp only
    cases d.pick ars with
    | some k => exact h k D
    | none => trivial
  | none =>
    dsimp only
    cases isTwo ars with
    | false => trivial
    | true => exact ⟨h .., h ..⟩

/-- The two trees say the same: the same places to wait at, and the same results, and `at_` holds for the maps there.
The events need no check of their own, since they are the choices on the way (`Honest`). -/
def like (P P' : ID → Option Nat) (at_ : DecisionMap → DecisionMap → Bool) :
    Shape (List Bool) → Shape (List Bool) → Bool
  | .ok v D, .ok w E => decide (v = w) && at_ D E
  | .need i s₀ s₁, .need j t₀ t₁ => decide (P i = P' j) && (like P P' at_ s₀ t₀ && like P P' at_ s₁ t₁)
  | _, _ => false

/-- What `like` decides about one list of alternatives. -/
def Both (P P' : ID → Option Nat) (at_ : DecisionMap → DecisionMap → Bool) (r r' : Walk (List Bool)) : Prop :=
  LikeLog P P' r r' ∧ ∀ {v D w E}, r = .ok v D [] → r' = .ok w E [] → at_ D E = true

theorem like_iff {P P' : ID → Option Nat} {at_ : DecisionMap → DecisionMap → Bool} :
    ∀ {s t : Shape (List Bool)} {D E : DecisionMap}, Honest D s → Honest E t →
    D.map (decisionView P) = E.map (decisionView P') →
    (like P P' at_ s t = true ↔ ∀ ks, Both P P' at_ (s.run ks) (t.run ks))
  | .ok v _, .ok w _, _, _, hs, ht, h => by
    cases hs
    cases ht
    unfold like
    rw [Bool.and_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun hv _ => ⟨⟨rfl, hv.1, h⟩, fun h₁ h₂ => by cases h₁; cases h₂; exact hv.2⟩,
      fun h => ⟨(h []).1.2.1, (h []).2 rfl rfl⟩⟩
  | .need i s₀ s₁, .need j t₀ t₁, D, E, hs, ht, h => by
    have next : P i = P' j → ∀ k, ((i, dec k) :: D).map (decisionView P) = ((j, dec k) :: E).map (decisionView P') :=
      fun hP k => by
        show (P i, _) :: D.map (decisionView P) = (P' j, _) :: E.map (decisionView P')
        rw [hP, h]
    unfold like
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨hP, h₀, h₁⟩ ks
      match ks with
      | [] => exact ⟨hP, fun h => nomatch h⟩
      | false :: ks => exact (like_iff hs.1 ht.1 (next hP _)).mp h₀ ks
      | true :: ks => exact (like_iff hs.2 ht.2 (next hP _)).mp h₁ ks
    · intro h
      have hP : P i = P' j := (h []).1
      exact ⟨hP, (like_iff hs.1 ht.1 (next hP _)).mpr fun ks => h (false :: ks),
        (like_iff hs.2 ht.2 (next hP _)).mpr fun ks => h (true :: ks)⟩
  | .ok _ _, .need _ _ _, _, _, _, _, _ => ⟨nofun, fun h => (h []).1.elim⟩
  | .ok _ _, .bad, _, _, _, _, _ => ⟨nofun, fun h => (h []).1.elim⟩
  | .need _ _ _, .ok _ _, _, _, _, _, _ => ⟨nofun, fun h => (h []).1.elim⟩
  | .need _ _ _, .bad, _, _, _, _, _ => ⟨nofun, fun h => (h []).1.elim⟩
  | .bad, .ok _ _, _, _, _, _, _ => ⟨nofun, fun h => (h []).1.elim⟩
  | .bad, .need _ _ _, _, _, _, _, _ => ⟨nofun, fun h => (h []).1.elim⟩
  | .bad, .bad, _, _, _, _, _ => ⟨nofun, fun h => (h []).1.elim⟩

end Shape

/-! ## The tree of an order -/

def bitShape : Bool.L → DecisionMap → Shape Bool
  | .false, D => .ok false D
  | .true, D => .ok true D
  | .choice i ars alts, D => Shape.atChoice i ars D fun k => bitShape (alts k)
  | _, _ => .bad

def pairShape {α β : Type} : Pair.L α β → DecisionMap → Shape (α × β)
  | .mk x y, D => .ok (x, y) D
  | .choice i ars alts, D => Shape.atChoice i ars D fun k => pairShape (alts k)
  | _, _ => .bad

def headShape : (a : Ty) → L a → DecisionMap → Shape (Head a)
  | .bit, x => bitShape x
  | .pair _ _, x => pairShape x

def underShape : {a : Ty} → Leaf a → Head a → DecisionMap → Shape Bool
  | _, .bit, b, D => .ok b D
  | .pair a _, .fst l, y, D => (headShape a y.1 D).bind (underShape l)
  | .pair _ b, .snd l, y, D => (headShape b y.2 D).bind (underShape l)

/-- One bit of a lifted value. -/
def bitOf {a : Ty} (l : Leaf a) (x : L a) (D : DecisionMap) : Shape Bool := (headShape a x D).bind (underShape l)

/-- **All runs of an order**, at once. -/
def allRuns {a : Ty} : List (Leaf a) → L a → DecisionMap → Shape (List Bool)
  | [], _, D => .ok [] D
  | l :: ls, x, D => (bitOf l x D).bind fun v D => (allRuns ls x D).bind fun vs D => .ok (v :: vs) D

theorem bit_run : ∀ (x : Bool.L) (D : DecisionMap) (ks : List Bool), walkBit x D ks = (bitShape x D).run ks
  | .false, _, _ => rfl
  | .true, _, _ => rfl
  | .choice _ _ alts, _, ks => Shape.atChoice_run (fun k => bit_run (alts k)) ks
  | .fail, _, _ => rfl
  | .hole _, _, _ => rfl
  | .guard _ _ _, _, _ => rfl
  | .cut, _, _ => rfl

theorem pair_run {α β : Type} : ∀ (x : Pair.L α β) (D : DecisionMap) (ks : List Bool),
    walkPair x D ks = (pairShape x D).run ks
  | .mk _ _, _, _ => rfl
  | .choice _ _ alts, _, ks => Shape.atChoice_run (fun k => pair_run (alts k)) ks
  | .fail, _, _ => rfl
  | .hole _, _, _ => rfl
  | .guard _ _ _, _, _ => rfl
  | .cut, _, _ => rfl

theorem head_run : (a : Ty) → (x : L a) → (D : DecisionMap) → (ks : List Bool) →
    walk a x D ks = (headShape a x D).run ks
  | .bit, x, D, ks => bit_run x D ks
  | .pair _ _, x, D, ks => pair_run x D ks

theorem under_run : {a : Ty} → (l : Leaf a) → (y : Head a) → (D : DecisionMap) → (ks : List Bool) →
    under l y D ks = (underShape l y D).run ks
  | _, .bit, _, _, _ => rfl
  | .pair a _, .fst l, y, D, ks => by
    show (walk a y.1 D ks).bind (under l) = ((headShape a y.1 D).bind (underShape l)).run ks
    rw [Shape.run_bind, ← head_run]
    exact congrArg _ (funext fun y => funext fun D => funext fun ks => under_run l y D ks)
  | .pair _ b, .snd l, y, D, ks => by
    show (walk b y.2 D ks).bind (under l) = ((headShape b y.2 D).bind (underShape l)).run ks
    rw [Shape.run_bind, ← head_run]
    exact congrArg _ (funext fun y => funext fun D => funext fun ks => under_run l y D ks)

theorem demand_run {a : Ty} (l : Leaf a) (x : L a) (D : DecisionMap) (ks : List Bool) :
    demand l x D ks = (bitOf l x D).run ks := by
  unfold demand bitOf
  rw [Shape.run_bind, ← head_run]
  exact congrArg _ (funext fun y => funext fun D => funext fun ks => under_run l y D ks)

/-- **The tree of an order says what every run of it says.** -/
theorem demands_run {a : Ty} : ∀ (ls : List (Leaf a)) (x : L a) (D : DecisionMap) (ks : List Bool),
    demands ls x D ks = (allRuns ls x D).run ks
  | [], _, _, _ => rfl
  | l :: ls, x, D, ks => by
    show (demand l x D ks).bind _ = ((bitOf l x D).bind _).run ks
    rw [Shape.run_bind, ← demand_run]
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    show (demands ls x D ks).bind _ = ((allRuns ls x D).bind _).run ks
    rw [Shape.run_bind, ← demands_run ls]
    rfl

theorem bit_honest : ∀ (x : Bool.L) (D : DecisionMap), (bitShape x D).Honest D
  | .false, _ => rfl
  | .true, _ => rfl
  | .choice _ _ alts, D => .atChoice (fun k => bit_honest (alts k)) D
  | .fail, _ => trivial
  | .hole _, _ => trivial
  | .guard _ _ _, _ => trivial
  | .cut, _ => trivial

theorem pair_honest {α β : Type} : ∀ (x : Pair.L α β) (D : DecisionMap), (pairShape x D).Honest D
  | .mk _ _, _ => rfl
  | .choice _ _ alts, D => .atChoice (fun k => pair_honest (alts k)) D
  | .fail, _ => trivial
  | .hole _, _ => trivial
  | .guard _ _ _, _ => trivial
  | .cut, _ => trivial

theorem head_honest : (a : Ty) → (x : L a) → (D : DecisionMap) → (headShape a x D).Honest D
  | .bit, x, D => bit_honest x D
  | .pair _ _, x, D => pair_honest x D

theorem under_honest : {a : Ty} → (l : Leaf a) → (y : Head a) → (D : DecisionMap) → (underShape l y D).Honest D
  | _, .bit, _, _ => rfl
  | .pair a _, .fst l, y, D => (head_honest a y.1 D).bind (under_honest l)
  | .pair _ b, .snd l, y, D => (head_honest b y.2 D).bind (under_honest l)

theorem allRuns_honest {a : Ty} : ∀ (ls : List (Leaf a)) (x : L a) (D : DecisionMap), (allRuns ls x D).Honest D
  | [], _, _ => rfl
  | l :: ls, x, D => by
    refine Shape.Honest.bind (fun v E => ?_) (Shape.Honest.bind (under_honest l) (head_honest a x D))
    refine Shape.Honest.bind (fun vs E => ?_) (allRuns_honest ls x E)
    exact rfl

/-! ## The decision -/

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- Whether two states are the same for the demands `t`. -/
def sameAt (d : Tm [] c) (P P' : ID → Option Nat) (D E : DecisionMap) (t : List (Leaf c)) : Bool :=
  Shape.like P P' (fun _ _ => true) (allRuns t (copy d 0 []) D) (allRuns t (copy d 0 []) E)

theorem sameAt_iff {P P' : ID → Option Nat} {D E : DecisionMap} {t : List (Leaf c)}
    (h : D.map (decisionView P) = E.map (decisionView P')) : sameAt d P P' D E t = true ↔
      ∀ ks, LikeLog P P' (demands t (copy d 0 []) D ks) (demands t (copy d 0 []) E ks) := by
  refine (Shape.like_iff (allRuns_honest t (copy d 0 []) D) (allRuns_honest t (copy d 0 []) E) h).trans
    (forall_congr' fun ks => ?_)
  rw [demands_run, demands_run]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => rfl⟩⟩

/-- **Whether the two pieces agree in the orders with the fields `g` before the result**: with none after it, and with
each of `ts`. The runs up to the result are read once. -/
def sameAfter (d : Tm [] c) (e e' : Tm [.shared c] .bit) (g : List (Leaf c)) (ts : List (List (Leaf c))) : Bool :=
  Shape.like (placeOf (pack d e)) (placeOf (pack d e'))
    (fun D E => ts.all (sameAt d (placeOf (pack d e)) (placeOf (pack d e')) D E))
    (allRuns (order g []) (both d e) []) (allRuns (order g []) (both d e') [])

theorem sameAfter_iff {g : List (Leaf c)} {ts : List (List (Leaf c))} : sameAfter d e e' g ts = true ↔
    SameOn d e e' (order g []) ∧ ∀ t ∈ ts, SameOn d e e' (order g t) := by
  have split : ∀ t : List (Leaf c), order g t = order g [] ++ t.map field := fun t => by
    show _ = (g.map field ++ [res]) ++ t.map field
    rw [List.append_assoc]
    rfl
  refine (Shape.like_iff (P := placeOf (pack d e)) (P' := placeOf (pack d e'))
    (allRuns_honest (order g []) (both d e) []) (allRuns_honest (order g []) (both d e') []) rfl).trans ?_
  constructor
  · intro h
    have h₀ : SameOn d e e' (order g []) := fun ks => by
      have := (h ks).1
      rwa [← demands_run, ← demands_run] at this
    refine ⟨h₀, fun t ht => ?_⟩
    rw [split]
    refine extend (x := both d e) (x' := both d e') h₀ fun {u vs D E} h₁ h₂ hlog r => ?_
    have := (h u).2 ((demands_run ..).symm.trans h₁) ((demands_run ..).symm.trans h₂)
    rw [both_env, both_env]
    exact (sameAt_iff hlog).mp (List.all_eq_true.mp this t ht) r
  · rintro ⟨h₀, h⟩ ks
    rw [← demands_run, ← demands_run]
    refine ⟨h₀ ks, fun {v D w E} h₁ h₂ => List.all_eq_true.mpr fun t ht => ?_⟩
    have T := h₀ ks
    rw [h₁, h₂] at T
    obtain ⟨_, rfl, hlog⟩ := T
    refine (sameAt_iff hlog).mpr fun r => ?_
    have ht := h t ht
    rw [split] at ht
    have := after (x := both d e) (x' := both d e') ht h₁ h₂ r
    rwa [both_env, both_env] at this

/-- Whether the two pieces agree in one order. -/
def sameWhole (d : Tm [] c) (e e' : Tm [.shared c] .bit) (g t : List (Leaf c)) : Bool :=
  Shape.like (placeOf (pack d e)) (placeOf (pack d e')) (fun _ _ => true)
    (allRuns (order g t) (both d e) []) (allRuns (order g t) (both d e') [])

theorem sameWhole_iff {g t : List (Leaf c)} : sameWhole d e e' g t = true ↔ SameOn d e e' (order g t) := by
  refine (Shape.like_iff (P := placeOf (pack d e)) (P' := placeOf (pack d e'))
    (allRuns_honest (order g t) (both d e) []) (allRuns_honest (order g t) (both d e') []) rfl).trans
    (forall_congr' fun ks => ?_)
  rw [demands_run, demands_run]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => rfl⟩⟩

/-- Whether the two pieces agree for every client. -/
def everywhere (d : Tm [] c) (e e' : Tm [.shared c] .bit) : Bool :=
  (parts (Leaf.all c)).all fun g => sameAfter d e e' g (afters g)

/-- The fields `g` and then the result, with nothing more, is one of the orders. -/
theorem nil_afters (g : List (Leaf c)) : [] ∈ afters g :=
  List.mem_filter.mpr ⟨mem_seqs_of .nil (fun _ h => (List.not_mem_nil h).elim) (Nat.zero_le _), rfl⟩

/-- **Agreement for every client in a fixed environment is computed.** -/
theorem everywhere_iff : everywhere d e e' = true ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  refine (List.all_eq_true.trans ?_).trans fields_iff
  constructor
  · intro h o ho
    obtain ⟨g, hg, ho⟩ := List.mem_flatMap.mp ho
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    exact (sameAfter_iff.mp (h g hg)).2 t ht
  · intro h g hg
    have := fun t ht => h (g, t) (List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨t, ht, rfl⟩⟩)
    exact sameAfter_iff.mpr ⟨this [] (nil_afters g), this⟩

end Cleap.Trace.Obs.FieldsEnv
