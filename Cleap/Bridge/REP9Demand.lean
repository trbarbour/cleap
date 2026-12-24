import Cleap.Bridge.REP9Mark
library_module bridge

/-!
# Cleap.Bridge.REP9Demand: demands of constructors and fields, one after another (step REP9.2)

doc/TASK-LEAN-AFTER-476.md, REP9; doc/DESIGN.md D24, D33, Q22.

* A `Pos` of a type is something that a client of the extended language can demand: a bit, or the constructor of a pair,
  at any depth. `stup l ls` is the client that demands the positions `l :: ls` of a shared value in this order and
  returns what it finds, a constructor as `false`.
* **`asked`** is what that client sees: the values in order, the events with their places, the alternatives left, or the
  place at which it waits. `asked_log` reads it off the marked program.
* **`asked_again`**: a demand that is a repetition can be deleted. What the shorter client sees determines what the
  longer one sees, events and waiting included.
* **`asked_known`**: so can a demand of the outer constructor before or after any other demand, but not when it is the
  only one. Nothing here goes from a run that has ended back to a prefix of it.
-/

namespace Cleap.Trace.Seen

open KicsLean Cleap.Trace.Obs

/-! ## Positions -/

/-- **What can be demanded** of a value: a bit, or the constructor of a pair. -/
inductive Pos : Ty → Type where
  | bit : Pos .bit
  | con {a b : Ty} : Pos (.pair a b)
  | fst {a b : Ty} (l : Pos a) : Pos (.pair a b)
  | snd {a b : Ty} (l : Pos b) : Pos (.pair a b)
  deriving DecidableEq, Repr

/-- All positions: a constructor before what is under it. -/
def Pos.all : (a : Ty) → List (Pos a)
  | .bit => [.bit]
  | .pair a b => .con :: ((Pos.all a).map .fst ++ (Pos.all b).map .snd)

theorem Pos.mem_all : ∀ {a : Ty} (l : Pos a), l ∈ Pos.all a
  | _, .bit => List.mem_cons_self
  | _, .con => List.mem_cons_self
  | _, .fst l => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, l.mem_all, rfl⟩))
  | _, .snd l => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, l.mem_all, rfl⟩))

/-- The program that demands the position and returns the bit, or `false` for a constructor. -/
def Pos.tm {Γ : Ctx} : {a : Ty} → Pos a → STm Γ a → STm Γ .bit
  | _, .bit, t => t
  | _, .con, t => .seen t
  | _, .fst l, t => l.tm (.fst t)
  | _, .snd l, t => l.tm (.snd t)

/-- The bit of the marked type for a position: a constructor is the mark. -/
def Pos.leaf : {a : Ty} → Pos a → Leaf a.mark
  | _, .bit => .bit
  | _, .con => .fst .bit
  | _, .fst l => .snd (.fst l.leaf)
  | _, .snd l => .snd (.snd l.leaf)

/-- Every bit of the marked type is a position. -/
def Pos.of : (a : Ty) → Leaf a.mark → Pos a
  | .bit, _ => .bit
  | .pair _ _, .fst _ => .con
  | .pair a _, .snd (.fst l) => .fst (Pos.of a l)
  | .pair _ b, .snd (.snd l) => .snd (Pos.of b l)

theorem Pos.leaf_of : ∀ (a : Ty) (l : Leaf a.mark), (Pos.of a l).leaf = l
  | .bit, .bit => rfl
  | .pair _ _, .fst .bit => rfl
  | .pair a _, .snd (.fst l) => congrArg (fun l => Leaf.snd (Leaf.fst l)) (Pos.leaf_of a l)
  | .pair _ b, .snd (.snd l) => congrArg (fun l => Leaf.snd (Leaf.snd l)) (Pos.leaf_of b l)

theorem Pos.of_leaf : ∀ {a : Ty} (l : Pos a), Pos.of a l.leaf = l
  | _, .bit => rfl
  | _, .con => rfl
  | _, .fst l => congrArg Pos.fst l.of_leaf
  | _, .snd l => congrArg Pos.snd l.of_leaf

theorem Pos.mark_tm {Γ : Ctx} : ∀ {a : Ty} (l : Pos a) (t : STm Γ a),
    Trace.Seen.mark (l.tm t) = l.leaf.tm (Trace.Seen.mark t)
  | _, .bit, _ => rfl
  | _, .con, _ => rfl
  | _, .fst l, t => l.mark_tm (.fst t)
  | _, .snd l, t => l.mark_tm (.snd t)

/-! ## The clients that demand a sequence -/

section Tests

variable {a : Ty}

/-- The type of a tuple of one more bit than the list has. -/
def posTy : List (Pos a) → Ty
  | [] => .bit
  | _ :: ls => .pair .bit (posTy ls)

/-- **A test**: the positions `l :: ls` of a shared value, demanded in this order. -/
def stup : (l : Pos a) → (ls : List (Pos a)) → STm [.shared a] (posTy ls)
  | l, [] => l.tm (.var .here)
  | l, m :: ls => .pair (l.tm (.var .here)) (stup m ls)

/-- The bits of a tuple. -/
def sflat : (ls : List (Pos a)) → Val (posTy ls) → List Bool
  | [], b => [b]
  | _ :: ls, (b, v) => b :: sflat ls v

/-- The bits of a marked tuple, without the marks. -/
def mflat : (ls : List (Pos a)) → Val (posTy ls).mark → List Bool
  | [], b => [b]
  | _ :: ls, (_, b, v) => b :: mflat ls v

theorem mflat_mark : ∀ (ls : List (Pos a)) (v : Val (posTy ls)), mflat ls (markVal _ v) = sflat ls v
  | [], _ => rfl
  | _ :: ls, (b, v) => congrArg (b :: ·) (mflat_mark ls v)

theorem sflat_inj : ∀ (ls : List (Pos a)) {v w : Val (posTy ls)}, sflat ls v = sflat ls w → v = w
  | [], _, _, h => (List.cons.inj h).1
  | _ :: ls, (_, _), (_, _), h => by
    rw [(List.cons.inj h).1, sflat_inj ls (List.cons.inj h).2]

theorem flat_inj {a : Ty} : ∀ (ls : List (Leaf a)) {v w : Val (tupTy ls)}, flat ls v = flat ls w → v = w
  | [], _, _, h => (List.cons.inj h).1
  | _ :: ls, (_, _), (_, _), h => by
    rw [(List.cons.inj h).1, flat_inj ls (List.cons.inj h).2]

/-- **What the test sees**: the bits in the order of the demands, the events, and the alternatives left; or where it
waits. -/
def asked (e : STm [] a) (l : Pos a) (ls : List (Pos a)) (ks : List Bool) : Out (List Bool) :=
  mapOut (sflat ls) (soutcome (srun (.letS e (stup l ls)) ks))

theorem mapOut_comp {α β γ : Type} (f : α → β) (g : β → γ) (o : Out α) :
    mapOut g (mapOut f o) = mapOut (fun x => g (f x)) o := by cases o <;> rfl

/-- To agree for a test is to see the same. -/
theorem agree_asked {e e' : STm [] a} {l : Pos a} {ls : List (Pos a)} :
    SAgree (.letS e (stup l ls)) (.letS e' (stup l ls)) ↔ ∀ ks, asked e l ls ks = asked e' l ls ks :=
  ⟨fun h ks => congrArg _ (h ks), fun h ks => mapOut_inj (sflat_inj ls) (h ks)⟩

end Tests

/-! ## Runs and readings -/

section Read

variable {a : Ty}

def mapRes {α β : Type} (f : α → β) (r : Res α) : Res β := r.bind fun v s => .ok (f v) s
def mapWalk {α β : Type} (f : α → β) (w : Walk α) : Walk β := w.bind fun v D ks => .ok (f v) D ks

theorem outcome_map {α β : Type} (f : α → β) (r : Res α) : outcome (mapRes f r) = mapOut f (outcome r) := by
  cases r <;> rfl

theorem mapWalk_comp {α β γ : Type} (f : α → β) (g : β → γ) (w : Walk α) :
    mapWalk g (mapWalk f w) = mapWalk (fun x => g (f x)) w := by cases w <;> rfl

theorem same_map {α β : Type} (f : α → β) {P : ID → Option Nat} {r : Res α} {w : Walk α} (h : Same P (Log P) r w) :
    Same P (Log P) (mapRes f r) (mapWalk f w) := by
  cases r <;> cases w <;> first | exact h.elim | exact h | exact ⟨congrArg f h.1, h.2⟩

/-- The marks' own program at the root. -/
abbrev root (e : Tm [] a) : L a := target e 0

/-- It stands beside itself. -/
theorem root_sim (e : Tm [] a) : SimVal (fun i j => i = j ∧ Reg Supply.root 0 (0 + e.sites) i)
    (Beside (Reg Supply.root 0 (0 + e.sites)) [] []) a (root e) (root e) :=
  tr_local e 0 Supply.root (fun _ h => (List.not_mem_nil h).elim) (fun _ _ => rfl)

theorem beside_nil (R : ID → Prop) : Beside R [] [] [] [] :=
  ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem demands_not_bad (e : Tm [] a) (g : List (Leaf a)) (ks : List Bool) : demands g (root e) [] ks ≠ .bad :=
  ((root_sim e).demands g (beside_nil _) ks).left

/-- The tests of step REP5, as demands. -/
theorem tup_log (e : Tm [] a) (l : Leaf a) (ls : List (Leaf a)) (ks : List Bool) :
    Same (placeOf e) (Log (placeOf e)) (mapRes (flat ls) (run (.letS e (tup l ls)) ks))
      (demands (l :: ls) (root e) [] ks) := by
  rw [← whole_tup (root_sim e) 0 Supply.root 0 l ls (beside_nil _) ks]
  exact same_map _ (run_shared_root e (tup l ls) (tup_sites l ls) ks)

theorem mark_tup_sites : ∀ (l : Pos a) (ls : List (Pos a)), (mark (stup l ls)).sites = 0
  | l, [] => (congrArg Tm.sites (l.mark_tm (.var .here))).trans (l.leaf.tm_sites _)
  | l, m :: ls => by
    show 0 + ((mark (l.tm (.var .here))).sites + (mark (stup m ls)).sites) = 0
    have h : (mark (l.tm (Γ := [.shared a]) (.var .here))).sites = 0 :=
      (congrArg Tm.sites (l.mark_tm (.var .here))).trans (l.leaf.tm_sites _)
    rw [mark_tup_sites m ls, h]

/-- The program for a position, marked, demands its bit. -/
theorem demand_tm {x : L a.mark} {D : DecisionMap} {ks : List Bool} (l : Pos a) (s : Supply) (n : Nat)
    (h : demand l.leaf x D ks ≠ .bad) : demand .bit (tr kics 0 (mark (l.tm (Γ := [.shared a]) (.var .here)))
      (.cons (b := .shared a.mark) x .nil) s n) D ks = demand l.leaf x D ks :=
  (congrArg (fun t : Tm [.shared a.mark] .bit => demand (a := .bit) .bit
    (tr kics 0 t (.cons (b := .shared a.mark) x .nil) s n) D ks) (l.mark_tm (.var .here))).trans (l.leaf.tm_demand 0 _ s n D ks (.var .here) h)

/-- **A test of the extended language, marked, is a sequence of demands.** -/
theorem whole_stup {N : ID → ID → Prop} {I : DecisionMap → DecisionMap → Prop} {x y : L a.mark}
    (h : SimVal N I a.mark x y) (s : Supply) (n : Nat) : ∀ (l : Pos a) (ls : List (Pos a)) {D E : DecisionMap}, I D E →
    ∀ ks, mapWalk (mflat ls) (whole (posTy ls).mark (tr kics 0 (mark (stup l ls)) (.cons (b := .shared a.mark) x .nil)
      s n) D ks) = demands ((l :: ls).map Pos.leaf) x D ks
  | l, [], D, E, hI, ks => by
    have e := demand_tm l s n (h l.leaf D E hI ks).left
    refine (congrArg (mapWalk _) e).trans ?_
    show (demand l.leaf x D ks).bind _ = (demand l.leaf x D ks).bind _
    cases demand l.leaf x D ks <;> rfl
  | l, m :: ls, D, E, hI, ks => by
    let τ : Row kics.Name (markCtx [.shared a]) := .cons (b := .shared a.mark) x .nil
    have e := demand_tm l s (n + 0) (h l.leaf D E hI ks).left
    let n' := n + 0 + (mark (l.tm (Γ := [.shared a]) (.var .here))).sites
    show ((((demand .bit (tr kics 0 (mark (l.tm (.var .here))) τ s (n + 0)) D ks).bind fun v D ks =>
      (whole (posTy ls).mark (tr kics 0 (mark (stup m ls)) τ s n') D ks).bind fun w D ks =>
        .ok (v, w) D ks).bind fun w D ks => .ok (false, w) D ks).bind _) = _
    rw [e]
    show ((((demand l.leaf x D ks).bind _).bind _).bind _) = (demand l.leaf x D ks).bind _
    have hl := h l.leaf D E hI ks
    cases hr : demand l.leaf x D ks with
    | need i => rfl
    | bad => rfl
    | ok v D₁ ks₁ =>
      rw [hr] at hl
      cases hr' : demand l.leaf y E ks with
      | need i => rw [hr'] at hl; exact hl.elim
      | bad => rw [hr'] at hl; exact hl.elim
      | ok v' E₁ ks₁' =>
        rw [hr'] at hl
        have ih := whole_stup h s n' m ls hl.2.2 ks₁
        show ((((whole _ (tr kics 0 (mark (stup m ls)) τ s n') D₁ ks₁).bind _).bind _).bind _) =
          (demands ((m :: ls).map Pos.leaf) x D₁ ks₁).bind _
        rw [← ih]
        cases whole _ (tr kics 0 (mark (stup m ls)) τ s n') D₁ ks₁ <;> rfl

/-- **What a test sees, read off the marked program.** -/
theorem stup_log (e : STm [] a) (l : Pos a) (ls : List (Pos a)) (ks : List Bool) :
    Same (placeOf (mark e)) (Log (placeOf (mark e))) (mapRes (mflat ls) (run (mark (.letS e (stup l ls))) ks))
      (demands ((l :: ls).map Pos.leaf) (root (mark e)) [] ks) := by
  rw [← whole_stup (root_sim (mark e)) Supply.root 0 l ls (beside_nil _) ks]
  exact same_map _ (run_shared_root (mark e) (mark (stup l ls)) (mark_tup_sites l ls) ks)

theorem asked_eq (e : STm [] a) (l : Pos a) (ls : List (Pos a)) (ks : List Bool) :
    outcome (mapRes (mflat ls) (run (mark (.letS e (stup l ls))) ks)) = asked e l ls ks := by
  rw [outcome_map, run_mark, mapOut_comp]
  unfold asked
  congr 1
  exact funext (mflat_mark ls)

theorem Like.self {α : Type} {P : ID → Option Nat} {w : Walk α} (h : w ≠ .bad) : LikeLog P P w w := by
  cases w with
  | ok v D ks => exact ⟨rfl, rfl, rfl⟩
  | need i => exact rfl
  | bad => exact (h rfl).elim

/-- **Two programs**: agreement for a test, as related demands. -/
theorem asked_iff {e e' : STm [] a} {l : Pos a} {ls : List (Pos a)} {ks : List Bool} :
    asked e l ls ks = asked e' l ls ks ↔ LikeLog (placeOf (mark e)) (placeOf (mark e'))
      (demands ((l :: ls).map Pos.leaf) (root (mark e)) [] ks)
      (demands ((l :: ls).map Pos.leaf) (root (mark e')) [] ks) := by
  rw [← asked_eq, ← asked_eq]
  exact outcome_iff (stup_log e l ls ks) (stup_log e' l ls ks)

/-- **Two tests of one program**: if the longer sequence's reading comes from the shorter one's by the function `f` on
the bits, so does what is seen. -/
theorem asked_of_demands (e : STm [] a) {l m : Pos a} {ls ms : List (Pos a)} {ks : List Bool} (f : List Bool → List Bool)
    (h : demands ((l :: ls).map Pos.leaf) (root (mark e)) [] ks =
      mapWalk f (demands ((m :: ms).map Pos.leaf) (root (mark e)) [] ks)) :
    asked e l ls ks = mapOut f (asked e m ms ks) := by
  rw [← asked_eq, ← asked_eq, ← outcome_map]
  refine (outcome_iff (stup_log e l ls ks) (same_map f (stup_log e m ms ks))).mpr ?_
  rw [← h]
  exact Like.self (demands_not_bad _ _ _)

end Read

/-! ## A repeated demand -/

section Repeat

variable {a : Ty}

theorem demands_append (x : L a) : ∀ (g g' : List (Leaf a)) (D : DecisionMap) (ks : List Bool),
    demands (g ++ g') x D ks = (demands g x D ks).bind fun vs D ks => mapWalk (vs ++ ·) (demands g' x D ks)
  | [], g', D, ks => by
    show demands g' x D ks = mapWalk _ (demands g' x D ks)
    cases demands g' x D ks <;> rfl
  | l :: g, g', D, ks => by
    show (demand l x D ks).bind _ = ((demand l x D ks).bind _).bind _
    rw [Walk.bind_assoc]
    refine congrArg _ (funext fun v => funext fun D => funext fun ks => ?_)
    refine (congrArg (Walk.bind · _) (demands_append x g g' D ks)).trans ?_
    rw [Walk.bind_assoc, Walk.bind_assoc]
    refine congrArg _ (funext fun vs => funext fun D => funext fun ks => ?_)
    show (mapWalk _ (demands g' x D ks)).bind _ = mapWalk _ (demands g' x D ks)
    cases demands g' x D ks <;> rfl

theorem demands_length (x : L a) : ∀ (g : List (Leaf a)) {D D' : DecisionMap} {ks ks' vs : List Bool},
    demands g x D ks = .ok vs D' ks' → vs.length = g.length
  | [], _, _, _, _, _, h => by cases h; rfl
  | l :: g, D, _, ks, _, _, h => by
    change (demand l x D ks).bind _ = _ at h
    cases hr : demand l x D ks with
    | need i => rw [hr] at h; cases h
    | bad => rw [hr] at h; cases h
    | ok v D₁ ks₁ =>
      rw [hr] at h
      change (demands g x D₁ ks₁).bind _ = _ at h
      cases hr' : demands g x D₁ ks₁ with
      | need i => rw [hr'] at h; cases h
      | bad => rw [hr'] at h; cases h
      | ok ws D₂ ks₂ =>
        rw [hr'] at h
        cases h
        exact congrArg (· + 1) (demands_length x g hr')

/-- The bits with number `i` written once more, after the first `n`. -/
def again (n i : Nat) (vs : List Bool) : List Bool := vs.take n ++ vs[i]?.toList ++ vs.drop n

/-- A demand of something that has been demanded reads the map and changes nothing. -/
theorem demands_again (x : L a) {g g' : List (Leaf a)} {l : Leaf a} {i : Nat} (hi : g[i]? = some l) (D : DecisionMap)
    (ks : List Bool) : demands (g ++ l :: g') x D ks = mapWalk (again g.length i) (demands (g ++ g') x D ks) := by
  rw [demands_append, demands_append]
  cases hr : demands g x D ks with
  | need i => rfl
  | bad => rfl
  | ok vs D₁ ks₁ =>
    obtain ⟨v, hv, hd⟩ := demands_known hi hr
    have hn := demands_length x g hr
    show mapWalk _ ((demand l x D₁ ks₁).bind _) = mapWalk _ (mapWalk _ (demands g' x D₁ ks₁))
    rw [hd]
    show mapWalk _ ((demands g' x D₁ ks₁).bind _) = _
    cases demands g' x D₁ ks₁ with
    | need i => rfl
    | bad => rfl
    | ok ws D₂ ks₂ =>
      show Walk.ok _ _ _ = .ok _ _ _
      congr 1
      have hl : i < vs.length := lt_of_some hv
      unfold again
      rw [← hn, List.take_left, List.drop_left, List.getElem?_append_left hl, hv, List.append_assoc]
      rfl

/-- **A repeated demand can be deleted, and nothing is lost**: what the client without it sees determines what the
client with it sees: the bits, the events with their places, the alternatives left, and where it waits. -/
theorem asked_again (e : STm [] a) (m : Pos a) (g g' : List (Pos a)) {l : Pos a} {i : Nat} (hi : (m :: g)[i]? = some l)
    (ks : List Bool) : asked e m (g ++ l :: g') ks = mapOut (again (g.length + 1) i) (asked e m (g ++ g') ks) := by
  refine asked_of_demands e _ ?_
  have h := demands_again (root (mark e)) (g := (m :: g).map Pos.leaf) (g' := g'.map Pos.leaf) (l := l.leaf) (i := i)
    (by rw [List.getElem?_map, hi]; rfl) [] ks
  rw [List.length_map, ← List.map_cons (f := Pos.leaf), ← List.map_append, ← List.map_append] at h
  exact h

end Repeat

/-! ## The outer constructor -/

section Each

variable {α β : Type}

/-- Every pair that the value can become, by any alternatives, has the property. Failure has none, and the rest doesn't
occur. -/
def Each (Q : α → β → Prop) : Pair.L α β → Prop
  | .mk x y => Q x y
  | .choice _ _ alts => ∀ k, Each Q (alts k)
  | .fail => True
  | _ => False

/-- A value made of bits, choices and failure. -/
def Plain : Bool.L → Prop
  | .false => True
  | .true => True
  | .choice _ _ alts => ∀ k, Plain (alts k)
  | .fail => True
  | _ => False

theorem Each.imp {Q Q' : α → β → Prop} (h : ∀ x y, Q x y → Q' x y) : ∀ {p : Pair.L α β}, Each Q p → Each Q' p
  | .mk _ _, hp => h _ _ hp
  | .choice _ _ _, hp => fun k => (hp k).imp h
  | .fail, _ => trivial

/-- A property that choices and failure keep. -/
structure Closed {γ : Type} [NonDet γ] (Q : γ → Prop) : Prop where
  choice : ∀ i ars alts, (∀ k, Q (alts k)) → Q (NonDet.choice i ars alts)
  fail : Q NonDet.fail

theorem each_closed [NonDet α] [NonDet β] (Q : α → β → Prop) : Closed (Each Q) := ⟨fun _ _ _ h => h, trivial⟩

theorem Each.fst [NonDet α] [NonDet β] {Q : α → β → Prop} {R : α → Prop} (hR : Closed R) (h : ∀ x y, Q x y → R x)
    (k : Pair.L α β → α) : ∀ {p : Pair.L α β}, Each Q p → R (fst.G k p)
  | .mk _ _, hp => h _ _ hp
  | .choice _ _ _, hp => hR.choice _ _ _ fun j => (hp j).fst hR h k
  | .fail, _ => hR.fail

theorem Each.snd [NonDet α] [NonDet β] {Q : α → β → Prop} {R : β → Prop} (hR : Closed R) (h : ∀ x y, Q x y → R y)
    (k : Pair.L α β → β) : ∀ {p : Pair.L α β}, Each Q p → R (sndG k p)
  | .mk _ _, hp => h _ _ hp
  | .choice _ _ _, hp => hR.choice _ _ _ fun j => (hp j).snd hR h k
  | .fail, _ => hR.fail

theorem Plain.ite {γ : Type} [NonDet γ] {R : γ → Prop} (hR : Closed R) (k : Bool.L → γ) {e₀ e₁ : Unit → γ}
    (h₀ : R (e₀ ())) (h₁ : R (e₁ ())) : ∀ {c : Bool.L}, Plain c → R (iteG k e₀ e₁ c)
  | .false, _ => h₀
  | .true, _ => h₁
  | .choice _ _ _, hc => hR.choice _ _ _ fun j => Plain.ite hR k h₀ h₁ (hc j)
  | .fail, _ => hR.fail

theorem each_choice {β' : Type} {i : ID} {ars : List Nat} {D D' : DecisionMap} {ks ks' : List Bool} {y : β'}
    {go : Nat → DecisionMap → List Bool → Walk β'} {Q : β' → Prop}
    (h : ∀ k D ks, go k D ks = .ok y D' ks' → Q y) (hr : atChoice i ars D ks go = .ok y D' ks') : Q y := by
  unfold atChoice at hr
  split at hr
  · split at hr
    · exact h _ _ _ hr
    · cases hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr
      · exact h _ _ _ hr

theorem Each.walk {Q : α → β → Prop} : ∀ {p : Pair.L α β}, Each Q p → ∀ {D D' : DecisionMap} {ks ks' : List Bool}
    {y : α × β}, walkPair p D ks = .ok y D' ks' → Q y.1 y.2
  | .mk _ _, hp, _, _, _, _, _, h => by cases h; exact hp
  | .choice _ _ _, hp, _, _, _, _, _, h => each_choice (Q := fun y => Q y.1 y.2) (fun k _ _ h => (hp k).walk h) h
  | .fail, _, _, _, _, _, _, h => nomatch h

end Each

/-- **A lifted value with its marks**: each pair in it has the literal `false` in front. -/
def Marked : (a : Ty) → L a.mark → Prop
  | .bit => Plain
  | .pair a b => Each (α := Bool.L) (β := Pair.L (L a.mark) (L b.mark)) fun f p => f = litL false ∧
      Each (fun x y => Marked a x ∧ Marked b y) p

theorem marked_closed : ∀ a : Ty, Closed (Marked a)
  | .bit => ⟨fun _ _ _ h => h, trivial⟩
  | .pair _ _ => ⟨fun _ _ _ h => h, trivial⟩

/-- What the names stand for has its marks. -/
def MarkedName : (b : Bind) → kics.Name b.mark → Prop
  | .shared a => Marked a
  | .code a => fun f => ∀ s, Marked a (f s)

theorem marked_choice2 {a : Ty} (i : ID) {x y : Unit → L a.mark} (hx : Marked a (x ())) (hy : Marked a (y ())) :
    Marked a (choice2 i x y) := by
  refine (marked_closed a).choice _ _ _ fun k => ?_
  match k with
  | 0 => exact hx
  | 1 => exact hy
  | _ + 2 => exact (marked_closed a).fail

/-- **The translation of a marked program has its marks.** -/
theorem tr_marked (n₀ : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : STm Γ a) {τ : Row kics.Name (markCtx Γ)} (s : Supply) (n : Nat),
    (∀ {b : Bind} (x : Var Γ b), MarkedName b (τ.get (markVar x))) → Marked a (tr kics n₀ (mark t) τ s n)
  | _, _, .lit false, _, _, _, _ => trivial
  | _, _, .lit true, _, _, _, _ => trivial
  | _, _, .choice _ e₀ e₁, τ, s, n, h =>
    marked_choice2 _ (x := fun _ => tr kics n₀ (mark e₀) τ s n)
      (y := fun _ => tr kics n₀ (mark e₁) τ s (n + (mark e₀).sites)) (tr_marked n₀ e₀ _ _ h) (tr_marked n₀ e₁ _ _ h)
  | _, a, .ite c e₀ e₁, τ, s, n, h => by
    have hc := tr_marked n₀ c (τ := τ) s n h
    have h₀ := tr_marked n₀ e₀ (τ := τ) s (n + (mark c).sites) h
    have h₁ := tr_marked n₀ e₁ (τ := τ) s (n + (mark c).sites + (mark e₀).sites) h
    show Marked a (iteL n₀ _ _ _)
    cases n₀ <;> exact Plain.ite (marked_closed a) _ (e₀ := fun _ => _) (e₁ := fun _ => _) h₀ h₁ hc
  | _, _, .pair e₁ e₂, _, _, _, h => ⟨rfl, tr_marked n₀ e₁ _ _ h, tr_marked n₀ e₂ _ _ h⟩
  | _, a, .fst (b := b) e, τ, s, n, h => by
    have he := inner n₀ (tr_marked n₀ e (τ := τ) s n h)
    show Marked a (fst.L n₀ _)
    cases n₀ <;> exact he.fst (marked_closed a) (fun _ _ h => h.1) _
  | _, b, .snd (a := a) e, τ, s, n, h => by
    have he := inner n₀ (tr_marked n₀ e (τ := τ) s n h)
    show Marked b (sndL n₀ _)
    cases n₀ <;> exact he.snd (marked_closed b) (fun _ _ h => h.2) _
  | _, _, .seen e, τ, s, n, h => by
    have he := tr_marked n₀ e (τ := τ) s n h
    show Plain (fst.L n₀ _)
    cases n₀ <;> exact Each.fst (marked_closed .bit) (fun x _ h => by rw [h.1]; trivial) _ he
  | _, _, .var x, _, _, _, h => h x
  | _, _, .call x, _, _, _, h => h x _
  | _, _, .letS e e', _, _, _, h => tr_marked n₀ e' _ _ fun
    | .here => tr_marked n₀ e _ _ h
    | .there x => h x
  | _, _, .letN e e', _, _, _, h => tr_marked n₀ e' _ _ fun
    | .here => fun s => tr_marked n₀ e s 0 h
    | .there x => h x
where
  inner (n₀ : Nat) {a b : Ty} {x : L (Ty.pair a b).mark} (h : Marked (.pair a b) x) :
      Each (fun x y => Marked a x ∧ Marked b y) (sndL n₀ (show Pair.L Bool.L (Pair.L (L a.mark) (L b.mark)) from x)) := by
    cases n₀ <;> exact Each.snd (each_closed _) (fun _ _ h => h.2) _ h

theorem root_marked {a : Ty} (e : STm [] a) : Marked a (root (mark e)) := tr_marked 0 e _ _ fun x => nomatch x

section Outer

variable {a b : Ty} {x : L (Ty.pair a b).mark}

/-- The mark of the outer pair. -/
abbrev outer (a b : Ty) : Leaf (Ty.pair a b).mark := .fst .bit

/-- **To demand the mark is to demand the constructor.** -/
theorem demand_outer (h : Marked (.pair a b) x) (D : DecisionMap) (ks : List Bool) :
    demand (outer a b) x D ks = (walk (Ty.pair a b).mark x D ks).bind fun _ D ks => .ok false D ks := by
  show (walk (Ty.pair a b).mark x D ks).bind _ = _
  cases hr : walk (Ty.pair a b).mark x D ks with
  | need i => rfl
  | bad => rfl
  | ok y D₁ ks₁ =>
    have hy : y.1 = litL false := (Each.walk h hr).1
    show (walkBit y.1 D₁ ks₁).bind _ = _
    rw [hy]
    rfl

/-- The constructor is known at the map `D`, and stays known. -/
def Known (x : L (Ty.pair a b).mark) (D : DecisionMap) : Prop :=
  ∃ y, ∀ E, Ext D E → ∀ ks, walk (Ty.pair a b).mark x E ks = .ok y E ks

theorem known_of_walk {D D' : DecisionMap} {ks ks' : List Bool} {y : Head (Ty.pair a b).mark}
    (h : walk (Ty.pair a b).mark x D ks = .ok y D' ks') : Known x D' := ⟨y, (walk_ends _ x h).settled⟩

theorem known_of_demand {l : Leaf (Ty.pair a b).mark} {D D' : DecisionMap} {ks ks' : List Bool} {v : Bool}
    (h : demand l x D ks = .ok v D' ks') : Known x D' := by
  unfold demand at h
  cases hr : walk (Ty.pair a b).mark x D ks with
  | need i => rw [hr] at h; cases h
  | bad => rw [hr] at h; cases h
  | ok y D₁ ks₁ =>
    rw [hr] at h
    obtain ⟨y, hy⟩ := known_of_walk hr
    exact ⟨y, fun E hE => hy E ((under_ends l _ h).ext.trans hE)⟩

/-- The sequence without the outer constructor. -/
def fields (g : List (Leaf (Ty.pair a b).mark)) : List (Leaf (Ty.pair a b).mark) := g.filter fun l => decide (l ≠ outer a b)

/-- The bits of the sequence `g`, from those of `fields g`: a constructor is `false`. -/
def fill : List (Leaf (Ty.pair a b).mark) → List Bool → List Bool
  | [], _ => []
  | l :: g, vs => if l = outer a b then false :: fill g vs else match vs with
    | [] => []
    | v :: vs => v :: fill g vs

theorem fields_outer (g : List (Leaf (Ty.pair a b).mark)) : fields (outer a b :: g) = fields g :=
  List.filter_cons_of_neg (by simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true])

theorem fields_other {l : Leaf (Ty.pair a b).mark} (h : l ≠ outer a b) (g : List (Leaf (Ty.pair a b).mark)) :
    fields (l :: g) = l :: fields g := List.filter_cons_of_pos (decide_eq_true h)

theorem fill_outer (g : List (Leaf (Ty.pair a b).mark)) (vs : List Bool) : fill (outer a b :: g) vs = false :: fill g vs :=
  ite_eq_left rfl

theorem fill_other {l : Leaf (Ty.pair a b).mark} (h : l ≠ outer a b) (g : List (Leaf (Ty.pair a b).mark)) (v : Bool)
    (vs : List Bool) : fill (l :: g) (v :: vs) = v :: fill g vs := ite_eq_right h

/-- Once the constructor is known, each demand of it can be deleted. -/
theorem demands_known_outer (h : Marked (.pair a b) x) : ∀ (g : List (Leaf (Ty.pair a b).mark)) {D : DecisionMap},
    Known x D → ∀ ks, demands g x D ks = mapWalk (fill g) (demands (fields g) x D ks)
  | [], _, _, _ => rfl
  | l :: g, D, hD, ks => by
    by_cases hl : l = outer a b
    · subst hl
      rw [fields_outer]
      show (demand (outer a b) x D ks).bind _ = _
      obtain ⟨y, hy⟩ := hD
      rw [demand_outer h, hy D (Ext.refl D)]
      show (demands g x D ks).bind _ = _
      rw [demands_known_outer h g ⟨y, hy⟩ ks]
      refine (mapWalk_comp (fill g) (false :: ·) (demands (fields g) x D ks)).trans ?_
      exact congrArg (mapWalk · _) (funext fun vs => (fill_outer g vs).symm)
    · rw [fields_other hl]
      show (demand l x D ks).bind _ = mapWalk _ ((demand l x D ks).bind _)
      cases hr : demand l x D ks with
      | need i => rfl
      | bad => rfl
      | ok v D₁ ks₁ =>
        show (demands g x D₁ ks₁).bind _ = mapWalk _ ((demands (fields g) x D₁ ks₁).bind _)
        rw [demands_known_outer h g (known_of_demand hr) ks₁]
        refine (mapWalk_comp (fill g) (v :: ·) (demands (fields g) x D₁ ks₁)).trans ?_
        refine Eq.trans ?_ (mapWalk_comp (v :: ·) (fill (l :: g)) (demands (fields g) x D₁ ks₁)).symm
        exact congrArg (mapWalk · _) (funext fun vs => (fill_other hl g v vs).symm)

/-- A demand below the constructor starts with the constructor. -/
theorem demands_walk (l : Leaf (Ty.pair a b).mark) (g : List (Leaf (Ty.pair a b).mark)) (D : DecisionMap)
    (ks : List Bool) : demands (l :: g) x D ks =
      (walk (Ty.pair a b).mark x D ks).bind fun _ D ks => demands (l :: g) x D ks := by
  show ((walk (Ty.pair a b).mark x D ks).bind _).bind _ = _
  cases hr : walk (Ty.pair a b).mark x D ks with
  | need i => rfl
  | bad => rfl
  | ok y D₁ ks₁ =>
    show _ = ((walk (Ty.pair a b).mark x D₁ ks₁).bind _).bind _
    rw [(walk_ends _ x hr).settled D₁ (Ext.refl _) ks₁]

/-- A demand of the outer constructor in front of another demand adds its `false` and nothing else. -/
theorem demands_outer_first (h : Marked (.pair a b) x) (m : Leaf (Ty.pair a b).mark)
    (r : List (Leaf (Ty.pair a b).mark)) (D : DecisionMap) (ks : List Bool) :
    demands (outer a b :: m :: r) x D ks = mapWalk (false :: ·) (demands (m :: r) x D ks) := by
  show (demand (outer a b) x D ks).bind _ = _
  rw [demand_outer h, demands_walk m r]
  cases walk (Ty.pair a b).mark x D ks <;> rfl

/-- **The outer constructor can be deleted from every sequence that demands something else too.** -/
theorem demands_fields (h : Marked (.pair a b) x) (g : List (Leaf (Ty.pair a b).mark)) (hg : fields g ≠ [])
    (D : DecisionMap) (ks : List Bool) : demands g x D ks = mapWalk (fill g) (demands (fields g) x D ks) := by
  cases hf : fields g with
  | nil => exact (hg hf).elim
  | cons m r =>
    cases g with
    | nil => cases hf
    | cons l g =>
      rw [demands_walk l g, demands_walk m r]
      cases hr : walk (Ty.pair a b).mark x D ks with
      | need i => rfl
      | bad => rfl
      | ok y D₁ ks₁ =>
        show demands (l :: g) x D₁ ks₁ = mapWalk _ (demands (m :: r) x D₁ ks₁)
        rw [demands_known_outer h (l :: g) (known_of_walk hr) ks₁, hf]

end Outer

end Cleap.Trace.Seen
