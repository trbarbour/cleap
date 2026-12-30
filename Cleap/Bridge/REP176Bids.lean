import Cleap.Bridge.REP163Tries

/-!
# Cleap.Bridge.REP176Bids: lower bounds if some tails are there and some are not (step REP176)

doc/TASK-LEAN-AFTER-1440.md; doc/DESIGN.md D24, D33, Q22. The demands and their weights are those of step REP163. A list is known to have
the tails `K`, and not to have the tails `E`. So those in `E` may have a load of more than `D`. The tails of `K` have none, so each counts whole.

* **`least`**: all weights, and `D` for each tail of `K`, are at most `D` for each tail of the list, and what the tails of `K` carry.
* **`walk`**: one walk through all tails checks that no load is too large, and adds up all weights. The places of a tail are in two parts:
  those of its own fields, and those of the other fields. The second ones are the weights of the demands that are this tail itself.
* **`walk_sound`**: what the walk says.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Weights

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The bound -/

section
variable {α : Type} [DecidableEq α] {y : α → List α → Nat} {xs : List α} {ws K : List (List α)} {D W : Nat}

/-- **A lower bound for lists that have the tails `K`**, and no tail that carries more than `D`. -/
theorem least (S : Serves xs ws) (hx : xs.Nodup) (hK : K.Nodup) (sub : ∀ w ∈ K, w ∈ ws)
    (cap : ∀ w ∈ ws, load y xs w ≤ D) (all : W ≤ total y xs) (light : ∀ w ∈ K, load y xs w = 0) :
    W + D * K.length ≤ D * ws.length := by
  have h := Nat.le_trans all (carries (y := y) S hx)
  have both {l : List (List α)} (hl : ∀ w ∈ l, w ∈ ws) : sum (fun w => D - load y xs w) l + sum (load y xs) l = D * l.length := by
    rw [← sum_add, ← sum_same (n := D)]
    have on : ∀ w ∈ l, D - load y xs w + load y xs w = D := fun w hw => Nat.sub_add_cancel (cap w (hl w hw))
    exact Nat.le_antisymm (sum_le fun w hw => Nat.le_of_eq (on w hw)) (sum_le fun w hw => Nat.le_of_eq (on w hw).symm)
  have a := both (l := ws) fun _ h => h
  have b := both sub
  have z : sum (load y xs) K ≤ 0 := Nat.le_trans (sum_le (g := fun _ => 0) fun w hw => Nat.le_of_eq (light w hw))
    (Nat.le_of_eq (sum_same.trans (Nat.zero_mul _)))
  have c : sum (fun w => D - load y xs w) K ≤ sum (fun w => D - load y xs w) ws := sum_sub hK sub
  omega

end

/-! ## The walk -/

/-- The weights of some places. -/
noncomputable def heavy (l : List Place) : Nat := List.rec 0 (fun p _ n => Nat.add p.weight n) l

/-- The weights of some places with their fields. -/
noncomputable def spare (l : List (Nat × Place)) : Nat := List.rec 0 (fun p _ n => Nat.add p.2.weight n) l

/-- All places go on to `x`. -/
noncomputable def on (x : Nat) (l : List Place) : List Place := List.rec [] (fun p _ r => step p x :: r) l

/-- The places of other fields go on to `x`, before those in `r`. -/
noncomputable def off (x : Nat) (l r : List (Nat × Place)) : List (Nat × Place) := List.rec r (fun p _ r => (p.1, step p.2 x) :: r) l

/-- Adds up two answers. The answer 0 says that something is wrong. -/
noncomputable def join (a b : Nat) : Nat := Nat.rec 0 (fun a _ => Nat.rec 0 (fun b _ => Nat.succ (Nat.add a b)) b) a

/-- The answers for each of the places, with the other ones. -/
noncomputable def turns (f : Nat → Place → List (Nat × Place) → Nat) (l : List (Nat × Place)) : List (Nat × Place) → Nat :=
  List.rec (motive := fun _ => List (Nat × Place) → Nat) (fun _ => 1)
    (fun p l next seen => join (f p.1 p.2 (off p.1 seen (off p.1 l []))) (next (p :: seen))) l

/-- What is left of the tails that begin with `x`. -/
noncomputable def after (x : Nat) (E : List (List Nat)) : List (List Nat) :=
  List.rec [] (fun w _ r => List.rec r (fun y u _ => when% (Nat.beq y x) (u :: r) r) w) E

/-- Whether the empty tail is there. -/
noncomputable def ends (E : List (List Nat)) : Bool := List.rec false (fun w _ r => List.rec true (fun _ _ _ => r) w) E

/-- Whether a load is allowed. -/
noncomputable def fits (D load : Nat) (E K : List (List Nat)) : Bool :=
  when% (when% (Nat.ble load D) true (ends E)) (when% (Nat.beq load 0) true (when% (ends K) false true)) false

/-- **The walk.** `own`: the places of the fields of the tail. `rest`: those of the others. `E`: the ends of the tails that may carry more.
`K`: the ends of those that may carry nothing. -/
noncomputable def walk (D n : Nat) : List Place → List (Nat × Place) → List (List Nat) → List (List Nat) → Nat :=
  Nat.rec (motive := fun _ => List Place → List (Nat × Place) → List (List Nat) → List (List Nat) → Nat)
    (fun own rest E K => when% (fits D (Nat.add (heavy own) (spare rest)) E K) (Nat.succ (spare rest)) 0)
    (fun _ next own rest E K => when% (fits D (Nat.add (heavy own) (spare rest)) E K)
      (join (Nat.succ (spare rest)) (turns (fun x p others => next (p :: on x own) others (after x E) (after x K)) rest [])) 0) n

/-! ## What it says -/

theorem mem_after {x : Nat} {u : List Nat} : ∀ {E : List (List Nat)}, u ∈ after x E ↔ x :: u ∈ E
  | [] => ⟨nofun, nofun⟩
  | [] :: E => (mem_after (E := E)).trans ⟨List.mem_cons_of_mem _, fun h => (List.mem_cons.mp h).resolve_left nofun⟩
  | (y :: v) :: E => by
    have ih := mem_after (x := x) (u := u) (E := E)
    rw [show after x ((y :: v) :: E) = (when% (Nat.beq y x) (v :: after x E) (after x E) : List (List Nat)) from rfl]
    cases c : Nat.beq y x with
    | true =>
      cases Nat.eq_of_beq_eq_true c
      refine List.mem_cons.trans ((or_congr ⟨fun e => e ▸ rfl, fun e => (List.cons.inj e).2⟩ ih).trans List.mem_cons.symm)
    | false =>
      have ne : x ≠ y := fun e => by rw [e, Nat.beq_refl] at c; cases c
      exact ih.trans ⟨List.mem_cons_of_mem _, fun h => (List.mem_cons.mp h).resolve_left fun e => ne (List.cons.inj e).1⟩

theorem mem_ends : ∀ {E : List (List Nat)}, [] ∈ E → ends E = true
  | [] :: _, _ => rfl
  | (_ :: _) :: E, h => mem_ends (E := E) ((List.mem_cons.mp h).resolve_left nofun)

theorem ends_mem : ∀ {E : List (List Nat)}, ends E = true → [] ∈ E
  | [] :: _, _ => List.mem_cons_self
  | (_ :: _) :: E, h => List.mem_cons_of_mem _ (ends_mem (E := E) h)

theorem fits_or {D n : Nat} {E K : List (List Nat)} (h : fits D n E K = true) : ([] ∈ E ∨ n ≤ D) ∧ ([] ∈ K → n = 0) := by
  obtain ⟨a, b⟩ := when_true h
  constructor
  · cases c : Nat.ble n D with
    | true => exact .inr (Nat.le_of_ble_eq_true c)
    | false => rw [c] at a; exact .inl (ends_mem a)
  · intro k
    cases c : Nat.beq n 0 with
    | true => exact Nat.eq_of_beq_eq_true c
    | false => rw [c, mem_ends k] at b; cases b

theorem join_some {a b k : Nat} (h : join a b = k + 1) : ∃ i j, a = i + 1 ∧ b = j + 1 ∧ k = i + j := by
  cases a with
  | zero => cases h
  | succ i => cases b with
    | zero => cases h
    | succ j => exact ⟨i, j, rfl, rfl, (Nat.succ.inj h).symm⟩

theorem when_some {b : Bool} {a k : Nat} (h : (when% b a 0 : Nat) = k + 1) : b = true ∧ a = k + 1 := by
  cases b with
  | true => exact ⟨rfl, h⟩
  | false => cases h

/-- The place of the field `m` for the tail `w`. -/
noncomputable def at_ (N : Place) (w : List Nat) (m : Nat) : Place := follow (step N m) (without m w)

theorem at_step {N : Place} {w : List Nat} {m x : Nat} (ne : x ≠ m) : step (at_ N w m) x = at_ N (w ++ [x]) m := by
  unfold at_
  rw [show without m (w ++ [x]) = without m w ++ without m [x] from List.filter_append .., without_other ne,
    show without m [] = [] from rfl, follow_snoc]

theorem at_same {N : Place} {w : List Nat} {x : Nat} : at_ N w x = at_ N (w ++ [x]) x := by
  unfold at_
  rw [show without x (w ++ [x]) = without x w ++ without x [x] from List.filter_append .., without_same,
    show without x [] = [] from rfl, List.append_nil]

theorem on_map {f : Nat → Place} {x : Nat} : ∀ {l : List Nat}, on x (l.map f) = l.map fun m => step (f m) x
  | [] => rfl
  | m :: l => congrArg (step (f m) x :: ·) (on_map (l := l))

theorem heavy_map {f : Nat → Place} : ∀ {l : List Nat}, heavy (l.map f) = sum (fun m => (f m).weight) l
  | [] => rfl
  | m :: l => congrArg ((f m).weight + ·) (heavy_map (l := l))

theorem spare_map {f : Nat → Place} : ∀ {l : List Nat}, spare (l.map fun m => (m, f m)) = sum (fun m => (f m).weight) l
  | [] => rfl
  | m :: l => congrArg ((f m).weight + ·) (spare_map (l := l))

theorem off_map {f : Nat → Place} {x : Nat} {r : List Nat} : ∀ {l : List Nat},
    off x (l.map fun m => (m, f m)) (r.map fun m => (m, step (f m) x)) = (l ++ r).map fun m => (m, step (f m) x)
  | [] => rfl
  | m :: l => congrArg ((m, step (f m) x) :: ·) (off_map (l := l))

/-- The answers for each field, with the other ones. -/
def turn {β : Type} (f : Nat → List Nat → List β) : List Nat → List Nat → List β
  | [], _ => []
  | x :: l, seen => f x (seen ++ l) ++ turn f l (x :: seen)

/-- **The tails that the walk meets** from `w` on, with at most `n` of the fields `l`. -/
def onward : Nat → List Nat → List Nat → List (List Nat)
  | 0, _, w => [w]
  | n + 1, l, w => w :: turn (fun x others => onward n others (w ++ [x])) l []

theorem mem_turn {β : Type} {f : Nat → List Nat → List β} {b : β} : ∀ {l seen : List Nat}, b ∈ turn f l seen ↔
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ b ∈ f x (l₁.reverse ++ seen ++ l₂)
  | [], seen => ⟨nofun, fun ⟨l₁, x, l₂, e, _⟩ => by cases l₁ <;> cases e⟩
  | a :: l, seen => by
    unfold turn
    rw [List.mem_append, mem_turn]
    constructor
    · rintro (h | ⟨l₁, x, l₂, rfl, h⟩)
      · exact ⟨[], a, l, rfl, h⟩
      · refine ⟨a :: l₁, x, l₂, rfl, ?_⟩
        rwa [List.reverse_cons, List.append_assoc l₁.reverse [a] seen]
    · rintro ⟨l₁, x, l₂, e, h⟩
      cases l₁ with
      | nil => cases e; exact .inl h
      | cons b l₁ =>
        cases e
        refine .inr ⟨l₁, x, l₂, rfl, ?_⟩
        rwa [List.reverse_cons, List.append_assoc l₁.reverse [a] seen] at h

/-- One field, and the others in some order. -/
theorem apart_perm {l₁ l₂ : List Nat} {x : Nat} : (x :: (l₁.reverse ++ [] ++ l₂)).Perm (l₁ ++ x :: l₂) := by
  rw [List.append_nil]
  exact ((l₁.reverse_perm.append_right l₂).cons x).trans List.perm_middle.symm

/-- The tails begin with `w`, and have different fields. -/
theorem of_onward : ∀ {n : Nat} {l w v : List Nat}, v ∈ onward n l w → l.Nodup → ∃ u : List Nat, v = w ++ u ∧ u.Nodup ∧ ∀ x ∈ u, x ∈ l
  | 0, _, w, v, h, _ => ⟨[], (List.mem_singleton.mp h).trans (List.append_nil w).symm, .nil, nofun⟩
  | n + 1, l, w, v, h, hl => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], (List.append_nil _).symm, .nil, nofun⟩
    · obtain ⟨l₁, x, l₂, rfl, h'⟩ := mem_turn.mp h
      have p := apart_perm (l₁ := l₁) (l₂ := l₂) (x := x)
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp (p.nodup_iff.mpr hl)
      obtain ⟨u, rfl, hu, sub⟩ := of_onward h' hn
      refine ⟨x :: u, List.append_assoc w [x] u, List.nodup_cons.mpr ⟨fun h => hx (sub x h), hu⟩, fun y hy => p.mem_iff.mp ?_⟩
      exact (List.mem_cons.mp hy).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sub y h)

/-- All tails are met. -/
theorem mem_onward : ∀ {n : Nat} {u l w : List Nat}, u.length ≤ n → u.Nodup → (∀ x ∈ u, x ∈ l) → w ++ u ∈ onward n l w
  | 0, [], _, w, _, _, _ => by rw [List.append_nil]; exact List.mem_cons_self
  | _ + 1, [], _, w, _, _, _ => by rw [List.append_nil]; exact List.mem_cons_self
  | 0, _ :: _, _, _, h, _, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, x :: u, l, w, h, hu, hl => by
    refine List.mem_cons_of_mem _ (mem_turn.mpr ?_)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hl x List.mem_cons_self)
    obtain ⟨hx, hu⟩ := List.nodup_cons.mp hu
    refine ⟨l₁, x, l₂, rfl, ?_⟩
    rw [show w ++ x :: u = (w ++ [x]) ++ u from (List.append_assoc w [x] u).symm]
    refine mem_onward (Nat.le_of_succ_le_succ h) hu fun y hy => ?_
    exact (List.mem_cons.mp (apart_perm.mem_iff.mpr (hl y (List.mem_cons_of_mem _ hy)))).resolve_left fun e => hx (e ▸ hy)

/-- No tail is met twice. -/
theorem onward_nodup : ∀ {n : Nat} {l w : List Nat}, l.Nodup → (onward n l w).Nodup
  | 0, _, _, _ => List.nodup_cons.mpr ⟨nofun, .nil⟩
  | n + 1, l, w, hl => by
    have go : ∀ (l seen : List Nat), (l.reverse ++ seen).Nodup →
        (turn (fun x others => onward n others (w ++ [x])) l seen).Nodup ∧
          ∀ v ∈ turn (fun x others => onward n others (w ++ [x])) l seen, ∃ x ∈ l, ∃ u, v = w ++ x :: u := by
      intro l
      induction l with
      | nil => exact fun _ _ => ⟨.nil, nofun⟩
      | cons a l ih =>
        intro seen h
        rw [List.reverse_cons, List.append_assoc] at h
        obtain ⟨hn, fit⟩ := ih (a :: seen) h
        obtain ⟨hr, hs, apart⟩ := List.nodup_append.mp h
        have here : (seen ++ l).Nodup := List.nodup_append.mpr ⟨(List.nodup_cons.mp hs).2, l.reverse_perm.nodup_iff.mp hr,
          fun x hx y hy e => apart y (List.mem_reverse.mpr hy) x (List.mem_cons_of_mem _ hx) e.symm⟩
        have mine : ∀ v ∈ onward n (seen ++ l) (w ++ [a]), ∃ u, v = w ++ a :: u := fun v hv => by
          obtain ⟨u, e, _⟩ := of_onward hv here
          exact ⟨u, e.trans (List.append_assoc w [a] u)⟩
        unfold turn
        refine ⟨List.nodup_append.mpr ⟨onward_nodup here, hn, fun v hv v' hv' e => ?_⟩, fun v hv => ?_⟩
        · obtain ⟨u, e₁⟩ := mine v hv
          obtain ⟨x, hx, u', e₂⟩ := fit v' hv'
          have := List.append_cancel_left (e₁.symm.trans (e.trans e₂))
          exact apart x (List.mem_reverse.mpr hx) a List.mem_cons_self (List.cons.inj this).1.symm
        · rcases List.mem_append.mp hv with h | h
          · exact ⟨a, List.mem_cons_self, mine v h⟩
          · obtain ⟨x, hx, h⟩ := fit v h
            exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    obtain ⟨hn, fit⟩ := go l [] (by rw [List.append_nil]; exact l.reverse_perm.nodup_iff.mpr hl)
    refine List.nodup_cons.mpr ⟨fun h => ?_, hn⟩
    obtain ⟨x, _, u, e⟩ := fit w h
    exact nomatch List.append_cancel_left ((List.append_nil w).trans e)

variable {D : Nat} {N : Place} {E K : List (List Nat)} {xs : List Nat}

/-- What is right for a tail. -/
def Right (D : Nat) (N : Place) (E K : List (List Nat)) (xs w : List Nat) : Prop :=
  (w ∈ E ∨ load (weight N) xs w ≤ D) ∧ (w ∈ K → load (weight N) xs w = 0)

/-- The weight of the demand that is the tail itself, for a field that it doesn't have. -/
noncomputable def self (N : Place) (w : List Nat) (m : Nat) : Nat := if m ∈ w then 0 else weight N m w

theorem sum_append {β : Type} {f : β → Nat} {k : List β} : ∀ {l : List β}, sum f (l ++ k) = sum f l + sum f k
  | [] => (Nat.zero_add _).symm
  | x :: l => by rw [List.cons_append, sum_cons, sum_cons, sum_append, Nat.add_assoc]

theorem sum_flat {β : Type} {f : β → Nat} {g : Nat → List Nat → List β} {x : Nat} {l seen : List Nat} :
    sum f (turn g (x :: l) seen) = sum f (g x (seen ++ l)) + sum f (turn g l (x :: seen)) := sum_append

theorem walk_from : ∀ {n : Nat} {o l w : List Nat} {k : Nat} {F G : List (List Nat)}, (∀ u ∈ F, w ++ u ∈ E) → (∀ u, w ++ u ∈ K → u ∈ G) →
    walk D n (o.map (at_ N w)) (l.map fun m => (m, at_ N w m)) F G = k + 1 → (o ++ l).Perm xs → (o ++ l).Nodup →
      (∀ m, m ∈ o ↔ m ∈ w) → (∀ v ∈ onward n l w, Right D N E K xs v) ∧ k ≤ sum (fun v => sum (self N v) xs) (onward n l w) := by
  -- What the walk checks at a tail, and what it adds there.
  have here {o l w : List Nat} {F G : List (List Nat)} (f : ∀ u ∈ F, w ++ u ∈ E) (g : ∀ u, w ++ u ∈ K → u ∈ G)
      (p : (o ++ l).Perm xs) (hn : (o ++ l).Nodup) (ho : ∀ m, m ∈ o ↔ m ∈ w)
      (h : fits D (Nat.add (heavy (o.map (at_ N w))) (spare (l.map fun m => (m, at_ N w m)))) F G = true) :
      Right D N E K xs w ∧ spare (l.map fun m => (m, at_ N w m)) = sum (self N w) xs := by
    refine ⟨?_, ?_⟩
    · have e : load (weight N) xs w = Nat.add (heavy (o.map (at_ N w))) (spare (l.map fun m => (m, at_ N w m))) := by
        rw [heavy_map, spare_map]
        unfold load
        rw [← sum_perm p, sum_append]
        rfl
      unfold Right
      rw [e]
      exact (fits_or h).imp (Or.imp_left fun h => List.append_nil w ▸ f [] h) fun a h => a (g [] ((List.append_nil w).symm ▸ h))
    · rw [spare_map, ← sum_perm p, sum_append]
      have a : sum (self N w) o = 0 := by
        have : sum (self N w) o ≤ sum (fun _ => 0) o := sum_le fun m hm => Nat.le_of_eq (ite_eq_left ((ho m).mp hm))
        rw [sum_same, Nat.zero_mul] at this
        exact Nat.le_zero.mp this
      have b : ∀ m ∈ l, (at_ N w m).weight = self N w m := fun m hm => by
        have no : m ∉ w := fun h => (List.nodup_append.mp hn).2.2 m ((ho m).mpr h) m hm rfl
        exact (congrArg (fun u => (follow (step N m) u).weight) (without_self no)).trans (ite_eq_right no).symm
      rw [a, Nat.zero_add]
      exact Nat.le_antisymm (sum_le fun m hm => Nat.le_of_eq (b m hm)) (sum_le fun m hm => Nat.le_of_eq (b m hm).symm)
  intro n
  induction n with
  | zero =>
    intro o l w k F G f g h p hn ho
    obtain ⟨c, e⟩ := when_some h
    obtain ⟨r, s⟩ := here f g p hn ho c
    refine ⟨fun v hv => List.mem_singleton.mp hv ▸ r, ?_⟩
    exact Nat.le_of_eq ((Nat.succ.inj e).symm.trans s)
  | succ n ih =>
    intro o l w k F G f g h p hn ho
    obtain ⟨c, e⟩ := when_some h
    obtain ⟨r, s⟩ := here f g p hn ho c
    obtain ⟨i, j, ei, ej, rfl⟩ := join_some e
    rw [s] at ei
    have go : ∀ (t seen : List Nat) (j : Nat), (seen.reverse ++ t).Perm l →
        turns (fun x p others => walk D n (p :: on x (o.map (at_ N w))) others (after x F) (after x G)) (t.map fun m => (m, at_ N w m))
          (seen.map fun m => (m, at_ N w m)) = j + 1 →
        (∀ v ∈ turn (fun x others => onward n others (w ++ [x])) t seen, Right D N E K xs v) ∧
          j ≤ sum (fun v => sum (self N v) xs) (turn (fun x others => onward n others (w ++ [x])) t seen) := by
      intro t
      induction t with
      | nil => exact fun _ j _ h => ⟨nofun, Nat.le_of_eq (Nat.succ.inj h).symm⟩
      | cons x t it =>
        intro seen j q h
        obtain ⟨a, b, ea, eb, rfl⟩ := join_some h
        have q' : (x :: (seen ++ t)).Perm l :=
          (((seen.reverse_perm.symm.append_right t).cons x).trans List.perm_middle.symm).trans q
        have p' : ((x :: o) ++ (seen ++ t)).Perm xs := (List.perm_middle.symm.trans (q'.append_left o)).trans p
        have hn' : ((x :: o) ++ (seen ++ t)).Nodup := p'.nodup_iff.mpr (p.nodup_iff.mp hn)
        obtain ⟨hx, _⟩ := List.nodup_cons.mp hn'
        have ea' : walk D n ((x :: o).map (at_ N (w ++ [x]))) ((seen ++ t).map fun m => (m, at_ N (w ++ [x]) m)) (after x F) (after x G) =
            a + 1 := by
          rw [← ea]
          have e₁ : (x :: o).map (at_ N (w ++ [x])) = at_ N w x :: on x (o.map (at_ N w)) := by
            rw [on_map, List.map_cons, ← at_same]
            exact congrArg _ (List.map_congr_left fun m hm => (at_step fun e => hx (List.mem_append_left _ (by rw [e]; exact hm))).symm)
          have e₂ : ((seen ++ t).map fun m => (m, at_ N (w ++ [x]) m)) =
              off x (seen.map fun m => (m, at_ N w m)) (off x (t.map fun m => (m, at_ N w m)) []) := by
            have : off x (t.map fun m => (m, at_ N w m)) [] = t.map fun m => (m, step (at_ N w m) x) := by
              have := off_map (f := at_ N w) (x := x) (r := []) (l := t)
              rwa [List.append_nil] at this
            rw [this, off_map]
            exact List.map_congr_left fun m hm => Prod.ext rfl (at_step fun e => hx (List.mem_append_right _ (by rw [e]; exact hm))).symm
          rw [e₁, e₂]
        obtain ⟨r₁, s₁⟩ := ih (fun u hu => (List.append_assoc w [x] u).symm ▸ f _ (mem_after.mp hu))
          (fun u hu => mem_after.mpr (g _ (List.append_assoc w [x] u ▸ hu))) ea' p' hn' fun m => by
          rw [List.mem_cons, List.mem_append, List.mem_singleton, ho]
          exact ⟨Or.symm, Or.symm⟩
        obtain ⟨r₂, s₂⟩ := it (x :: seen) b (by rwa [List.reverse_cons, List.append_assoc]) eb
        refine ⟨fun v hv => (List.mem_append.mp hv).elim (r₁ v) (r₂ v), ?_⟩
        rw [sum_flat]
        exact Nat.add_le_add s₁ s₂
    obtain ⟨r', s'⟩ := go l [] j (.refl _) ej
    refine ⟨fun v hv => (List.mem_cons.mp hv).elim (· ▸ r) (r' v), ?_⟩
    rw [show onward (n + 1) l w = w :: _ from rfl, sum_cons]
    exact Nat.add_le_add (Nat.le_of_eq (Nat.succ.inj ei).symm) s'

/-- The places at the start. -/
noncomputable def start (N : Place) (xs : List Nat) : List (Nat × Place) := xs.map fun m => (m, step N m)

/-- **What the walk says**: no tail carries more than `D`, except those in `E`, and that all weights are at least `k`. -/
theorem walk_sound {n k : Nat} (h : walk D n [] (start N xs) E K = k + 1) (hx : xs.Nodup) (hn : xs.length ≤ n) :
    (∀ w : List Nat, w.Nodup → (∀ x ∈ w, x ∈ xs) → 
      (w ∉ E → load (weight N) xs w ≤ D) ∧ (w ∈ K → load (weight N) xs w = 0)) ∧ k ≤ total (weight N) xs := by
  obtain ⟨r, s⟩ := walk_from (E := E) (K := K) (o := []) (w := []) (xs := xs) (fun _ h => h) (fun _ h => h) h (.refl _) hx fun _ => .rfl
  refine ⟨fun w hw hs => ?_, Nat.le_trans s ?_⟩
  · exact (r w (mem_onward (w := []) (Nat.le_trans (length_le_of_nodup hw hs) hn) hw hs)).imp Or.resolve_left id
  · rw [sum_swap]
    refine sum_le fun m _ => ?_
    rw [sum_split (p := fun v => !decide (m ∈ v))]
    have a : sum (fun v => self N v m) ((onward n xs []).filter fun v => !!decide (m ∈ v)) = 0 := by
      have : sum (fun v => self N v m) ((onward n xs []).filter fun v => !!decide (m ∈ v)) ≤ sum (fun _ => 0) _ :=
        sum_le fun v hv => Nat.le_of_eq (ite_eq_left (of_decide_eq_true ((Bool.not_not _).symm.trans (List.mem_filter.mp hv).2)))
      rw [sum_same, Nat.zero_mul] at this
      exact Nat.le_zero.mp this
    rw [a, Nat.add_zero]
    have no {v : List Nat} (hv : v ∈ (onward n xs []).filter fun v => !decide (m ∈ v)) : m ∉ v :=
      of_decide_eq_false (Bool.not_eq_true' _ ▸ (List.mem_filter.mp hv).2)
    refine Nat.le_trans (sum_le (g := weight N m) fun v hv => Nat.le_of_eq (ite_eq_right (no hv))) ?_
    refine sum_sub ((onward_nodup hx).sublist List.filter_sublist) fun v hv => Extra.mem_targets.mpr ?_
    obtain ⟨u, e, hu, sub⟩ := of_onward (List.mem_filter.mp hv).1 hx
    cases e
    exact ⟨hu, fun x hx => ⟨sub x hx, fun e => no hv (e ▸ hx)⟩⟩

end Cleap.Trace.Obs.FieldsEnv.Weights
