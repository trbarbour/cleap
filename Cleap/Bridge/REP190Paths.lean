import Cleap.Bridge.REP179Chosen

/-!
# Cleap.Bridge.REP190Paths: from a path over an unknown number to the number and the draws it used (step REP190, second part)

doc/TASK-LEAN-AFTER-1508.md, "REP190"; doc/DESIGN.md D12, D23, D24, Q22; doc/reports/REPORT-REP190.md. Step REP179 has one world for a
list of numbers, for a program that it builds itself. A generated program with an unknown number has no such constructor. Its search
finds the number one `succ` at a time, and its draws have places of their own. Here a path of that search is read as step REP179's tags.

* **`Along`**: what the program asks for under a valuation with the number `d` is a part of the number, or a draw for `d`. So
  **`path_asks`**: a path that the valuation satisfies has decided nothing else.
* `fits d D`: the path `D` belongs to the number `d`. It is computed. `seen d D` has a bit for each draw for `d` that the path used,
  and `none` for the others. **`sat_iff`**: an assignment for `d` is on the path exactly if the path fits `d` and shows its bits.
* `weight d D`: `2 ^ k` for the `k` draws that the path left open, or 0. **`weight_count`**: so many assignments are on the path.
* **`all_paths`**: at every fuel and budget the weights of all paths of a round add up to the assignments for `d`.
  **`answers_between`**, **`failed_between`**: answers and failures are never more than there are, and what is missing is open.
  `answers_exact`: they are exact if no path for `d` was cut or waits.

**No command, rule or table reads this module.**
-/

namespace Cleap.REP190

open KicsLean Cleap.REP59 Cleap.REP107 Cleap.REP157 Cleap.REP168
open Cleap.REP24 (round everywhere round_nodes round_covers round_honest at_most_one round_forks kids_suffix)
open Cleap.REP31 (Settled)
open Cleap.REP37 (val val_coherent set set_same set_other)
open Cleap.REP41 (Ty Val all)
open Cleap.REP51 (record assign code bitTy)

/-! ## What a program asks for under a valuation -/

/-- **Under `σ` the term asks only for unknowns in `L`**, and each has a constructor that fits. There is no guard. -/
inductive Along (σ : Valuation) (L : ID → Prop) : Bit → Prop
  | false : Along σ L .false
  | true : Along σ L .true
  | fail : Along σ L .fail
  | cut : Along σ L .cut
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bit} {k : Nat} : L i → choose σ i ars = some k → Along σ L (alts k) →
      Along σ L (.choice i ars alts)
  | hole {i : ID} {k : Nat} : L i → choose σ i [0, 0] = some k → Along σ L (.hole i)

section Asks

variable {σ : Valuation} {L : ID → Prop}

theorem test_along {t f : Bit} (ht : Along σ L t) (hf : Along σ L f) : ∀ (n : Nat) {x : Bit}, Along σ L x →
    Along σ L (REP31.test t f n x) := by
  have body : ∀ {k : Bit → Bit}, Along σ L (k .false) → Along σ L (k .true) → ∀ {x : Bit}, Along σ L x →
      Along σ L (REP31.test.G t f k x) := by
    intro k h₀ h₁ x hx
    induction hx with
    | false => exact hf
    | true => exact ht
    | fail => exact .fail
    | cut => exact .cut
    | choice hi hc _ ih => exact .choice hi hc ih
    | @hole i j hi hc => exact .choice hi hc (match j with | 0 => h₀ | 1 => h₁ | _ + 2 => .fail)
  intro n
  induction n with
  | zero => exact body .cut .cut
  | succ n ih => exact body (ih .false) (ih .true)

/-- The `j`-th predecessor of `i`. -/
def part (i : ID) : Nat → ID
  | 0 => i
  | j + 1 => .arg 0 (part i j)

theorem part_arg {i : ID} : ∀ {j : Nat}, part (.arg 0 i) j = part i (j + 1)
  | 0 => rfl
  | _ + 1 => congrArg (ID.arg 0) part_arg

theorem part_inj {p : Supply} : ∀ {j l : Nat}, part (.prog p) j = part (.prog p) l → j = l
  | 0, 0, _ => rfl
  | 0, _ + 1, h | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => congrArg (· + 1) (part_inj (ID.arg.inj h).2)

/-- What a run on the unknown number `i` may ask for: the number, down to `zero`, and the draws. -/
theorem run_along {m : Nat} (r : Rec m) (hσ : Coherent σ) : ∀ (n d : Nat) (i : ID) (s : Supply) (e : Fin m → Bit),
    KicsLean.N.L.decode (σ i) = some d → (∀ j, j ≤ d → L (part i j)) →
    (∀ p ∈ r.places d s, L (.prog p) ∧ ∃ k, choose σ (.prog p) [0, 0] = some k) → (∀ x, Along σ L (e x)) →
    Along σ L (r.run n (.hole i) s e) := by
  have kept : ∀ n, Kept n (Along σ L) (fun p => L (.prog p) ∧ ∃ k, choose σ (.prog p) [0, 0] = some k) := fun n =>
    ⟨fun b => by cases b <;> constructor, .fail, fun h => h.2.elim fun _ hk => .hole h.1 hk, fun he ht hf => test_along ht hf n he⟩
  intro n
  induction n with
  | zero =>
    intro d i s e hd hL _ _
    obtain ⟨j, hj, h2⟩ := known_choice hd
    exact .choice (hL 0 (Nat.zero_le _)) hj (match j, h2 with | 0, _ => .cut | 1, _ => .cut)
  | succ n ih =>
    intro d i s e hd hL hp he
    cases d with
    | zero =>
      refine .choice (hL 0 (Nat.le_refl _)) (known_zero hd) ?_
      show Along σ L (r.run n (num 0) s e)
      rw [run_zero]
      exact (kept n).text (fun _ _ _ _ => .fail) _ s e _ hp he
    | succ d =>
      obtain ⟨hc, ha⟩ := known_succ hσ hd
      refine .choice (hL 0 (Nat.zero_le _)) hc ?_
      show Along σ L (r.run n (.succ (.hole (.arg 0 i))) s e)
      rw [show r.run n (.succ (.hole (.arg 0 i))) s e = r.step.run n (r.run n (.hole (.arg 0 i))) s e (r.base.next 0) by
        cases n <;> rfl]
      refine (kept n).text (self' := r.places d) (fun s e hp he => ih d _ s e ha (fun j hj => ?_) hp he) _ s e _ hp he
      rw [part_arg]; exact hL _ (Nat.succ_le_succ hj)

/-- What a probe can say under a valuation that is on the path. -/
inductive Stands (σ : Valuation) (L : ID → Prop) (t : Bit) : Probe Bit → Prop
  | value {v : Bit} : KicsLean.Bool.L.sem σ t = KicsLean.Bool.L.sem σ v → Stands σ L t (.value v)
  | fail : KicsLean.Bool.L.sem σ t = .fail → Stands σ L t .fail
  | cut : KicsLean.Bool.L.sem σ t = .cut → Stands σ L t .cut
  | need {i : ID} {ars : List Nat} {k : Nat} : L i → choose σ i ars = some k → Stands σ L t (.need i ars)

/-- **A probe asks for an unknown in `L`**, and else it says what the term means. -/
theorem along_probe {D : DecisionMap} (hA : D.hasAlias = false) (hs : σ ⊨ D) {t : Bit} (ht : Along σ L t) :
    Stands σ L t (KicsLean.Bool.L.probe D t) := by
  have hcan : ∀ i, D.canon i = i := fun i => by unfold DecisionMap.canon; rw [hA]; rfl
  induction ht with
  | false | true => exact .value rfl
  | fail => exact .fail rfl
  | cut => exact .cut rfl
  | @choice i ars alts k hi hc _ ih =>
    simp only [KicsLean.Bool.L.probe, hcan]
    cases hl : D.lookup i with
    | none => exact .need hi hc
    | some dec =>
      have hh := hs _ (DecisionMap.lookup_mem hl)
      cases dec with
      | alias j =>
        have : D.hasAlias = true := List.any_eq_true.mpr ⟨_, DecisionMap.lookup_mem hl, rfl⟩
        rw [hA] at this; cases this
      | ctor k' a =>
        obtain ⟨as, e, hlen⟩ := Decision.holds_ctor_iff.mp hh
        obtain ⟨h₁, h₂⟩ := choose_eq_some_iff.mp hc
        have hk : k' = k := by rw [e] at h₁; exact h₁
        subst hk
        have ha : nth ars k' = some a := by rw [h₂, e, ← hlen]; rfl
        have hpick : Decision.pick ars (.ctor k' a) = some k' := by
          show (if nth ars k' = some a then _ else _) = _
          rw [ite_eq_left ha]
        have hsem : KicsLean.Bool.L.sem σ (.choice i ars alts) = KicsLean.Bool.L.sem σ (alts k') := by
          simp only [KicsLean.Bool.L.sem, hc]
        simp only [hpick]
        generalize KicsLean.Bool.L.probe D (alts k') = p at ih
        cases ih with
        | value h => exact .value (hsem.trans h)
        | fail h => exact .fail (hsem.trans h)
        | cut h => exact .cut (hsem.trans h)
        | need h h' => exact .need h h'
  | @hole i k hi hc =>
    simp only [KicsLean.Bool.L.probe, KicsLean.Bool.L.resolve, hcan]
    cases hl : D.lookup i with
    | none => exact .value rfl
    | some dec =>
      have hh := hs _ (DecisionMap.lookup_mem hl)
      cases dec with
      | alias j =>
        have : D.hasAlias = true := List.any_eq_true.mpr ⟨_, DecisionMap.lookup_mem hl, rfl⟩
        rw [hA] at this; cases this
      | ctor k' a =>
        obtain ⟨as, e, hlen⟩ := Decision.holds_ctor_iff.mp hh
        obtain ⟨h₁, h₂⟩ := choose_eq_some_iff.mp hc
        have hk : k' = k := by rw [e] at h₁; exact h₁
        subst hk
        rw [e] at h₂
        match k', as, h₂, hlen with
        | 0, [], _, hlen => subst hlen; exact .value (by simp only [KicsLean.Bool.L.sem, e]; rfl)
        | 1, [], _, hlen => subst hlen; exact .value (by simp only [KicsLean.Bool.L.sem, e]; rfl)

/-- What a path has that `σ` satisfies: only constructors, for unknowns in `L`. -/
structure Asked (L : ID → Prop) (D : DecisionMap) : Prop where
  ctor : D.hasAlias = false
  only : ∀ e ∈ D, L e.1 ∧ ∃ k a, e.2 = .ctor k a

/-- **A path that the valuation satisfies has decided nothing else.** -/
theorem path_asks {t : Bit} (ht : Along σ L t) : ∀ (l : Nat) (D : DecisionMap), D ∈ levels t l → (σ ⊨ D) → Asked L D
  | 0, D, hD, _ => by cases List.mem_singleton.mp hD; exact ⟨rfl, fun _ h => nomatch h⟩
  | l + 1, E, hE, hs => by
    obtain ⟨D, hD, hk⟩ := List.mem_flatMap.mp hE
    have hsD : σ ⊨ D := fun e he => hs e ((kids_suffix hk).subset he)
    have ih := path_asks ht l D hD hsD
    have hp := along_probe ih.ctor hsD ht
    unfold kids at hk
    change E ∈ children D (KicsLean.Bool.L.probe D t) at hk
    generalize KicsLean.Bool.L.probe D t = p at hp hk
    cases hp with
    | value | fail | cut => cases hk
    | need hi _ =>
      obtain ⟨k, a, _, rfl⟩ := branchMaps_mem hk
      exact ⟨ih.ctor, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hi, k, a, rfl⟩) (ih.only e)⟩

/-- **The valuation is on exactly one path of a round**, at every fuel and budget. -/
theorem on_one {t : Bit} (ht : Along σ L t) (budget : Nat) : (everywhere (round t budget)).countP (satB σ) = 1 := by
  refine Nat.le_antisymm (at_most_one t budget σ) ?_
  obtain ⟨D, hD, hI⟩ := round_covers t budget (fun D => D.hasAlias = false ∧ (σ ⊨ D)) ⟨rfl, fun _ h => nomatch h⟩
    fun D ⟨hA, hs⟩ => by
      have hp := along_probe hA hs ht
      show REP24.Ends (KicsLean.Bool.L.probe D t) ∨ ∃ E ∈ children D (KicsLean.Bool.L.probe D t), _
      generalize KicsLean.Bool.L.probe D t = p at hp
      cases hp with
      | value | fail | cut => exact .inl trivial
      | @need i ars k hi hc =>
        obtain ⟨h₁, h₂⟩ := choose_eq_some_iff.mp hc
        refine .inr ⟨(i, .ctor k (σ i).arity) :: D, ?_, hA, fun e he => (List.mem_cons.mp he).elim (fun h => ?_) (hs e)⟩
        · have := mem_branchMaps (c := i) (D := D) ars 0 k _ h₂
          rw [Nat.zero_add] at this; exact this
        · subst h
          refine Decision.holds_ctor_iff.mpr ?_
          subst h₁
          cases σ i with | app k as => exact ⟨as, rfl, rfl⟩
  exact List.countP_pos_iff.mpr ⟨D, hD, (satB_iff _ _).mpr hI.2⟩

end Asks

/-! ## Assignments with a number -/

/-- The number as a value. -/
def number : Nat → GTerm
  | 0 => .app 0 []
  | d + 1 => .app 1 [number d]

/-- The place of the unknown number: the caller's label 0. -/
abbrev place : Supply := [0]

theorem number_decode : ∀ d, KicsLean.N.L.decode (number d) = some d
  | 0 => rfl
  | d + 1 => by simp only [number, KicsLean.N.L.decode, number_decode d]; rfl

theorem part_val {ρ : REP37.Assign} {d : Nat} (h : ρ place = number d) : ∀ {j : Nat}, j ≤ d →
    val ρ (part (.prog place) j) = number (d - j)
  | 0, _ => h
  | j + 1, hj => by
    show (nth (val ρ (part (.prog place) j)).args 0).getD _ = _
    rw [part_val h (Nat.le_of_succ_le hj), show d - j = (d - (j + 1)) + 1 by omega]; rfl

/-- The bit that an assignment has at a place. -/
def bitAt {W : REP51.World} (x : Point W) (p : Supply) : Bool := (assign x p).index == 1

/-- In a world of bits each place has one. -/
theorem assign_bit : ∀ {W : REP51.World}, (∀ e ∈ W, e.2 = bitTy) → ∀ (x : Point W) (p : Supply),
    assign x p = .app (bitAt x p).toNat []
  | [], _, _, _ => rfl
  | (q, t) :: W, h, .pair v w, p => by
    obtain rfl : t = bitTy := h _ List.mem_cons_self
    unfold bitAt
    show set q (code v) (assign w) p = .app ((set q (code v) (assign w) p).index == 1).toNat []
    by_cases e : p = q
    · subst e
      rw [set_same]
      exact match v with | .con (.here .unit) => rfl | .con (.there (.here .unit)) => rfl
    · rw [set_other e]; exact assign_bit (fun e he => h e (List.mem_cons_of_mem _ he)) w p

/-- The fields of an assignment are what it has at the places, in their order. -/
theorem code_assign : ∀ {W : REP51.World}, (W.map Prod.fst).Nodup → ∀ x : Point W,
    (code x : List GTerm) = (W.map Prod.fst).map (assign x)
  | [], _, .unit => rfl
  | (q, t) :: W, hn, .pair v w => by
    obtain ⟨hq, hn⟩ := List.nodup_cons.mp hn
    show (code v : GTerm) :: (code w : List GTerm) = set q (code v) (assign w) q :: (W.map Prod.fst).map (set q (code v) (assign w))
    rw [set_same, code_assign hn w]
    exact congrArg _ (List.map_congr_left fun p hp => (set_other (show p ≠ q from fun e => hq (e ▸ hp)) _ _).symm)

/-- The fields have the bits that a tag shows, position by position. -/
def shows : List (Option Bool) → List GTerm → Bool
  | [], [] => true
  | some b :: bs, g :: gs => ((g.index == 1) == b) && shows bs gs
  | none :: bs, _ :: gs => shows bs gs
  | _, _ => false

/-- The assignment has the bits that `f` shows. -/
def agrees (f : Supply → Option Bool) (l : List Supply) (g : Supply → Bool) : Bool := l.all fun p => match f p with
  | some b => g p == b
  | none => true

theorem shows_agrees (f : Supply → Option Bool) (g : Supply → GTerm) : ∀ l : List Supply,
    shows (l.map f) (l.map g) = agrees f l fun p => (g p).index == 1
  | [] => rfl
  | p :: l => by
    have ih := shows_agrees f g l
    unfold agrees at ih ⊢
    rw [List.all_cons, List.map_cons, List.map_cons, ← ih]
    cases f p <;> rfl

theorem countP_and {γ : Type} (c : Bool) (q : γ → Bool) (l : List γ) :
    l.countP (fun x => c && q x) = if c then l.countP q else 0 := by
  cases c with
  | true => rfl
  | false => exact REP24.countP_zero fun _ _ h => nomatch h

/-- **As many assignments have the shown bits as there are ways to fill the others.** -/
theorem agrees_count (f : Supply → Option Bool) : ∀ {W : REP51.World}, (∀ e ∈ W, e.2 = bitTy) → (W.map Prod.fst).Nodup →
    (all (record W)).countP (fun x => agrees f (W.map Prod.fst) (bitAt x)) = 2 ^ (W.map Prod.fst).countP fun p => (f p).isNone
  | [], _, _ => rfl
  | (q, t) :: W, h, hn => by
    obtain rfl : t = bitTy := h _ List.mem_cons_self
    obtain ⟨hq, hn⟩ := List.nodup_cons.mp hn
    have ih := agrees_count f (fun e he => h e (List.mem_cons_of_mem _ he)) hn
    have split : ∀ (v : Val bitTy) (w : Point W), agrees f (((q, bitTy) :: W).map Prod.fst) (bitAt (W := (q, bitTy) :: W) (.pair v w)) =
        ((match f q with | some b => ((code v : GTerm).index == 1) == b | none => true) &&
          agrees f (W.map Prod.fst) (bitAt w)) := by
      intro v w
      have h₀ : bitAt (W := (q, bitTy) :: W) (.pair v w) q = ((code v : GTerm).index == 1) := by
        show (GTerm.index (set q (code v) (assign w) q) == 1) = _
        rw [set_same]
      show ((match f q with | some b => bitAt (W := (q, bitTy) :: W) (.pair v w) q == b | none => true) && _) = _
      rw [h₀]
      refine congrArg (_ && ·) ?_
      unfold agrees
      suffices ∀ l : List Supply, q ∉ l → (l.all fun p => match f p with
          | some b => bitAt (W := (q, bitTy) :: W) (.pair v w) p == b | none => true) =
          l.all fun p => match f p with | some b => bitAt w p == b | none => true from this _ hq
      intro l hl
      induction l with
      | nil => rfl
      | cons p l ihl =>
        have hp : bitAt (W := (q, bitTy) :: W) (.pair v w) p = bitAt w p := by
          show (GTerm.index (set q (code v) (assign w) p) == 1) = _
          rw [set_other (show p ≠ q from fun e => hl (e ▸ List.mem_cons_self))]; rfl
        rw [List.all_cons, List.all_cons, hp, ihl fun h => hl (List.mem_cons_of_mem _ h)]
    have half : ∀ v : Val bitTy, (((all (record W)).map (Val.pair v) : List (Point ((q, bitTy) :: W))).countP fun x =>
        agrees f (((q, bitTy) :: W).map Prod.fst) (bitAt x)) =
        if (match f q with | some b => ((code v : GTerm).index == 1) == b | none => true) = true
          then 2 ^ (W.map Prod.fst).countP (fun p => (f p).isNone) else 0 := fun v => by
      refine List.countP_map.trans ?_
      refine (congrArg (List.countP · _) (funext (split v))).trans ((countP_and _ _ _).trans ?_)
      rw [ih]
    refine (List.countP_append (l₁ := ((all (record W)).map (Val.pair (.con (.here .unit))) : List (Point ((q, bitTy) :: W))))
      (l₂ := ((all (record W)).map (Val.pair (.con (.there (.here .unit)))) ++ [] : List (Point ((q, bitTy) :: W))))).trans ?_
    refine (congr (congrArg (· + ·) (half _)) ((congrArg (List.countP _) (List.append_nil _)).trans (half _))).trans ?_
    rw [List.map_cons, List.countP_cons]
    cases f q with
    | none => show _ + _ = 2 ^ (_ + 1); rw [Nat.pow_succ, Nat.mul_two]; rfl
    | some b => cases b with
      | false => exact Nat.add_zero _
      | true => exact Nat.zero_add _

/-- Counting by paths and by assignments is the same. -/
theorem countP_swap {γ δ : Type} (q : γ → δ → Bool) (xs : List γ) : ∀ Ds : List δ,
    (Ds.map fun D => xs.countP (q · D)).sum = (xs.map fun x => Ds.countP (q x)).sum
  | [] => by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  | D :: Ds => by
    rw [List.map_cons, List.sum_cons, countP_swap q xs Ds]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.countP_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.countP_cons, ← ih]
      omega

theorem sum_le {γ : Type} {f g : γ → Nat} : ∀ {l : List γ}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: _, h => Nat.add_le_add (h x List.mem_cons_self) (sum_le fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem countP_sum {γ : Type} (p : γ → Bool) : ∀ l : List γ, l.countP p = (l.map fun x => (p x).toNat).sum
  | [] => rfl
  | x :: l => by
    rw [List.countP_cons, List.map_cons, List.sum_cons, ← countP_sum p l]; cases p x <;> simp <;> omega

theorem sum_add {γ : Type} (f g : γ → Nat) : ∀ l : List γ, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.sum_cons, sum_add f g l]; omega

end Cleap.REP190

namespace Cleap.REP168.Ask

open KicsLean Cleap.REP59 Cleap.REP107 Cleap.REP157 Cleap.REP168 Cleap.REP190
open Cleap.REP24 (round everywhere round_nodes round_honest at_most_one)
open Cleap.REP37 (val val_coherent set set_same set_other)
open Cleap.REP41 (Ty Val all)
open Cleap.REP51 (record assign code bitTy)

variable {m : Nat} (a : Ask m)

/-- **The caller's label 0 is the number's.** No argument of the call is drawn there. -/
def Spare : Prop := 0 < a.label ∧ ∀ i l, a.args i = .inr l → l.val ≠ 0

theorem spare_draws {a : Ask m} (h : a.Spare) (d : Nat) : place ∉ a.draws d := by
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp hm
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp (List.mem_filter.mp hl).2
    exact h.2 i l (of_decide_eq_true hi) (List.cons.inj e).1
  · obtain ⟨u, hu⟩ := rec_below _ _ _ _ hm
    have := (List.cons.inj (List.append_inj_right' (s₁ := []) (show [] ++ [0] = u ++ [a.label] from hu) rfl)).1
    have := h.1
    omega

/-- An assignment for the number `d`, together with the number. -/
def with' (d : Nat) (x : Point (a.world d)) : Valuation := val (set place (number d) (assign x))

/-- What a path has decided of the number, and of the draws. -/
def numberPart (d : Nat) (e : ID × Decision) : Bool :=
  (List.range (d + 1)).any fun j => decide (e.1 = part (.prog place) j) && match e.2 with
    | .ctor k a => (number (d - j)).ctorIs k a
    | .alias _ => false
def drawPart (d : Nat) (e : ID × Decision) : Bool :=
  (a.draws d).any fun p => decide (e.1 = .prog p) && (decide (e.2 = .ctor 0 0) || decide (e.2 = .ctor 1 0))

/-- **The path belongs to the number `d`**: it has decided only what `d` has, and draws for `d`. -/
def fits (d : Nat) (D : DecisionMap) : Bool := D.all fun e => numberPart d e || a.drawPart d e

/-- The bit that a path has for a draw. -/
def _root_.Cleap.REP190.bitOf (D : DecisionMap) (p : Supply) : Option Bool := match D.lookup (.prog p) with
  | some (.ctor k _) => some (k == 1)
  | _ => none

/-- **The tag of a path for the number `d`**, as in step REP179: the number, and for each of its draws the bit. `none` is a draw that
the path didn't use. -/
def seen (d : Nat) (D : DecisionMap) : Nat × List (Option Bool) := (d, (a.draws d).map (bitOf D))

/-- **How many assignments for `d` are on the path.** -/
def weight (d : Nat) (D : DecisionMap) : Nat := if a.fits d D then 2 ^ (a.seen d D).2.countP (·.isNone) else 0

/-! ## The program under an assignment -/

/-- The unknown number. -/
abbrev _root_.Cleap.REP190.unknown : Num := .hole (.prog place)

/-- What a path for the number `d` may decide: the number, down to `zero`, and the draws. -/
def May (d : Nat) (i : ID) : Prop := (∃ j, j ≤ d ∧ i = part (.prog place) j) ∨ ∃ p ∈ a.draws d, i = .prog p

theorem world_bits (d : Nat) : ∀ e ∈ a.world d, e.2 = bitTy := by
  intro e he
  unfold world flat REP51.nest at he
  rw [List.map_map] at he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

section Assignment

variable {a} {d : Nat}

theorem with_number (x : Point (a.world d)) : a.with' d x (.prog place) = number d :=
  set_same place (number d) (assign x)

theorem with_bit (x : Point (a.world d)) {p : Supply} (hp : p ≠ place) : a.with' d x (.prog p) = .app (bitAt x p).toNat [] :=
  (set_other hp _ _).trans (assign_bit (a.world_bits d) x p)

theorem with_choose (x : Point (a.world d)) {p : Supply} (hp : p ≠ place) : ∃ k, choose (a.with' d x) (.prog p) [0, 0] = some k :=
  ⟨(bitAt x p).toNat, choose_eq_some_iff.mpr (by rw [with_bit x hp]; cases bitAt x p <;> exact ⟨rfl, rfl⟩)⟩

/-- **Under an assignment for `d` the program asks for the number and the draws for `d`**, at every fuel. -/
theorem ask_along (h : a.Spare) (x : Point (a.world d)) (n : Nat) : Along (a.with' d x) (a.May d) (a.ask unknown n Supply.root) := by
  have ok : ∀ p ∈ a.draws d, a.May d (.prog p) ∧ ∃ k, choose (a.with' d x) (.prog p) [0, 0] = some k := fun p hp =>
    ⟨.inr ⟨p, hp, rfl⟩, with_choose x fun e => spare_draws h d (e ▸ hp)⟩
  refine test_along .true .false n (run_along a.text (val_coherent _) n d _ _ _ ?_ (fun j hj => .inl ⟨j, hj, rfl⟩)
    (fun p hp => ok p (List.mem_append_right _ hp)) fun i => ?_)
  · exact (congrArg _ (with_number x)).trans (number_decode d)
  · unfold arg
    split
    · next b _ => cases b <;> constructor
    · next l e =>
      obtain ⟨h₁, _, h₂⟩ := ok _ (List.mem_append_left _ (a.front_mem e))
      exact .hole h₁ h₂

/-- **It says what the text gives for `d`, or is cut.** -/
theorem with_says (h : a.Spare) (x : Point (a.world d)) (n : Nat) :
    KicsLean.Bool.L.sem (a.with' d x) (a.ask unknown n Supply.root) = .ofOption (a.at' d x) ∨
      KicsLean.Bool.L.sem (a.with' d x) (a.ask unknown n Supply.root) = .cut := by
  have hd : KicsLean.N.L.decode (a.with' d x (.prog place)) = some d := by rw [with_number]; exact number_decode d
  refine (a.unknown_any (val_coherent _) hd n).imp_left fun e => e.trans ?_
  refine Eq.trans ?_ (a.meaning_known (Nat.le_refl 1) x)
  show _ = KicsLean.Bool.L.sem (val (assign x)) (a.ask (num d) 1 Supply.root)
  refine a.kept (Q := fun t => KicsLean.Bool.L.sem (a.with' d x) t = KicsLean.Bool.L.sem (val (assign x)) t) ⟨fun b => by cases b <;> rfl,
    rfl, fun {p} hp => ?_, fun {e t f} he ht hf => ?_⟩
  · have : a.with' d x (.prog p) = val (assign x) (.prog p) := set_other (show p ≠ place from fun e => spare_draws h d (e ▸ hp)) _ _
    simp only [KicsLean.Bool.L.sem, this]
  · have h₁ := (REP157.test_sem (σ := a.with' d x) t f 1 e).resolve_right fun h => nomatch h.1
    have h₂ := (REP157.test_sem (σ := val (assign x)) t f 1 e).resolve_right fun h => nomatch h.1
    rw [h₁, h₂, he, ht, hf]

/-! ## Reading a path -/

theorem holds_of_fits (x : Point (a.world d)) {e : ID × Decision} (h : numberPart d e = true) : e.2.holds (a.with' d x) e.1 = true := by
  obtain ⟨j, hj, h⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i, dec⟩ := e
  obtain rfl : i = _ := of_decide_eq_true h₁
  cases dec with
  | alias => cases h₂
  | ctor k b =>
    show ((a.with' d x) (part (.prog place) j)).ctorIs k b = true
    rw [with', part_val (set_same _ _ _) (Nat.le_of_lt_succ (List.mem_range.mp hj))]; exact h₂

/-- What an assignment satisfies on a path belongs to its number. -/
theorem fits_of_holds (h : a.Spare) (x : Point (a.world d)) {e : ID × Decision} (hm : a.May d e.1) {k b : Nat} (he : e.2 = .ctor k b)
    (hh : e.2.holds (a.with' d x) e.1 = true) : (numberPart d e || a.drawPart d e) = true := by
  obtain ⟨i, dec⟩ := e
  obtain rfl : dec = _ := he
  rcases hm with ⟨j, hj, rfl⟩ | ⟨p, hp, rfl⟩
  · refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩))
    change ((a.with' d x) (part (.prog place) j)).ctorIs k b = true at hh
    rw [with', part_val (set_same _ _ _) hj] at hh; exact hh
  · refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨p, hp, Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, ?_⟩⟩))
    obtain ⟨as, e, hl⟩ := Decision.holds_ctor_iff.mp hh
    rw [with_bit x fun e => spare_draws h d (e ▸ hp)] at e
    cases hb : bitAt x p <;> rw [hb] at e <;> cases e <;> cases hl <;> rfl

/-- **An assignment for `d` is on a path exactly if the path fits `d` and shows its bits.** -/
theorem sat_iff (h : a.Spare) (x : Point (a.world d)) {n l : Nat} {D : DecisionMap} (hD : D ∈ levels (a.ask unknown n Supply.root) l) :
    satB (a.with' d x) D = (a.fits d D && agrees (bitOf D) (a.draws d) (bitAt x)) := by
  have hn := levels_nodup _ _ D hD
  refine Bool.eq_iff_iff.mpr ((satB_iff _ _).trans (Iff.trans ?_ Bool.and_eq_true_iff.symm))
  constructor
  · intro hs
    have hA := path_asks (ask_along h x n) l D hD hs
    refine ⟨List.all_eq_true.mpr fun e he => ?_, List.all_eq_true.mpr fun p hp => ?_⟩
    · obtain ⟨hm, k, b, hk⟩ := hA.only e he
      exact fits_of_holds h x hm hk (hs e he)
    · unfold bitOf
      cases hl : D.lookup (.prog p) with
      | none => rfl
      | some dec =>
        cases dec with
        | alias => rfl
        | ctor k b =>
          obtain ⟨as, e, _⟩ := Decision.holds_ctor_iff.mp (hs _ (DecisionMap.lookup_mem hl))
          rw [with_bit x fun e => spare_draws h d (e ▸ hp)] at e
          show (bitAt x p == (k == 1)) = true
          cases hb : bitAt x p <;> rw [hb] at e <;> cases e <;> rfl
  · intro ⟨hf, hb⟩ e he
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hf e he) with h' | h'
    · exact holds_of_fits x h'
    · obtain ⟨p, hp, h'⟩ := List.any_eq_true.mp h'
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h'
      obtain ⟨i, dec⟩ := e
      obtain rfl : i = _ := of_decide_eq_true h₁
      have hl := DecisionMap.lookup_of_mem hn he
      have hb := List.all_eq_true.mp hb p hp
      unfold bitOf at hb
      rw [hl] at hb
      have hw := with_bit x fun e => spare_draws h d (e ▸ hp)
      rcases Bool.or_eq_true_iff.mp h₂ with h₂ | h₂
      all_goals
        obtain rfl : dec = _ := of_decide_eq_true h₂
        refine Decision.holds_ctor_iff.mpr ⟨[], ?_, rfl⟩
        rw [hw]
      · exact congrArg (fun b : Bool => GTerm.app b.toNat []) (beq_iff_eq.mp hb)
      · exact congrArg (fun b : Bool => GTerm.app b.toNat []) (beq_iff_eq.mp hb)

end Assignment

/-! ## The counts -/

/-- **`2 ^ k` assignments for `d` are on a path that fits `d` and left `k` of its draws open**, and none are on one that doesn't. -/
theorem weight_count {a : Ask m} (h : a.Spare) (d : Nat) {n l : Nat} {D : DecisionMap} (hD : D ∈ levels (a.ask unknown n Supply.root) l) :
    (all (record (a.world d))).countP (fun x => satB (a.with' d x) D) = a.weight d D := by
  have hk := a.world_keys d
  have hc := agrees_count (bitOf D) (a.world_bits d) (by rw [hk]; exact a.draws_nodup d)
  rw [hk] at hc
  refine (congrArg (List.countP · _) (funext fun x => sat_iff h x hD)).trans ((countP_and _ _ _).trans ?_)
  unfold weight seen
  rw [hc, List.countP_map]; rfl

/-- **All paths of a round**: the finished ones and those that wait. -/
def paths (n budget : Nat) : REP24.Account Bit × List DecisionMap := round (a.ask unknown n Supply.root) budget

/-- The paths of the answers `v`, those that fail, and those that are open: cut, or waiting for budget. -/
def says (n budget : Nat) (v : Bool) : List DecisionMap :=
  ((a.paths n budget).1.answers.filter fun b => REP31.bit b == v).map Answer.map
def fails (n budget : Nat) : List DecisionMap := (a.paths n budget).1.failed
def opens (n budget : Nat) : List DecisionMap := (a.paths n budget).1.cut ++ (a.paths n budget).2

/-- **The assignments for `d` on some paths.** -/
def mass (d : Nat) (Ds : List DecisionMap) : Nat := (Ds.map (a.weight d)).sum

variable {a}

theorem mass_count (h : a.Spare) (d : Nat) {n budget : Nat} {Ds : List DecisionMap}
    (hD : ∀ D ∈ Ds, D ∈ everywhere (a.paths n budget)) :
    a.mass d Ds = ((all (record (a.world d))).map fun x => Ds.countP (satB (a.with' d x))).sum := by
  refine Eq.trans ?_ (countP_swap (fun x D => satB (a.with' d x) D) _ Ds)
  refine congrArg List.sum (List.map_congr_left fun D hm => ?_)
  obtain ⟨l, hl⟩ := round_nodes _ budget D (hD D hm)
  exact (weight_count h d hl).symm

theorem sum_ones {γ : Type} : ∀ l : List γ, (l.map fun _ => 1).sum = l.length
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.sum_cons, sum_ones l, List.length_cons, Nat.add_comm]

/-- **The paths of a round share out the assignments for each number**, at every fuel and budget. -/
theorem all_paths (h : a.Spare) (d n budget : Nat) :
    a.mass d (everywhere (a.paths n budget)) = (all (record (a.world d))).length := by
  rw [mass_count h d fun _ h => h, ← sum_ones]
  exact congrArg List.sum (List.map_congr_left fun x _ => on_one (ask_along h x n) budget)

/-- How often an assignment is on the paths of each kind. -/
theorem kinds (n budget : Nat) (p : DecisionMap → Bool) : (everywhere (a.paths n budget)).countP p =
    (a.says n budget true).countP p + (a.says n budget false).countP p + (a.fails n budget).countP p + (a.opens n budget).countP p := by
  have split : ∀ l : List (Answer Bit), (l.map Answer.map).countP p =
      ((l.filter fun b => REP31.bit b == true).map Answer.map).countP p +
        ((l.filter fun b => REP31.bit b == false).map Answer.map).countP p := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.countP_cons, ih, List.filter_cons, List.filter_cons]
      cases REP31.bit b
      · show _ = ((l.filter fun b => REP31.bit b == true).map Answer.map).countP p +
          (b.map :: (l.filter fun b => REP31.bit b == false).map Answer.map).countP p
        rw [List.countP_cons]; omega
      · show _ = (b.map :: (l.filter fun b => REP31.bit b == true).map Answer.map).countP p +
          ((l.filter fun b => REP31.bit b == false).map Answer.map).countP p
        rw [List.countP_cons]; omega
  unfold everywhere REP24.Account.maps says fails opens
  rw [List.countP_append, List.countP_append, List.countP_append, List.countP_append, split]
  omega

theorem mem_says {n budget : Nat} {v : Bool} : ∀ D ∈ a.says n budget v, D ∈ everywhere (a.paths n budget) := fun _ hD => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hD
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp hb).1))
theorem mem_fails {n budget : Nat} : ∀ D ∈ a.fails n budget, D ∈ everywhere (a.paths n budget) := fun _ hD =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hD))
theorem mem_opens {n budget : Nat} : ∀ D ∈ a.opens n budget, D ∈ everywhere (a.paths n budget) := fun _ hD =>
  (List.mem_append.mp hD).elim (fun h => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h)))
    (List.mem_append_right _)

section One

variable {d : Nat} (h : a.Spare) (x : Point (a.world d)) {n budget : Nat}
include h

/-- What the probe of a path says of an assignment on it. -/
theorem path_stands {D : DecisionMap} (hD : D ∈ everywhere (a.paths n budget)) (hs : satB (a.with' d x) D = true) :
    Stands (a.with' d x) (a.May d) (a.ask unknown n Supply.root) (KicsLean.Bool.L.probe D (a.ask unknown n Supply.root)) := by
  have hs := (satB_iff _ _).mp hs
  obtain ⟨l, hl⟩ := round_nodes _ budget D hD
  exact along_probe (path_asks (ask_along h x n) l D hl hs).ctor hs (ask_along h x n)

/-- **On the path of an answer the text gives that answer.** -/
theorem says_right {v : Bool} (hp : 0 < (a.says n budget v).countP (satB (a.with' d x))) : a.at' d x = some v := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands h x (mem_says D hD) hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hD
  obtain ⟨hb, hv⟩ := List.mem_filter.mp hb
  have hpr : KicsLean.Bool.L.probe b.map (a.ask unknown n Supply.root) = .value b.value := (round_honest _ budget).answers b hb
  rw [hpr] at hst
  cases hst with
  | value e =>
    have hw : KicsLean.Bool.L.sem (a.with' d x) b.value = .value v := by
      have hv := beq_iff_eq.mp hv
      unfold REP31.bit at hv
      rcases REP31.probe_settled (REP31.test_settled .true .false n _) hpr with e | e <;> rw [e] at hv ⊢ <;> cases hv <;> rfl
    rcases with_says h x n with e' | e'
    · have := e'.symm.trans (e.trans hw)
      cases hx : a.at' d x with
      | none => rw [hx] at this; cases this
      | some w => rw [hx] at this; cases this; rfl
    · exact nomatch e'.symm.trans (e.trans hw)

/-- **On a path that fails it gives nothing.** -/
theorem fails_right (hp : 0 < (a.fails n budget).countP (satB (a.with' d x))) : a.at' d x = none := by
  obtain ⟨D, hD, hs⟩ := List.countP_pos_iff.mp hp
  have hst := path_stands h x (mem_fails D hD) hs
  have hpr : KicsLean.Bool.L.probe D (a.ask unknown n Supply.root) = .fail := (round_honest _ budget).failed D hD
  rw [hpr] at hst
  cases hst with
  | fail e =>
    rcases with_says h x n with e' | e'
    · have := e'.symm.trans e
      cases hx : a.at' d x with
      | none => rfl
      | some w => rw [hx] at this; cases this
    · exact nomatch e'.symm.trans e

theorem one_kind : (a.says n budget true).countP (satB (a.with' d x)) + (a.says n budget false).countP (satB (a.with' d x)) +
    (a.fails n budget).countP (satB (a.with' d x)) + (a.opens n budget).countP (satB (a.with' d x)) = 1 :=
  (kinds n budget _).symm.trans (on_one (ask_along h x n) budget)

/-- The answers are right, and an assignment whose answer isn't found is on an open path. The same holds for the failures. -/
theorem one_bounds (v : Bool) :
    ((a.says n budget v).countP (satB (a.with' d x)) ≤ (decide (a.at' d x = some v)).toNat ∧
      (decide (a.at' d x = some v)).toNat ≤
        (a.says n budget v).countP (satB (a.with' d x)) + (a.opens n budget).countP (satB (a.with' d x))) ∧
    (a.fails n budget).countP (satB (a.with' d x)) ≤ (decide (a.at' d x = none)).toNat ∧
      (decide (a.at' d x = none)).toNat ≤
        (a.fails n budget).countP (satB (a.with' d x)) + (a.opens n budget).countP (satB (a.with' d x)) := by
  have h₁ := one_kind h x (n := n) (budget := budget)
  have ht := says_right h x (n := n) (budget := budget) (v := true)
  have hf := says_right h x (n := n) (budget := budget) (v := false)
  have hn := fails_right h x (n := n) (budget := budget)
  generalize a.at' d x = w at *
  match w with
  | none =>
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [t0, f0] at h₁
    cases v
    · rw [f0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some true =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have f0 := Nat.eq_zero_of_not_pos fun h => nomatch hf h
    rw [n0, f0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · rw [f0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
  | some false =>
    have n0 := Nat.eq_zero_of_not_pos fun h => nomatch hn h
    have t0 := Nat.eq_zero_of_not_pos fun h => nomatch ht h
    rw [n0, t0] at h₁
    rw [n0]
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    cases v
    · exact ⟨by show _ ≤ 1; omega, by show 1 ≤ _; omega⟩
    · rw [t0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end One

/-- **The answers of a round for the number `d`**, each with its weight, are never more than the text gives, and what is missing is on
an open path. So a cut is never taken for a failure. -/
theorem answers_between (h : a.Spare) (d n budget : Nat) (v : Bool) : a.mass d (a.says n budget v) ≤ a.ways d v ∧
    a.ways d v ≤ a.mass d (a.says n budget v) + a.mass d (a.opens n budget) := by
  unfold ways
  rw [mass_count h d mem_says, mass_count h d mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun x _ => (one_bounds h x v).1.1, sum_le fun x _ => (one_bounds h x v).1.2⟩

/-- **The same for the failures.** -/
theorem failed_between (h : a.Spare) (d n budget : Nat) : a.mass d (a.fails n budget) ≤ (a.dead d).mass ∧
    (a.dead d).mass ≤ a.mass d (a.fails n budget) + a.mass d (a.opens n budget) := by
  show _ ≤ (all (record (a.world d))).countP (fun x => decide (a.at' d x = none)) ∧
    (all (record (a.world d))).countP (fun x => decide (a.at' d x = none)) ≤ _
  rw [mass_count h d mem_fails, mass_count h d mem_opens, countP_sum, ← sum_add]
  exact ⟨sum_le fun x _ => (one_bounds h x true).2.1, sum_le fun x _ => (one_bounds h x true).2.2⟩

/-- **The counts are exact as soon as no open path belongs to `d`.** Paths for other numbers may be cut. -/
theorem answers_exact (h : a.Spare) {d n budget : Nat} (ho : a.mass d (a.opens n budget) = 0) (v : Bool) :
    a.mass d (a.says n budget v) = a.ways d v := by
  have := answers_between h d n budget v
  omega

/-- **From fuel `d + 2` on no path for `d` is cut.** So only the budget can leave something open. -/
theorem cut_none (h : a.Spare) {d n : Nat} (hn : d + 2 ≤ n) (budget : Nat) : a.mass d (a.paths n budget).1.cut = 0 := by
  have hm : ∀ D ∈ (a.paths n budget).1.cut, D ∈ everywhere (a.paths n budget) := fun D hD => mem_opens D (List.mem_append_left _ hD)
  rw [mass_count h d hm]
  suffices ∀ l : List (Point (a.world d)), (l.map fun x => (a.paths n budget).1.cut.countP (satB (a.with' d x))).sum = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, REP24.countP_zero fun D hD hs => ?_]
    have hst := path_stands h x (hm D hD) hs
    have hpr : KicsLean.Bool.L.probe D (a.ask unknown n Supply.root) = .cut := (round_honest _ budget).cut D hD
    rw [hpr] at hst
    cases hst with
    | cut e =>
      have hd : KicsLean.N.L.decode (a.with' d x (.prog place)) = some d := (congrArg _ (with_number x)).trans (number_decode d)
      have h₁ := a.ask_says (val_coherent _) (x := unknown) (d := d) (by
        show Sem.ofOption (KicsLean.N.L.decode (a.with' d x (.prog place))) = _
        rw [hd]; rfl) n
      have h₂ := h₁.resolve_right fun h => h.1 (by
        show (match KicsLean.N.L.decode (a.with' d x (.prog place)) with | some d => d + 2 | none => 0) ≤ n
        rw [hd]; exact hn)
      have h₂ := e.symm.trans h₂
      generalize a.gives d _ = w at h₂
      cases w <;> cases h₂

/-! ## Lists of numbers -/

/-- **The runtime's answers are these**, in the opposite order. It doesn't list the paths that are cut, and has only a flag for them. -/
theorem reported (n budget : Nat) (v : Bool) :
    ((searchAt (a.ask unknown) n budget).answers.filter fun b => REP31.bit b == v).map Answer.map = (a.says n budget v).reverse := by
  rw [(REP24.searchAt_round (a.ask unknown) n budget).1, List.filter_reverse, List.map_reverse]; rfl

variable (a)

/-- **The tags of a path**, one for each position of the list whose number it fits. -/
def tags (ds : List Nat) (D : DecisionMap) : List (Nat × List (Option Bool)) := (ds.filter fun d => a.fits d D).map (a.seen · D)

/-- The assignments of the list on some paths. A number that stands twice in the list counts twice. -/
def massAll (ds : List Nat) (Ds : List DecisionMap) : Nat := (ds.map (a.mass · Ds)).sum

variable {a}

/-- **One search for the whole list** counts what step REP179's one world counts, if nothing for the list is open. -/
theorem total_exact (h : a.Spare) {n budget : Nat} (v : Bool) : ∀ {ds : List Nat}, a.massAll ds (a.opens n budget) = 0 →
    a.massAll ds (a.says n budget v) = a.total ds v
  | [], _ => rfl
  | d :: ds, ho => by
    have ho : a.mass d (a.opens n budget) + a.massAll ds (a.opens n budget) = 0 := ho
    show a.mass d _ + a.massAll ds _ = a.ways d v + a.total ds v
    rw [answers_exact h (by omega) v, total_exact h v (by omega)]

/-- **An assignment of step REP179's one world is on a path exactly if the path has its number and shows its draws.** The tag of the
assignment is `tag v`, and that of the path is `seen`. -/
theorem tag_iff (h : a.Spare) {ds : List Nat} (v : Val (a.alts ds)) : ∃ (d : Nat) (x : Point (a.world d)), a.tag v = (d, code x) ∧
    a.chosen v = a.at' d x ∧ ∀ (n l : Nat) (D : DecisionMap), D ∈ levels (a.ask unknown n Supply.root) l →
      satB (a.with' d x) D = (a.fits (a.tag v).1 D && shows (a.seen (a.tag v).1 D).2 (a.tag v).2) := by
  obtain ⟨d, x, _, _, h₃, h₄⟩ := a.open_point v
  refine ⟨d, x, h₄, h₃, fun n l D hD => ?_⟩
  have hk := a.world_keys d
  rw [h₄, sat_iff h x hD]
  show _ = (a.fits d D && shows ((a.draws d).map (bitOf D)) (code x))
  rw [code_assign (by rw [hk]; exact a.draws_nodup d) x, hk, shows_agrees]; rfl

/-- **A path that found the number has one tag at most**: if it decided that the predecessor `d` is `zero`, it fits no other number. -/
theorem fits_one (hs : a.Spare) {d e : Nat} {D : DecisionMap} (hD : (part (.prog place) d, .ctor 0 0) ∈ D)
    (h : a.fits e D = true) : e = d := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h _ hD) with h | h
  · obtain ⟨j, hj, h⟩ := List.any_eq_true.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    have hj := Nat.le_of_lt_succ (List.mem_range.mp hj)
    obtain rfl := part_inj (of_decide_eq_true h₁)
    change (number (e - d)).ctorIs 0 0 = true at h₂
    cases hk : e - d with
    | zero => omega
    | succ k => rw [hk] at h₂; cases h₂
  · obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    have h₁ : part (.prog place) d = .prog p := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    cases d with
    | zero => cases h₁; exact absurd hp (spare_draws hs e)
    | succ d => cases h₁

end Cleap.REP168.Ask
