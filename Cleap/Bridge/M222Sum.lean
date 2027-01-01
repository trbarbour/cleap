import Cleap.Bridge.M222Steps

/-!
# Cleap.Bridge.M222Sum: the bound of a sum of unknowns, and the fact that it gives (step M222, an experiment)

doc/TASK-LEAN-AFTER-1635.md M222; doc/reports/REPORT-M222.md. Step M213 follows the bound of one unknown. Here the same is done for a sum such as `x - z`, for which the finder adds an equation to the table of the round.

* `amount`: the value of a sum. `objective_at`: the finder's equation for it says so, at whatever numbers satisfy the table.
* `Seat`: a corner between two searches. `Aimed`: a table in which the largest value of one sum is searched.
* `Aimed.exact`: **the new fact is the sum with its largest value in fractions, rounded down**, and nothing weaker or stronger.
* `Aimed.capped`, `Aimed.unbounded`: so a limit that holds for the sum is one that the fact has. `Aimed.spared`: and a sum whose limit a fact of the round has already gives nothing new.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M222Sum

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State Corner Best start push lowest implied tryPoint)
open Cleap.Bridge.M41Pair (Direction)
open Cleap.Bridge.M87Exact (Vec view Good)
open Cleap.Bridge.M57Bits (numbers)
open Cleap.Bridge.M87Run (Even)
open Cleap.Bridge.AbsCases (unit)
open Cleap.Bridge.M80Support (part implied_iff)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M113Look (InRound)
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M162Clash (sides)
open Cleap.Bridge.M187Enough (all Fine)
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Replay
open Cleap.Bridge.M213Fact

variable {n : Nat} {gs : List Con} {st st₀ : State} {t u : Tab} {v : Src → Int} {h : Int} {dir : Direction}

/-! ## The value of a sum -/

/-- The sum at these numbers. -/
def amount (dir : Direction) (Y : Nat → Int) : Int := (dir.map fun cj => cj.1 * Y cj.2).sum

theorem amount_cons (c : Int) (j : Nat) (dir : Direction) (Y : Nat → Int) : amount ((c, j) :: dir) Y = c * Y j + amount dir Y := rfl

/-- The sum is linear in its numbers. -/
theorem amount_line (Y Z : Nat → Int) (a b : Int) : ∀ dir : Direction, amount dir (fun j => a * Y j + b * Z j) = a * amount dir Y + b * amount dir Z
  | [] => by show (0 : Int) = a * 0 + b * 0; omega
  | (c, j) :: dir => by
    rw [amount_cons, amount_cons, amount_cons, amount_line Y Z a b dir, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_left_comm c a, Int.mul_left_comm c b]; omega

theorem amount_congr {Y Z : Nat → Int} : ∀ {dir : Direction}, (∀ cj ∈ dir, Y cj.2 = Z cj.2) → amount dir Y = amount dir Z
  | [], _ => rfl
  | (c, j) :: dir, e => by rw [amount_cons, amount_cons, e _ (.head _), amount_congr fun cj m => e cj (.tail _ m)]

theorem amount_neg (dir : Direction) (Y : Nat → Int) : amount dir (fun j => -Y j) = -amount dir Y := by
  have := amount_line Y Y (-1) 0 dir
  rw [Int.zero_mul] at this
  rw [amount_congr (Z := fun j => -1 * Y j + 0 * Y j) fun _ _ => by omega, this]; omega

theorem amount_scale (dir : Direction) (Y : Nat → Int) (a : Int) : amount dir (fun j => a * Y j) = a * amount dir Y := by
  have := amount_line Y Y a 0 dir
  rw [Int.zero_mul, Int.add_zero] at this
  rw [← this]; exact amount_congr fun _ _ => by omega

/-- The coefficient of the unknown `i`. -/
def coef (dir : Direction) (i : Nat) : Int := amount dir fun j => if j = i then 1 else 0

/-- The row `sum ≤ B`. -/
def capRow (n : Nat) (dir : Direction) (B : Int) : Row := ((List.range n).map (coef dir), -B)

theorem capRow_length (n : Nat) (dir : Direction) (B : Int) : (capRow n dir B).1.length = n := (List.length_map _).trans List.length_range

theorem capRow_at {i : Nat} (hi : i < n) (B : Int) : (capRow n dir B).1.getD i 0 = coef dir i := by
  show ((List.range n).map (coef dir)).getD i 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

/-! ## The equation of a sum -/

/-- The name is in the table, as a column or as the owner of an equation. -/
def There (s : Src) (t : Tab) : Prop := s ∈ t.columns ∨ ∃ r ∈ t.eqns, r.owner = s

/-- **A pivot loses no name.** -/
theorem There.pivot {s : Src} (w : There s t) (g : Good t) {p : Eqn} (hp : p ∈ t.eqns) {q : Nat} (ha : p.entries.getD q 0 ≠ 0) : There s (t.pivot p q) := by
  have hq := column_lt g hp ha
  have enters : ∃ r ∈ (t.pivot p q).eqns, r.owner = t.columns.getD q p.owner := ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, by rw [ite_eq_left rfl]⟩
  have leaves : p.owner ∈ (t.pivot p q).columns := List.mem_of_getElem? (i := q) (List.getElem?_set_self hq)
  rcases w with w | ⟨r, hr, e⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem w
    by_cases c : q = i
    · subst c
      refine .inr (enters.imp fun _ h => ⟨h.1, h.2.trans ?_⟩)
      rw [List.getD_eq_getElem?_getD, hi]; rfl
    · exact .inl (List.mem_of_getElem? (i := i) ((List.getElem?_set_ne c).trans hi))
  · by_cases c : r.owner = p.owner
    · exact .inl (e ▸ c ▸ leaves)
    · exact .inr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [ite_eq_right c]; exact e⟩

/-- The numbers of the columns, in the shape of step M97's lemmas. -/
theorem across_eq (v : Src → Int) (h : Int) (cols : List Src) (z : List Int) : across v h cols z = view (fun k => (cols.map fun s => (fun _ => v s : Vec)).getD k zero) z 0 := by
  have : (fun c => level v h cols (c + 1)) = fun k => (cols.map fun s => (fun _ => v s : Vec)).getD k zero := funext fun c => funext fun i => by
    show (cols.map v).getD c 0 = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    cases cols[c]? <;> rfl
  show view (fun c => level v h cols (c + 1)) z 0 = _
  rw [this]

/-- **The equation that the finder adds says what the sum is**, at all numbers that satisfy the table. Each unknown has to be in the table. -/
theorem objective_at (a : At v h t) (wide : ∀ r ∈ t.eqns, r.entries.length = t.columns.length) (nodup : t.columns.Nodup) (hd : ∀ cj ∈ dir, There (.unknown cj.2) t) :
    (M41Pair.objective n t dir).entries.length = t.columns.length ∧
      t.den * amount dir (fun j => v (.unknown j)) + ((M41Pair.objective n t dir).const * h + across v h t.columns (M41Pair.objective n t dir).entries) = 0 := by
  have key : ∀ (dir : Direction) (z : Eqn) (w : Int), (∀ cj ∈ dir, There (.unknown cj.2) t) → z.entries.length = t.columns.length → t.den * w + (z.const * h + across v h t.columns z.entries) = 0 →
      let u := dir.foldl (init := z) fun z (c, j) => match t.eqns.find? (·.owner == .unknown j) with
        | some r => (⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩ : Eqn)
        | none => ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩
      u.entries.length = t.columns.length ∧ t.den * (w + amount dir fun j => v (.unknown j)) + (u.const * h + across v h t.columns u.entries) = 0 := by
    intro dir
    induction dir with
    | nil => intro z w _ hl e; exact ⟨hl, by show t.den * (w + 0) + _ = 0; rw [Int.add_zero]; exact e⟩
    | cons cj dir ih =>
      obtain ⟨c, j⟩ := cj
      intro z w hs hl e
      dsimp only
      rw [List.foldl_cons, amount_cons]
      dsimp only
      cases f : t.eqns.find? (·.owner == .unknown j) with
      | some r =>
        have hr := List.mem_of_find?_eq_some f
        have ho : r.owner = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) f)
        have e' := At.row a hr
        rw [ho] at e'
        have hl' : z.entries.length = r.entries.length := hl.trans (wide r hr).symm
        refine (fun x => ⟨x.1, by rw [← Int.add_assoc w]; exact x.2⟩) <| ih ⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩ (w + c * v (.unknown j)) (fun cj h => hs cj (.tail _ h)) (by show (z.entries.zipWith _ r.entries).length = _; rw [List.length_zipWith, ← hl', Nat.min_self, hl]) ?_
        have h8 := M87Exact.view_zip 1 1 c (fun x y => x + c * y) 0 (fun k => level v h t.columns (k + 1)) z.entries r.entries hl' fun xy _ => by rw [Int.one_mul, Int.one_mul]
        rw [Int.one_mul, Int.one_mul] at h8
        show t.den * (w + c * v (.unknown j)) + ((z.const + c * r.const) * h + view _ (z.entries.zipWith (fun x y => x + c * y) r.entries) 0) = 0
        rw [h8, Int.mul_add, Int.mul_left_comm t.den c, Int.add_mul, Int.mul_assoc c]
        have e2 := congrArg (c * ·) e'
        rw [Int.mul_add, Int.mul_add, Int.mul_zero] at e2
        show _ + (_ + (across v h t.columns z.entries + c * across v h t.columns r.entries)) = 0
        omega
      | none =>
        have hm : Src.unknown j ∈ t.columns := (hs _ (.head _)).resolve_right fun ⟨r, hr, ho⟩ => List.find?_eq_none.mp f r hr (beq_iff_eq.mpr ho)
        refine (fun x => ⟨x.1, by rw [← Int.add_assoc w]; exact x.2⟩) <| ih ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩ (w + c * v (.unknown j)) (fun cj h => hs cj (.tail _ h)) (by show (z.entries.zipWith _ t.columns).length = _; rw [List.length_zipWith, hl, Nat.min_self]) ?_
        have h8 := M87Exact.view_mark t.den c 0 (.unknown j) z.entries t.columns (fun k => (t.columns.map fun s => (fun _ => v s : Vec)).getD k zero) hl
        show t.den * (w + c * v (.unknown j)) + (z.const * h + across v h t.columns (z.entries.zipWith _ t.columns)) = 0
        rw [across_eq, h8, ← across_eq v h, view_mark_one c _ 0 _ nodup, ite_eq_left hm, Int.mul_add, Int.neg_mul, Int.mul_neg]
        omega
  have := key dir ⟨.unknown n, t.columns.map fun _ => 0, 0⟩ 0 hd (List.length_map _) (by
    show t.den * 0 + (0 * h + view _ (t.columns.map fun _ => 0) 0) = 0
    rw [M87Exact.view_zeros 0 _ _ fun x hx => by obtain ⟨_, _, e⟩ := List.mem_map.mp hx; exact e.symm]; omega)
  rw [Int.zero_add] at this
  exact this

/-! ## Between two searches -/

/-- **A corner of a round between two searches**: step M204's invariant, the sizes of step M113, every unknown is in the table, and all numbers for the unknowns satisfy it. -/
structure Seat (n : Nat) (gs : List Con) (st₀ : State) (t : Tab) : Prop where
  stand : Stand n gs st₀ t
  round : InRound n st₀.facts t
  full : ∀ j, j < n → There (.unknown j) t
  forth : ∀ Y h, At (sides n Y h st₀.facts) h t

theorem Seat.settle (told : Told n gs st₀) {fuel left : Nat} (e : (start n st₀.facts).settle fuel = (.reached u, left)) : Seat n gs st₀ u := by
  have h := M97Rounds.settle_keeps (P := fun t => Good t ∧ (∀ j, j < n → There (.unknown j) t) ∧ ∀ Y h, At (sides n Y h st₀.facts) h t)
    (fun t p q ⟨g, a, b⟩ hp nz => ⟨g.pivot hp nz, fun j hj => (a j hj).pivot g hp nz, fun Y h => (b Y h).forth g hp nz⟩) fuel
    ⟨(M187Enough.start_fine told).good, fun j hj => .inl (List.mem_map_of_mem (List.mem_range.mpr hj)), M162Clash.start_at told⟩ e
  exact ⟨.settle told e, M213Second.inRound_settle e, h.2.1, h.2.2⟩

/-- **The search for an unknown's bound** ends at such a corner again. -/
theorem Seat.bound (S : Seat n gs st₀ t) (j fuel : Nat) : M97Rounds.Ends j (Seat n gs st₀) (t.bound j fuel).1 :=
  bound_keeps (fun t _ _ (S : Seat n gs st₀ t) hp pos _ least =>
    have h := S.stand
    have g := h.fit.real.good
    have nz := Int.ne_of_gt pos
    ⟨⟨h.fit.pivot hp nz, h.low.pivot g hp pos least, fine_pivot h.fine hp nz, List.length_set.trans h.width⟩, let ⟨k, r⟩ := S.round; ⟨k + 1, r.pivot hp nz⟩,
      fun j hj => (S.full j hj).pivot g hp nz, fun Y h => (S.forth Y h).forth g hp nz⟩) fuel S

/-! ## In the search for a sum -/

/-- **A table in which the largest value of a sum is searched.** Its equation has the owner `n`. Without it the table is one of the round. -/
structure Summed (n : Nat) (gs : List Con) (st₀ : State) (dir : Direction) (t : Tab) : Prop where
  real : ∃ w, Real n gs st₀ (aim n (meaning n gs st₀) w) t
  own : ∃ r ∈ t.eqns, r.owner = .unknown n
  fit : Fit n gs st₀ (Tab.known n t)
  low : Low (Tab.known n t)
  fine : Fine (.unknown n :: all n st₀) t
  width : t.columns.length = n
  round : InRound n st₀.facts t
  full : ∀ j, j < n → There (.unknown j) t
  forth : ∀ Y h, ∃ v, At v h t ∧ ∀ s, s ≠ .unknown n → v s = sides n Y h st₀.facts s
  goal : ∀ v h, At v h t → v (.unknown n) = amount dir fun j => v (.unknown j)

/-- What is asked of a sum: unknowns of the request, each with a coefficient of 1 or -1, and at most two. The finder's sums are such (`directions_fit`). -/
structure Fits (n : Nat) (dir : Direction) : Prop where
  small : ∀ i, (coef dir i).natAbs ≤ 1
  some_ : ∃ i, i < n ∧ coef dir i ≠ 0
  within : ∀ cj ∈ dir, cj.2 < n
  weight : M95Reach.weight dir ≤ 2

theorem Summed.start (S : Seat n gs st₀ t) (F : Fits n dir) : Summed n gs st₀ dir (withSum n t dir) := by
  have f := S.stand.fit
  have g := f.real.good
  obtain ⟨w, _, _, hr⟩ := f.real.objective f.plain dir F.within
  have ho := M97Rounds.objective_owner n t dir
  have e0 : Tab.known n (withSum n t dir) = t := by
    unfold Tab.known withSum
    dsimp only
    rw [List.filter_append, List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr (f.plain r hr), List.filter_cons_of_neg (by rw [ho, bne_self_eq_false]; exact Bool.false_ne_true),
      List.filter_nil, List.append_nil]
  have full : ∀ cj ∈ dir, There (.unknown cj.2) t := fun cj h => S.full _ (F.within cj h)
  have here : ∀ {v h}, At v h t → _ := fun a => (objective_at (n := n) (dir := dir) a g.wide S.stand.fine.clean.nodup full).2
  have last : M41Pair.objective n t dir ∈ (withSum n t dir).eqns := List.mem_append_right _ (.head _)
  refine ⟨⟨w, hr⟩, ⟨_, last, ho⟩, by rw [e0]; exact f, by rw [e0]; exact S.stand.low, S.stand.sum_fine dir F.within, S.stand.width, ?_, fun j hj => ?_, fun Y h => ?_, fun v h a => ?_⟩
  · obtain ⟨k, r⟩ := S.round
    exact ⟨k, r.objective dir (fun cj h => List.mem_map_of_mem (List.mem_range.mpr (F.within cj h))) F.weight⟩
  · exact (S.full j hj).imp id fun ⟨r, hr, e⟩ => ⟨r, List.mem_append_left _ hr, e⟩
  · -- The place `n` has the value of the sum.
    let y := sides n Y h st₀.facts
    let v : Src → Int := fun s => if s = .unknown n then amount dir fun j => y (.unknown j) else y s
    have away : ∀ s, s ≠ .unknown n → v s = y s := fun s ne => ite_eq_right ne
    have cols : ∀ z, across v h t.columns z = across y h t.columns z := fun z => by
      rw [across_eq, across_eq, List.map_congr_left fun s hs => ?_]
      rw [away s fun e => (e ▸ f.real.columns s hs : Knows n gs st₀ _ (.unknown n)).place]
    refine ⟨v, fun r hr => ?_, away⟩
    show t.den * v r.owner + (r.const * h + across v h t.columns r.entries) = 0
    rw [cols]
    rcases List.mem_append.mp hr with hr | hr
    · rw [away _ (f.plain r hr)]; exact At.row (S.forth Y h) hr
    · rw [List.mem_singleton.mp hr, ho, show v (.unknown n) = _ from ite_eq_left rfl]
      exact here (S.forth Y h)
  · have a' : At v h t := fun r hr => a r (List.mem_append_left _ hr)
    have h1 := At.row a last
    rw [ho] at h1
    have h1 : t.den * v (.unknown n) + ((M41Pair.objective n t dir).const * h + across v h t.columns (M41Pair.objective n t dir).entries) = 0 := h1
    have h2 := here a'
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt g.pos) (by omega)

/-- **A step of the search keeps all of it.** -/
theorem Summed.pivot (S : Summed n gs st₀ dir t) {p : Eqn} {q : Nat} (hp : p ∈ t.eqns) (pos : 0 < p.entries.getD q 0)
    (neg : ∀ r, t.eqns.find? (·.owner == .unknown n) = some r → r.entries.getD q 0 < 0)
    (least : ∀ r ∈ t.eqns, 0 < r.entries.getD q 0 → p.const * r.entries.getD q 0 ≤ r.const * p.entries.getD q 0) : Summed n gs st₀ dir (t.pivot p q) := by
  obtain ⟨⟨w, a⟩, ⟨r, hr, ho⟩, fit, low, fine, width, round, full, forth, goal⟩ := S
  have g := fine.good
  have nz := Int.ne_of_gt pos
  have ne : p.owner ≠ .unknown n := fun e => by
    cases f : t.eqns.find? (·.owner == .unknown n) with
    | none => exact absurd (beq_iff_eq.mpr ho) (List.find?_eq_none.mp f r hr)
    | some r' =>
      have := neg r' f
      have hr' := List.mem_of_find?_eq_some f
      have ho' : r'.owner = .unknown n := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown n) f)
      have same : p.entries.getD q 0 = r'.entries.getD q 0 := congrArg (fun z : List Int => z.getD (q + 1) 0) (a.lone p hp r' hr' e ho')
      omega
  have hc : t.columns.getD q p.owner ≠ .unknown n := fun e => by
    have hq := column_lt g hp nz
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at e
    have := a.columns _ (List.getElem_mem hq)
    rw [show t.columns[q] = .unknown n from e] at this
    exact this.place
  have hp' : p ∈ (Tab.known n t).eqns := known_mem.mpr ⟨hp, ne⟩
  refine ⟨⟨w, a.pivot hp nz ne⟩, ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩, ?_, ?_, fine_pivot fine hp nz, List.length_set.trans width, let ⟨k, r⟩ := round; ⟨k + 1, r.pivot hp nz⟩,
    fun j hj => (full j hj).pivot g hp nz, fun Y h => let ⟨v, a, b⟩ := forth Y h; ⟨v, a.forth g hp nz, b⟩, fun v h a => goal v h (a.back g fine.same hp nz)⟩
  · rw [ite_eq_right fun e => ne (e.symm.trans ho)]; exact ho
  · rw [known_pivot ne hc]; exact fit.pivot hp' nz
  · rw [known_pivot ne hc]; exact low.pivot fit.real.good hp' pos fun r hr => least r (known_mem.mp hr).1

/-- **So the search ends in such a table.** -/
theorem Summed.bound (S : Summed n gs st₀ dir t) (fuel : Nat) : M97Rounds.Ends n (Summed n gs st₀ dir) (t.bound n fuel).1 :=
  bound_keeps (fun _ _ _ S hp pos neg least => S.pivot hp pos neg least) fuel S

/-- **Without the sum's equation it is a corner for the next search.** -/
theorem Summed.seat (S : Summed n gs st₀ dir t) : Seat n gs st₀ (Tab.known n t) := by
  have sub : ∀ r ∈ (Tab.known n t).eqns, r ∈ t.eqns := fun r hr => (known_mem.mp hr).1
  have f := S.fit
  refine ⟨⟨f, S.low, ⟨f.real.good, f.real.clean, f.same, fun s hs => ?_, fun r hr => ?_⟩, S.width⟩, let ⟨k, r⟩ := S.round; ⟨k, r.sub rfl rfl sub⟩, fun j hj => ?_, fun Y h => ?_⟩
  · exact (List.mem_cons.mp (S.fine.columns s hs)).resolve_left fun e => (e ▸ f.real.columns s hs : Knows n gs st₀ _ (.unknown n)).place
  · exact (List.mem_cons.mp (S.fine.owners r (sub r hr))).resolve_left (known_mem.mp hr).2
  · exact (S.full j hj).imp id fun ⟨r, hr, e⟩ => ⟨r, known_mem.mpr ⟨hr, fun e' => by have := Src.unknown.inj (e.symm.trans e'); omega⟩, e⟩
  · obtain ⟨v, a, b⟩ := S.forth Y h
    intro r hr
    have := At.row a (sub r hr)
    rw [b _ (known_mem.mp hr).2, across_eq, List.map_congr_left fun s hs => ?_, ← across_eq (sides n Y h st₀.facts) h] at this
    · exact this
    · rw [b s fun e => (e ▸ f.real.columns s hs : Knows n gs st₀ _ (.unknown n)).place]

/-! ## The largest value -/

/-- **A table for one sum**, whose value has the name `s`: an unknown itself, or the place `n`. So the bounds of both kinds are one case. -/
structure Aimed (n : Nat) (gs : List Con) (st₀ : State) (dir : Direction) (s : Src) (u : Tab) : Prop where
  real : ∃ ρ, Real n gs st₀ ρ u
  fine : Fine (.unknown n :: all n st₀) u
  width : u.columns.length = n
  low : ∀ r ∈ u.eqns, r.owner ≠ .unknown n → 0 ≤ r.const
  back : ∀ v h, At v h u → ∀ f ∈ st₀.facts, v f.1 = side (fun j => -v (.unknown j)) h f.2
  told : Told n gs st₀
  forth : ∀ Y h, ∃ v, At v h u ∧ ∀ s, s ≠ .unknown n → v s = sides n Y h st₀.facts s
  full : ∀ j, j < n → There (.unknown j) u
  there : There s u
  goal : ∀ v h, At v h u → v s = amount dir fun j => v (.unknown j)

theorem Seat.aimed (told : Told n gs st₀) (S : Seat n gs st₀ u) {j : Nat} (hj : j < n) : Aimed n gs st₀ [(1, j)] (.unknown j) u := by
  have f := S.stand.fine
  refine ⟨⟨_, S.stand.fit.real⟩, ⟨f.good, f.clean, f.same, fun s h => .tail _ (f.columns s h), fun r h => .tail _ (f.owners r h)⟩, S.stand.width, fun r hr _ => S.stand.low r hr, S.stand.fit.back,
    told, fun Y h => ⟨_, S.forth Y h, fun _ _ => rfl⟩, S.full, S.full j hj, fun v h _ => ?_⟩
  show _ = 1 * v (.unknown j) + 0
  omega

theorem Summed.aimed (told : Told n gs st₀) (S : Summed n gs st₀ dir u) : Aimed n gs st₀ dir (.unknown n) u := by
  refine ⟨S.real.imp' _ fun _ h => h, S.fine, S.width, fun r hr ne => S.low r (known_mem.mpr ⟨hr, ne⟩), fun v h a f hf => ?_, told, S.forth, S.full, .inr S.own, S.goal⟩
  exact S.fit.back v h (fun r hr => a r (known_mem.mp hr).1) f hf

/-- A row sees only the unknowns that it has a place for. -/
theorem side_congr {Y Z : Nat → Int} {r : Row} (e : ∀ j, j < r.1.length → Y j = Z j) : side Y h r = side Z h r := by
  have key : ∀ (cs : List Int) (C D : Nat → Vec), (∀ c, c < cs.length → C c 0 = D c 0) → view C cs 0 = view D cs 0 := by
    intro cs
    induction cs with
    | nil => exact fun _ _ _ => rfl
    | cons c cs ih =>
      intro C D e
      show c * C 0 0 + view _ cs 0 = c * D 0 0 + view _ cs 0
      rw [e 0 (Nat.succ_pos _), ih _ _ fun i hi => e (i + 1) (Nat.succ_lt_succ hi)]
  refine key _ _ _ fun c hc => ?_
  cases c with
  | zero => rfl
  | succ c => exact e c (Nat.lt_of_succ_lt_succ hc)

theorem sides_unknown (told : Told n gs st₀) (Y : Nat → Int) (h : Int) {j : Nat} (hj : j < n) : sides n Y h st₀.facts (.unknown j) = -Y j := by
  unfold sides
  cases e : st₀.facts.find? (·.1 == .unknown j) with
  | none => exact ite_eq_left hj
  | some x =>
    have ho : x.1 = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun y : Src × Row => y.1 == .unknown j) e)
    have h1 := told.facts x (List.mem_of_find?_eq_some e)
    rw [ho, say_unknown hj] at h1
    show side Y h x.2 = _
    rw [← Except.ok.inj h1]; exact M162Clash.side_unit Y h hj

theorem sides_low {Y : Nat → Int} (hY : ∀ j, 0 ≤ Y j) (hold : ∀ f ∈ st₀.facts, side Y h f.2 ≤ 0) (s : Src) : sides n Y h st₀.facts s ≤ 0 := by
  unfold sides
  split
  · next e => exact hold _ (List.mem_of_find?_eq_some e)
  · next j _ => split
                · exact Int.neg_nonpos_of_nonneg (hY j)
                · exact Int.le_refl 0
  · exact Int.le_refl 0

/-- **No point in fractions has `B + 1` or more for the sum.** So in whole numbers it is at most `B`. `M213Fact.Under` for one unknown. -/
def UnderSum (rows : List Row) (dir : Direction) (B : Int) : Prop := ∀ (Y : Nat → Int) (h : Int), 0 < h → (∀ k, 0 ≤ Y k) → (∀ r ∈ rows, side Y h r ≤ 0) → amount dir Y < (B + 1) * h

namespace Aimed

variable {s : Src} {B : Int}

theorem corner_below (A : Aimed n gs st₀ dir s u) {x : Src} (ne : x ≠ .unknown n) : value u x ≤ 0 := by
  unfold value
  split
  · next r e =>
    have ho : r.owner = x := beq_iff_eq.mp (List.find?_some (p := fun y : Eqn => y.owner == x) e)
    exact Int.neg_nonpos_of_nonneg (A.low r (List.mem_of_find?_eq_some e) (ho ▸ ne))
  · exact Int.le_refl 0

/-- What a limit says of all numbers that satisfy the table and have no wrong sign. -/
theorem under (A : Aimed n gs st₀ dir s u) (wd : ∀ cj ∈ dir, cj.2 < n) (H : UnderSum (st₀.facts.map (·.2)) dir B) {v : Src → Int} (a : At v u.den u) (low : ∀ x, x ≠ .unknown n → v x ≤ 0) :
    -v s < (B + 1) * u.den := by
  let Y : Nat → Int := fun j => if j < n then -v (.unknown j) else 0
  have inner : ∀ j, j < n → v (.unknown j) ≤ 0 := fun j hj => low _ fun e => by have := Src.unknown.inj e; omega
  have same : amount dir Y = -v s := by
    rw [A.goal v _ a, ← amount_neg]
    exact amount_congr fun cj m => ite_eq_left (wd cj m)
  rw [← same]
  refine H Y u.den A.fine.good.pos (fun k => ?_) fun r hr => ?_
  · show 0 ≤ if k < n then -v (.unknown k) else 0
    split
    · next hk => have := inner k hk; omega
    · exact Int.le_refl 0
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    refine Int.le_trans (Int.le_of_eq ?_) (low f.1 fun e => (meaning_eq (e ▸ A.told.facts f hf) : Knows n gs st₀ _ (.unknown n)).place)
    rw [A.back v _ a f hf]
    exact side_congr fun j hj => ite_eq_left (A.told.even.facts f hf ▸ hj)

/-- **The largest value is below `B + 1`**, where a limit holds. -/
theorem bounded (A : Aimed n gs st₀ dir s u) (wd : ∀ cj ∈ dir, cj.2 < n) (H : UnderSum (st₀.facts.map (·.2)) dir B) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = s) : r.const < (B + 1) * u.den := by
  have := A.under wd H (corner_at A.fine.clean A.fine.same) fun _ ne => A.corner_below ne
  rwa [← ho, value_owner A.fine.same hr, Int.neg_neg] at this

/-- **It is the largest value**: where no entry of the equation is below 0, no point has more. -/
theorem most (A : Aimed n gs st₀ dir s u) (wd : ∀ cj ∈ dir, cj.2 < n) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = s) (up : ∀ x ∈ r.entries, 0 ≤ x) {Y : Nat → Int} {h : Int} (hY : ∀ j, 0 ≤ Y j)
    (hold : ∀ f ∈ st₀.facts, side Y h f.2 ≤ 0) : amount dir Y * u.den ≤ r.const * h := by
  obtain ⟨v, a, b⟩ := A.forth Y h
  obtain ⟨ρ, real⟩ := A.real
  have e := At.row a hr
  have val : v s = -amount dir Y := by
    rw [A.goal v h a, ← amount_neg]
    refine amount_congr fun cj m => ?_
    rw [b _ fun e => by have := Src.unknown.inj e; have := wd cj m; omega, sides_unknown A.told Y h (wd cj m)]
  have low : across v h u.columns r.entries ≤ 0 := by
    refine M162Clash.view_below 0 _ _ up fun c => ?_
    cases e : u.columns[c]? with
    | none => rw [level_out e]; exact Int.le_refl 0
    | some x =>
      rw [level_at e, b x fun e' => (e' ▸ real.columns x (List.mem_of_getElem? e) : Knows n gs st₀ ρ (.unknown n)).place]
      exact sides_low hY hold x
  rw [ho, val, Int.mul_neg, Int.mul_comm u.den] at e
  omega

/-- **Where a limit holds the search doesn't find that the sum grows for ever.** -/
theorem unbounded (A : Aimed n gs st₀ dir s u) (wd : ∀ cj ∈ dir, cj.2 < n) (H : UnderSum (st₀.facts.map (·.2)) dir B) {j : Nat} (hs : s = .unknown j) {fuel k : Nat} (e : t.bound j fuel = (.unbounded u, k)) : False := by
  subst hs
  -- A direction in which no name gets a wrong sign and the sum grows leaves every limit.
  have ray : ∀ w : Src → Int, At w 0 u → (∀ x, x ≠ .unknown n → w x ≤ 0) → ¬ w (.unknown j) < 0 := fun w a low grow => by
    have b := corner_at A.fine.clean A.fine.same
    let T : Int := ((B + 1) * u.den).natAbs + (value u (.unknown j)).natAbs
    have pos : 0 ≤ T := by show (0 : Int) ≤ ((B + 1) * u.den).natAbs + (value u (.unknown j)).natAbs; omega
    have := A.under wd H (v := fun x => value u x + T * w x) (fun r hr => by
        have h1 := At.row a hr
        have h2 := At.row b hr
        show u.den * (value u r.owner + T * w r.owner) + (r.const * u.den + across _ u.den u.columns r.entries) = 0
        rw [across_add, Int.mul_add, Int.mul_left_comm u.den]
        have h3 := congrArg (T * ·) h1
        rw [Int.mul_zero, Int.mul_zero, Int.zero_add, Int.mul_add] at h3
        omega)
      fun x ne => by
        have h1 := Int.mul_nonneg pos (Int.neg_nonneg_of_nonpos (low x ne)); rw [Int.mul_neg] at h1
        have := A.corner_below ne
        show value u x + T * w x ≤ 0
        omega
    have h1 := Int.mul_le_mul_of_nonneg_left (show w (.unknown j) ≤ -1 by omega) pos
    have this : -(value u (.unknown j) + T * w (.unknown j)) < (B + 1) * u.den := this
    have hT : T = ((B + 1) * u.den).natAbs + (value u (.unknown j)).natAbs := rfl
    omega
  rcases M213Fact.ends_shape j fuel e with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
  · rcases A.there with hm | ⟨r, hr, ho⟩
    · unfold grows at h1; rw [h2] at h1
      exact absurd (beq_self_eq_true _) (Bool.eq_false_iff.mp (List.findIdx?_eq_none_iff.mp h1 _ hm))
    · exact List.find?_eq_none.mp h2 r hr (beq_iff_eq.mpr ho)
  · have at_ : ∃ s, u.columns[q]? = some s ∧ along u q (.unknown j) < 0 := by
      unfold grows at h1
      split at h1
      · next r e =>
        have hr := List.mem_of_find?_eq_some e
        have ho : r.owner = .unknown j := beq_iff_eq.mp (List.find?_some (p := fun x : Eqn => x.owner == .unknown j) e)
        have neg : r.entries.getD q 0 < 0 := of_decide_eq_true (M57Bits.enters_ok h1)
        have hq := column_lt A.fine.good hr (Int.ne_of_lt neg)
        exact ⟨_, List.getElem?_eq_getElem hq, by rw [← ho, along_owner A.fine hr]; exact neg⟩
      · have h := M204Bound.findIdx_at h1
        exact ⟨_, h, by rw [along_column A.fine h, ite_eq_left rfl]; have := A.fine.good.pos; omega⟩
    obtain ⟨s, hs, grow⟩ := at_
    refine ray _ (along_at A.fine hs) (fun x _ => ?_) grow
    unfold along
    split
    · next r e => exact stops_none h2 r (List.mem_of_find?_eq_some e)
    · have := A.fine.good.pos
      split <;> omega

/-! ### The new fact -/

/-- **The row that the bound gives**: the sum itself, and its largest value rounded down. -/
structure Exact (n : Nat) (dir : Direction) (top : Int) (row : Row) : Prop where
  wide : row.1.length = n
  coefs : ∀ i, i < n → row.1.getD i 0 = coef dir i
  const : row.2 = -top

/-- What is asked of the divisor: the common factor of the sum's row. -/
def Reduces (n : Nat) (dir : Direction) (D : Row → Nat) : Prop := ∀ (sum : Row) (k : Nat), 0 < k → sum.1.length = n → (∀ i, i < n → sum.1.getD i 0 = k * coef dir i) → D sum = k

/-- **The sum and its division are always made, and the new row is the sum with its largest value, rounded down.** `st` is the state by now. -/
theorem exact (A : Aimed n gs st₀ dir s u) (F : Fits n dir) (told : Told n gs st) (long : Longer st₀ st) {D : Row → Nat} (hD : Reduces n dir D) {r : Eqn} (hr : r ∈ u.eqns)
    (ho : r.owner = s) (up : ∀ x ∈ r.entries, 0 ≤ x) : ∃ ls x row, fact n gs st.lines (lowest (u.parts r)) D = some (ls, x, row) ∧ Exact n dir (r.const / u.den) row := by
  obtain ⟨ρ, real₀⟩ := A.real
  have real := real₀.longer long
  have good := A.fine.good
  have low : ∀ p ∈ lowest (u.parts r), 0 ≤ p.1 ∧ Knows n gs st ρ p.2 := fun p hp => by
    obtain ⟨q, hq, e⟩ := lowest_names _ p hp
    refine ⟨M187Enough.lowest_nonneg (fun p hp => up _ (List.of_mem_zip (List.mem_filter.mp hp).1).1) p hp, e ▸ real.columns _ (List.of_mem_zip (List.mem_filter.mp hq).1).2⟩
  obtain ⟨row, h⟩ := M187Enough.total_ok (n := n) fun p hp => (⟨(low p hp).1, (low p hp).2.imp fun _ h => h.1⟩ : 0 ≤ p.1 ∧ ∃ r, say n gs st.lines p.2 = .ok r)
  obtain ⟨ls, x, sum, h1, h2, h3⟩ := summed_some h fun p hp => (low p hp).2.imp fun _ h => h.1
  have wide : sum.1.length = n := h3.elim (fun h => M80Support.total_wide (fun _ _ => say_even told.even) h) fun ⟨s, _, h⟩ => say_even told.even h
  obtain ⟨g, hg, h4⟩ := lowest_combine (u.parts r)
  have raw : ∀ i, (g : Int) * vec sum i = -(u.den * ρ s i) - r.const * e0 i := fun i => by
    rw [sum_vec told (ρ := ρ) (fun p hp r' e' => by obtain ⟨_, a, b⟩ := (low p hp).2; rw [a] at e'; cases e'; exact b) h3 i, h4, real.says.parts good.wide hr i, ho]
  -- The name `s` stands for the sum, place by place.
  have unk : ∀ j, j < n → ρ (.unknown j) = vec (unit n j (-1), 0) := fun j hj => by
    have k : Knows n gs st₀ ρ (.unknown j) := (A.full j hj).elim (fun h => real₀.columns _ h) fun ⟨r, hr, e⟩ =>
      e ▸ (real₀.owners r hr).resolve_left fun e' => by have := Src.unknown.inj (e.symm.trans e'); omega
    obtain ⟨r, a, b⟩ := k
    rw [say_unknown hj] at a; cases a; exact b.symm
  have stands : ∀ i, ρ s i = amount dir fun j => ρ (.unknown j) i := fun i =>
    A.goal (fun x => ρ x i) (e0 i) fun r hr => by
      have := real₀.says r hr i
      show u.den * ρ r.owner i + (r.const * e0 i + across _ _ _ _) = 0
      rw [across_eq, show (fun k => (u.columns.map fun s => (fun _ => ρ s i : Vec)).getD k zero) = fun k _ => (u.columns.map ρ).getD k zero i from funext fun k => funext fun _ => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]; cases u.columns[k]? <;> rfl]
      have same : ∀ (zs : List Int) (C : Nat → Vec), view (fun k _ => C k i) zs 0 = view C zs i := fun zs => by
        induction zs with
        | nil => exact fun _ => rfl
        | cons z zs ih => exact fun C => congrArg (z * C 0 i + ·) (ih fun k => C (k + 1))
      rw [same]; exact this
  have at0 : ρ s 0 = 0 := by
    rw [stands, amount_congr (Z := fun _ => 0 * 0) fun cj m => by rw [unk _ (F.within cj m)]; rfl, amount_scale, Int.zero_mul]
  have atS : ∀ i, i < n → ρ s (i + 1) = -coef dir i := fun i hi => by
    rw [stands]
    unfold coef
    rw [← amount_neg]
    refine amount_congr fun cj m => ?_
    rw [unk _ (F.within cj m), unit_vec]
    by_cases e : cj.2 = i
    · rw [ite_eq_left ⟨congrArg (· + 1) e.symm, F.within cj m⟩, ite_eq_left e]
    · rw [ite_eq_right fun h => e (Nat.succ.inj h.1).symm, ite_eq_right e]; rfl
  have hg : (0 : Int) < g := Int.ofNat_lt.mpr hg
  have c0 : (g : Int) * sum.2 = -r.const := by
    have := raw 0
    rw [at0, show e0 0 = 1 from rfl, Int.mul_zero, Int.mul_one] at this
    have this : (g : Int) * sum.2 = -0 - r.const := this
    omega
  have cS : ∀ i, i < n → (g : Int) * sum.1.getD i 0 = u.den * coef dir i := fun i hi => by
    have := raw (i + 1)
    rw [atS i hi, show e0 (i + 1) = 0 from rfl, Int.mul_zero, Int.sub_zero, Int.mul_neg, Int.neg_neg] at this
    exact this
  -- One coefficient is 1 or -1, so that the numbers of the row have the factor `k` and no other.
  obtain ⟨k, hk, den⟩ : ∃ k : Nat, 0 < k ∧ u.den = g * k := by
    obtain ⟨i, hi, ne⟩ := F.some_
    have one := F.small i
    have e := cS i hi
    have pos := good.pos
    refine ⟨(sum.1.getD i 0).natAbs, Int.natAbs_pos.mpr fun z => ?_, ?_⟩
    · rw [z, Int.mul_zero] at e
      exact (Int.mul_ne_zero (Int.ne_of_gt pos) ne) e.symm
    · rcases (show coef dir i = 1 ∨ coef dir i = -1 by omega) with c | c
      · rw [c, Int.mul_one] at e
        have : 0 < sum.1.getD i 0 := Int.not_le.mp fun z => by have := Int.mul_nonneg (Int.le_of_lt hg) (Int.neg_nonneg_of_nonpos z); rw [Int.mul_neg] at this; omega
        rw [Int.natAbs_of_nonneg (Int.le_of_lt this), e]
      · rw [c, Int.mul_neg, Int.mul_one] at e
        have : sum.1.getD i 0 < 0 := Int.not_le.mp fun z => by have := Int.mul_nonneg (Int.le_of_lt hg) z; omega
        rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt this), Int.mul_neg, e, Int.neg_neg]
  have hk' : (0 : Int) < k := Int.ofNat_lt.mpr hk
  have coefs : ∀ i, i < n → sum.1.getD i 0 = k * coef dir i := fun i hi =>
    Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hg) (by rw [cS i hi, den, Int.mul_assoc])
  have top : r.const / u.den = -sum.2 / k := by
    rw [den, show r.const = g * -sum.2 by rw [Int.mul_neg, c0, Int.neg_neg], Int.mul_ediv_mul_of_pos _ _ hg]
  have hdiv : D sum = k := hD sum k hk wide coefs
  have exact : Exact n dir (r.const / u.den) (divide k sum) := by
    refine ⟨(List.length_map ..).trans wide, fun i hi => ?_, by rw [top]; rfl⟩
    show (sum.1.map (· / (k : Int))).getD i 0 = _
    rw [getD_map (· / (k : Int)) (Int.zero_ediv _), coefs i hi, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hk')]
  unfold fact
  rw [h1]
  show ∃ ls' s' row, (if D sum ≤ 1 then _ else _) = _ ∧ _
  rw [hdiv]
  by_cases one : k ≤ 1
  · rw [ite_eq_left one]
    obtain rfl : k = 1 := by omega
    refine ⟨_, _, _, rfl, wide, fun i hi => ?_, ?_⟩
    · rw [coefs i hi]; exact Int.one_mul _
    · rw [top]; show _ = -(-sum.2 / 1); rw [Int.ediv_one, Int.neg_neg]
  · rw [ite_eq_right one]
    have hp : push n gs ls (.div k x) = some (ls ++ [⟨.div k x, divide k sum⟩], .line ls.length, divide k sum) := by
      unfold push
      have : derive n (M23Round.find n gs ls ls.length) (.div k x) = .ok (divide k sum) := by
        show (if k = 0 then _ else _) = _
        rw [ite_eq_right (by omega), show M23Round.find n gs ls ls.length x = .ok sum from h2]
        dsimp only
        rw [firstLeft_free fun c hc => ?_]
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
        have e : sum.1.getD i 0 = c := (List.getD_eq_getElem?_getD ..).trans (congrArg (Option.getD · 0) hi)
        rw [← e, coefs i (wide ▸ (List.getElem?_eq_some_iff.mp hi).1)]
        exact Int.mul_emod_right _ _
      rw [this]
    exact ⟨_, _, _, hp, exact⟩

end Aimed

/-- **Such a row has every limit that holds for the sum.** -/
theorem Exact.capped {B top : Int} {row : Row} (E : Aimed.Exact n dir top row) (h : top ≤ B) : implied (capRow n dir B) row = true := by
  refine (implied_iff ((capRow_length ..).trans E.wide.symm)).mpr fun o => ?_
  cases o with
  | none => show -B ≤ row.2; rw [E.const]; omega
  | some i =>
    show (capRow n dir B).1.getD i 0 ≤ row.1.getD i 0
    by_cases hi : i < n
    · rw [capRow_at hi, E.coefs i hi]; exact Int.le_refl _
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [capRow_length]; omega), List.getElem?_eq_none (by rw [E.wide]; omega)]; exact Int.le_refl 0

/-- **A sum that gives no new fact**, with its reason: a point, or a direction where `h` is 0, at which the sum grows for ever, or reaches the limit that the row of a fact sets for it. -/
def Spared (n : Nat) (rows : List Row) (dir : Direction) : Prop := ∃ (Y : Nat → Int) (h : Int), (∀ j, 0 ≤ Y j) ∧ (∀ r ∈ rows, side Y h r ≤ 0) ∧
  ((h = 0 ∧ 0 < amount dir Y) ∨ (0 < h ∧ ∃ r ∈ rows, (∀ i, i < n → coef dir i ≤ r.1.getD i 0) ∧ -r.2 * h ≤ amount dir Y))

/-- **So its new row follows from a fact that the round began with.** -/
theorem Aimed.spared {s : Src} (A : Aimed n gs st₀ dir s u) (wd : ∀ cj ∈ dir, cj.2 < n) (S : Spared n (st₀.facts.map (·.2)) dir) {r : Eqn} (hr : r ∈ u.eqns) (ho : r.owner = s)
    (up : ∀ x ∈ r.entries, 0 ≤ x) : ∃ f ∈ st₀.facts, ∀ row, Aimed.Exact n dir (r.const / u.den) row → implied row f.2 = true := by
  obtain ⟨Y, h, hY, hold, S⟩ := S
  have most := A.most wd hr ho up hY fun f hf => hold _ (List.mem_map_of_mem hf)
  have pos := A.fine.good.pos
  rcases S with ⟨rfl, grow⟩ | ⟨hh, _, hm, le, reach⟩
  · have := Int.mul_pos grow pos
    rw [Int.mul_zero] at most
    exact absurd most (by omega)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    refine ⟨f, hf, fun row E => ?_⟩
    have wide := A.told.even.facts f hf
    refine (implied_iff (E.wide.trans wide.symm)).mpr fun o => ?_
    cases o with
    | none =>
      show row.2 ≤ f.2.2
      rw [E.const]
      have h1 : -f.2.2 * u.den * h ≤ r.const * h := by
        have := Int.mul_le_mul_of_nonneg_right reach (Int.le_of_lt pos)
        rw [Int.mul_right_comm] at this
        exact Int.le_trans this most
      have := (Int.le_ediv_iff_mul_le pos).mpr (Int.le_of_mul_le_mul_right h1 hh)
      omega
    | some i =>
      show row.1.getD i 0 ≤ f.2.1.getD i 0
      by_cases hi : i < n
      · rw [E.coefs i hi]; exact le i hi
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [E.wide]; omega), List.getElem?_eq_none (by rw [wide]; omega)]; exact Int.le_refl 0

end Cleap.Bridge.M222Sum
