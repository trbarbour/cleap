import Cleap.Bridge.M198Gaps
import Cleap.Bridge.M202Front

/-!
# Cleap.Bridge.M211Each: each alternative by itself, with what its names have in front, and what that says of a changed input (step M211)

doc/TASK-LEAN-AFTER-1570.md M211; doc/reports/REPORT-M211.md. Step M202's `front` moves the unknowns, guards and choices of a name in front of the query if the query needs the name. It asks that of the whole query, and says no wherever a choice follows.

* `each` writes the alternatives of a query out first (`M178Ways.ways`) and moves in each one what that one needs. **`ways_each`: its alternatives are those of the query, in their order, each one moved.** So alternative `w` of a reply is the one that the text shows, and one alternative may be read where another isn't.
* `works_front`: an input's number has a result after the move exactly where it has one before. This holds for every number of the input, since step M202's theorem holds for every environment.
* **`parts_each`: what is said about a change of an input for the moved query holds of the query as it was written**, alternative by alternative: what is excluded, and the number that is enough. `again`: asked with that number, the query as it was written has a result. `again_for`: and the requested value, if there is one.

`#logic_neg_find` reads a query so where it can't read it as it was written (`NegFind.front`, `M198Seek.request?`; step M211A).
-/

namespace Cleap.Bridge.M211Each

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.M33First (Yes)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M167Repair (Works Found)
open Cleap.Bridge.M178Ways (ways count count_eq)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.M188Fixed (pin WorksFor works_pin)
open Cleap.Bridge.M198Gaps
open Cleap.Bridge.M202Front (front front_iff count_front Same)

/-! ## The alternatives, each moved -/

/-- One query with these alternatives. -/
def gather {Γ : Ctx} {a : Ty} (b : Tm Γ a) : List (Tm Γ a) → Tm Γ a
  | [] => b
  | c :: cs => .choice b (gather c cs)

/-- **The query with its alternatives written out, and in each one the unknowns, guards and choices of the names that it needs in front.** -/
def each {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Tm Γ a := match (ways e).map front with
  | [] => e
  | b :: bs => gather b bs

theorem count_pos {Γ : Ctx} {a : Ty} (e : Tm Γ a) : 0 < count e := by
  fun_induction count e with
  | case1 _ _ l r h1 _ => exact Nat.add_pos_left h1 _
  | case2 _ _ _ _ ih => exact ih
  | case3 _ _ _ _ _ h1 h2 => exact Nat.mul_pos h1 h2
  | case4 => exact Nat.one_pos

theorem ways_ne {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ways e ≠ [] := fun h => absurd (count_pos e) (by rw [← count_eq, h]; exact Nat.lt_irrefl 0)

/-- A query with one alternative is that alternative. -/
theorem ways_one {Γ : Ctx} {a : Ty} (e : Tm Γ a) : count e = 1 → ways e = [e] := by
  fun_induction ways e with
  | case1 _ _ l r =>
    intro h
    have two : 1 + 1 ≤ count l + count r := Nat.add_le_add (count_pos l) (count_pos r)
    exact absurd (Nat.le_trans two (Nat.le_of_eq h)) (by decide)
  | case2 _ _ c e ih => intro h; rw [ih h]; rfl
  | case3 _ _ _ e body h2 h1 =>
    intro h
    change count e * count body = 1 at h
    have h3 : count e = 1 := Nat.eq_one_of_mul_eq_one_right h
    have h4 : count body = 1 := Nat.eq_one_of_mul_eq_one_left h
    rw [h1 h3, h2 h4]; rfl
  | case4 => exact fun _ => rfl

/-- An alternative has no choice left. -/
theorem count_way {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ b ∈ ways e, count b = 1 := by
  fun_induction ways e with
  | case1 _ _ l r h1 h2 => exact fun b hb => (List.mem_append.mp hb).elim (h1 b) (h2 b)
  | case2 _ _ c e ih => rintro _ hb; obtain ⟨b, h, rfl⟩ := List.mem_map.mp hb; exact ih b h
  | case3 _ _ _ e body h2 h1 =>
    rintro _ hb
    obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨b, h, rfl⟩ := List.mem_map.mp hb
    change count c * count b = 1
    rw [h1 c hc, h2 b h]
  | case4 _ _ e h1 h2 h3 => rintro _ hb; cases List.mem_singleton.mp hb; cases e <;> first | rfl | exact (h1 _ _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h3 _ _ _ rfl).elim

theorem ways_gather {Γ : Ctx} {a : Ty} : ∀ (bs : List (Tm Γ a)) (b : Tm Γ a), (∀ c ∈ b :: bs, count c = 1) → ways (gather b bs) = b :: bs
  | [], b, h => ways_one b (h b (.head _))
  | c :: cs, b, h => by
    show ways b ++ ways (gather c cs) = _
    rw [ways_one b (h b (.head _)), ways_gather cs c fun d hd => h d (.tail _ hd)]; rfl

/-- **The same alternatives in the same order, each one moved.** -/
theorem ways_each {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ways (each e) = (ways e).map front := by
  have h1 : ∀ c ∈ (ways e).map front, count c = 1 := fun c hc => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    rw [count_front, count_way e b hb]
  have h2 : (ways e).map front ≠ [] := fun h => ways_ne e (List.map_eq_nil_iff.mp h)
  unfold each
  generalize (ways e).map front = bs at h1 h2 ⊢
  cases bs with
  | nil => exact absurd rfl h2
  | cons b bs => exact ways_gather bs b h1

/-- **The same total results**, for every environment. -/
theorem same_each {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Same ρ e (each e) := fun v hv => by
  rw [M178Ways.derives_iff (each e), M178Ways.derives_iff e, ways_each]
  constructor
  · rintro ⟨_, hb, h⟩
    obtain ⟨b, h', rfl⟩ := List.mem_map.mp hb
    exact ⟨b, h', (front_iff b hv).mp h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨front b, List.mem_map.mpr ⟨b, hb, rfl⟩, (front_iff b hv).mpr h⟩

/-! ## A changed input -/

section Meaning

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side}

/-- **A number of the input has a result after the move exactly where it has one before.** -/
theorem works_front {m : Nat} : Works ρ (front e) i side m ↔ Works ρ e i side m :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun hv => front_iff e hv

theorem holds_congr {t : Nat} {P Q : Nat → Prop} (h : ∀ m, P m ↔ Q m) : ∀ {l : Low}, l.Holds side t P → l.Holds side t Q
  | .unknown, _ => trivial
  | .before _, hl => ⟨hl.1, hl.2.1, fun m hm => hl.2.2 m ((h m).mpr hm)⟩
  | .all, hl => fun m hm => hl m ((h m).mpr hm)

/-- **What the parts say of the moved query, they say of the query as it was written**, of each of its alternatives. -/
theorem parts_each {s : Parts} (h : s.Means ρ (each e) i side) : s.Means ρ e i side := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [ways_each] at h1 h2
  refine ⟨by rw [h1, List.length_map], fun w b l hb hl => ?_, fun n w hn => ?_⟩
  · exact holds_congr (fun _ => works_front) (h2 w (front b) l (by rw [List.getElem?_map, hb]; rfl) hl)
  · obtain ⟨h0, c, hc, hw⟩ := h3 n w hn
    rw [ways_each, List.getElem?_map] at hc
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨h0, b, hb, works_front.mp hw⟩

/-- **From the reading of the request**, and evidence for the moved query, to the query as it was written. -/
theorem each_reading {input : NegTable.Inp Γ} {ask : M33First.Ask .nat} {v : Option Nat} (h : NegFind.Reading input ask ns v) {fs : List (Option Found)} {plan : Option Plan} {s : Parts}
    (hs : parts? ns (each e) i side fs plan = .ok s) : s.Means (NegTable.Inp.env input) e i side := parts_each (parts_reading h hs)

/-- **Asked again with the number that is enough, the query as it was written has a result**, whatever is still open. -/
theorem again {s : Parts} (h : s.Means ρ e i side) {n w : Nat} (hp : s.plan = some (n, w)) : Yes (put ρ i n) e .any := (enough_works h hp).2.2

/-- **And the requested value**, where one was asked for. -/
theorem again_for {m : Nat} {s : Parts} (h : s.Means ρ (pin m e) i side) {n w : Nat} (hp : s.plan = some (n, w)) : Yes (put ρ i n) e (.value (.ofNat m) (Total.ofNat m)) :=
  (works_pin.mp (enough_works h hp).2).2

end Meaning

end Cleap.Bridge.M211Each
