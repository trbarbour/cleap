import Cleap.Tests.REP43Witness
import Cleap.Bridge.REP43Toss

/-!
# Cleap.Tests.REP43Three: clients that choose their next question, for three shared fields (step REP43)

doc/TASK-LEAN-AFTER-692.md; results in doc/reports/REPORT-REP43.md.

* **`eighteen_iff`**: 18 fixed orders decide every client, where step REP32 needed 23. The difference is four orders that
  ask for all fields that are left, two or three: each does the work of two or three others.
* **`decides_iff`**: which families of the 38 orders decide every client: those that are `enough`.
* **`least`**, `least_met`: a deciding family of clients that choose has 18 members too, or more.
* **`usual_paths`** and **`swap`**: in every deciding family each client that chooses can be replaced by one fixed order,
  its path under the usual answers. So choosing by an answer saves nothing.
* `tossed`: outside of the class, one client with a choice of its own is worth two orders.
* `four_decide`: for four fields 57 orders are enough.
* `hidden`: the control. A client that asks one of two questions, by an answer that never varies, misses what the other
  one shows.
-/

namespace Cleap.Tests.REP43Three

open KicsLean
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Adaptive
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss Fields)
open Cleap.Tests.REP29Three hiding Order

/-- 38 orders: the 26 of step REP29, and 12 that ask for every field with two or more after the result. -/
example : (allOrders Fields).length = 38 ∧ (allOrders Fields).Nodup ∧ (∀ o ∈ orders Fields, o ∈ allOrders Fields) ∧
    groups.length = 29 := by decide +kernel

/-! ## Meeting every group is enough -/

/-- The family has a member in each group. -/
def Meets (F : List Order) : Prop := ∀ K ∈ groups, ∃ o ∈ F, o ∈ K

theorem enough_of_meets {F : List Order} (h : Meets F) : enough F = true := by
  -- Each thing that `enough` asks for is given by any member of one group.
  have k₀ : ∀ g ∈ parts (Leaf.all Fields), [(g, [])] ∈ groups := by decide +kernel
  have k₁ : ∀ o ∈ orders Fields, ∀ m ∈ rest o.1, ∃ K ∈ groups, ∀ s ∈ K, s.1 = o.1 ∧ without m s.2 = without m o.2 := by
    decide +kernel
  have k₂ : ∀ o ∈ orders Fields, ∀ m ∈ rest o.1, m ∉ o.2 ∨ ∃ K ∈ groups, ∀ s ∈ K, s.1 = o.1 ∧ m ∈ s.2 := by
    decide +kernel
  have any : ∀ {p : Order → Prop} [DecidablePred p] {K : List Order}, K ∈ groups → (∀ s ∈ K, p s) →
      (F.any fun s => decide (p s)) = true := fun hK hp =>
    let ⟨o, ho, hoK⟩ := h _ hK
    List.any_eq_true.mpr ⟨o, ho, decide_eq_true (hp o hoK)⟩
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun g hg => ?_, List.all_eq_true.mpr fun o ho =>
    List.all_eq_true.mpr fun m hm => Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨o, ho, hK⟩ := h _ (k₀ g hg)
    cases List.mem_singleton.mp hK
    exact decide_eq_true ho
  · obtain ⟨K, hK, hs⟩ := k₁ o ho m hm
    obtain ⟨s, hsF, hsK⟩ := h K hK
    exact List.any_eq_true.mpr ⟨s, hsF, Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (hs s hsK).1, decide_eq_true (hs s hsK).2⟩⟩
  · rcases k₂ o ho m hm with hn | ⟨K, hK, hs⟩
    · rw [decide_eq_false hn]; rfl
    · obtain ⟨s, hsF, hsK⟩ := h K hK
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨s, hsF, Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (hs s hsK).1, decide_eq_true (hs s hsK).2⟩⟩))

/-! ## 18 orders -/

/-- **18 orders**: each set of fields and then the result, and ten that ask for more. Four of these ten ask for all
fields that are left, two or three. -/
def eighteen : List Order :=
  [([], []), ([x₁], []), ([x₂], []), ([x₃], []), ([x₁, x₂], []), ([x₁, x₃], []), ([x₂, x₃], []), ([x₁, x₂, x₃], []),
    ([], [x₃, x₂, x₁]), ([], [x₁, x₂]), ([], [x₁, x₃]), ([], [x₂, x₃]),
    ([x₁], [x₂, x₃]), ([x₂], [x₁, x₃]), ([x₃], [x₁, x₂]),
    ([x₁, x₂], [x₃]), ([x₁, x₃], [x₂]), ([x₂, x₃], [x₁])]

theorem eighteen_enough : enough eighteen = true := by decide +kernel

/-- Pieces that are the same for every client agree in every order. -/
theorem order_same {d : Tm [] Fields} {e e' : Piece}
    (h : ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) :
    ∀ o : Order, SameOn d e e' (order o.1 o.2)
  | ([], t) => client_iff.mp (h (client res (t.map field)))
  | (l :: g, t) => client_iff.mp (h (client (.fst l) (order g t)))

/-- **18 fixed orders decide every client** that shares the result of a piece beside three fields. -/
theorem eighteen_iff {d : Tm [] Fields} {e e' : Piece} : (∀ o ∈ eighteen, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  exact ⟨enough_client eighteen_enough, fun h o _ => order_same h o⟩

/-- The number of questions in an order. -/
def questions (o : Order) : Nat := (order o.1 o.2).length

/-- **Clients and their cost, counted apart.** Both families have clients with four questions, and none with more. The
18 ask 57 questions together, and the 23 ask 68. -/
example : eighteen.length = 18 ∧ (eighteen.map questions).max? = some 4 ∧ (eighteen.map questions).sum = 57 ∧
    needed_orders.length = 23 ∧ (needed_orders.map questions).max? = some 4 ∧
    (needed_orders.map questions).sum = 68 := by decide +kernel

/-- **One for three**: the result and then all three fields, instead of three orders with two fields. Without it the
other 17 aren't enough, and two of the three don't make up for it. -/
example : enough (eighteen.erase ([], [x₃, x₂, x₁])) = false ∧
    enough (([], [x₃, x₂]) :: ([], [x₃, x₁]) :: ([], [x₂, x₁]) :: eighteen.erase ([], [x₃, x₂, x₁])) = true ∧
    enough (([], [x₃, x₂]) :: ([], [x₂, x₁]) :: eighteen.erase ([], [x₃, x₂, x₁])) = false := by decide +kernel

/-! ## Clients that choose -/

/-- A client that chooses among the four bits. The type limits it to `n` questions, each asked once. -/
abbrev Client : Type := (n : Nat) × Chooser Fields n

/-- The client doesn't tell the two pieces apart. -/
abbrev Client.Same (p : Client) (d : Tm [] Fields) (e e' : Piece) : Prop := SameBy d e e' p.2

def fieldOf : Leaf All → Option (Leaf Fields)
  | .fst l => some l
  | .snd _ => none

/-- The order that asks for the bits `q`, with the fields before the result as the environment has them. If `q` doesn't
have the result, it is asked for at the end. -/
def orderOf (q : List (Leaf All)) : Order :=
  ((Leaf.all Fields).filter fun l => decide (field l ∈ q.takeWhile fun m => !decide (m = res)),
    (q.dropWhile fun m => !decide (m = res)).filterMap fieldOf)

theorem takeWhile_order (t : List (Leaf Fields)) : ∀ g : List (Leaf Fields),
    ((order g t).takeWhile fun m => !decide (m = res)) = g.map field ∧
      ((order g t).dropWhile fun m => !decide (m = res)) = res :: t.map field
  | [] => ⟨rfl, rfl⟩
  | l :: g => by
    have ih := takeWhile_order t g
    have hn : (!decide (field l = (res : Leaf All))) = true := by rw [decide_eq_false fun h => nomatch h]; rfl
    constructor
    · show ((field l :: order g t).takeWhile _) = _
      rw [List.takeWhile_cons, hn, ite_eq_left rfl, ih.1]
      rfl
    · show ((field l :: order g t).dropWhile _) = _
      rw [List.dropWhile_cons, hn, ite_eq_left rfl, ih.2]

theorem fields_of (t : List (Leaf Fields)) : ((res :: t.map field : List (Leaf All)).filterMap fieldOf) = t := by
  show (t.map field).filterMap fieldOf = t
  induction t with
  | nil => rfl
  | cons l t ih => exact congrArg (l :: ·) ih

theorem orderOf_order (g t : List (Leaf Fields)) :
    orderOf (order g t) = ((Leaf.all Fields).filter fun l => decide (l ∈ g), t) := by
  obtain ⟨h₁, h₂⟩ := takeWhile_order t g
  unfold orderOf
  rw [h₁, h₂, fields_of]
  refine congrArg (·, t) (List.filter_congr fun l _ => decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨m, hm, e⟩ := List.mem_map.mp h
    cases e
    exact hm
  · exact List.mem_map.mpr ⟨l, h, rfl⟩

theorem orderOf_mem {g t : List (Leaf Fields)} (h : (g ++ t).Nodup) :
    orderOf (order g t) ∈ allOrders Fields := by
  obtain ⟨_, ht, hd⟩ := List.nodup_append.mp h
  rw [orderOf_order]
  have hr : ∀ l ∈ t, l ∈ rest ((Leaf.all Fields).filter fun l => decide (l ∈ g)) := fun l hl =>
    mem_rest.mpr fun h => hd l (of_decide_eq_true (List.mem_filter.mp h).2) l hl rfl
  exact List.mem_flatMap.mpr ⟨_, filter_parts _ _, List.mem_map.mpr
    ⟨t, mem_seqs_of ht hr (length_le_of_nodup ht hr), rfl⟩⟩

/-- **A client that misses a group in its usual path sees no difference** between the two pieces of that group. -/
theorem misses {K : List Order} {d : Tm [] Fields} {e e' : Piece} {ρ : Hint All} (h : Splits K d e e' ρ) (p : Client)
    (hp : orderOf (p.2.path usual) ∉ K) : p.Same d e e' := by
  refine by_paths h.says₁ h.says₂ p.2 fun μ hμ => ?_
  have hnd := (p.2.path_nodup μ).1
  rcases order_of hnd with ⟨t, e⟩ | ⟨g, t, e, hgt⟩
  · rw [e]
    exact env_same t
  -- The path, as one of the 38 orders.
  let s := (Leaf.all Fields).filter fun l => decide (l ∈ g)
  have hs : ∀ l, l ∈ s ↔ l ∈ g := fun l =>
    ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2, fun h => List.mem_filter.mpr ⟨l.mem_all, decide_eq_true h⟩⟩
  have hm : (s, t) ∈ allOrders Fields := orderOf_order g t ▸ orderOf_mem hgt
  rw [e]
  refine before (fun l => (hs l).mp) (fun l => (hs l).mpr) (h.others (s, t) hm fun hK => hp ?_)
  -- It is in the group, so the usual answers lead along it.
  have hf := List.all_eq_true.mp (h.follows _ hK)
  have mem : ∀ l, l ∈ order s t ↔ l ∈ order g t := fun l => by
    rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map]
    exact or_congr (exists_congr fun m => and_congr (hs m) Iff.rfl) Iff.rfl
  have key : p.2.path usual = order g t := by
    -- Both forms of the order end with the same question `m`.
    obtain ⟨q₂, m, hm₂⟩ : ∃ q m, (res :: t.map field : List (Leaf All)) = q ++ [m] :=
      ⟨_, _, (List.dropLast_concat_getLast (List.cons_ne_nil _ _)).symm⟩
    have form : ∀ g : List (Leaf Fields), order g t = (g.map field ++ q₂) ++ [m] := fun g => by
      rw [List.append_assoc, ← hm₂]
    rw [form g] at e
    have hqm : m ∉ g.map field ++ q₂ := fun h =>
      (List.nodup_append.mp (e ▸ hnd)).2.2 m h m List.mem_cons_self rfl
    have hu : ∀ l ∈ g.map field ++ q₂, μ l = usual l := fun l hl => by
      rcases Bool.or_eq_true_iff.mp (hf l ((mem l).mpr (form g ▸ List.mem_append_left _ hl))) with h | h
      · exact hμ l _ (of_decide_eq_true h)
      · have h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
        change (order s t).getLast? = _ at h
        rw [form s, List.getLast?_concat] at h
        cases h
        exact (hqm hl).elim
    rw [form g]
    rcases Bool.or_eq_true_iff.mp (hf m ((mem m).mpr (form g ▸ List.mem_append_right _ List.mem_cons_self))) with h | h
    · -- The last answer is the usual one too.
      rw [← e]
      refine p.2.path_same fun l hl => ?_
      rcases List.mem_append.mp (e ▸ hl) with hl | hl
      · exact hu l hl
      · cases List.mem_singleton.mp hl
        exact hμ m _ (of_decide_eq_true h)
    · -- After it there is nothing left to ask.
      have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
      obtain ⟨r, hr⟩ := p.2.path_congr e hu
      cases r with
      | nil => exact hr
      | cons l r =>
        have hl := (mem l).mp (of_decide_eq_true (all l l.mem_all))
        rw [form g] at hl
        have hnd := (p.2.path_nodup usual).1
        rw [hr, List.append_cons] at hnd
        exact ((List.nodup_append.mp hnd).2.2 l hl l List.mem_cons_self rfl).elim
  rw [key, orderOf_order]
  exact hK

/-- **What a deciding family of clients does, their usual paths do** as fixed orders: they meet every group. -/
def Decides (P : List Client) : Prop := ∀ (d : Tm [] Fields) (e e' : Piece), (∀ p ∈ P, p.Same d e e') →
  ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))

theorem meets_of_decides {P : List Client} (h : Decides P) : Meets (P.map fun p => orderOf (p.2.path usual)) :=
  fun K hK => by
    obtain ⟨d, e, e', ρ, hs⟩ := splits K hK
    refine Decidable.byContradiction fun hn => ?_
    have all : ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
      h d e e' fun p hp => misses hs p fun hpK => hn ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hpK⟩
    obtain ⟨o, _, ho⟩ := hs.differs
    exact ho (order_same all o)

/-- **Choosing saves nothing**: in a family of clients that decides, replace each by one fixed order, its path under the
usual answers. The family still decides. -/
theorem usual_paths {P : List Client} (h : Decides P) {d : Tm [] Fields} {e e' : Piece}
    (hP : ∀ p ∈ P, let o := orderOf (p.2.path usual); SameOn d e e' (order o.1 o.2)) :
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  enough_client (enough_of_meets (meets_of_decides h)) fun o ho => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    exact hP p hp

/-! ## No fewer than 18 -/

/-- Disjoint parts of the 38 orders, and how many members of a family must be in each: one for each set of fields and
then the result; one for each one or two fields, the result and more; and four for the result and then some fields. -/
def shares : List (List Order × Nat) := alone.map (·, 1) ++
  ((parts (Leaf.all Fields)).filter fun g => decide (g ≠ [])).filterMap (fun g =>
    if g.length = 3 then none else some ((allOrders Fields).filter fun o => decide (o.1 = g ∧ o.2 ≠ []), 1)) ++
  [((allOrders Fields).filter fun o => decide (o.1 = [] ∧ o.2 ≠ []), 4)]

theorem shares_sum : (shares.map (·.2)).sum = 18 ∧ shares.length = 15 := by decide +kernel

/-- **Parts that are disjoint add up.** -/
theorem add_up : ∀ (S : List (List Order × Nat)) (F : List Order), S.Pairwise (fun s t => ∀ o ∈ s.1, o ∉ t.1) →
    (∀ s ∈ S, s.2 ≤ (F.filter fun o => decide (o ∈ s.1)).length) → (S.map (·.2)).sum ≤ F.length
  | [], _, _, _ => Nat.zero_le _
  | s :: S, F, hd, h => by
    obtain ⟨hs, hd⟩ := List.pairwise_cons.mp hd
    -- The members of `F` that aren't in the first part do for the others.
    have ih := add_up S (F.filter fun o => !decide (o ∈ s.1)) hd fun t ht => by
      rw [List.filter_filter]
      refine Nat.le_trans (h t (List.mem_cons_of_mem _ ht)) (Nat.le_of_eq (congrArg _ (List.filter_congr fun o _ => ?_)))
      by_cases ho : o ∈ t.1
      · rw [decide_eq_true ho, decide_eq_false fun hso => hs t ht o hso ho]; rfl
      · rw [decide_eq_false ho]; rfl
    have split : ∀ F : List Order, (F.filter fun o => decide (o ∈ s.1)).length +
        (F.filter fun o => !decide (o ∈ s.1)).length = F.length := fun F => by
      induction F with
      | nil => rfl
      | cons o F ih =>
        rw [List.filter_cons, List.filter_cons]
        cases decide (o ∈ s.1)
        · show _ + (_ + 1) = _ + 1
          rw [← ih, Nat.add_assoc]
          rfl
        · show (_ + 1) + _ = _ + 1
          rw [← ih, Nat.add_right_comm]
          rfl
    show s.2 + (S.map (·.2)).sum ≤ F.length
    rw [← split F]
    exact Nat.add_le_add (h s List.mem_cons_self) ih

/-- The orders that begin with the result and ask for more. -/
def resultFirst : List Order := (allOrders Fields).filter fun o => decide (o.1 = [] ∧ o.2 ≠ [])

/-- The groups of such orders. -/
def firstGroups : List (List Order) := groups.filter fun K => decide (∀ o ∈ K, o ∈ resultFirst)

/-- **Three orders that begin with the result aren't enough**, whichever they are: some group is missed. -/
theorem not_three : ∀ a ∈ resultFirst, ∀ b ∈ resultFirst, ∀ c ∈ resultFirst,
    ∃ K ∈ firstGroups, a ∉ K ∧ b ∉ K ∧ c ∉ K := by
  have h : (resultFirst.all fun a => resultFirst.all fun b => resultFirst.all fun c =>
      firstGroups.any fun K => decide (a ∉ K ∧ b ∉ K ∧ c ∉ K)) = true := by decide +kernel
  intro a ha b hb c hc
  obtain ⟨K, hK, h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb) c hc)
  exact ⟨K, hK, of_decide_eq_true h⟩

theorem four_first {F : List Order} (h : Meets F) : 4 ≤ (F.filter fun o => decide (o ∈ resultFirst)).length := by
  have hr : ([], [x₁]) ∈ resultFirst := by decide +kernel
  have hm : ∀ o ∈ F.filter (fun o => decide (o ∈ resultFirst)), o ∈ resultFirst := fun o ho =>
    of_decide_eq_true (List.mem_filter.mp ho).2
  -- Every group within these orders is met by one of them.
  have hK : ∀ K ∈ firstGroups, ∃ o ∈ F.filter (fun o => decide (o ∈ resultFirst)), o ∈ K := fun K hK =>
    let ⟨hK, hs⟩ := List.mem_filter.mp hK
    let ⟨o, ho, hoK⟩ := h K hK
    ⟨o, List.mem_filter.mpr ⟨ho, decide_eq_true (of_decide_eq_true hs o hoK)⟩, hoK⟩
  generalize F.filter (fun o => decide (o ∈ resultFirst)) = M at hm hK
  have no : ∀ a ∈ resultFirst, ∀ b ∈ resultFirst, ∀ c ∈ resultFirst, (∀ o ∈ M, o = a ∨ o = b ∨ o = c) → False :=
    fun a ha b hb c hc hM => by
      obtain ⟨K, hKg, na, nb, nc⟩ := not_three a ha b hb c hc
      obtain ⟨o, ho, hoK⟩ := hK K hKg
      rcases hM o ho with rfl | rfl | rfl
      · exact na hoK
      · exact nb hoK
      · exact nc hoK
  match M, hm, no with
  | [], _, no => exact (no _ hr _ hr _ hr fun _ h => (List.not_mem_nil h).elim).elim
  | [a], hm, no =>
    have ha := hm a List.mem_cons_self
    exact (no a ha a ha a ha fun o h => .inl (List.mem_singleton.mp h)).elim
  | [a, b], hm, no =>
    have ha := hm a List.mem_cons_self
    have hb := hm b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (no a ha b hb b hb fun o h => by
      rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_singleton.mp h))).elim
  | [a, b, c], hm, no =>
    have ha := hm a List.mem_cons_self
    have hb := hm b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc := hm c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (no a ha b hb c hc fun o h => by
      rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (List.mem_singleton.mp h))).elim
  | _ :: _ :: _ :: _ :: M, _, _ => exact Nat.le_add_left 4 M.length

/-- **A family that meets every group has 18 members or more.** -/
theorem meets_length {F : List Order} (h : Meets F) : 18 ≤ F.length := by
  rw [← shares_sum.1]
  refine add_up shares F (by decide +kernel) fun s hs => ?_
  have hc : ∀ s ∈ shares, (s.2 = 1 ∧ ∃ K ∈ groups, ∀ o ∈ K, o ∈ s.1) ∨ s = (resultFirst, 4) := by decide +kernel
  rcases hc s hs with ⟨h₁, K, hK, hKs⟩ | rfl
  · obtain ⟨o, ho, hoK⟩ := h K hK
    rw [h₁]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ho, decide_eq_true (hKs o hoK)⟩)
  · exact four_first h

/-- **18 is the least number also for clients that choose.** Each member asks at most four questions, each once, and
returns its answers. -/
theorem least {P : List Client} (h : Decides P) : 18 ≤ P.length := by
  have := meets_length (meets_of_decides h)
  rwa [List.length_map] at this

/-- **Which families of the 38 orders decide every client**: those that `enough` computes. -/
theorem decides_iff {F : List Order} (hF : ∀ o ∈ F, o ∈ allOrders Fields) :
    (∀ (d : Tm [] Fields) (e e' : Piece), (∀ o ∈ F, SameOn d e e' (order o.1 o.2)) →
      ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ↔
    enough F = true := by
  refine ⟨fun h => enough_of_meets fun K hK => ?_, fun h _ _ _ hs => enough_client h hs⟩
  obtain ⟨d, e, e', ρ, hs⟩ := splits K hK
  refine Decidable.byContradiction fun hn => ?_
  obtain ⟨o, _, ho⟩ := hs.differs
  exact ho (order_same (h d e e' fun q hq => hs.others q (hF q hq) fun hqK => hn ⟨q, hq, hqK⟩) o)

/-- **One client that chooses, beside fixed orders**: if it does the work of the orders that were taken away, then so does
one fixed order, its path under the usual answers. -/
theorem swap {F : List Order} (hF : ∀ o ∈ F, o ∈ allOrders Fields) (p : Client)
    (h : ∀ (d : Tm [] Fields) (e e' : Piece), (∀ o ∈ F, SameOn d e e' (order o.1 o.2)) → p.Same d e e' →
      ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) :
    enough (orderOf (p.2.path usual) :: F) = true := enough_of_meets fun K hK => by
  obtain ⟨d, e, e', ρ, hs⟩ := splits K hK
  refine Decidable.byContradiction fun hn => ?_
  obtain ⟨o, _, ho⟩ := hs.differs
  exact ho (order_same (h d e e' (fun q hq => hs.others q (hF q hq) fun hqK =>
    hn ⟨q, List.mem_cons_of_mem _ hq, hqK⟩) (misses hs p fun hpK => hn ⟨_, List.mem_cons_self, hpK⟩)) o)

/-- A fixed order as a client. -/
def fixed (o : Order) (h : (order o.1 o.2).Nodup) : Client :=
  ⟨_, .fixed (order o.1 o.2) [] (fun _ _ => List.not_mem_nil) h⟩

theorem fixed_same {o : Order} {h : (order o.1 o.2).Nodup} {d : Tm [] Fields} {e e' : Piece} :
    (fixed o h).Same d e e' ↔ SameOn d e e' (order o.1 o.2) := forall_congr' fun _ => Plan.fixed_same h

/-- **18 clients of the class do decide**, so the bound of `least` is met. -/
theorem least_met : ∃ P : List Client, P.length = 18 ∧ Decides P := by
  have hn : ∀ o ∈ eighteen, (order o.1 o.2).Nodup := by decide +kernel
  refine ⟨eighteen.attach.map fun o => fixed o.1 (hn o.1 o.2), by rw [List.length_map, List.length_attach]; rfl, ?_⟩
  exact fun d e e' h => enough_client eighteen_enough fun o ho =>
    fixed_same.mp (h _ (List.mem_map.mpr ⟨⟨o, ho⟩, List.mem_attach _ _, rfl⟩))

/-! ## Controls -/

/-- **Outside of the class: a client with a choice of its own.** It tosses a coin and asks in one of two orders. A test
looks at every list of alternatives, so this one client is worth both orders. The count of 18 is for clients that make
no choice. -/
theorem tossed (site : Nat) {p q : Order} (hp : (order p.1 p.2).Nodup)
    (hq : (order q.1 q.2).Nodup) (hl : (order q.1 q.2).length = (order p.1 p.2).length) :
    ∃ t : Tm [.shared .bit, .shared Fields] (Out (order p.1 p.2).length), ∀ (d : Tm [] Fields) (e e' : Piece),
      Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) ↔
        SameOn d e e' (order p.1 p.2) ∧ SameOn d e e' (order q.1 q.2) := by
  let P := (fixed p hp).2
  obtain ⟨Q, hQ⟩ : ∃ Q : Chooser Fields (order p.1 p.2).length, ∀ d e e', SameBy d e e' Q ↔ SameOn d e e' (order q.1 q.2) :=
    hl ▸ ⟨(fixed q hq).2, fun _ _ _ => fixed_same⟩
  exact ⟨packed (toss₂ site P Q), fun d e e' =>
    (two_clients site P Q).trans (and_congr (fixed_same (h := hp)) (hQ d e e'))⟩

/-- **A client that chooses**: `x₁`, the result, and then `x₂` or `x₃`, by the answer to `x₁`. -/
def chooses : Client := ⟨3, .ask (field x₁) (by decide)
  (.ask res (by decide) (.ask (field x₃) (by decide) .stop .stop) (.ask (field x₃) (by decide) .stop .stop))
  (.ask res (by decide) (.ask (field x₂) (by decide) .stop .stop) (.ask (field x₂) (by decide) .stop .stop))⟩

/-- It has two paths, and one run takes one of them. -/
example : chooses.2.path usual = order [x₁] [x₂] ∧ chooses.2.path (fun _ => false) = order [x₁] [x₃] ∧
    chooses.2.worst = 3 := by decide +kernel

/-- **An answer that never varies hides the other branch.** In these pieces `x₁` is always `true`. The client that chooses
never asks for `x₃` and sees no difference. The fixed order with `x₃` does see one, and so does the one that asks for both
fields after the result. -/
theorem hidden : Agree (.letS (field₂ .acb) (.letS (beforeToss .acb) (packed chooses.2.tm)))
      (.letS (field₂ .acb) (.letS (afterToss .acb) (packed chooses.2.tm))) ∧
    says (field₂ .acb) .nil x₁ = some true ∧
    ¬ SameOn (field₂ .acb) (beforeToss .acb) (afterToss .acb) (order [x₁] [x₃]) ∧
    ¬ SameOn (field₂ .acb) (beforeToss .acb) (afterToss .acb) (order [x₁] [x₂, x₃]) := by
  refine ⟨(plan_client chooses.2).mpr (misses split_a_y_c chooses (by decide +kernel)), by decide +kernel,
    fun h => ?_, fun h => ?_⟩
  · have := sameWhole_iff.mpr h
    revert this
    decide +kernel
  · have := sameWhole_iff.mpr h
    revert this
    decide +kernel

/-- So it doesn't stand in for the two orders of its paths, beside the other 21 of step REP32. One fixed order does. -/
example : let others := (needed_orders.erase ([x₁], [x₂])).erase ([x₁], [x₃])
    others.length = 21 ∧ enough (orderOf (chooses.2.path usual) :: others) = false ∧
    enough (([x₁], [x₂, x₃]) :: others) = true := by decide +kernel

/-- **No client packs several tests into one result.** Whatever the answers, it asks four questions at most. -/
theorem four_questions (p : Client) (μ : Leaf All → Bool) : (p.2.path μ).length ≤ 4 :=
  length_le_of_nodup (xs := Leaf.all All) (p.2.path_nodup μ).1 fun l _ => l.mem_all

/-- With two fields: seven orders are enough instead of eight. -/
example : enough (c := .pair .bit .bit) [([], []), ([.fst .bit], []), ([.snd .bit], []), ([.fst .bit, .snd .bit], []),
      ([], [.fst .bit, .snd .bit]), ([.fst .bit], [.snd .bit]), ([.snd .bit], [.fst .bit])] = true ∧
    (orders (.pair .bit .bit)).length = 8 := by decide +kernel

/-! ## Four fields -/

/-- What to ask for after the result, by the fields that are left: a few short orders, and some that ask for all. -/
def few {α : Type} : List α → List (List α)
  | [a] => [[a]]
  | [a, b] => [[a, b]]
  | [a, b, c] => [[c, b, a], [a, b], [a, c], [b, c]]
  | [a, b, c, d] => [[b, a], [b, d], [c, a], [c, b], [c, d], [d, a], [a, b, c], [a, d, b], [a, d, c], [d, b, c],
      [b, a, c, d], [b, d, c, a], [c, a, b, d], [c, d, b, a], [d, a, c, b]]
  | _ => []

def fewOrders (c : Ty) : List (Adaptive.Order c) :=
  (parts (Leaf.all c)).flatMap fun g => (g, []) :: (few (rest g)).map (g, ·)

abbrev Four : Ty := .pair (.pair .bit .bit) (.pair .bit .bit)

/-- For three fields these are 18 again, and for four they are 57. -/
theorem few_enough : enough (fewOrders Fields) = true ∧ (fewOrders Fields).length = 18 ∧
    enough (fewOrders Four) = true ∧ (fewOrders Four).length = 57 := by decide +kernel

/-- **57 orders decide every client beside four fields.** Of the 108 orders of step REP29 at least 84 are needed (step
REP38). That 57 is the least with all orders is not shown. -/
theorem four_decide {d : Tm [] Four} {e e' : Tm [.shared Four] Bit}
    (h : ∀ o ∈ fewOrders Four, SameOn d e e' (order o.1 o.2)) :
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared Four] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  enough_client few_enough.2.2.1 h

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Adaptive.enough_client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enough_client
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Adaptive.plan_client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms plan_client
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Adaptive.by_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms by_paths
/-- info: 'Cleap.Tests.REP43Three.splits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms splits
/-- info: 'Cleap.Tests.REP43Three.eighteen_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eighteen_iff
/-- info: 'Cleap.Tests.REP43Three.decides_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decides_iff
/-- info: 'Cleap.Tests.REP43Three.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least
/-- info: 'Cleap.Tests.REP43Three.usual_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms usual_paths
/-- info: 'Cleap.Tests.REP43Three.swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swap
/-- info: 'Cleap.Tests.REP43Three.least_met' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_met
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Adaptive.two_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_clients
/-- info: 'Cleap.Tests.REP43Three.tossed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tossed
/-- info: 'Cleap.Tests.REP43Three.four_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_decide
/-- info: 'Cleap.Tests.REP43Three.hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hidden

end Cleap.Tests.REP43Three
