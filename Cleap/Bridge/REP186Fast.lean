import Cleap.Bridge.REP151BOpen

/-!
# Cleap.Bridge.REP186Fast: the search of step REP151B, with less to work out for a word

doc/trace/REP186.md; results in doc/reports/REPORT-REP186.md. Most of the kernel's time goes into the entries of the words, and into finding
a word that it has met before.

* `sweep`: the set of the words that serve a demand, in one pass over the demand instead of one for each word. **`sweep_eq`**.
* `forced`: a value for a number that is worked out first. The kernel keeps such values, so there is no tree of words to walk.
* **`refuted₃`**, `refuted₃_eq`: the same search as `refuted`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Open.Several

open Absent (Word)
open Reuse (Setup Tree inserts lor_bit land_bit land_zero code_inj code_lt mem_inserts)
open Learn (code_at)

local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-! ## The set of a demand -/

/-- The set of the words that serve the demand `m :: u`. At each place of `u`: `r` is the rank of `m` among the letters not seen, `P` the
number of what was read, and `S` the number of what is left, if `m` was seen before. `ks` pairs each count of step REP72 with the next. -/
noncomputable def sweep (m : Nat) (ks : List (Nat × Nat)) : List Nat → Word → Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Word → Nat → Nat → Nat → Nat) (fun _ _ _ P _ => bit P) (fun k _ next seen u r P S =>
    Nat.lor (bit (Nat.add P (Nat.succ (Nat.add (Nat.mul r k.1) S)))) (List.rec (bit P) (fun x u _ =>
      (fun a l => next (x :: seen) u (when% l (Nat.pred r) r) (Nat.add P (Nat.succ (Nat.mul a k.1)))
          (Nat.pred (Nat.sub S (Nat.mul (when% l a (Nat.pred a)) k.2))))
        (Nat.sub x (fewer x seen)) (Nat.blt x m)) u)) ks

/-- Each count with the next. -/
def steps (ks : List Nat) : List (Nat × Nat) := ks.zip (ks.drop 1 ++ [0])

theorem steps_cons {k k' : Nat} {ks : List Nat} : steps (k :: k' :: ks) = (k, k') :: steps (k' :: ks) := rfl

theorem fewer_last {x m : Nat} : ∀ {seen : List Nat}, fewer x (seen ++ [m]) = when% (Nat.blt m x) (Nat.succ (fewer x seen)) (fewer x seen)
  | [] => rfl
  | y :: seen => by
    show (when% (Nat.blt y x) (Nat.succ (fewer x (seen ++ [m]))) (fewer x (seen ++ [m])) : Nat) =
      when% (Nat.blt m x) (Nat.succ (when% (Nat.blt y x) (Nat.succ (fewer x seen)) (fewer x seen))) (when% (Nat.blt y x) (Nat.succ (fewer x seen)) (fewer x seen))
    rw [fewer_last]
    cases Nat.blt y x <;> cases Nat.blt m x <;> rfl

theorem place_same : ∀ {ks seen seen' : List Nat} {w : Word}, (∀ x, fewer x seen = fewer x seen') → place ks seen w = place ks seen' w
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, [], _ => rfl
  | k :: ks, seen, seen', x :: w, h => by
    show Nat.succ (Nat.add (Nat.mul (Nat.sub x (fewer x seen)) k) (place ks (x :: seen) w)) =
      Nat.succ (Nat.add (Nat.mul (Nat.sub x (fewer x seen')) k) (place ks (x :: seen') w))
    rw [h, place_same (seen := x :: seen) (seen' := x :: seen') fun y => by
      show (when% (Nat.blt x y) (Nat.succ (fewer y seen)) (fewer y seen) : Nat) = when% (Nat.blt x y) (Nat.succ (fewer y seen')) (fewer y seen')
      rw [h]]

theorem ins_cons {m x : Nat} {u : Word} : ins m (x :: u) = (m :: x :: u) :: (ins m u).map (x :: ·) := by
  rw [ins_eq, ins_eq]; rfl

/-- What `sweep` does at one more letter. -/
theorem sweep_next {m k x P : Nat} {ks seen : List Nat} {u : Word} (ne : x ≠ m) :
    sweep m (steps (k :: ks)) seen (x :: u) (m - fewer m seen) P (place ks (seen ++ [m]) (x :: u)) =
      Nat.lor (bit (P + place (k :: ks) seen (m :: x :: u))) (sweep m (steps ks) (x :: seen) u (m - fewer m (x :: seen))
        (P + Nat.succ ((x - fewer x seen) * k)) (place (ks.drop 1) (x :: seen ++ [m]) u)) := by
  have first : place ks (seen ++ [m]) (x :: u) = place ks (m :: seen) (x :: u) := place_same fun _ => fewer_last
  have rank : (when% (Nat.blt x m) (Nat.pred (m - fewer m seen)) (m - fewer m seen) : Nat) = m - fewer m (x :: seen) := by
    show _ = m - (when% (Nat.blt x m) (Nat.succ (fewer m seen)) (fewer m seen) : Nat)
    cases Nat.blt x m <;> rfl
  match ks with
  | [] =>
    show Nat.lor (bit (P + Nat.succ ((m - fewer m seen) * k + place [] (seen ++ [m]) (x :: u)))) (bit _) = _
    rw [first]; rfl
  | k' :: ks =>
    have after : Nat.pred (place (k' :: ks) (seen ++ [m]) (x :: u) - (when% (Nat.blt x m) (x - fewer x seen) (Nat.pred (x - fewer x seen))) * k') =
        place ks (x :: seen ++ [m]) u := by
      show Nat.pred (Nat.succ ((x - fewer x (seen ++ [m])) * k' + place ks (x :: (seen ++ [m])) u) - _) = _
      have e : x - fewer x (seen ++ [m]) = when% (Nat.blt x m) (x - fewer x seen) (Nat.pred (x - fewer x seen)) := by
        rw [fewer_last]
        cases a : Nat.blt x m with
        | true =>
          have := Nat.blt_eq.mp a
          rw [show Nat.blt m x = false from Bool.eq_false_iff.mpr fun b => by have := Nat.blt_eq.mp b; omega]
        | false =>
          rw [show Nat.blt m x = true from Nat.blt_eq.mpr (by
            have : ¬ x < m := fun h => by rw [Nat.blt_eq.mpr h] at a; cases a
            omega)]
          rfl
      rw [e]
      generalize (when% (Nat.blt x m) (x - fewer x seen) (Nat.pred (x - fewer x seen)) : Nat) * k' = E
      show Nat.pred (E + place ks (x :: (seen ++ [m])) u + 1 - E) = place ks (x :: (seen ++ [m])) u
      rw [show E + place ks (x :: (seen ++ [m])) u + 1 - E = place ks (x :: (seen ++ [m])) u + 1 by omega]; rfl
    show Nat.lor (bit (P + Nat.succ ((m - fewer m seen) * k + place (k' :: ks) (seen ++ [m]) (x :: u))))
      (sweep m (steps (k' :: ks)) (x :: seen) u (when% (Nat.blt x m) (Nat.pred (m - fewer m seen)) (m - fewer m seen))
        (P + Nat.succ ((x - fewer x seen) * k)) (Nat.pred (place (k' :: ks) (seen ++ [m]) (x :: u) -
          (when% (Nat.blt x m) (x - fewer x seen) (Nat.pred (x - fewer x seen))) * k'))) = _
    rw [rank, after, first]; rfl

theorem sweep_bit {m b : Nat} : ∀ {ks : List Nat} {seen : List Nat} {u : Word} {P : Nat}, m ∉ u →
    ((sweep m (steps ks) seen u (m - fewer m seen) P (place (ks.drop 1) (seen ++ [m]) u)).testBit b = true ↔
      ∃ v ∈ u :: ins m u, b = P + place ks seen v)
  | [], seen, u, P, _ => by
    show (bit P).testBit b = true ↔ _
    rw [bit_iff]
    exact ⟨fun h => ⟨u, .head _, h⟩, fun ⟨_, _, h⟩ => h⟩
  | k :: ks, seen, [], P, _ => by
    have e : sweep m (steps (k :: ks)) seen [] (m - fewer m seen) P (place ks (seen ++ [m]) []) =
        Nat.lor (bit (P + place (k :: ks) seen [m])) (bit P) := by
      cases ks <;> rfl
    show (sweep m (steps (k :: ks)) seen [] (m - fewer m seen) P (place ks (seen ++ [m]) [])).testBit b = true ↔ _
    rw [e]
    refine lor_bit.trans ?_
    rw [bit_iff, bit_iff]
    exact ⟨fun h => h.elim (fun h => ⟨[m], .tail _ (.head _), h⟩) fun h => ⟨[], .head _, h⟩, fun ⟨v, hv, h⟩ => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .inr h
      · cases List.mem_singleton.mp hv; exact .inl h⟩
  | k :: ks, seen, x :: u, P, hm => by
    show (sweep m (steps (k :: ks)) seen (x :: u) (m - fewer m seen) P (place ks (seen ++ [m]) (x :: u))).testBit b = true ↔ _
    rw [sweep_next (x := x) (m := m) fun e => hm (e ▸ List.mem_cons_self), ins_cons]
    refine lor_bit.trans ((or_congr bit_iff (sweep_bit fun h => hm (.tail _ h))).trans ?_)
    have e (v : Word) : P + Nat.succ ((x - fewer x seen) * k) + place ks (x :: seen) v = P + place (k :: ks) seen (x :: v) := by
      show _ = P + Nat.succ ((x - fewer x seen) * k + place ks (x :: seen) v)
      omega
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨_, .tail _ (.head _), h⟩
      · refine ⟨x :: v, ?_, h.trans (e v)⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact .head _
        · exact .tail _ (.tail _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
    · rintro ⟨v, hv, h⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .inr ⟨u, .head _, h.trans (e u).symm⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .inl h
      · obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hv
        exact .inr ⟨v, .tail _ hv', h.trans (e v).symm⟩

/-- **`sweep` is the set of the demand.** -/
theorem sweep_eq {Z : Setup} {m : Nat} {u : Word} (hm : m ∉ u) :
    sweep m (steps Z.ks) [] u m 0 (place (Z.ks.drop 1) [m] u) = set Z (m :: u) := by
  refine Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.mpr ?_
  refine (sweep_bit (seen := []) hm).trans (.trans ?_ set_bit.symm)
  rw [ins_eq]
  refine exists_congr fun v => and_congr Iff.rfl ?_
  rw [Nat.zero_add, place_eq]; rfl

/-! ## The search -/

section
variable (Z : Setup) (word : Nat → Word) (ks : List (Nat × Nat))

/-- `f` of a number that is worked out first. The kernel keeps the values, one for each number. -/
noncomputable def forced {β : Type} (f : Nat → β) (n : Nat) : β := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

/-- The bit of a demand, and the set of the words that serve it. -/
noncomputable def ask₃ (d : Word) : Nat × Nat :=
  List.rec (0, 0) (fun m u _ => (bit (code Z d), sweep m ks [] u m 0 (place (Z.ks.drop 1) [m] u))) d

/-- The entry of the word with a number. -/
noncomputable def entry₃ (n : Nat) : Entry :=
  (fun w => ⟨bit (code Z w), Nat.lor (bit (Nat.add Z.size (code Z w))) (List.rec 0 (fun m _ s => Nat.lor (bit (code Z (m :: drop m w))) s) Z.xs),
    Z.xs.map fun m => ask₃ Z ks (m :: drop m w)⟩) (word n)

/-- The row of the demand with a number. -/
noncomputable def row₃ (n : Nat) : Row :=
  List.rec ⟨0, 0, [⟨0, 0, []⟩]⟩ (fun m u _ => ⟨bit (code Z (m :: u)), (ask₃ Z ks (m :: u)).2,
    (u :: ins m u).map fun v => forced (entry₃ Z word ks) (code Z v)⟩) (word n)

/-- A value for each number of a word. -/
noncomputable def upto {β : Type} (f : Nat → β) (n : Nat) : Option β := when% (Nat.blt n Z.size) (some (forced f n)) none

/-- **The search of `refuted`**, if `word` has the words. -/
noncomputable def refuted₃ (os ws cs : List Nat) : Bool :=
  load Z.size (upto Z (entry₃ Z word ks)) (fun s f os => walk Z.size (upto Z (row₃ Z word ks)) cs (.cons s f os .nil)) ws 0 0 os

end

theorem forced_eq {β : Type} {f : Nat → β} : ∀ {n : Nat}, forced f n = f n
  | 0 => rfl
  | _ + 1 => rfl

/-- What is at a place in a list is found, if the tree is deep enough. -/
theorem get_all {β : Type} : ∀ {k : Nat} {l : List β}, (∀ n, 2 ^ k ≤ n + 1 → l[n]? = none) → ∀ n, get (Tree.build k l) n = l[n]?
  | 0, l, h, n => (h n (Nat.le_add_left ..)).symm
  | _ + 1, [], _, _ => rfl
  | k + 1, x :: l, h, n => by
    have up (j : Nat) (hj : 2 ^ k ≤ j + 1) : l[2 * j]? = none ∧ l[2 * j + 1]? = none := by
      rw [Nat.pow_succ] at h
      exact ⟨h (2 * j + 1) (by omega), h (2 * j + 2) (by omega)⟩
    show (when% (Nat.beq n 0) (some x) (when% (Nat.beq (Nat.land n 1) 1) (get (Tree.build k (Tree.half true l)) (Nat.shiftRight n 1))
      (get (Tree.build k (Tree.half false l)) (Nat.pred (Nat.shiftRight n 1)))) : Option β) = _
    rw [get_all fun j hj => (Tree.half_get l j).1.trans (up j hj).1, get_all fun j hj => (Tree.half_get l j).2.trans (up j hj).2,
      (Tree.half_get l _).1, (Tree.half_get l _).2, show Nat.shiftRight n 1 = n / 2 from Nat.shiftRight_succ n 0,
      show Nat.land n 1 = n % 2 from Nat.and_one_is_mod n]
    match n with
    | 0 => rfl
    | n + 1 =>
      show (when% (Nat.beq ((n + 1) % 2) 1) l[2 * ((n + 1) / 2)]? l[2 * Nat.pred ((n + 1) / 2) + 1]? : Option β) = l[n]?
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with e | e
      · rw [e, show 2 * Nat.pred ((n + 1) / 2) + 1 = n by rw [Nat.pred_eq_sub_one]; omega]; rfl
      · rw [e, show 2 * ((n + 1) / 2) = n by omega]; rfl

section
variable {Z : Setup} (G : Z.Good) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))
  (close : ∀ w ∈ Z.words, ∀ m ∈ Z.xs, m :: without m w ∈ Z.words) {k : Nat} (hk : Z.size < 2 ^ k)
include G at_ close hk

omit at_ close hk in
theorem ask₃_eq {d : Word} (hd : d ∈ Z.words) (ne : d ≠ []) : ask₃ Z (steps Z.ks) d = (bit (code Z d), pick Z (set Z) (sets Z k) d) := by
  match d, ne with
  | m :: u, _ =>
    show (_, sweep m (steps Z.ks) [] u m 0 (place (Z.ks.drop 1) [m] u)) = _
    rw [sweep_eq (List.nodup_cons.mp (G.only _ hd).1).1]
    exact congrArg (Prod.mk _) (pick_eq G hd).symm

omit hk in
theorem entry₃_eq {n : Nat} (hn : n < Z.size) : entry₃ Z word (steps Z.ks) n = entry Z k (word n) := by
  have hw := List.mem_of_getElem? (at_ n hn)
  show Entry.mk _ _ _ = Entry.mk _ _ _
  refine congrArg (Entry.mk _ _) (List.map_congr_left fun m hm => ?_)
  exact ask₃_eq G (by rw [drop_eq]; exact close _ hw m hm) nofun

omit hk in
theorem row₃_eq {n : Nat} (hn : n < Z.size) : row₃ Z word (steps Z.ks) n = row Z k (word n) := by
  have hw := List.mem_of_getElem? (at_ n hn)
  unfold row₃
  generalize word n = d at hw
  match d with
  | [] => rfl
  | m :: u =>
    show Row.mk _ _ _ = Row.mk _ _ _
    rw [ask₃_eq G (k := k) hw nofun]
    refine congrArg (Row.mk _ _) (List.map_congr_left fun v hv => ?_)
    rw [ins_eq] at hv
    have hv : v ∈ Z.words := by
      obtain ⟨n, o, l⟩ := G.only _ hw
      obtain ⟨hm, hu⟩ := List.nodup_cons.mp n
      rcases List.mem_cons.mp hv with rfl | hv
      · exact G.all _ hu (fun x hx => o x (.tail _ hx)) (Nat.le_trans (Nat.le_succ _) l)
      · have p := perm_of hv
        exact G.all _ (p.nodup_iff.mpr n) (fun x hx => o x (p.mem_iff.mp hx)) (p.length_eq ▸ l)
    have lt := code_lt G hv
    have e : word (Z.code v) = v :=
      code_inj G (List.mem_of_getElem? (at_ _ lt)) hv (code_at G (at_ _ lt))
    rw [forced_eq, code_eq, entry₃_eq G at_ close (k := k) lt, e]
    exact (pick_eq G hv).symm

omit close in
theorem upto_eq {β : Type} {f : Nat → β} {g : Word → β} (h : ∀ n < Z.size, f n = g (word n)) :
    upto Z f = get (Tree.build k (Z.words.map g)) := funext fun n => by
  have len : Z.words.length = Z.size := by
    have := congrArg List.length G.apart
    rwa [List.length_map, List.length_range] at this
  rw [get_all (fun n hn => List.getElem?_eq_none (by rw [List.length_map]; omega)), List.getElem?_map]
  unfold upto
  rw [forced_eq]
  cases e : Nat.blt n Z.size with
  | true =>
    have hn := Nat.blt_eq.mp e
    rw [at_ n hn, h n hn]; rfl
  | false =>
    rw [List.getElem?_eq_none (by rw [len]; exact Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at e; cases e)]; rfl

/-- **It is the same search.** -/
theorem refuted₃_eq {os ws cs : List Nat} : refuted₃ Z word (steps Z.ks) os ws cs = refuted Z k os ws cs := by
  unfold refuted₃ refuted entries rows
  rw [upto_eq G at_ hk fun n hn => entry₃_eq G at_ close (k := k) hn, upto_eq G at_ hk fun n hn => row₃_eq G at_ close (k := k) hn]

end

end Cleap.Trace.Obs.FieldsEnv.Open.Several
