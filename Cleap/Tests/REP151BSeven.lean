import Cleap.Tests.REP138BGlued
import Cleap.Tests.REP151BWays
import Cleap.Tests.REP151Seven

/-!
# Cleap.Tests.REP151BSeven: no table for seven fields lacks three lists (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md.

* `ends`: a way has all words of a lesson, in one more face or in all seven fields, and lacks lists that fit it. **`ends_sound`**: then it
  isn't the way of a table. **`part₀`** to **`part₃`**: the kernel finds that each of the 3,288 ways ends so.
* **`no_long`**: so no table for seven fields lacks three lists of four fields or more. **`no_three`**: with step REP151, none lacks
  three lists at all.
* **`next_bound`**: seven fields need 6,400 orders, if no table has an empty extra list and lacks two others.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Seven
open Absent (Word)
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## What ends a way -/

/-- What a way says about a list, with the names of a face. -/
def One.spec (g : Nat) (o : One) : Known := match o.known with
  | some w => (true, w.map (lower g))
  | none => (false, ((List.range 7).filter (has o.fields)).map (lower g))

/-- A list without one entry, if it has it. -/
def pull (a : Known) : List Known → Option (List Known)
  | [] => none
  | b :: l => if a = b then some l else (pull a l).map (b :: ·)

/-- Whether two lists have the same entries. -/
def alike : List Known → List Known → Bool
  | [], l => l.isEmpty
  | a :: k, l => match pull a l with
    | none => false
    | some l => alike k l

theorem pull_perm {a : Known} : ∀ {l l' : List Known}, pull a l = some l' → l.Perm (a :: l')
  | b :: l, l', h => by
    unfold pull at h
    by_cases e : a = b
    · rw [ite_eq_left e] at h; exact e ▸ Option.some.inj h ▸ .refl _
    · rw [ite_eq_right e] at h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ((pull_perm hk).cons b).trans (.swap ..)

theorem alike_perm : ∀ {k l : List Known}, alike k l = true → l.Perm k
  | [], [], _ => .refl _
  | a :: k, l, h => by
    unfold alike at h
    cases e : pull a l with
    | none => rw [e] at h; cases h
    | some l' => rw [e] at h; exact (pull_perm e).trans ((alike_perm h).cons a)

/-- What a way says about the lists that lack a field. -/
def Way.specs (W : Way) (g : Nat) : List Known := ([W.p, W.q, W.r].filter fun o => !has o.fields g).map (One.spec g)

/-- **The words of the face without `g`** that the other known faces have. -/
noncomputable def told (g : Nat) : List Nat → List (Option Face) → Nat
  | a :: done, some f :: fs => bif Nat.beq a g then told g done fs else Nat.lor (f.2.getD g 0) (told g done fs)
  | _ :: done, none :: fs => told g done fs
  | _, _ => 0

/-- Whether one of the faces has a word. -/
noncomputable def seen (w : Word) : List Nat → List (Option Face) → Bool
  | a :: done, some f :: fs =>
    bif has w a then seen w done fs else (Nat.testBit f.1 (Open.code S₆ (w.map (lower a))) || seen w done fs)
  | _ :: done, none :: fs => seen w done fs
  | _, _ => false

/-- The fields, the last one first. -/
def turns : List Nat := [4, 2, 5, 1, 3, 6, 0]

/-- **Whether the face without `g` has all words of a lesson**, by what the others say, and the lists fit. -/
noncomputable def Way.ends (W : Way) (g : Nat) (e : Lesson) : Bool :=
  alike e.1 (W.specs g) && (fun l => Nat.beq (Nat.land l (told g turns W.faces)) l) e.2

/-- The same for a lesson over seven fields. -/
noncomputable def Way.ends₇ (W : Way) (e : List Known × List Word) : Bool :=
  alike e.1 (W.specs 7) && e.2.all fun w => seen w turns W.faces

/-- Whether the lesson with this number ends a way. The field comes from a list, so that it is a plain number: then the kernel works out
only once what a table says about a face. -/
noncomputable def ended (six : Tree Lesson) (seven : Tree (List Known × List Word)) (W : Way) (h : Nat) : Bool :=
  Option.rec (Option.rec false W.ends₇ (Open.get seven (Nat.shiftRight h 3)))
    (fun g => Option.rec false (W.ends g) (Open.get six (Nat.shiftRight h 3))) (Open.get (Tree.build 3 [0, 1, 2, 3, 4, 5, 6]) (Nat.land h 7))

/-- Whether each way has a lesson that ends it. -/
noncomputable def covers (six : Tree Lesson) (seven : Tree (List Known × List Word)) : List Way → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | W :: Ws, h :: hs => ended six seven W h && covers six seven Ws hs

/-- The ways for the first three fields. -/
noncomputable def begun : List Way := after (levels [1, 5, 2, 4] [] [0, 6, 3]) nothing

/-- The other fields. -/
noncomputable def others₄ : List Level := levels [] [3, 6, 0] [1, 5, 2, 4]

/-- Some of the ways: those that go on from some of these. -/
noncomputable def ways (i n : Nat) : List Way := ((begun.drop i).take n).flatMap (after others₄)

/-- Whether lessons end them, with the hints from the `h`th on. -/
noncomputable def covered (i n h : Nat) : Bool :=
  covers (Tree.build 10 sixes) (Tree.build 5 sevens) (ways i n) (hints.drop h)

/-! ## The check is right -/

theorem covers_ended {six : Tree Lesson} {seven : Tree (List Known × List Word)} : ∀ {Ws : List Way} {hs : List Nat},
    covers six seven Ws hs = true → ∀ W ∈ Ws, ∃ h, ended six seven W h = true
  | V :: Ws, h :: hs, e, W, hW => by
    obtain ⟨e, r⟩ := Bool.and_eq_true_iff.mp e
    rcases List.mem_cons.mp hW with rfl | hW
    · exact ⟨h, e⟩
    · exact covers_ended r W hW

/-- What a way says about a list is right, with the names of a face too. -/
theorem spec_is {l : Word} {o : One} (R : RealOne turns l o) (hl : l.Nodup) (ol : ∀ x ∈ l, x ∈ List.range 7) (g : Nat) :
    Is (o.spec g) (l.map (lower g)) := by
  unfold One.spec
  cases e : o.known with
  | some w => exact R.known w e ▸ ⟨.refl _, fun _ => rfl⟩
  | none =>
    refine ⟨(Extra.same_perm ((Reuse.nodup_range _).sublist List.filter_sublist) hl fun x => ?_).map _, nofun⟩
    rw [List.mem_filter, has_iff, R.fields]
    exact ⟨fun h => ⟨ol x h, (by decide : ∀ x ∈ List.range 7, x ∈ turns) x (ol x h), h⟩, fun h => h.2.2⟩

/-- What a way says about each of these lists is right. -/
def Reals : List Word → List One → Prop
  | [], [] => True
  | l :: ls, o :: os => RealOne turns l o ∧ Reals ls os
  | _, _ => False

/-- **So the lists that lack a field fit.** -/
theorem specs_fit {g : Nat} (hg : g ∈ turns ∨ g = 7) : ∀ {ls : List Word} {os : List One}, Reals ls os →
    (∀ l ∈ ls, l.Nodup ∧ ∀ x ∈ l, x ∈ List.range 7) →
      Fit ((os.filter fun o => !has o.fields g).map (One.spec g)) ((left g ls).map (List.map (lower g)))
  | [], [], _, _ => trivial
  | l :: ls, o :: os, ⟨R, Rs⟩, hl => by
    obtain ⟨n, ol⟩ := hl l List.mem_cons_self
    have rest := specs_fit hg Rs fun l h => hl l (List.mem_cons_of_mem _ h)
    have e : has o.fields g = true ↔ g ∈ l := by
      rw [has_iff, R.fields]
      refine ⟨And.right, fun h => ⟨hg.resolve_right fun e => ?_, h⟩⟩
      exact absurd (List.mem_range.mp (ol g h)) (e ▸ Nat.lt_irrefl 7)
    by_cases h : g ∈ l
    · rw [left_cons_not h, List.filter_cons_of_neg (by rw [e.mpr h]; exact Bool.false_ne_true)]
      exact rest
    · rw [left_cons_of h, List.filter_cons_of_pos (by cases c : has o.fields g with | true => exact absurd (e.mp c) h | false => rfl)]
      exact ⟨spec_is R n ol g, rest⟩

/-- Each table has bits. -/
theorem bits_of (ws : List Word) (g : Nat) : ∃ n, REP152.Is ws g n :=
  ⟨List.rec 0 (fun w _ s => Nat.lor (Open.bit (S₆.code w)) s) (S₆.words.filter fun w => decide (w ∈ face g ws)), fun w hw =>
    Iff.symm <| (Open.union_bit (f := fun w => Open.bit (S₆.code w))).trans
      ⟨fun ⟨v, hv, e⟩ => by
        obtain ⟨hv, m⟩ := List.mem_filter.mp hv
        exact code_inj good₆ hw hv (Open.bit_iff.mp e) ▸ of_decide_eq_true m,
      fun h => ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true h⟩, Open.bit_iff.mpr rfl⟩⟩⟩

/-- **What one face says about another is right.** -/
theorem spread_real {ws : List Word} {a g n : Nat} (ha : a < 7) (hg : g < 7) (ne : a ≠ g) (h : REP152.Is ws a n) {w : Word}
    (hw : w ∈ S₆.words) (b : (spread n (moved a g)).testBit (S₆.code w) = true) : w ∈ face g ws := by
  obtain ⟨n', h'⟩ := bits_of ws g
  refine (h' w hw).mpr ?_
  have b' : ∃ x ∈ moved a g, n.testBit x.1 = true ∧ S₆.code w = x.2 := by
    generalize moved a g = l at b
    induction l with
    | nil => rw [show spread n [] = 0 from rfl, Nat.zero_testBit] at b; cases b
    | cons x l ih =>
      rcases lor_bit.mp (show (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight n x.1) 1) x.2) (spread n l)).testBit _ = true from b)
        with b | b
      · refine ⟨x, List.mem_cons_self, ?_⟩
        have e : Nat.land (Nat.shiftRight n x.1) 1 = (n >>> x.1) % 2 := Nat.and_one_is_mod _
        have t : n.testBit x.1 = decide ((n >>> x.1) % 2 = 1) := by rw [← Nat.testBit_zero, Nat.testBit_shiftRight]; rfl
        rw [e] at b
        rcases Nat.mod_two_eq_zero_or_one (n >>> x.1) with z | z
        · rw [z, show Nat.shiftLeft 0 x.2 = 0 from Nat.zero_shiftLeft _, Nat.zero_testBit] at b; cases b
        · rw [z] at b t
          exact ⟨t.trans rfl, Open.bit_iff.mp b⟩
      · obtain ⟨y, hy, h⟩ := ih b
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
  obtain ⟨x, hx, b, e⟩ := b'
  rw [e]
  have k := same_rest ha hg ne.symm h h'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  unfold moved cut at hi
  rw [look_eq, List.getElem?_zip_eq_some] at hi
  have t := congrArg (fun m => m.testBit i) k
  dsimp only [REP152.key] at t
  rw [REP152.pick_bit, REP152.pick_bit, hi.1, hi.2] at t
  exact t.trans b

/-- **The known faces say only what is right.** -/
theorem told_real {ws : List Word} {g : Nat} (hg : g < 7) {w : Word} (hw : w ∈ S₆.words) : ∀ {done : List Nat} {fs : List (Option Face)},
    (∀ a ∈ done, a < 7) → RealFaces ws [] done fs → (told g done fs).testBit (S₆.code w) = true → w ∈ face g ws
  | [], [], _, _, h => by rw [show told g [] [] = 0 from rfl, Nat.zero_testBit] at h; cases h
  | _ :: done, none :: fs, hd, R, h => told_real (done := done) (fs := fs) hg hw (fun a h => hd a (List.mem_cons_of_mem _ h)) R h
  | a :: done, some f :: fs, hd, ⟨⟨i, e⟩, R⟩, h => by
    have rest := told_real (done := done) (fs := fs) hg hw (fun a h => hd a (List.mem_cons_of_mem _ h)) R
    unfold told at h
    cases c : Nat.beq a g with
    | true => rw [c] at h; exact rest h
    | false =>
      rw [c] at h
      rcases lor_bit.mp h with h | h
      · refine spread_real (hd a List.mem_cons_self) hg (fun e => ?_) i hw ?_
        · rw [e, Nat.beq_refl] at c; cases c
        · rw [e] at h
          match g, hg with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact h
      · exact rest h

theorem seen_real {ws : List Word} {w : Word} (hn : w.Nodup) (hw : ∀ x ∈ w, x < 7) : ∀ {done : List Nat} {fs : List (Option Face)},
    (∀ a ∈ done, a < 7) → RealFaces ws [] done fs → seen w done fs = true → w ∈ ws
  | [], [], _, _, h => nomatch h
  | _ :: done, none :: fs, hd, R, h => seen_real (done := done) (fs := fs) hn hw (fun a h => hd a (List.mem_cons_of_mem _ h)) R h
  | a :: done, some f :: fs, hd, ⟨⟨i, _⟩, R⟩, h => by
    have rest := seen_real (done := done) (fs := fs) hn hw (fun a h => hd a (List.mem_cons_of_mem _ h)) R
    have ha := hd a List.mem_cons_self
    unfold seen at h
    cases c : has w a with
    | true => rw [c] at h; exact rest h
    | false =>
      have na : a ∉ w := fun m => by rw [has_iff.mpr m] at c; cases c
      have o : ∀ x ∈ w.map (lower a), x ∈ List.range 6 := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [← lowered a ha]
        exact List.mem_map.mpr ⟨y, mem_without.mpr ⟨List.mem_range.mpr (hw y hy), fun e => na (e ▸ hy)⟩, rfl⟩
      have m : w.map (lower a) ∈ S₆.words := Open.word_of good₆ (by decide) (nodup_map hn fun x _ y _ => lower_inj ha x y) o
      rw [c] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [Open.code_eq] at h
        have := (mem_face ha fun x hx => List.mem_range.mp (o x hx)).mp ((i _ m).mpr h)
        rw [List.map_map] at this
        exact (List.map_congr_left fun x hx => raise_lower a ha x (hw x hx) fun e => na (e ▸ hx)).trans (List.map_id' w) ▸ this
      · exact rest h

/-- **A way that ends is not that of a table.** -/
theorem ended_false {ws : List Word} {p q r : Word} (N : Named ws p q r) {W : Way} (R : Real ws p q r turns [] W) {h : Nat} {m k : Nat}
    (e : ended (Tree.build m sixes) (Tree.build k sevens) W h = true) : False := by
  have small : ∀ a ∈ turns, a < 7 := by decide
  have fit {g : Nat} (hg : g ∈ turns ∨ g = 7) := specs_fit hg (ls := [p, q, r]) (os := [W.p, W.q, W.r])
    ⟨R.p, R.q, R.r, trivial⟩ N.table.clean
  unfold ended at e
  cases c : Open.get (Tree.build 3 [0, 1, 2, 3, 4, 5, 6]) (Nat.land h 7) with
  | some g =>
    rw [c] at e
    have hg : g < 7 := (by decide : ∀ g ∈ [0, 1, 2, 3, 4, 5, 6], g < 7) g (Tree.of_get (Open.get_eq.symm.trans c))
    cases d : Open.get (Tree.build m sixes) (Nat.shiftRight h 3) with
    | none => rw [d] at e; cases e
    | some x =>
      rw [d] at e
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (show W.ends g x = true from e)
      obtain ⟨gs, P, F⟩ := (fit (.inl ((by decide : ∀ g < 7, g ∈ turns) g hg))).perm (alike_perm a)
      refine six_dead (Tree.of_get (Open.get_eq.symm.trans d)) ((face_lacks N hg).perm P) (fun s hs => ?_) F fun w hw hb =>
        told_real hg hw small R.faces ?_
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (P.mem_iff.mpr hs)
        obtain ⟨hl, nl⟩ := mem_left.mp hl
        obtain ⟨n, o⟩ := N.table.clean l hl
        refine ⟨nodup_map n fun x _ y _ => lower_inj hg x y, fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [← lowered g hg]
        exact List.mem_map.mpr ⟨y, mem_without.mpr ⟨o y hy, fun e => nl (e ▸ hy)⟩, rfl⟩
      · have b : (Nat.land x.2 (told g turns W.faces)).testBit (S₆.code w) = x.2.testBit (S₆.code w) :=
          congrArg (fun n => n.testBit (S₆.code w)) (Nat.eq_of_beq_eq_true b)
        rw [hb, show Nat.land x.2 _ = x.2 &&& _ from rfl, Nat.testBit_and, Bool.and_eq_true_iff] at b
        exact b.2
  | none =>
    rw [c] at e
    cases d : Open.get (Tree.build k sevens) (Nat.shiftRight h 3) with
    | none => rw [d] at e; cases e
    | some x =>
      rw [d] at e
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (show W.ends₇ x = true from e)
      have hx := Tree.of_get (Open.get_eq.symm.trans d)
      obtain ⟨gs, P, F⟩ := (fit (.inr rfl)).perm (alike_perm a)
      have same : (left 7 [p, q, r]).map (List.map (lower 7)) = [p, q, r] := by
        have no : ∀ l ∈ [p, q, r], 7 ∉ l := fun l hl h => absurd (List.mem_range.mp ((N.table.clean l hl).2 7 h)) (Nat.lt_irrefl 7)
        rw [show left 7 [p, q, r] = [p, q, r] from List.filter_eq_self.mpr fun l hl => by rw [decide_eq_false (no l hl)]; rfl]
        refine (List.map_congr_left fun l hl => ?_).trans (List.map_id' _)
        exact (List.map_congr_left fun x hx => (by decide : ∀ x < 7, lower 7 x = x) x
          (List.mem_range.mp ((N.table.clean l hl).2 x hx))).trans (List.map_id' l)
      rw [same] at P
      refine seven_dead hx ((Lacks.of_surplus N.table.surplus (Reuse.nodup_range _) N.table.empty N.table.distinct N.table.absent).perm P) (fun s hs => N.table.clean s (P.mem_iff.mpr hs)) F fun w hw => ?_
      obtain ⟨n, o⟩ := sevens_tidy hx hw
      exact seen_real n o small R.faces (List.all_eq_true.mp b w hw)

end Cleap.Tests.REP151B
