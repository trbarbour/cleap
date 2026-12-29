import Cleap.Bridge.REP149Names
import Cleap.Tests.REP128Data

/-!
# Cleap.Tests.REP149Data: what the certificates of step REP149 say

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP149.md. Six fields, `0` to `5`. The extra lists of a table are the
empty one and an absent list `p`. The search is that of step REP128, with `p` as the only list that is left open.

* `check p known starts steps`: whether a certificate refutes some known sets of words. The single letters are always there.
* `Void p l`: no such table has all words of the set `l`. **`void_of_check`**: a certificate shows it.
* `triples p`: three words that serve one demand of `p`. They are the first known sets, as `p` comes once more only.
* `images p starts maps`: the starts under other names and in the other direction. **`images_void`**: they are void too.
* **`none_of`**: the whole refutation, from its certificates. `Two` and `Four`: the lists `0 1` and `0 1 2 3`.
-/

namespace Cleap.Tests.REP149

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Bij Reuse
open Absent (Word)
open REP128 (S₆ good₆ cut)

/-- The single letters. -/
def letters : List Nat := (List.range 6).map fun x => S₆.code [x]

/-- Whether the certificate refutes the known sets, each with the single letters. -/
noncomputable def check (p : Word) (known : Tree Nat) (starts steps : List Nat) : Bool :=
  Open.refuted S₆ 11 known (Open.bit (S₆.code p)) letters (cut starts []) steps

/-- All sets of some pieces. -/
def sets (l : List (List Nat × List Nat)) : List (List Nat) := l.flatMap fun x => cut x.1 []

/-- **No table has all words of the set.** -/
def Void (p : Word) (l : List Nat) : Prop :=
  ∀ F, Exact p (List.range 6) F → ¬ ∀ v ∈ S₆.words, S₆.code v ∈ l → F v

/-- What a known number says about all tables. -/
def Known (p : Word) (known : Tree Nat) : Prop :=
  ∀ n b, known.get n = some b → ∀ F, Exact p (List.range 6) F → Open.Alone.Dead S₆ F b

theorem void_of_check {p : Word} (hp : p.Nodup) (op : ∀ x ∈ p, x ∈ List.range 6) {known : Tree Nat} (hk : Known p known)
    {starts steps : List Nat} (h : check p known starts steps = true) : ∀ l ∈ cut starts [], Void p l := fun l hl F hF =>
  Open.Alone.refuted_sound good₆ (by decide) h hF.lone hp op (Open.bit_iff.mpr rfl) (fun n b e => hk n b e F hF)
    (fun v hv h => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp h
      have hx' : [x] ∈ S₆.words := good₆.all [x] (List.nodup_cons.mpr ⟨nofun, .nil⟩)
        (fun y hy => List.mem_singleton.mp hy ▸ hx) (Nat.succ_le_succ (Nat.zero_le 5))
      exact code_inj good₆ hx' hv e ▸ hF.lone.single hx) l hl

theorem void_of_checks {p : Word} (hp : p.Nodup) (op : ∀ x ∈ p, x ∈ List.range 6) {known : Tree Nat} (hk : Known p known)
    {l : List (List Nat × List Nat)} (h : ∀ x ∈ l, check p known x.1 x.2 = true) : ∀ s ∈ sets l, Void p s := fun s hs => by
  obtain ⟨x, hx, hs⟩ := List.mem_flatMap.mp hs
  exact void_of_check hp op hk (h x hx) s hs

/-! ## The words by their numbers -/

/-- The words, to look up. -/
def words : Tree Word := Tree.build 11 S₆.words

/-- The word with this number. -/
def word (n : Nat) : Word := (words.get n).getD []

theorem word_code {w : Word} (hw : w ∈ S₆.words) : word (S₆.code w) = w := by
  unfold word
  cases e : words.get (S₆.code w) with
  | none =>
    have : ∀ n < 1957, words.get n ≠ none := by decide +kernel
    exact (this _ (code_lt good₆ hw) e).elim
  | some v =>
    have h := Tree.get_at e
    have : (S₆.words.map S₆.code)[S₆.code w]? = some (S₆.code v) := by rw [List.getElem?_map, h]; rfl
    rw [good₆.apart, List.getElem?_range (code_lt good₆ hw)] at this
    exact (code_inj good₆ hw (List.mem_of_getElem? h) (Option.some.inj this)).symm

theorem word_mem (n : Nat) : word n ∈ S₆.words := by
  unfold word
  cases e : words.get n with
  | none => exact good₆.all [] .nil nofun (Nat.zero_le _)
  | some v => exact Tree.of_get e

/-! ## Three words for one demand -/

/-- The sets of three elements. -/
def threes : Word → List Word → List (List Word)
  | _, [] => []
  | p, w :: ws => (pairs ws).map (w :: ·) ++ threes p ws
where
  /-- The sets of two. -/
  pairs : List Word → List (List Word)
    | [] => []
    | v :: vs => vs.map (fun u => [v, u]) ++ pairs vs

/-- The words that serve the demand of `m` that `p` serves, without `p`. -/
def servers (p : Word) (m : Nat) : List Word :=
  (without m p :: inserts m (without m p)).filter fun w => !Absent.same w p

/-- Three words for one demand of `p`, by their numbers. -/
def triples (p : Word) : List (List Nat) := (List.range 6).flatMap fun m => (threes p (servers p m)).map (List.map S₆.code)

/-- What is wrong with a set of three numbers. -/
def bad (p : Word) : List Nat → Bool
  | [x, y, z] => Nat.beq (S₆.code (word x)) x && Nat.beq (S₆.code (word y)) y && Nat.beq (S₆.code (word z)) z &&
    !Nat.beq x y && !Nat.beq x z && !Nat.beq y z && (List.range 6).any fun m => Absent.same (without m (word x)) (without m p) &&
      Absent.same (without m (word y)) (without m p) && Absent.same (without m (word z)) (without m p)
  | _ => false

theorem void_of_bad {p : Word} : ∀ {l : List Nat}, bad p l = true → Void p l
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => nomatch h
  | [x, y, z], h => fun F hF hw => by
    simp only [bad, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨ex, ey⟩, ez⟩, xy⟩, xz⟩, yz⟩, m, hm, ⟨ea, eb⟩, ec⟩ := h
    have ex := Nat.eq_of_beq_eq_true ex
    have ey := Nat.eq_of_beq_eq_true ey
    have ez := Nat.eq_of_beq_eq_true ez
    have ne {a b : Nat} (ea : S₆.code (word a) = a) (eb : S₆.code (word b) = b) (h : Nat.beq a b = false) :
        word a ≠ word b := fun e => by
      rw [← ea, ← eb, e, Nat.beq_refl] at h; cases h
    exact hF.few m hm _ _ _ (hw _ (word_mem x) (by rw [ex]; exact .head _)) (hw _ (word_mem y) (by rw [ey]; exact .tail _ (.head _)))
      (hw _ (word_mem z) (by rw [ez]; exact .tail _ (.tail _ (.head _)))) (ne ex ey xy) (ne ex ez xz) (ne ey ez yz)
      (Absent.same_iff.mp ea) (Absent.same_iff.mp eb) (Absent.same_iff.mp ec)

/-- The known sets of a certificate: these triples, and then the sets `l`. -/
noncomputable def after (p : Word) (l : List (List Nat)) : Tree Nat := Tree.build 11 ((triples p ++ l).map (Open.owns 1957))

theorem after_known {p : Word} (ht : ∀ l ∈ triples p, Void p l) {l : List (List Nat)} (h : ∀ s ∈ l, Void p s) :
    Known p (after p l) := fun n b e F hF => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (Tree.of_get e)
  exact Open.Alone.dead_of ((List.mem_append.mp hs).elim (ht s) (h s) F hF)

/-! ## Names -/

/-- A word under other names: letter `x` becomes the letter at place `x` of `s`. The number says whether it is read backwards. -/
def image (s : Word) (b : Nat) (w : Word) : Word :=
  bif Nat.beq b 0 then w.map fun x => s.getD x 0 else (w.map fun x => s.getD x 0).reverse

/-- Whether these are names for all letters that leave `p` as it is. -/
def keeps (p s : Word) (b : Nat) : Bool := Nat.beq s.length 6 && Absent.same (image s b p) p

/-- The starts under other names. Three numbers say which start, which names, and which direction. Names that change `p` are
left out. -/
def images (p : Word) (starts : List (List Nat)) : List Nat → List (List Nat)
  | i :: s :: b :: r => bif keeps p (word s) b then
      match starts[i]? with
      | some l => (l.map fun n => S₆.code (image (word s) b (word n))) :: images p starts r
      | none => images p starts r
    else images p starts r
  | _ => []

section
variable {s : Word} (hs : s ∈ S₆.words) (h₆ : s.length = 6)
include hs h₆

theorem at_ {x : Nat} (hx : x ∈ List.range 6) : s.getD x 0 ∈ List.range 6 := by
  have h : x < s.length := h₆ ▸ List.mem_range.mp hx
  rw [← List.getElem_eq_getD (h := h)]
  exact (good₆.only s hs).2.1 _ (List.getElem_mem h)

theorem names_inj : ∀ x ∈ List.range 6, ∀ y ∈ List.range 6, s.getD x 0 = s.getD y 0 → x = y := fun x hx y hy e => by
  have hx : x < s.length := h₆ ▸ List.mem_range.mp hx
  have hy : y < s.length := h₆ ▸ List.mem_range.mp hy
  rw [← List.getElem_eq_getD (h := hx), ← List.getElem_eq_getD (h := hy)] at e
  exact (good₆.only s hs).1.getElem_inj.mp e

theorem names_onto : ∀ y ∈ List.range 6, ∃ x ∈ List.range 6, s.getD x 0 = y := fun y hy => by
  obtain ⟨hn, ho, _⟩ := good₆.only s hs
  have h : y ∈ s := Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hn⟩) (xs := List.range 6) fun x hx =>
      (List.mem_cons.mp hx).elim (· ▸ hy) (ho x)
    rw [List.length_cons, h₆] at this
    exact absurd this (by decide)
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, List.mem_range.mpr (h₆ ▸ hi), by rw [← List.getElem_eq_getD (h := hi), e]⟩

/-- The image of a table is a table. -/
theorem image_exact {p : Word} (op : ∀ x ∈ p, x ∈ List.range 6) {b : Nat} (e : image s b p = p) {F : Word → Prop}
    (h : Exact p (List.range 6) F) : Exact p (List.range 6) fun w => (∀ x ∈ w, x ∈ List.range 6) ∧ F (image s b w) := by
  unfold image at e ⊢
  cases c : Nat.beq b 0 with
  | true =>
    rw [c] at e
    replace e : (p.map fun x => s.getD x 0) = p := e
    exact Exact.onto (σ := fun x => s.getD x 0) (e.symm ▸ h) (names_inj hs h₆) (names_onto hs h₆) (fun x => at_ hs h₆) op
  | false =>
    rw [c] at e
    replace e : (p.map fun x => s.getD x 0).reverse = p := e
    have e : (p.map fun x => s.getD x 0) = p.reverse :=
      (List.reverse_reverse (p.map fun x => s.getD x 0)).symm.trans (congrArg List.reverse e)
    exact Exact.onto (σ := fun x => s.getD x 0) (e.symm ▸ h.back) (names_inj hs h₆) (names_onto hs h₆) (fun x => at_ hs h₆) op

theorem image_mem {b : Nat} {w : Word} (hw : w ∈ S₆.words) : image s b w ∈ S₆.words := by
  obtain ⟨hn, ho, hl⟩ := good₆.only w hw
  have hn := nodup_map hn fun x hx y hy => names_inj hs h₆ x (ho x hx) y (ho y hy)
  have ho : ∀ y ∈ w.map fun x => s.getD x 0, y ∈ List.range 6 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact at_ hs h₆ (ho x hx)
  have hl : (w.map fun x => s.getD x 0).length ≤ S₆.long := by rw [List.length_map]; exact hl
  unfold image
  cases Nat.beq b 0 with
  | true => exact good₆.all _ hn ho hl
  | false =>
    have ho := fun x hx => ho x (List.mem_reverse.mp hx)
    exact good₆.all _ (nodup_back.mpr hn) ho (Nat.le_trans (Nat.le_of_eq List.length_reverse) hl)

end

/-- **Under other names, and in the other direction, a set stays void.** -/
theorem images_void {p : Word} (op : ∀ x ∈ p, x ∈ List.range 6) {starts : List (List Nat)} (h : ∀ l ∈ starts, Void p l) :
    ∀ {maps : List Nat}, ∀ l ∈ images p starts maps, Void p l
  | [], _, hl | [_], _, hl | [_, _], _, hl => nomatch hl
  | i :: s :: b :: r, l, hl => by
    have ih := images_void op h (maps := r) l
    replace hl : l ∈ (bif keeps p (word s) b then
      match starts[i]? with
      | some l => (l.map fun n => S₆.code (image (word s) b (word n))) :: images p starts r
      | none => images p starts r
    else images p starts r) := hl
    cases c : keeps p (word s) b with
    | false => rw [c] at hl; exact ih hl
    | true =>
      rw [c] at hl
      cases e : starts[i]? with
      | none => rw [e] at hl; exact ih hl
      | some k =>
        rw [e] at hl
        rcases List.mem_cons.mp hl with rfl | hl
        · obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp c
          have h₆ := Nat.eq_of_beq_eq_true c₁
          have hs := word_mem s
          exact fun F hF hw => h k (List.mem_of_getElem? e) _ (image_exact hs h₆ op (Absent.same_iff.mp c₂) hF)
            fun v hv hc => ⟨(good₆.only v hv).2.1,
              hw _ (image_mem hs h₆ hv) (List.mem_map.mpr ⟨_, hc, by rw [word_code hv]⟩)⟩
        · exact ih hl

/-- **The whole refutation.** The parts refute the starts, the starts under other names all arrangements, and with these no set
of words is left. -/
theorem none_of {p : Word} (hp : p.Nodup) (op : ∀ x ∈ p, x ∈ List.range 6) (ht : (triples p).all (bad p) = true)
    {parts starts tops : List (List Nat × List Nat)} {maps last : List Nat}
    (h₁ : ∀ x ∈ parts, check p (after p []) x.1 x.2 = true)
    (h₂ : ∀ x ∈ starts, check p (after p (sets parts)) x.1 x.2 = true)
    (h₃ : ∀ x ∈ tops, check p (after p (images p (sets starts) maps)) x.1 x.2 = true)
    (h₄ : check p (after p (images p (sets starts) maps ++ sets tops)) [0] last = true) {F : Word → Prop} :
    ¬ Exact p (List.range 6) F := fun hF => by
  have ht : ∀ l ∈ triples p, Void p l := fun l hl => void_of_bad (List.all_eq_true.mp ht l hl)
  have v₁ := void_of_checks hp op (after_known (l := []) ht fun _ h => nomatch h) h₁
  have v₂ := images_void op (void_of_checks hp op (after_known ht v₁) h₂) (maps := maps)
  have v₃ := void_of_checks hp op (after_known ht v₂) h₃
  exact void_of_check hp op (after_known ht fun s hs => (List.mem_append.mp hs).elim (v₂ s) (v₃ s)) h₄ []
    (List.mem_singleton_self _) F hF fun _ _ h => nomatch h

/-! ## The two words -/

namespace Two
/-- The absent list. -/
abbrev p : Word := [0, 1]
/-- `check` for it. -/
noncomputable abbrev check := REP149.check p
/-- `after` for it. -/
noncomputable abbrev after := REP149.after p
/-- The known sets of the parts. -/
noncomputable def first : Tree Nat := after []
theorem triples_bad : (triples p).all (bad p) = true ∧ (triples p).length = 4 := by decide +kernel
end Two

namespace Four
/-- The absent list. -/
abbrev p : Word := [0, 1, 2, 3]
/-- `check` for it. -/
noncomputable abbrev check := REP149.check p
/-- `after` for it. -/
noncomputable abbrev after := REP149.after p
/-- The known sets of the parts. -/
noncomputable def first : Tree Nat := after []
theorem triples_bad : (triples p).all (bad p) = true ∧ (triples p).length = 36 := by decide +kernel
end Four

end Cleap.Tests.REP149
