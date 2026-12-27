import Cleap.Bridge.REP62Search
import Cleap.Bridge.REP74Sound

/-!
# Cleap.Bridge.REP94Marks: a list of words as one number (step REP94)

doc/TASK-LEAN-AFTER-976.md. To compare two lists of some hundred words one pair at a time costs the kernel gigabytes. Here
a list is one number with a bit for each word, so that one look says whether a word is in it.

* `key`: the number of a word, for letters below `b`. `key_inj`: different words have different numbers.
* `within`, `beyond`, `fresh`: whether a list is part of another one, is not, and has no word twice.
* **`marks`**: the bits of all words of a list. **`marked_iff`**: a word is in the list if and only if its bit is set.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Absent

/-- The number of a word, in base `b` after a leading `1`. -/
def key (b : Nat) : Word → Nat
  | [] => 1
  | x :: w => key b w * b + x

theorem key_pos {b : Nat} (hb : 0 < b) : ∀ w : Word, 0 < key b w
  | [] => Nat.one_pos
  | _ :: w => Nat.lt_of_lt_of_le (Nat.mul_pos (key_pos hb w) hb) (Nat.le_add_right _ _)

theorem key_inj {b : Nat} (hb : 1 < b) : ∀ {v w : Word}, (∀ x ∈ v, x < b) → (∀ x ∈ w, x < b) → key b v = key b w → v = w
  | [], [], _, _, _ => rfl
  | [], x :: w, _, _, e => absurd e (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb
      (Nat.le_mul_of_pos_left b (key_pos (Nat.lt_of_succ_lt hb) w))) (Nat.le_add_right _ x)))
  | x :: v, [], _, _, e => absurd e.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb
      (Nat.le_mul_of_pos_left b (key_pos (Nat.lt_of_succ_lt hb) v))) (Nat.le_add_right _ x)))
  | x :: v, y :: w, hv, hw, e => by
    have hx := hv x List.mem_cons_self
    have hy := hw y List.mem_cons_self
    have hb₀ := Nat.lt_of_succ_lt hb
    have e : key b v * b + x = key b w * b + y := e
    have e₁ : x = y := by
      have := congrArg (· % b) e
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact this
    subst e₁
    rw [key_inj hb (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (Nat.eq_of_mul_eq_mul_right hb₀ (Nat.add_right_cancel e))]

/-- One bit for each word. -/
def marks (b : Nat) : List Word → Nat
  | [] => 0
  | w :: l => Nat.lor (Nat.shiftLeft 1 (key b w)) (marks b l)

theorem bit_marks {b k : Nat} : ∀ {l : List Word}, (marks b l).testBit k = true ↔ ∃ w ∈ l, key b w = k
  | [] => ⟨fun h => (by rw [marks, Nat.zero_testBit] at h; cases h), fun ⟨_, h, _⟩ => nomatch h⟩
  | w :: l => by
    refine Search.lor_bit.trans ⟨fun h => ?_, fun ⟨v, hv, e⟩ => ?_⟩
    · rcases h with h | h
      · exact ⟨w, List.mem_cons_self, (Search.one_bit.mp h).symm⟩
      · obtain ⟨v, hv, e⟩ := bit_marks.mp h
        exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact .inl (Search.one_bit.mpr e.symm)
      · exact .inr (bit_marks.mpr ⟨v, hv, e⟩)

/-- Whether a word is one of those that are marked. -/
def marked (b m : Nat) (w : Word) : Bool := m.testBit (key b w)

/-- All letters are below `b`. -/
def lettersBelow (b : Nat) (l : List Word) : Bool := l.all fun w => w.all (Nat.blt · b)

theorem letters_of {b : Nat} {l : List Word} (h : lettersBelow b l = true) {w : Word} (hw : w ∈ l) : ∀ x ∈ w, x < b :=
  fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h w hw) x hx)

/-- **One look is enough.** -/
theorem marked_iff {b : Nat} (hb : 1 < b) {l : List Word} (hl : lettersBelow b l = true) {w : Word}
    (hw : ∀ x ∈ w, x < b) : marked b (marks b l) w = true ↔ w ∈ l :=
  bit_marks.trans ⟨fun ⟨_, hv, e⟩ => key_inj hb (letters_of hl hv) hw e ▸ hv, fun h => ⟨w, h, rfl⟩⟩

/-- Whether all words of one list are in the other one. -/
def within (b : Nat) (l l' : List Word) : Bool :=
  lettersBelow b l && lettersBelow b l' && (fun m => l.all (marked b m)) (marks b l')

theorem within_iff {b : Nat} (hb : 1 < b) {l l' : List Word} (h : within b l l' = true) : ∀ w ∈ l, w ∈ l' := fun w hw => by
  obtain ⟨h, h₃⟩ := and_iff.mp h
  obtain ⟨h₁, h₂⟩ := and_iff.mp h
  exact (marked_iff hb h₂ (letters_of h₁ hw)).mp (List.all_eq_true.mp h₃ w hw)

/-- Whether some word of one list isn't in the other one. -/
def beyond (b : Nat) (l l' : List Word) : Bool :=
  lettersBelow b l && lettersBelow b l' && (fun m => l.any fun w => !marked b m w) (marks b l')

theorem beyond_iff {b : Nat} (hb : 1 < b) {l l' : List Word} (h : beyond b l l' = true) : ¬ ∀ w ∈ l, w ∈ l' := fun all => by
  obtain ⟨h, h₃⟩ := and_iff.mp h
  obtain ⟨h₁, h₂⟩ := and_iff.mp h
  obtain ⟨w, hw, e⟩ := List.any_eq_true.mp h₃
  rw [(marked_iff hb h₂ (letters_of h₁ hw)).mpr (all w hw)] at e
  cases e

/-- Whether no word comes twice: `m` has the bits of those before. -/
def fresh (b : Nat) : Nat → List Word → Bool
  | _, [] => true
  | m, w :: l => !marked b m w && fresh b (Nat.lor (Nat.shiftLeft 1 (key b w)) m) l

theorem fresh_iff {b : Nat} : ∀ {l : List Word} {m : Nat}, fresh b m l = true → l.Nodup ∧ ∀ w ∈ l, marked b m w = false
  | [], _, _ => ⟨.nil, nofun⟩
  | w :: l, m, h => by
    obtain ⟨h₁, h₂⟩ := and_iff.mp h
    obtain ⟨d, q⟩ := fresh_iff h₂
    refine ⟨List.nodup_cons.mpr ⟨fun hw => ?_, d⟩, fun v hv => ?_⟩
    · have : marked b (Nat.lor (Nat.shiftLeft 1 (key b w)) m) w = true := Search.lor_bit.mpr (.inl (Search.one_bit.mpr rfl))
      exact nomatch (q w hw).symm.trans this
    · rcases List.mem_cons.mp hv with rfl | hv
      · cases e : marked b m v with
        | true => rw [e] at h₁; cases h₁
        | false => rfl
      · cases e : marked b m v with
        | true => exact nomatch (q v hv).symm.trans (Search.lor_bit.mpr (.inr e))
        | false => rfl

/-- The words of a tree, from left to right. -/
def Tree.words {β : Type} : Tree β → List β
  | .leaf x => [x]
  | .two l r => l.words ++ r.words

theorem Tree.at_mem {β : Type} : ∀ (t : Tree β) (i : Nat), t.at i ∈ t.words
  | .leaf _, _ => List.mem_cons_self
  | .two l r, i => by
    unfold Tree.at
    cases Nat.beq (i % 2) 0 with
    | true => exact List.mem_append_left _ (l.at_mem _)
    | false => exact List.mem_append_right _ (r.at_mem _)

end Cleap.Trace.Obs.FieldsEnv.Absent
