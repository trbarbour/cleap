import Cleap.Bridge.REP74Table
import Cleap.Bridge.REP74Check

/-!
# Cleap.Bridge.REP74Sound: the check of step REP74 is sound (step REP74)

doc/TASK-LEAN-AFTER-867.md.

* `Known`: the table has all words of the given faces.
* **`sift_sound`**: `sift` leaves out only lists of faces that no table can have.
* `Holds`: what the bits of a state say about a table. `dead`: a word with a demand that is taken isn't there, unless it was
  chosen before. `branch_sound`, `ask_sound`, `sweep_sound`: no step loses a table.
* **`Case.sound`, `allOk_sound`**: if the check succeeds, no table without `w` has the words of the faces.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Absent

/-! ## What the tests on words say -/

theorem beq_iff {x y : Nat} : Nat.beq x y = true ↔ x = y := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl x⟩

theorem same_iff : ∀ {a b : Word}, same a b = true ↔ a = b
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨nofun, nofun⟩
  | _ :: _, [] => ⟨nofun, nofun⟩
  | x :: a, y :: b => by
    unfold same
    cases e : Nat.beq x y with
    | true =>
      cases beq_iff.mp e
      exact ⟨fun h => congrArg _ (same_iff.mp h), fun h => same_iff.mpr (List.cons.inj h).2⟩
    | false => exact ⟨nofun, fun h => by rw [beq_iff.mpr (List.cons.inj h).1] at e; cases e⟩

theorem not_same {a b : Word} (h : (!same a b) = true) : a ≠ b := fun e => by rw [same_iff.mpr e] at h; cases h

theorem has_iff {x : Nat} : ∀ {l : Word}, has x l = true ↔ x ∈ l
  | [] => ⟨nofun, nofun⟩
  | y :: l => by
    unfold has
    cases e : Nat.beq x y with
    | true => exact ⟨fun _ => beq_iff.mp e ▸ List.mem_cons_self, fun _ => rfl⟩
    | false =>
      exact ⟨fun h => List.mem_cons_of_mem _ (has_iff.mp h), fun h => (List.mem_cons.mp h).elim
        (fun h => by rw [beq_iff.mpr h] at e; cases e) has_iff.mpr⟩

theorem not_has {x : Nat} {l : Word} (h : (!has x l) = true) : x ∉ l := fun e => by rw [has_iff.mpr e] at h; cases h

theorem era_eq {m : Nat} : ∀ w : Word, era m w = without m w
  | [] => rfl
  | x :: w => by
    unfold era
    cases e : Nat.beq x m with
    | true => cases beq_iff.mp e; exact (era_eq w).trans without_same.symm
    | false =>
      exact (congrArg _ (era_eq w)).trans (without_other fun h => by rw [beq_iff.mpr h] at e; cases e).symm

theorem mem_puts {m : Nat} : ∀ {p q : Word}, p ++ m :: q ∈ puts m (p ++ q)
  | [], [] => List.mem_cons_self
  | [], _ :: _ => List.mem_cons_self
  | _ :: _, _ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, mem_puts, rfl⟩)

theorem and_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff

theorem fine_iff {n c : Nat} : ∀ {u : Word}, fine n c u = true → u.Nodup ∧ ∀ x ∈ u, x ≤ n ∧ x ≠ c
  | [], _ => ⟨.nil, nofun⟩
  | x :: u, h => by
    obtain ⟨h, h₄⟩ := and_iff.mp h
    obtain ⟨h, h₃⟩ := and_iff.mp h
    obtain ⟨h₁, h₂⟩ := and_iff.mp h
    obtain ⟨a, b⟩ := fine_iff h₄
    refine ⟨List.nodup_cons.mpr ⟨not_has h₃, a⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨Nat.le_of_ble_eq_true h₁, fun e => by rw [beq_iff.mpr e] at h₂; cases h₂⟩
    · exact b y hy

theorem lacks_iff {m : Nat} {p : Word} : ∀ {is : Word}, lacks m p is = true → ∃ i ∈ is, i ≠ m ∧ i ∉ p
  | [], h => nomatch h
  | i :: is, h => by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨a, b⟩ := and_iff.mp h
      exact ⟨i, List.mem_cons_self, (fun e => by rw [beq_iff.mpr e] at a; cases a), not_has b⟩
    · obtain ⟨j, hj, r⟩ := lacks_iff h
      exact ⟨j, List.mem_cons_of_mem _ hj, r⟩

/-! ## Stores -/

theorem Tree.all_at {β : Type} {p : β → Bool} : ∀ {t : Tree β}, t.all p = true → ∀ i, p (t.at i) = true
  | .leaf _, h, _ => h
  | .two l r, h, i => by
    obtain ⟨a, b⟩ := and_iff.mp h
    unfold Tree.at
    cases Nat.beq (i % 2) 0 with
    | true => exact Tree.all_at a _
    | false => exact Tree.all_at b _

theorem Trie.all_find {p : Word → Entry → Bool} : ∀ {t : Trie} {path : Word}, t.all p path = true → ∀ {v e},
    t.find v = some e → p (path.reverse ++ v) e = true
  | .no, _, _, _, _, h => nomatch h
  | .alt _ _ _ _, _, _, [], _, h => nomatch h
  | .alt y o d n, path, h, x :: xs, e, hf => by
    obtain ⟨h, hn⟩ := and_iff.mp h
    obtain ⟨ho, hd⟩ := and_iff.mp h
    unfold Trie.find at hf
    cases c : Nat.beq x y with
    | false => rw [c] at hf; exact Trie.all_find hn hf
    | true =>
      rw [c] at hf
      cases beq_iff.mp c
      match xs, hf with
      | [], hf =>
        cases (show o = some e from hf)
        exact ho
      | z :: zs, hf =>
        have := Trie.all_find hd (show d.find (z :: zs) = some e from hf)
        rwa [List.reverse_cons, List.append_assoc] at this

/-! ## Faces -/

section
variable {ts : List (Tree Word)} {n : Nat} {ws : List Word} {w inside : Word}

/-- The table has all words of the faces. -/
def Known (ts : List (Tree Word)) (ws : List Word) (fs : List Face) : Prop := ∀ k i, look ts fs k i ∈ ws

/-- The letters up to `n`. -/
abbrev Upto (n : Nat) : List Nat := List.range (n + 1)

theorem upto {m n : Nat} : m ∈ Upto n ↔ m ≤ n := List.mem_range.trans Nat.lt_succ_iff

variable (S : Surplus ws w (Upto n)) (hi : ∀ i ∈ inside, i ∈ w)
include S hi

theorem Hint.ok_sound {fs : List Face} {h : Hint} (ok : h.ok ts n inside fs = true) : ¬ Known ts ws fs := fun K => by
  obtain ⟨hm, ok⟩ := and_iff.mp ok
  obtain ⟨ok, hl⟩ := and_iff.mp ok
  obtain ⟨ne, e⟩ := and_iff.mp ok
  have e := same_iff.mp e
  rw [era_eq, era_eq] at e
  obtain ⟨i, h₁, h₂, h₃⟩ := lacks_iff hl
  exact not_same ne (S.once (upto.mpr (Nat.le_of_ble_eq_true hm)) (K _ _) (K _ _) e fun e' =>
    h₃ (mem_without.mp (e' ▸ mem_without.mpr ⟨hi i h₁, h₂⟩)).1)

/-- **`sift` leaves out only what cannot be.** -/
theorem sift_sound {fs : List Face} (K : Known ts ws fs) : ∀ {l : List (List Face)} {hs : List (Option Hint)},
    fs ∈ l → fs ∈ sift ts n inside l hs
  | gs :: r, [], h => (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sift_sound K h)
  | gs :: r, none :: _, h =>
    (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sift_sound K h)
  | gs :: r, some o :: hs, h => by
    unfold sift
    cases c : o.ok ts n inside gs with
    | true =>
      refine (List.mem_cons.mp h).elim (fun e => ?_) fun h => sift_sound K h
      exact (Hint.ok_sound S hi c (e ▸ K)).elim
    | false => exact (List.mem_cons.mp h).elim (· ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (sift_sound K h)

omit hi

/-! ## The book -/

variable {b : Book} (hb : b.ok n inside w = true)

/-- What the bits of the state `s` say about the table. -/
def Holds (ws : List Word) (inside : Word) (b : Book) (s : Nat) : Prop :=
  ∀ i, s.testBit i = true → match b.bits.at i with
    | .full c u => ∃ x ∈ ws, without c x = u ∧ (misses x inside = true ∨ ∃ e, b.entries.find x = some e ∧ s.testBit e.bit = true)
    | .out v => v ∉ ws
    | .here _ => True

omit S in
theorem setBits_iff {i : Nat} : ∀ {bs : List Nat}, (setBits bs).testBit i = true ↔ i ∈ bs
  | [] => ⟨(fun h => by rw [setBits, Nat.zero_testBit] at h; cases h), nofun⟩
  | b :: bs => by
    show (2 ^ b ||| setBits bs).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true_iff, setBits_iff, Nat.testBit_two_pow, decide_eq_true_iff, List.mem_cons]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl

omit S in
theorem allServe_mem {bits : Tree Bit} {v : Word} {i : Nat} : ∀ {bs : List Nat}, allServe bits v bs = true → i ∈ bs →
    serves v (bits.at i) = true
  | _ :: _, h, hi => (List.mem_cons.mp hi).elim (fun e => e ▸ (and_iff.mp h).1) (allServe_mem (and_iff.mp h).2)

/-- What `entryOk` says. -/
structure Sound (inside : Word) (b : Book) (v : Word) (e : Entry) : Prop where
  full : misses v inside = false
  conf : ∀ i, e.conf.testBit i = true → ∃ c u, b.bits.at i = .full c u ∧ without c v = u
  own : ∀ i, e.own.testBit i = true ↔ i = e.bit
  here : ∃ x, b.bits.at e.bit = .here x

include hb

omit S in
theorem sound {v : Word} {e : Entry} (h : b.entries.find v = some e) : Sound inside b v e := by
  have h : entryOk inside b.bits v e = true := Trie.all_find (path := []) (and_iff.mp (and_iff.mp (and_iff.mp hb).1).1).2 h
  obtain ⟨h, h₅⟩ := and_iff.mp h
  obtain ⟨h, h₄⟩ := and_iff.mp h
  obtain ⟨h, h₃⟩ := and_iff.mp h
  obtain ⟨h₁, h₂⟩ := and_iff.mp h
  refine ⟨?_, fun i hi => ?_, fun i => ?_, ?_⟩
  · cases c : misses v inside with
    | false => rfl
    | true => rw [c] at h₁; cases h₁
  · rw [beq_iff.mp h₂] at hi
    have := allServe_mem h₃ (setBits_iff.mp hi)
    match e : b.bits.at i with
    | .full c u =>
      rw [e] at this
      exact ⟨c, u, rfl, (era_eq v).symm.trans (same_iff.mp this)⟩
    | .here _ => rw [e] at this; cases this
    | .out _ => rw [e] at this; cases this
  · rw [beq_iff.mp h₄, Nat.testBit_two_pow, decide_eq_true_iff]
    exact ⟨Eq.symm, Eq.symm⟩
  · match e' : b.bits.at e.bit with
    | .here x => exact ⟨x, rfl⟩
    | .full _ _ => rw [e'] at h₅; cases h₅
    | .out _ => rw [e'] at h₅; cases h₅

/-- **A word whose demand is taken is not there, unless it was chosen itself.** -/
theorem dead {s : Nat} (H : Holds ws inside b s) {v : Word} (hv : v ∈ ws) {e : Entry} (h : b.entries.find v = some e)
    (hc : Nat.land e.conf s ≠ 0) : Nat.land e.own s ≠ 0 := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hc
  have hi : (e.conf &&& s).testBit i = true := hi
  rw [Nat.testBit_and] at hi
  obtain ⟨h₁, h₂⟩ := and_iff.mp hi
  have E := sound hb h
  obtain ⟨c, u, f, hu⟩ := E.conf i h₁
  have H := H i h₂
  have B := Tree.all_at (and_iff.mp (and_iff.mp (and_iff.mp hb).1).1).1 i
  rw [f] at H B
  obtain ⟨hc, hw⟩ := and_iff.mp B
  obtain ⟨x, hx, hxu, H⟩ := H
  have : v = x := S.once (upto.mpr (Nat.le_of_ble_eq_true hc)) hv hx (hu.trans hxu.symm) fun e' =>
    not_same hw ((hu.symm.trans e').trans (era_eq w).symm)
  subst this
  rcases H with H | ⟨e', h', H⟩
  · rw [E.full] at H; cases H
  · cases h.symm.trans h'
    intro z
    have : (e.own &&& s).testBit e.bit = true := by
      rw [Nat.testBit_and]; exact and_iff.mpr ⟨(E.own _).mpr rfl, H⟩
    rw [show e.own &&& s = 0 from z, Nat.zero_testBit] at this
    cases this

omit S in
/-- The state after the choice of `v`. -/
theorem choose {s : Nat} (H : Holds ws inside b s) {v : Word} (hv : v ∈ ws) {e : Entry} (h : b.entries.find v = some e) :
    Holds ws inside b (Nat.lor e.own (Nat.lor e.conf s)) := by
  have E := sound hb h
  have T (i) : (Nat.lor e.own (Nat.lor e.conf s)).testBit i = true ↔
      i = e.bit ∨ e.conf.testBit i = true ∨ s.testBit i = true := by
    show (e.own ||| (e.conf ||| s)).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true_iff, Bool.or_eq_true_iff, E.own]
  intro i hi
  rcases (T i).mp hi with rfl | hi | hi
  · obtain ⟨x, f⟩ := E.here
    rw [f]; trivial
  · obtain ⟨c, u, f, hu⟩ := E.conf i hi
    rw [f]
    exact ⟨v, hv, hu, .inr ⟨e, h, (T _).mpr (.inl rfl)⟩⟩
  · have H := H i hi
    match f : b.bits.at i, H with
    | .full c u, H =>
      obtain ⟨x, hx, hu, H⟩ := H
      exact ⟨x, hx, hu, H.imp id fun ⟨e', h', H⟩ => ⟨e', h', (T _).mpr (.inr (.inr H))⟩⟩
    | .out _, H => exact H
    | .here _, _ => trivial

/-- If none of the states after `branch` can be, neither can the goals before, and none of the `kids` is there. -/
theorem branch_sound {s : Nat} : ∀ {ks : List (Nat × Nat)} {gs gs' : List Nat}, branch s ks gs = some gs' →
    (∀ g ∈ gs', ¬ Holds ws inside b g) → (∀ g ∈ gs, ¬ Holds ws inside b g) ∧
      (Holds ws inside b s → ∀ v ∈ ws, ∀ e, b.entries.find v = some e → (e.conf, e.own) ∉ ks)
  | [], _, _, h, N => by cases h; exact ⟨N, fun _ _ _ _ _ => List.not_mem_nil⟩
  | k :: ks, gs, gs', h, N => by
    unfold branch at h
    cases c : Nat.beq (Nat.land k.1 s) 0 with
    | true =>
      rw [c] at h
      obtain ⟨N, K⟩ := branch_sound h N
      refine ⟨fun g hg => N g (List.mem_cons_of_mem _ hg), fun H v hv e he hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact N _ List.mem_cons_self (choose hb H hv he)
      · exact K H v hv e he hk
    | false =>
      rw [c] at h
      cases c' : Nat.beq (Nat.land k.2 s) 0 with
      | false => rw [c'] at h; cases h
      | true =>
        rw [c'] at h
        obtain ⟨N, K⟩ := branch_sound h N
        refine ⟨N, fun H v hv e he hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact dead S hb H hv he (fun z => by rw [beq_iff.mpr z] at c; cases c) (beq_iff.mp c')
        · exact K H v hv e he hk

omit S hb in
theorem covers_sound {but : Option Word} {out : Nat} {v : Word} (hv : v ≠ w) (hp : ∀ p, but = some p → v ≠ p) :
    ∀ {vs : List Word} {ks : List (Nat × Nat)}, covers w b.bits b.entries but out vs ks = true → v ∈ vs →
      (out ≠ 0 ∧ b.bits.at out = .out v) ∨ ∃ e, b.entries.find v = some e ∧ (e.conf, e.own) ∈ ks
  | x :: vs, ks, h, hm => by
    unfold covers at h
    cases c : skip w but x with
    | true =>
      rw [c] at h
      refine (List.mem_cons.mp hm).elim (fun e => ?_) fun hm => covers_sound hv hp h hm
      subst e
      rcases Bool.or_eq_true_iff.mp c with c | c
      · exact (hv (same_iff.mp c)).elim
      · match but, hp, c with
        | some p, hp, c => exact (hp p rfl (same_iff.mp c)).elim
    | false =>
      rw [c] at h
      match f : b.entries.find x, ks with
      | none, ks =>
        rw [f] at h
        obtain ⟨h, h₃⟩ := and_iff.mp h
        obtain ⟨h₁, h₂⟩ := and_iff.mp h
        refine (List.mem_cons.mp hm).elim (fun e => ?_) fun hm => covers_sound hv hp h₃ hm
        subst e
        refine .inl ⟨(fun z => by rw [beq_iff.mpr z] at h₁; cases h₁), ?_⟩
        match g : b.bits.at out with
        | .out y => rw [g] at h₂; exact congrArg _ (same_iff.mp h₂).symm
        | .full _ _ => rw [g] at h₂; cases h₂
        | .here _ => rw [g] at h₂; cases h₂
      | some e, [] => rw [f] at h; cases h
      | some e, k :: ks =>
        rw [f] at h
        obtain ⟨h, h₃⟩ := and_iff.mp h
        obtain ⟨h₁, h₂⟩ := and_iff.mp h
        refine (List.mem_cons.mp hm).elim (fun e' => ?_) fun hm =>
          (covers_sound hv hp h₃ hm).imp id fun ⟨e, he, hk⟩ => ⟨e, he, List.mem_cons_of_mem _ hk⟩
        subst e'
        refine .inr ⟨e, f, ?_⟩
        rw [← beq_iff.mp h₁, ← beq_iff.mp h₂]
        exact List.mem_cons_self

variable (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ Upto n)
include hw ho

theorem ask_sound {i s : Nat} {gs gs' : List Nat} (h : ask (b.clauses.at i) s gs = some gs')
    (N : ∀ g ∈ gs', ¬ Holds ws inside b g) : ∀ g ∈ s :: gs, ¬ Holds ws inside b g := by
  have C := Tree.all_at (and_iff.mp (and_iff.mp hb).1).2 i
  generalize b.clauses.at i = c at h C
  obtain ⟨C, hc⟩ := and_iff.mp C
  obtain ⟨C, h₂⟩ := and_iff.mp C
  obtain ⟨hm, hf⟩ := and_iff.mp C
  have hm := upto.mpr (Nat.le_of_ble_eq_true hm)
  obtain ⟨hf, hs⟩ := fine_iff hf
  unfold ask at h
  cases t : (Nat.testBit s c.out || Nat.beq c.out 0) with
  | false => rw [t] at h; cases h
  | true =>
    rw [t] at h
    obtain ⟨N, K⟩ := branch_sound S hb h N
    refine fun g hg => (List.mem_cons.mp hg).elim (fun e => e ▸ fun H => ?_) (N g)
    -- the word that the demand asks for
    obtain ⟨v, hv, hp, e⟩ : ∃ v ∈ ws, (∀ p, c.but = some p → v ≠ p) ∧ without c.letter v = c.rest := by
      match d : c.but with
      | none =>
        obtain ⟨v, hv, e⟩ := S.each hm hf fun x hx => ⟨upto.mpr (hs x hx).1, (hs x hx).2⟩
        exact ⟨v, hv, nofun, e⟩
      | some p =>
        rw [d] at h₂
        obtain ⟨v, hv, ne, e⟩ := S.other hw ho hm p
        exact ⟨v, hv, fun _ e => Option.some.inj e ▸ ne, e.trans ((era_eq w).symm.trans (same_iff.mp h₂).symm)⟩
    have : v ∈ c.rest :: puts c.letter c.rest := by
      rcases put_in (S.nodup v hv) e with e | ⟨p, q, e, e'⟩
      · exact e ▸ List.mem_cons_self
      · rw [e, e']; exact List.mem_cons_of_mem _ mem_puts
    rcases covers_sound (fun (e : v = w) => S.absent (e ▸ hv)) hp hc this with ⟨z, f⟩ | ⟨e, he, hk⟩
    · rcases Bool.or_eq_true_iff.mp t with t | t
      · have := H _ t
        rw [f] at this
        exact this hv
      · exact z (beq_iff.mp t)
    · exact K H v hv e he hk

theorem sweep_sound : ∀ {is gs : List Nat}, sweep b.clauses is gs = true → ∀ g ∈ gs, ¬ Holds ws inside b g
  | [], [], _ => nofun
  | _ :: _, [], _ => nofun
  | [], _ :: _, h => nomatch h
  | i :: is, s :: gs, h => by
    unfold sweep at h
    match e : ask (b.clauses.at i) s gs with
    | none => rw [e] at h; cases h
    | some gs' =>
      rw [e] at h
      exact ask_sound S hb hw ho e (sweep_sound h)

omit hw ho hb in
theorem claims_sound {fs : List Face} (K : Known ts ws fs) : ∀ {cs : List Claim},
    claimsOk ts n inside w fs b.bits cs = true → ∀ c ∈ cs, match b.bits.at c.bit with
      | .full m u => ∃ x ∈ ws, without m x = u ∧ misses x inside = true
      | .out v => v ∉ ws
      | .here _ => True
  | c :: cs, h, d, hd => by
    obtain ⟨h, h'⟩ := and_iff.mp h
    rcases List.mem_cons.mp hd with rfl | hd
    · unfold claimOk at h
      match e : b.bits.at d.bit with
      | .full m u =>
        rw [e] at h
        obtain ⟨h₁, h₂⟩ := and_iff.mp h
        exact ⟨_, K _ _, (era_eq _).symm.trans (same_iff.mp h₁), h₂⟩
      | .out v =>
        rw [e] at h
        obtain ⟨h, h₄⟩ := and_iff.mp h
        obtain ⟨h, h₃⟩ := and_iff.mp h
        obtain ⟨h₁, h₂⟩ := and_iff.mp h
        have h₃ := same_iff.mp h₃
        have h₄ := not_same h₄
        rw [era_eq, era_eq] at h₃ h₄
        exact fun hv => not_same h₂ (S.once (upto.mpr (Nat.le_of_ble_eq_true h₁)) hv (K _ _) h₃ h₄)
      | .here _ => trivial
    · exact claims_sound K h' d hd

/-- **If the check of a case succeeds, there is no table without `w` that has the words of the faces.** -/
theorem Case.sound {fs : List Face} {c : Case} (h : c.ok ts n inside w fs b = true) : ¬ Known ts ws fs := fun K => by
  obtain ⟨hc, h⟩ := and_iff.mp h
  refine sweep_sound S hb hw ho (Tree.all_at (and_iff.mp hb).2 c.start) _
    (show setBits (c.claims.map (·.bit)) ∈ _ from by rw [beq_iff.mp h]; exact List.mem_cons_self) fun i hi => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (setBits_iff.mp hi)
  have := claims_sound S K hc d hd
  match e : b.bits.at d.bit with
  | .full m u =>
    rw [e] at this
    obtain ⟨x, hx, hu, hm⟩ := this
    exact ⟨x, hx, hu, .inl hm⟩
  | .out v => rw [e] at this; exact this
  | .here _ => trivial

theorem allOk_sound {fs : List Face} : ∀ {l : List (List Face)} {cs : List Case}, allOk ts n inside w b l cs = true →
    fs ∈ l → ¬ Known ts ws fs
  | _ :: _, _ :: _, h, hm => (List.mem_cons.mp hm).elim (fun e => e ▸ Case.sound S hb hw ho (and_iff.mp h).1)
      (allOk_sound (and_iff.mp h).2)

end

end Cleap.Trace.Obs.FieldsEnv.Absent
