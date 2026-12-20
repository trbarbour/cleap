import Cleap.Bridge.AbsRules

/-!
# Cleap.Bridge.AbsCases: absence by a case split, through bindings, with two unknowns (step A2)

doc/TASK-A2.md (P1–P9, J1–J5); doc/reports/REPORT-A1.md (F1, F5); doc/DESIGN.md D43.

Step A1's private-binding rule (`AbsRuleA.letFree`) takes one certificate for **every** value of the
unknown. That is right for a joint contradiction and too strong when the reason depends on the
value: a body that cases on the unknown needs `caseZero` at zero and `caseSucc` at a successor, two
different trees. This module adds the rules that depend on it, in the brief's order:

* **A2.1** `letCases cz cs` (P1): a subtree at zero and one subtree for every successor, uniformly.
  The bottom case (and every incomplete value is either `⊥` or a successor) is justified in the
  rule's proof by the environment's **monotonicity**: what the body derives at `y = ⊥` it derives at
  `y = 0`, where `cz` excludes it. The user sees two subtrees, not three. `letFree` stays (P3), with
  the lemma `letCases_of_letFree` from it.
* **A2.2** `guardProj` (P4): a guard whose atom reads fields of pairs through a chain of `let`
  bindings of projections (`Proj`), at any depth of the leading guard chain (through `guardBody`).
  NEG4's `guardProjAtom` is the instance with one `.1` (`guardProj_of_guardProjAtom`).
* **A2.3** `choice` (P5), at the head and under a private binding (`letFree_choice`,
  `letCases_choice`).
* **A2.4** `free2 ls` (P6): `let y := free; let z := free; guards; body` is absent when the leading
  atoms are jointly unsatisfiable over `(y, z)`. The certificate carries the refutation: one integer
  multiplier per leading atom (non-negative for `≤`), whose combination is `A·y + B·z + K ≤ 0` with
  `A, B ≥ 0` and `K > 0`, false for natural numbers (`refutes`, `refutes_sound`). Independent
  intervals per variable are not the proof.
* **A2.5** The bounds of a private binding with an atom that doesn't read the unknown, decided at the
  environment before the meet (`srcLinB`, P9); refusal (`constant`, a foreign runtime ID) stays apart
  from falsity (an outer operand that doesn't decode).

**Not an edit of `AbsRuleA`.** The brief puts the new rules in a new module, stated against
`AbsRuleA` and `Cert`; constructors can't be added to an inductive from another module, and step R2
edits `AbsRules.lean` concurrently. So the extended certificate `CertX` embeds `Cert` (`base`), and
the relation `AbsRuleX` embeds `AbsRuleA` (`AbsRuleX.base`); the structural rules A1 has (`choice`,
`guardBody`, `letFree`, the case rules, the pair rules) are restated over `CertX` so that a new rule
can sit under them. The exclusion of each restated rule is A1's lemma. When the two are joined (the
report proposes how), `CertX`'s constructors become `Cert`'s and `base` disappears.

**The checker** `absCertX?` is a separate function that R2's table-aware search can call (step R2
had not merged when this step began); `absCertX?_sound` proves the relation at the certificate it
returns. Where it returns `none` the outcome is *no certificate found* (P7), never *not absent*.
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.Graph (iface mem_iface_prog numGraph)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.NEG4Absence (fstVal le_fstVal atomFalse atomFalse_spec envAt srcSpec)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms leadAtoms_holds Cert AbsRuleA split split_none
  split_some boundRelS boundRelS_holds srcLin srcLin_truth fail_excl choice_excl guardBody_excl
  letFree_excl caseZero_excl caseSucc_excl pairFst_excl pairSnd_excl guardHead? guardHead?_sound)

namespace Cleap.Bridge.AbsCases

/-! ## A2.2: projections read through local bindings -/

/-- The second field of a pair value (as NEG4's `fstVal`). -/
def sndVal {b c : Ty} : Val (.pair b c) → Val c
  | .pair _ w => w
  | .bot => .bot

/-- Every second field derived from a pair lies below the second field of its value. -/
theorem le_sndVal {b c : Ty} {w : Val c} {p : Val (.pair b c)} (h : Val.pair .bot w ⊑ p) :
    w ⊑ sndVal p := by
  cases h with
  | pair _ h₂ => exact h₂

/-- **A chain of projections bound by `let`** in front of a condition: `let x₁ := pᵢ.1;
let x₂ := pⱼ.2; …; g`, each projection of a variable in scope (an earlier binding included). -/
inductive Proj : Ctx → Ctx → Type where
  | nil {Γ : Ctx} : Proj Γ Γ
  | fst {Γ Δ : Ctx} {b c : Ty} (x : Var Γ (.pair b c)) (rest : Proj (b :: Γ) Δ) : Proj Γ Δ
  | snd {Γ Δ : Ctx} {b c : Ty} (x : Var Γ (.pair b c)) (rest : Proj (c :: Γ) Δ) : Proj Γ Δ

/-- The chain in front of a condition, as a term. -/
def Proj.tm {Γ Δ : Ctx} : Proj Γ Δ → Tm Δ .bit → Tm Γ .bit
  | .nil, g => g
  | .fst x r, g => .let_ (.fst (.var x)) (r.tm g)
  | .snd x r, g => .let_ (.snd (.var x)) (r.tm g)

/-- The environment the condition is read in: each binding at the field of its pair's value, the
greatest value the binding can derive. -/
def Proj.env {Γ Δ : Ctx} : Proj Γ Δ → Env Γ → Env Δ
  | .nil, ρ => ρ
  | .fst x r, ρ => r.env (.cons (fstVal (ρ.get x)) ρ)
  | .snd x r, ρ => r.env (.cons (sndVal (ρ.get x)) ρ)

/-- **A condition behind the chain succeeds only if it succeeds at the chain's environment**: each
binding derives a value below its field, and the environment's monotonicity lifts the rest. -/
theorem Proj.one_of {Γ Δ : Ctx} : ∀ (ch : Proj Γ Δ) {ρ : Env Γ} {g : Tm Δ .bit},
    Derives ρ (ch.tm g) .one → Derives (ch.env ρ) g .one
  | .nil, _, _, h => h
  | .fst x r, ρ, _, h => by
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    have hle : u ⊑ fstVal (ρ.get x) := by
      rcases Derives.fst_iff.mp hu with rfl | hp
      · exact .bot
      · exact le_fstVal (Derives.var_iff.mp hp)
    exact r.one_of (hb.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Cleap.Source.Le.refl _)))
  | .snd x r, ρ, _, h => by
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    have hle : u ⊑ sndVal (ρ.get x) := by
      rcases Derives.snd_iff.mp hu with rfl | hp
      · exact .bot
      · exact le_sndVal (Derives.var_iff.mp hp)
    exact r.one_of (hb.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Cleap.Source.Le.refl _)))

/-! ## A2.4: the refutation of a joint store over two unknowns -/

/-- How an atom over `z :: y :: Γ` reads, with the environment of `Γ` fixed: the summed coefficient
of `y`, of `z`, and the sum of the other terms (`none` when one of their variables isn't a total
number). A term over another variable is read in `ρ`, never cancelled (L10). -/
structure Split2 where
  cy : Int
  cz : Int
  rest : Option Int

/-- The split of an atom's terms at `ρ`; `z` is the innermost binding (`here`), `y` the next. -/
def split2 {Γ : Ctx} (ρ : Env Γ) : List (Int × Var (.nat :: .nat :: Γ) .nat) → Split2
  | [] => ⟨0, 0, some 0⟩
  | (c, .here) :: ts => let r := split2 ρ ts; ⟨r.cy, c + r.cz, r.rest⟩
  | (c, .there .here) :: ts => let r := split2 ρ ts; ⟨c + r.cy, r.cz, r.rest⟩
  | (c, .there (.there x)) :: ts =>
    let r := split2 ρ ts
    ⟨r.cy, r.cz, (match (ρ.get x).num?, r.rest with
      | some n, some s => some (c * n + s)
      | _, _ => none)⟩

/-- The number a value denotes, `0` when it isn't a total number. Used only where the atom's read
makes the value total, or where its coefficient is zero. -/
def numD {a : Ty} (u : Val a) : Nat := u.num?.getD 0

/-- **The split is the atom's value**: where the atom's sum is defined at `y = u, z = w`, the rest is
defined and the sum is `cy·y + cz·z + rest`. A variable with a non-zero coefficient was read, so it
is a total number; one that wasn't read has the coefficient `0`. -/
theorem split2_val {Γ : Ctx} {ρ : Env Γ} (u w : Val .nat) :
    ∀ {ts : List (Int × Var (.nat :: .nat :: Γ) .nat)} {s : Int},
      linVal (.cons w (.cons u ρ)) ts = some s →
      ∃ r, (split2 ρ ts).rest = some r ∧
        s = (split2 ρ ts).cy * (numD u : Int) + (split2 ρ ts).cz * (numD w : Int) + r
  | [], s, h => by
    cases h
    exact ⟨0, rfl, by simp only [split2, Int.zero_mul, Int.add_zero]⟩
  | (c, .here) :: ts, s, h => by
    unfold linVal at h
    cases hw : w.num? with
    | none =>
      have : (Env.get (.cons w (.cons u ρ)) .here).num? = none := hw
      rw [this] at h; cases h
    | some n =>
      have hg : (Env.get (.cons w (.cons u ρ)) .here).num? = some n := hw
      cases ht : linVal (.cons w (.cons u ρ)) ts with
      | none => rw [hg, ht] at h; cases h
      | some t =>
        rw [hg, ht] at h; cases h
        obtain ⟨r, hr, ht'⟩ := split2_val u w ht
        refine ⟨r, hr, ?_⟩
        show c * (n : Int) + t = (split2 ρ ts).cy * (numD u : Int) + (c + (split2 ρ ts).cz) * (numD w : Int) + r
        have : numD w = n := by unfold numD; rw [hw]; rfl
        rw [ht', this, Int.add_mul]
        simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_comm]
  | (c, .there .here) :: ts, s, h => by
    unfold linVal at h
    cases hu : u.num? with
    | none =>
      have : (Env.get (.cons w (.cons u ρ)) (.there .here)).num? = none := hu
      rw [this] at h; cases h
    | some n =>
      have hg : (Env.get (.cons w (.cons u ρ)) (.there .here)).num? = some n := hu
      cases ht : linVal (.cons w (.cons u ρ)) ts with
      | none => rw [hg, ht] at h; cases h
      | some t =>
        rw [hg, ht] at h; cases h
        obtain ⟨r, hr, ht'⟩ := split2_val u w ht
        refine ⟨r, hr, ?_⟩
        show c * (n : Int) + t = (c + (split2 ρ ts).cy) * (numD u : Int) + (split2 ρ ts).cz * (numD w : Int) + r
        have : numD u = n := by unfold numD; rw [hu]; rfl
        rw [ht', this, Int.add_mul]
        simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_comm]
  | (c, .there (.there x)) :: ts, s, h => by
    unfold linVal at h
    have hg : (Env.get (.cons w (.cons u ρ)) (.there (.there x))).num? = (ρ.get x).num? := rfl
    cases hx : (ρ.get x).num? with
    | none => rw [hg, hx] at h; cases h
    | some n =>
      cases ht : linVal (.cons w (.cons u ρ)) ts with
      | none => rw [hg, hx, ht] at h; cases h
      | some t =>
        rw [hg, hx, ht] at h; cases h
        obtain ⟨r, hr, ht'⟩ := split2_val u w ht
        refine ⟨c * n + r, ?_, ?_⟩
        · show (match (ρ.get x).num?, (split2 ρ ts).rest with
            | some n, some s => some (c * n + s) | _, _ => none) = some (c * n + r)
          rw [hx, hr]
        · show c * (n : Int) + t = (split2 ρ ts).cy * (numD u : Int) + (split2 ρ ts).cz * (numD w : Int) + (c * n + r)
          rw [ht']
          simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_comm]

/-- The relation of an atom admits the multiplier: any for `=`, a non-negative one for `≤`. -/
def admits : Rel → Int → Bool
  | .eq, _ => true
  | .le, l => decide (0 ≤ l)

/-- **The combination** of the leading atoms with the multipliers: `(A, B, K)` with
`Σ lᵢ·(atomᵢ) = A·y + B·z + K`. An atom with multiplier `0` is skipped (its operands need not
decode); `none` when the lists differ in length, a multiplier isn't admitted, or a used atom has an
operand that doesn't decode. -/
def combine {Γ : Ctx} (ρ : Env Γ) : List (Atom (.nat :: .nat :: Γ)) → List Int → Option (Int × Int × Int)
  | [], [] => some (0, 0, 0)
  | c :: cs, l :: ls =>
    match combine ρ cs ls with
    | none => none
    | some (A, B, K) =>
      if l = 0 then some (A, B, K)
      else if admits c.rel l then
        match (split2 ρ c.ts).rest with
        | some r => some (l * (split2 ρ c.ts).cy + A, l * (split2 ρ c.ts).cz + B, l * (r + c.k) + K)
        | none => none
      else none
  | _, _ => none

/-- **The check of a refutation** (P6): the combination is `A·y + B·z + K ≤ 0` with `A, B ≥ 0` and
`K > 0`, false at every pair of natural numbers. -/
def refutes {Γ : Ctx} (ρ : Env Γ) (cs : List (Atom (.nat :: .nat :: Γ))) (ls : List Int) : Bool :=
  match combine ρ cs ls with
  | some (A, B, K) => decide (0 ≤ A) && decide (0 ≤ B) && decide (0 < K)
  | none => false

/-- A multiplied atom keeps its sign: `l·(s + k) ≤ 0`. -/
theorem admits_mul {rel : Rel} {l s : Int} (ha : admits rel l = true) (ht : rel.test s = true) :
    l * s ≤ 0 := by
  cases rel with
  | eq =>
    have : s = 0 := of_decide_eq_true ht
    rw [this, Int.mul_zero]; exact Int.le_refl 0
  | le =>
    exact Int.mul_nonpos_of_nonneg_of_nonpos (of_decide_eq_true ha) (of_decide_eq_true ht)

/-- Where every atom holds at `y = u, z = w`, the combination is `≤ 0` there. -/
theorem combine_le {Γ : Ctx} {ρ : Env Γ} {u w : Val .nat} :
    ∀ {cs : List (Atom (.nat :: .nat :: Γ))} {ls : List Int} {A B K : Int},
      combine ρ cs ls = some (A, B, K) → (∀ c ∈ cs, c.Holds (.cons w (.cons u ρ))) →
      A * (numD u : Int) + B * (numD w : Int) + K ≤ 0
  | [], [], A, B, K, h, _ => by
    cases h; simp only [Int.zero_mul, Int.add_zero]; exact Int.le_refl 0
  | [], _ :: _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, h, _ => by cases h
  | c :: cs, l :: ls, A, B, K, h, hall => by
    unfold combine at h
    cases hc : combine ρ cs ls with
    | none => rw [hc] at h; cases h
    | some p =>
      obtain ⟨A', B', K'⟩ := p
      rw [hc] at h
      dsimp only at h
      have ih := combine_le hc (fun d hd => hall d (.tail _ hd))
      by_cases hl : l = 0
      · rw [if_pos hl] at h; cases h; exact ih
      · rw [if_neg hl] at h
        cases ha : admits c.rel l with
        | false => rw [ha] at h; cases h
        | true =>
          rw [if_pos ha] at h
          have hh := hall c (.head _)
          unfold Atom.Holds Atom.tm at hh
          obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp hh
          obtain ⟨r, hr, hsr⟩ := split2_val u w hs
          rw [hr] at h; cases h
          have hm := admits_mul ha ht
          rw [hsr] at hm
          have heq : (l * (split2 ρ c.ts).cy + A') * (numD u : Int) +
              (l * (split2 ρ c.ts).cz + B') * (numD w : Int) + (l * (r + c.k) + K') =
              l * ((split2 ρ c.ts).cy * (numD u : Int) + (split2 ρ c.ts).cz * (numD w : Int) + r + c.k) +
              (A' * (numD u : Int) + B' * (numD w : Int) + K') := by
            simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
            simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_comm]
          rw [heq]
          exact Int.add_nonpos hm ih

/-- **J5: the checked refutation is sound.** Where it passes, the leading atoms don't all hold at
any value of `y` and `z`, `⊥` and incomplete numbers included. -/
theorem refutes_sound {Γ : Ctx} {ρ : Env Γ} {cs : List (Atom (.nat :: .nat :: Γ))} {ls : List Int}
    (h : refutes ρ cs ls = true) (u w : Val .nat) : ¬ ∀ c ∈ cs, c.Holds (.cons w (.cons u ρ)) := by
  intro hall
  unfold refutes at h
  cases hc : combine ρ cs ls with
  | none => rw [hc] at h; cases h
  | some p =>
    obtain ⟨A, B, K⟩ := p
    rw [hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hA, hB⟩, hK⟩ := h
    have hle := combine_le hc hall
    have h1 : 0 ≤ A * (numD u : Int) := Int.mul_nonneg hA (Int.natCast_nonneg _)
    have h2 : 0 ≤ B * (numD w : Int) := Int.mul_nonneg hB (Int.natCast_nonneg _)
    have : 0 < A * (numD u : Int) + B * (numD w : Int) + K :=
      Int.add_pos_of_nonneg_of_pos (Int.add_nonneg h1 h2) hK
    exact absurd (Int.lt_of_lt_of_le this hle) (Int.lt_irrefl 0)

/-! ## A2.5: bounds, an atom independent of the unknown decided first (P9) -/

/-- An atom that doesn't read the bound variable has the same sum at every value of it. -/
theorem split_noread {Γ : Ctx} {ρ : Env Γ} (u : Val .nat) :
    ∀ {ts : List (Int × Var (.nat :: Γ) .nat)} {s : Int}, (split ρ ts).reads = false →
      (split ρ ts).rest = some s → linVal (.cons u ρ) ts = some s
  | [], s, _, h => h
  | (_, .here) :: _, _, hr, _ => by cases hr
  | (c, .there x) :: ts, s, hr, h => by
    show (match (ρ.get x).num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = some s
    change (match (ρ.get x).num?, (split ρ ts).rest with
      | some n, some s => some (c * n + s) | _, _ => none) = some s at h
    cases hx : (ρ.get x).num? with
    | none => rw [hx] at h; cases h
    | some m =>
      cases hrs : (split ρ ts).rest with
      | none => rw [hx, hrs] at h; cases h
      | some t =>
        rw [hx, hrs] at h
        rw [split_noread u (ts := ts) hr hrs]
        exact h

/-- **The bound of a source atom on the bound variable, with independence decided** (A2.5, P9): as
A1's `srcLin`, except that an atom which doesn't read the variable is decided at `ρ` before the
bounds are met, *true* (`x ≥ 0`) or *false*, instead of being refused. A zero summed coefficient
over a read of the variable stays a refusal (`constant`): coefficients that cancel are not taken as
a constant (the read may fail). An outer operand that doesn't decode is *false*. -/
def srcLinB {Γ : Ctx} (ρ : Env Γ) (c : Atom (.nat :: Γ)) : Except Refusal Lin :=
  match (split ρ c.ts).rest with
  | none => .ok .ff
  | some s =>
    if (split ρ c.ts).reads then boundRelS c.rel (split ρ c.ts).coeff (s + c.k)
    else if c.rel.test (s + c.k) then .ok (.ge 0) else .ok .ff

/-- Where `srcLin` translates, `srcLinB` agrees with it. -/
theorem srcLinB_of_srcLin {Γ : Ctx} {ρ : Env Γ} {c : Atom (.nat :: Γ)} {b : Lin}
    (h : srcLin ρ c = .ok b) : srcLinB ρ c = .ok b := by
  unfold srcLin at h; unfold srcLinB
  cases hr : (split ρ c.ts).rest with
  | none => rw [hr] at h; exact h
  | some s =>
    rw [hr] at h
    cases hre : (split ρ c.ts).reads with
    | true => rw [hre] at h; exact h
    | false => rw [hre] at h; cases h

/-- **The meaning, one direction**: where the atom holds at `y = u`, its bound holds at the number
`u` denotes. -/
theorem srcLinB_holds {Γ : Ctx} {ρ : Env Γ} {c : Atom (.nat :: Γ)} {b : Lin}
    (h : srcLinB ρ c = .ok b) {u : Val .nat} (hc : c.Holds (.cons u ρ)) : b.holds (numD u) := by
  unfold srcLinB at h
  cases hr : (split ρ c.ts).rest with
  | none =>
    unfold Atom.Holds Atom.tm at hc
    obtain ⟨_, hs, _⟩ := Derives.atom_one_iff.mp hc
    rw [split_none u hr] at hs; cases hs
  | some s =>
    rw [hr] at h
    cases hre : (split ρ c.ts).reads with
    | true =>
      rw [hre] at h
      have h' : srcLin ρ c = .ok b := by unfold srcLin; rw [hr]; exact (if_pos hre).trans h
      obtain ⟨n, hn, hb⟩ := (srcLin_truth h' u).mp hc
      have : numD u = n := by unfold numD; rw [hn]; rfl
      rw [this]; exact hb
    | false =>
      rw [hre] at h
      unfold Atom.Holds Atom.tm at hc
      obtain ⟨s', hs', ht⟩ := Derives.atom_one_iff.mp hc
      rw [split_noread u hre hr] at hs'; cases hs'
      dsimp only at h
      rw [if_neg Bool.false_ne_true, if_pos ht] at h; cases h
      exact Nat.zero_le _

/-- The bounds of a list of atoms (`srcLinB`), if every one translates. -/
def boundsB {Γ : Ctx} (ρ : Env Γ) : List (Atom (.nat :: Γ)) → Option (List Lin)
  | [] => some []
  | c :: cs => match srcLinB ρ c, boundsB ρ cs with
    | .ok b, some bs => some (b :: bs)
    | _, _ => none

theorem boundsB_holds {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} :
    ∀ {cs : List (Atom (.nat :: Γ))} {bs : List Lin}, boundsB ρ cs = some bs →
      (∀ c ∈ cs, c.Holds (.cons u ρ)) → ∀ b ∈ bs, b.holds (numD u)
  | [], bs, h, _ => by cases h; exact fun _ hm => nomatch hm
  | c :: cs, bs, h, hall => by
    unfold boundsB at h
    cases hc : srcLinB ρ c with
    | error _ => rw [hc] at h; cases h
    | ok b =>
      cases hcs : boundsB ρ cs with
      | none => rw [hc, hcs] at h; cases h
      | some bs' =>
        rw [hc, hcs] at h; cases h
        intro d hd
        cases hd with
        | head => exact srcLinB_holds hc (hall c (.head _))
        | tail _ hd => exact boundsB_holds hcs (fun e he => hall e (.tail _ he)) d hd

/-- **The bounds procedure with independent atoms decided** (A2.5): every leading atom translates
(`srcLinB`) and the meet is empty. -/
def jointEmptyB {Γ : Ctx} {a : Ty} (ρ : Env Γ) (body : Tm (.nat :: Γ) a) : Bool :=
  match boundsB ρ (leadAtoms body) with
  | some bs => (Lin.meetAll bs).isEmpty
  | none => false

/-- Sound at **every** value of `y`, `⊥` and incomplete numbers included. -/
theorem jointEmptyB_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a}
    (h : jointEmptyB ρ body = true) (u : Val .nat) : AbsRuleA .guardJoint (.cons u ρ) body := by
  refine .guardJoint fun hall => ?_
  unfold jointEmptyB at h
  cases hb : boundsB ρ (leadAtoms body) with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb] at h
    exact Lin.isEmpty_sound h _ ((Lin.meetAll_holds bs _).mpr (boundsB_holds hb hall))

/-! ## The extended certificate and its rules -/

/-- **The certificate of an absence, extended** (A2): A1's certificate (`base`), A1's structural
rules over extended subtrees, and the rules of this step. -/
inductive CertX where
  /-- A certificate of A1 (`Cert`), unchanged. -/
  | base (c : Cert)
  /-- L3, over extended subtrees; P5 at the head. -/
  | choice (l r : CertX)
  /-- A guard in front of an absent body. -/
  | guardBody (c : CertX)
  /-- **A2.2** (P4): a false atom read through a chain of projections bound by `let`. -/
  | guardProj
  /-- L5: one certificate for every value of a private unknown. -/
  | letFree (c : CertX)
  /-- **A2.1** (P1): a private number unknown, a subtree at zero and one for every successor. -/
  | letCases (cz cs : CertX)
  /-- L7 at zero, over an extended subtree. -/
  | caseZero (c : CertX)
  /-- L7 at a successor, over an extended subtree. -/
  | caseSucc (c : CertX)
  /-- L6, first component. -/
  | pairFst (c : CertX)
  /-- L6, second component. -/
  | pairSnd (c : CertX)
  /-- **A2.4** (P6): two private number unknowns, the leading atoms refuted by the multipliers. -/
  | free2 (ls : List Int)
  deriving DecidableEq, Repr

/-- **The rules of absence, extended** (A2), indexed by the extended certificate. -/
inductive AbsRuleX : {Γ : Ctx} → {a : Ty} → CertX → Env Γ → Tm Γ a → Prop where
  /-- A rule of A1. -/
  | base {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : Cert} :
      AbsRuleA c ρ e → AbsRuleX (.base c) ρ e
  | choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {c₁ c₂ : CertX} :
      AbsRuleX c₁ ρ e₁ → AbsRuleX c₂ ρ e₂ → AbsRuleX (.choice c₁ c₂) ρ (.choice e₁ e₂)
  | guardBody {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {e : Tm Γ a} {c : CertX} :
      AbsRuleX c ρ e → AbsRuleX (.guardBody c) ρ (.guard g e)
  /-- **A2.2.** A guard whose condition is a chain of projections bound by `let` and then an atom,
  false at the chain's environment. -/
  | guardProj {Γ Δ : Ctx} {a : Ty} {ρ : Env Γ} (ch : Proj Γ Δ) {rel : Rel}
      {ts : List (Int × Var Δ .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false) →
      AbsRuleX .guardProj ρ (.guard (ch.tm (.atom rel ts k)) e)
  | letFree {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : CertX} :
      (∀ u : Val b, AbsRuleX c (.cons u ρ) body) → AbsRuleX (.letFree c) ρ (.let_ .free body)
  /-- **A2.1.** A case split on a private number unknown: the body absent at `y = 0` with `cz`, and
  at `y = succ w` with `cs`, uniformly in `w`. No subtree for `⊥`: the proof covers it. -/
  | letCases {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {cz cs : CertX} :
      AbsRuleX cz (.cons .nzero ρ) body → (∀ w, AbsRuleX cs (.cons (.succ w) ρ) body) →
      AbsRuleX (.letCases cz cs) ρ (.let_ .free body)
  | caseZero {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {c : CertX} :
      ρ.get x = .nzero → AbsRuleX c ρ z → AbsRuleX (.caseZero c) ρ (.caseNat (.var x) z f)
  | caseSucc {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {u : Val .nat} {c : CertX} :
      ρ.get x = .succ u → AbsRuleX c (.cons u ρ) f → AbsRuleX (.caseSucc c) ρ (.caseNat (.var x) z f)
  | pairFst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : CertX} :
      AbsRuleX c ρ e₁ → AbsRuleX (.pairFst c) ρ (.pair e₁ e₂)
  | pairSnd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : CertX} :
      AbsRuleX c ρ e₂ → AbsRuleX (.pairSnd c) ρ (.pair e₁ e₂)
  /-- **A2.4.** Two private number unknowns whose body's leading atoms the multipliers refute. -/
  | free2 {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: .nat :: Γ) a} {ls : List Int} :
      refutes ρ (leadAtoms body) ls = true →
      AbsRuleX (.free2 ls) ρ (.let_ .free (.let_ .free body))

/-! ## The exclusion of each new rule -/

/-- **A2.2.** The condition can succeed only at the chain's environment, where the atom is false. -/
theorem guardProj_excl {Γ Δ : Ctx} {a : Ty} {ρ : Env Γ} (ch : Proj Γ Δ) {rel : Rel}
    {ts : List (Int × Var Δ .nat)} {k : Int} {e : Tm Γ a}
    (hf : ∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false) :
    Excl ρ (.guard (ch.tm (.atom rel ts k)) e) := by
  intro v hv hd
  rcases Derives.guard_iff.mp hd with rfl | ⟨hc, _⟩
  · exact nomatch hv
  · obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp (ch.one_of hc)
    rw [hf s hs] at ht; cases ht

/-- **A2.1, J1.** The case split excludes every total value. The unknown's approximation is `⊥`,
zero, or a successor (`Val.nat_ind`): zero and successors are the two subtrees; at `⊥` the body
derives only what it derives at zero (monotonicity in the environment, `Derives.env_mono`), which
the zero subtree excludes. -/
theorem letCases_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a}
    (hz : Excl (.cons .nzero ρ) body) (hs : ∀ w, Excl (.cons (.succ w) ρ) body) :
    Excl ρ (.let_ .free body) := by
  intro v hv hd
  obtain ⟨u, _, hb⟩ := Derives.let_iff.mp hd
  revert hb
  refine Val.nat_ind (P := fun u => ¬ Derives (.cons u ρ) body v) ?_ ?_ ?_ u
  · exact fun hb => hz v hv
      (hb.env_mono (Cleap.Source.Env.Le.cons .bot (fun _ _ => Cleap.Source.Le.refl _)))
  · exact hz v hv
  · exact fun w _ => hs w v hv

/-- **A2.4, J5.** A refuted joint store excludes every total value, at every pair of values of the
unknowns. -/
theorem free2_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: .nat :: Γ) a} {ls : List Int}
    (h : refutes ρ (leadAtoms body) ls = true) : Excl ρ (.let_ .free (.let_ .free body)) := by
  intro v hv hd
  obtain ⟨u, _, hd'⟩ := Derives.let_iff.mp hd
  obtain ⟨w, _, hb⟩ := Derives.let_iff.mp hd'
  exact refutes_sound h u w (leadAtoms_holds hv hb)

/-- **The exclusion of every extended rule**: no total value is derived. -/
theorem AbsRuleX.excl {Γ : Ctx} {a : Ty} {c : CertX} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleX c ρ e) : Excl ρ e := by
  induction h with
  | base h => exact h.excl
  | choice _ _ ih₁ ih₂ => exact choice_excl ih₁ ih₂
  | guardBody _ ih => exact guardBody_excl ih
  | guardProj ch hf => exact guardProj_excl ch hf
  | letFree _ ih => exact letFree_excl ih
  | letCases _ _ ihz ihs => exact letCases_excl ihz ihs
  | caseZero hx _ ih => exact caseZero_excl hx ih
  | caseSucc hx _ ih => exact caseSucc_excl hx ih
  | pairFst _ ih => exact pairFst_excl ih
  | pairSnd _ ih => exact pairSnd_excl ih
  | free2 h => exact free2_excl h

/-- **J1, invariance under public agreement**: every extended rule at a public input depends only
on the input. -/
theorem invariantX {a : Ty} (c : CertX) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleX c (envAt p ρ) body) :=
  fun _ τ hag h => show AbsRuleX c (.cons (gval (τ (.prog p))) .nil) body from
    (hag _ (mem_iface_prog p)) ▸ h

/-- **J1**: the case-split rule, invariant, for every pair of subtrees. -/
theorem letCases_invariant {a : Ty} (cz cs : CertX) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleX (.letCases cz cs) (envAt p ρ) body) :=
  invariantX _ body p

/-! ## J2: the uniform rule is the special case (P3) -/

/-- **J2.** One certificate for every value gives the case split with that certificate twice. -/
theorem letCases_of_uniform {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {c : CertX}
    (h : ∀ u, AbsRuleX c (.cons u ρ) body) : AbsRuleX (.letCases c c) ρ (.let_ .free body) :=
  .letCases (h _) (fun _ => h _)

/-- **J2**, from A1's rule: where `letFree c` applies, so does `letCases (base c) (base c)`. -/
theorem letCases_of_letFree {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {c : Cert}
    (h : AbsRuleA (.letFree c) ρ (.let_ .free body)) :
    AbsRuleX (.letCases (.base c) (.base c)) ρ (.let_ .free body) := by
  cases h with
  | letFree h => exact letCases_of_uniform (fun u => .base (h u))

/-! ## J3: projections, NEG4's rule as an instance (P4) -/

/-- **J3.** NEG4's `guardProjAtom` is the chain of one first projection. -/
theorem guardProj_of_guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel}
    {x : Var Γ (.pair b c)} {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a}
    (hf : ∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) :
    AbsRuleX .guardProj ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e) :=
  .guardProj (.fst x .nil) hf

/-- **J3**, from A1's leaf: a certificate `guardProjAtom` gives `guardProj`. -/
theorem guardProj_of_leaf {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel}
    {x : Var Γ (.pair b c)} {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a}
    (h : AbsRuleA .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)) :
    AbsRuleX .guardProj ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e) := by
  cases h with
  | guardProjAtom hf => exact guardProj_of_guardProjAtom hf

/-! ## J4: choice, at the head and under a private binding (P5) -/

/-- **J4** at the head: each alternative absent with its own subtree. -/
theorem choice_rule {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {c₁ c₂ : CertX}
    (h₁ : AbsRuleX c₁ ρ e₁) (h₂ : AbsRuleX c₂ ρ e₂) : Excl ρ (.choice e₁ e₂) :=
  (AbsRuleX.choice h₁ h₂).excl

/-- **J4** under a private binding, uniformly: one subtree per alternative, each for every value. -/
theorem letFree_choice {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ e₂ : Tm (b :: Γ) a} {c₁ c₂ : CertX}
    (h₁ : ∀ u, AbsRuleX c₁ (.cons u ρ) e₁) (h₂ : ∀ u, AbsRuleX c₂ (.cons u ρ) e₂) :
    AbsRuleX (.letFree (.choice c₁ c₂)) ρ (.let_ .free (.choice e₁ e₂)) :=
  .letFree fun u => .choice (h₁ u) (h₂ u)

/-- **J4** under a private binding, by cases: each alternative absent at zero and at every
successor, with its own subtrees. -/
theorem letCases_choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm (.nat :: Γ) a}
    {z₁ z₂ s₁ s₂ : CertX} (hz₁ : AbsRuleX z₁ (.cons .nzero ρ) e₁) (hz₂ : AbsRuleX z₂ (.cons .nzero ρ) e₂)
    (hs₁ : ∀ w, AbsRuleX s₁ (.cons (.succ w) ρ) e₁) (hs₂ : ∀ w, AbsRuleX s₂ (.cons (.succ w) ρ) e₂) :
    AbsRuleX (.letCases (.choice z₁ z₂) (.choice s₁ s₂)) ρ (.let_ .free (.choice e₁ e₂)) :=
  .letCases (.choice hz₁ hz₂) (fun w => .choice (hs₁ w) (hs₂ w))

/-! ## The checker -/

theorem map_some {α β : Type} {f : α → β} {o : Option α} {b : β} (h : o.map f = some b) :
    ∃ a, o = some a ∧ b = f a := by
  cases o with
  | none => cases h
  | some a => cases h; exact ⟨a, rfl, rfl⟩

/-- A2.2's head check: a chain of projections bound by `let`, then an atom false at the chain's
environment. Stated over every type index, so that its recursion is structural and it evaluates by
`rfl` (an index fixed at `.bit` would compile by well-founded recursion). -/
def projFalse {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Bool
  | .atom rel ts k => atomFalse ρ rel ts k
  | .let_ (.fst (.var x)) g => projFalse (.cons (fstVal (ρ.get x)) ρ) g
  | .let_ (.snd (.var x)) g => projFalse (.cons (sndVal (ρ.get x)) ρ) g
  | _ => false

theorem projFalse_sound' {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ a} (h : projFalse ρ g = true) :
    ∃ (ha : a = .bit) (Δ : Ctx) (ch : Proj Γ Δ) (rel : Rel) (ts : List (Int × Var Δ .nat)) (k : Int),
      ha ▸ g = ch.tm (.atom rel ts k) ∧
        ∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false := by
  fun_induction projFalse ρ g with
  | case1 => exact ⟨rfl, _, .nil, _, _, _, rfl, atomFalse_spec h⟩
  | case2 =>
    rename_i x _ ih
    obtain ⟨ha, hr⟩ := ih h
    cases ha
    obtain ⟨Δ, ch, rel, ts, k, he, hf⟩ := hr
    exact ⟨rfl, Δ, .fst x ch, rel, ts, k, congrArg _ he, hf⟩
  | case3 =>
    rename_i x _ ih
    obtain ⟨ha, hr⟩ := ih h
    cases ha
    obtain ⟨Δ, ch, rel, ts, k, he, hf⟩ := hr
    exact ⟨rfl, Δ, .snd x ch, rel, ts, k, congrArg _ he, hf⟩
  | case4 => cases h

theorem projFalse_sound {Γ : Ctx} {ρ : Env Γ} {g : Tm Γ .bit} (h : projFalse ρ g = true) :
    ∃ (Δ : Ctx) (ch : Proj Γ Δ) (rel : Rel) (ts : List (Int × Var Δ .nat)) (k : Int),
      g = ch.tm (.atom rel ts k) ∧ ∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false :=
  let ⟨_, Δ, ch, rel, ts, k, he, hf⟩ := projFalse_sound' h
  ⟨Δ, ch, rel, ts, k, he, hf⟩

/-- Rules that hold at **every** environment: failure, and the structural rules over them. -/
def indep? {Γ : Ctx} {a : Ty} : Tm Γ a → Option CertX
  | .failed => some (.base .fail)
  | .choice e₁ e₂ => match indep? e₁, indep? e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard _ e => (indep? e).map .guardBody
  | .pair e₁ e₂ => match indep? e₁ with
    | some c => some (.pairFst c)
    | none => (indep? e₂).map .pairSnd
  | _ => none

theorem indep?_sound {Γ : Ctx} {a : Ty} {e : Tm Γ a} {c : CertX} (h : indep? e = some c) :
    ∀ ρ, AbsRuleX c ρ e := by
  fun_induction indep? e generalizing c with
  | case1 => cases h; exact fun _ => .base .fail
  | case2 => rename_i h₂ h₁ ih₁ ih₂; cases h; exact fun ρ => .choice (ih₁ h₁ ρ) (ih₂ h₂ ρ)
  | case3 => cases h
  | case4 =>
    rename_i ih
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact fun ρ => .guardBody (ih hc ρ)
  | case5 => rename_i h₁ ih; cases h; exact fun ρ => .pairFst (ih h₁ ρ)
  | case6 =>
    rename_i ih₂
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact fun ρ => .pairSnd (ih₂ hc ρ)
  | case7 => cases h

/-- **Closure under the structural rules** of a predicate on certificates and terms: what the
generic checkers below need of the property they establish. -/
structure Closed {Δ : Ctx} (R : ∀ {b : Ty}, CertX → Tm Δ b → Prop) : Prop where
  fail : ∀ {b : Ty}, R (.base .fail) (.failed : Tm Δ b)
  choice : ∀ {b : Ty} {c₁ c₂ : CertX} {e₁ e₂ : Tm Δ b}, R c₁ e₁ → R c₂ e₂ →
    R (.choice c₁ c₂) (.choice e₁ e₂)
  guardBody : ∀ {b : Ty} {c : CertX} {g : Tm Δ .bit} {e : Tm Δ b}, R c e → R (.guardBody c) (.guard g e)
  pairFst : ∀ {b b' : Ty} {c : CertX} {e₁ : Tm Δ b} {e₂ : Tm Δ b'}, R c e₁ → R (.pairFst c) (.pair e₁ e₂)
  pairSnd : ∀ {b b' : Ty} {c : CertX} {e₁ : Tm Δ b} {e₂ : Tm Δ b'}, R c e₂ → R (.pairSnd c) (.pair e₁ e₂)

/-- The structural part of a uniform check, over any context (so its recursion is structural): a
guard is tried with the joint test `jt` first. -/
def uniG? {Δ : Ctx} {a : Ty} (jt : (b : Ty) → Tm Δ b → Bool) : Tm Δ a → Option CertX
  | .failed => some (.base .fail)
  | .choice e₁ e₂ => match uniG? jt e₁, uniG? jt e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => if jt _ (.guard g e) then some (.base .guardJoint) else (uniG? jt e).map .guardBody
  | .pair e₁ e₂ => match uniG? jt e₁ with
    | some c => some (.pairFst c)
    | none => (uniG? jt e₂).map .pairSnd
  | _ => none

theorem uniG?_sound {Δ : Ctx} {R : ∀ {b : Ty}, CertX → Tm Δ b → Prop} (hR : Closed R)
    {jt : (b : Ty) → Tm Δ b → Bool} (hjt : ∀ {b : Ty} (e : Tm Δ b), jt b e = true → R (.base .guardJoint) e)
    {a : Ty} {e : Tm Δ a} {c : CertX} (h : uniG? jt e = some c) : R c e := by
  fun_induction uniG? jt e generalizing c with
  | case1 => cases h; exact hR.fail
  | case2 => rename_i h₂ h₁ ih₁ ih₂; cases h; exact hR.choice (by apply ih₁ <;> assumption) (by apply ih₂ <;> assumption)
  | case3 => cases h
  | case4 => rename_i hj; cases h; exact hjt _ hj
  | case5 =>
    rename_i ih
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact hR.guardBody (by apply ih <;> assumption)
  | case6 => rename_i h₁ ih; cases h; exact hR.pairFst (by apply ih <;> assumption)
  | case7 =>
    rename_i ih₂
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact hR.pairSnd (by apply ih₂ <;> assumption)
  | case8 => cases h

/-- The extended relation at every value of the innermost binding is closed. -/
theorem closed_all {Γ : Ctx} (ρ : Env Γ) :
    Closed (Δ := .nat :: Γ) (fun c e => ∀ u, AbsRuleX c (.cons u ρ) e) where
  fail := fun _ => .base .fail
  choice := fun h₁ h₂ u => .choice (h₁ u) (h₂ u)
  guardBody := fun h u => .guardBody (h u)
  pairFst := fun h u => .pairFst (h u)
  pairSnd := fun h u => .pairSnd (h u)

/-- The extended relation at every successor value of the innermost binding is closed. -/
theorem closed_succ {Γ : Ctx} (ρ : Env Γ) :
    Closed (Δ := .nat :: Γ) (fun c e => ∀ w, AbsRuleX c (.cons (.succ w) ρ) e) where
  fail := fun _ => .base .fail
  choice := fun h₁ h₂ u => .choice (h₁ u) (h₂ u)
  guardBody := fun h u => .guardBody (h u)
  pairFst := fun h u => .pairFst (h u)
  pairSnd := fun h u => .pairSnd (h u)

/-- Rules that hold at **every** value of the innermost binding: failure and the bounds procedure
(`jointEmptyB`), with the structural rules over them. -/
def uni? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm (.nat :: Γ) a) : Option CertX :=
  uniG? (fun _ e => jointEmptyB ρ e) e

theorem uni?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a} {c : CertX}
    (h : uni? ρ e = some c) : ∀ u, AbsRuleX c (.cons u ρ) e :=
  uniG?_sound (R := fun c e => ∀ u, AbsRuleX c (.cons u ρ) e) (closed_all ρ)
    (fun _ hj u => .base (jointEmptyB_sound hj u)) h

/-- The structural part of the successor side, over any context: a choice and a guard are followed,
anything else goes to `leaf`. -/
def succG? {Δ : Ctx} {a : Ty} (leaf : (b : Ty) → Tm Δ b → Option CertX) : Tm Δ a → Option CertX
  | .choice e₁ e₂ => match succG? leaf e₁, succG? leaf e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match leaf _ (.guard g e) with
    | some c => some c
    | none => (succG? leaf e).map .guardBody
  | e => leaf _ e

theorem succG?_sound {Δ : Ctx} {R : ∀ {b : Ty}, CertX → Tm Δ b → Prop} (hR : Closed R)
    {leaf : (b : Ty) → Tm Δ b → Option CertX}
    (hleaf : ∀ {b : Ty} {e : Tm Δ b} {c : CertX}, leaf b e = some c → R c e)
    {a : Ty} {e : Tm Δ a} {c : CertX} (h : succG? leaf e = some c) : R c e := by
  fun_induction succG? leaf e generalizing c with
  | case1 => rename_i h₂ h₁ ih₁ ih₂; cases h; exact hR.choice (by apply ih₁ <;> assumption) (by apply ih₂ <;> assumption)
  | case2 => cases h
  | case3 => rename_i hl; cases h; exact hleaf hl
  | case4 =>
    rename_i ih
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact hR.guardBody (by apply ih <;> assumption)
  | case5 => exact hleaf h

/-- A leaf of the successor side: a match on `y` selects its successor branch, which must then hold
at every environment (`indep?`); anything else needs a certificate for every value (`uni?`). -/
def succLeaf? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm (.nat :: Γ) a → Option CertX
  | .caseNat (.var .here) _ f => (indep? f).map .caseSucc
  | e => uni? ρ e

theorem succLeaf?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a} {c : CertX}
    (h : succLeaf? ρ e = some c) : ∀ w, AbsRuleX c (.cons (.succ w) ρ) e := by
  unfold succLeaf? at h
  split at h
  · obtain ⟨c', hc, rfl⟩ := map_some h
    exact fun _ => .caseSucc rfl (indep?_sound hc _)
  · exact fun _ => uni?_sound h _

/-- **The successor side of A2.1**: valid at `y = succ w` for every `w`. -/
def succ? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm (.nat :: Γ) a) : Option CertX :=
  succG? (fun _ e => succLeaf? ρ e) e

theorem succ?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a} {c : CertX}
    (h : succ? ρ e = some c) : ∀ w, AbsRuleX c (.cons (.succ w) ρ) e :=
  succG?_sound (R := fun c e => ∀ w, AbsRuleX c (.cons (.succ w) ρ) e) (closed_succ ρ)
    (fun hl => succLeaf?_sound hl) h

/-- A list's first element the check passes. -/
def firstOk (p : List Int → Bool) : List (List Int) → Option (List Int)
  | [] => none
  | l :: ls => if p l then some l else firstOk p ls

theorem firstOk_spec {p : List Int → Bool} :
    ∀ {ls : List (List Int)} {l : List Int}, firstOk p ls = some l → p l = true
  | [], _, h => by cases h
  | l' :: ls, l, h => by
    unfold firstOk at h
    cases hp : p l' with
    | true => rw [if_pos hp] at h; cases h; exact hp
    | false => rw [if_neg (by rw [hp]; exact Bool.false_ne_true)] at h; exact firstOk_spec h

/-- The vector with `v` at `i`, `v'` at `j`, `0` elsewhere. -/
def vecAt (n i j : Nat) (v v' : Int) : List Int :=
  (List.range n).map fun k => if k = i then v else if k = j then v' else 0

/-- **The candidate refutations** (P6), a small fixed family, not a solver: each atom alone (with
either sign), and each pair of atoms with multipliers that cancel `y` or `z` (the absolute values
of the other atom's coefficients, or `1`), with every sign. Whatever is proposed is checked by
`refutes`; the family bounds what is found, not what is sound. -/
def candidates (sp : List (Int × Int)) : List (List Int) :=
  let n := sp.length
  let idx := List.range n
  let singles := idx.flatMap fun i => [vecAt n i i 1 1, vecAt n i i (-1) (-1)]
  let pairs := idx.flatMap fun i => idx.flatMap fun j =>
    if i < j then
      let pi := sp.getD i (0, 0)
      let pj := sp.getD j (0, 0)
      let ai : List Int := [1, (pj.2.natAbs : Int), (pj.1.natAbs : Int)]
      let aj : List Int := [1, (pi.2.natAbs : Int), (pi.1.natAbs : Int)]
      ai.flatMap fun x => aj.flatMap fun y =>
        [vecAt n i j x y, vecAt n i j x (-y), vecAt n i j (-x) y, vecAt n i j (-x) (-y)]
    else []
  singles ++ pairs

/-- The search for a refutation of two unknowns among the candidates. -/
def findRefut {Γ : Ctx} (ρ : Env Γ) (cs : List (Atom (.nat :: .nat :: Γ))) : Option (List Int) :=
  firstOk (refutes ρ cs)
    (candidates (cs.map fun c => ((split2 ρ c.ts).cy, (split2 ρ c.ts).cz)))

theorem findRefut_spec {Γ : Ctx} {ρ : Env Γ} {cs : List (Atom (.nat :: .nat :: Γ))} {ls : List Int}
    (h : findRefut ρ cs = some ls) : refutes ρ cs ls = true :=
  firstOk_spec h

/-- A2.4 at a private binding whose body is a second private number binding. -/
def two? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm (.nat :: Γ) a → Option CertX
  | .let_ (a := .nat) .free body => (findRefut ρ (leadAtoms body)).map .free2
  | _ => none

theorem two?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a} {c : CertX}
    (h : two? ρ e = some c) : AbsRuleX c ρ (.let_ .free e) := by
  unfold two? at h
  split at h
  · rename_i body
    cases hf : findRefut ρ (leadAtoms body) with
    | none => rw [hf] at h; cases h
    | some ls => rw [hf] at h; cases h; exact .free2 (findRefut_spec hf)
  · cases h

/-- **The checker of the new rules**: a certificate where A1's checker or a rule of this step applies,
recursively. A private number binding is tried, in order, as two unknowns (A2.4), uniformly (A1's
procedure, then `uni?`), and by cases (A2.1). -/
def absCertN? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Option CertX
  | .failed => some (.base .fail)
  | .choice e₁ e₂ => match absCertN? ρ e₁, absCertN? ρ e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match guardHead? ρ g with
    | some c => some (.base c)
    | none => if projFalse ρ g then some .guardProj else (absCertN? ρ e).map .guardBody
  | .let_ (a := .nat) .free body =>
    match two? ρ body with
    | some c => some c
    | none => match Cleap.Bridge.AbsRules.absCert?.letFree? ρ body with
      | some c => some (.base c)
      | none => match uni? ρ body with
        | some c => some (.letFree c)
        | none => match absCertN? (.cons .nzero ρ) body, succ? ρ body with
          | some cz, some cs => some (.letCases cz cs)
          | _, _ => none
  | .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (absCertN? ρ z).map .caseZero
    | .succ u => (absCertN? (.cons u ρ) f).map .caseSucc
    | _ => none
  | .pair e₁ e₂ => match absCertN? ρ e₁ with
    | some c => some (.pairFst c)
    | none => (absCertN? ρ e₂).map .pairSnd
  | _ => none

theorem absCertN?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertN? ρ e = some c) : AbsRuleX c ρ e := by
  fun_induction absCertN? ρ e generalizing c with
  | case1 => cases h; exact .base .fail
  | case2 => rename_i h₂ h₁ ih₁ ih₂; cases h; exact .choice (ih₁ h₁) (ih₂ h₂)
  | case3 => cases h
  | case4 => rename_i hg; cases h; exact .base (guardHead?_sound _ hg)
  | case5 =>
    rename_i hp
    cases h
    obtain ⟨Δ, ch, rel, ts, k, rfl, hf⟩ := projFalse_sound hp
    exact .guardProj ch hf
  | case6 =>
    rename_i ih
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact .guardBody (ih hc)
  | case7 => rename_i h2; cases h; exact two?_sound h2
  | case8 => rename_i hl; cases h; exact .base (Cleap.Bridge.AbsRules.letFree?_sound hl)
  | case9 => rename_i hu; cases h; exact .letFree (uni?_sound hu)
  | case10 => rename_i hs hz ih; cases h; exact .letCases (ih hz) (succ?_sound hs)
  | case11 => cases h
  | case12 =>
    rename_i hx ih
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact .caseZero hx (ih hc)
  | case13 =>
    rename_i hx ih
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact .caseSucc hx (ih hc)
  | case14 => cases h
  | case15 => rename_i h₁ ih; cases h; exact .pairFst (ih h₁)
  | case16 =>
    rename_i ih₂
    obtain ⟨c', hc, rfl⟩ := map_some h
    exact .pairSnd (ih₂ hc)
  | case17 => cases h

/-- **The checker** (for R2's search to call): A1's certificate where A1's checker finds one,
unchanged (`base`); otherwise the new rules. `none` is *no certificate found* (P7). -/
def absCertX? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  match Cleap.Bridge.AbsRules.absCert? ρ e with
  | some c => some (.base c)
  | none => absCertN? ρ e

/-- **The checker is sound**: the extended relation holds at the certificate it returns. -/
theorem absCertX?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertX? ρ e = some c) : AbsRuleX c ρ e := by
  unfold absCertX? at h
  cases ha : Cleap.Bridge.AbsRules.absCert? ρ e with
  | some c' => rw [ha] at h; cases h; exact .base (Cleap.Bridge.AbsRules.absCert?_sound ha)
  | none => rw [ha] at h; exact absCertN?_sound h

theorem absCertX?_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertX? ρ e = some c) : Excl ρ e :=
  (absCertX?_sound h).excl

/-! ## Printed forms (acceptance 2) -/

/-- The printed form of A1's certificate: the tree of rule names. -/
def renderCert : Cert → String
  | .guardAtom => "guardAtom"
  | .guardProjAtom => "guardProjAtom"
  | .fail => "fail"
  | .choice l r => s!"choice({renderCert l}, {renderCert r})"
  | .guardJoint => "guardJoint"
  | .guardBody c => s!"guardBody({renderCert c})"
  | .letFree c => s!"letFree({renderCert c})"
  | .caseZero c => s!"caseZero({renderCert c})"
  | .caseSucc c => s!"caseSucc({renderCert c})"
  | .pairFst c => s!"pairFst({renderCert c})"
  | .pairSnd c => s!"pairSnd({renderCert c})"

/-- **The printed form of an extended certificate**, a function of the certificate alone (P2): A1's
trees as A1 names them; the case split with its two subtrees labelled; the refutation of two
unknowns with its multipliers, one per leading atom in order. -/
def CertX.render : CertX → String
  | .base c => renderCert c
  | .choice l r => s!"choice({l.render}, {r.render})"
  | .guardBody c => s!"guardBody({c.render})"
  | .guardProj => "guardProj"
  | .letFree c => s!"letFree({c.render})"
  | .letCases cz cs => s!"letCases(zero: {cz.render}, succ: {cs.render})"
  | .caseZero c => s!"caseZero({c.render})"
  | .caseSucc c => s!"caseSucc({c.render})"
  | .pairFst c => s!"pairFst({c.render})"
  | .pairSnd c => s!"pairSnd({c.render})"
  | .free2 ls => s!"free2(multipliers {ls})"

end Cleap.Bridge.AbsCases
