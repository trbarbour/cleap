import Cleap.Bridge.AbsRules
import Cleap.Bridge.NegTable

/-!
# Cleap.Bridge.AbsLinear: several private unknowns, linear refutation, divisibility and bounds

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

The vector form (A3.5), the check of a refutation by linear combination, divisibility (A3.4), and the bounds of an unknown
with an atom that doesn't read it (A2.5). No certificate is mentioned here.
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.Graph (iface mem_iface_prog numGraph)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName AbsRuleN fstVal le_fstVal atomFalse atomFalse_spec
  atomFalse_of envAt srcSpec)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms leadAtoms_holds Cert Root AbsRuleA AdmA split
  split_none split_some boundRelS boundRelS_holds srcLin srcLin_truth fail_excl choice_excl
  guardBody_excl letFree_excl caseZero_excl caseSucc_excl pairFst_excl pairSnd_excl guardHead?
  jointEmpty bounds)

namespace Cleap.Bridge.AbsCases

/-! ## A3.5: several private unknowns, the vector form (K9) -/

/-- `n` private number unknowns in front of `Γ`, the innermost (last bound) first. -/
def natCtx : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | n + 1, Γ => .nat :: natCtx n Γ

/-- **The explicit order of binders**: `let y₁ := free; …; let yₙ := free; body`, `y₁` outermost.
In `body`, the unknown at depth `j` is `yₙ₋ⱼ` (`here` is depth `0`, the last bound). -/
def lets {Γ : Ctx} {a : Ty} : (n : Nat) → Tm (natCtx n Γ) a → Tm Γ a
  | 0, body => body
  | n + 1, body => lets n (.let_ .free body)

/-- The body under `n` private number bindings, if the term has that shape. -/
def peel {Γ : Ctx} {a : Ty} : (n : Nat) → Tm Γ a → Option (Tm (natCtx n Γ) a)
  | 0, e => some e
  | n + 1, e => match peel n e with
    | some (.let_ (a := .nat) .free body) => some body
    | _ => none

theorem peel_succ {Γ : Ctx} {a : Ty} {n : Nat} {e : Tm Γ a} :
    peel (n + 1) e = match peel n e with
      | some (.let_ (a := .nat) .free body) => some body
      | _ => none := rfl

theorem peel_spec {Γ : Ctx} {a : Ty} :
    ∀ {n : Nat} {e : Tm Γ a} {body : Tm (natCtx n Γ) a}, peel n e = some body → e = lets n body
  | 0, _, _, h => by cases h; rfl
  | n + 1, e, body, h => by
    unfold peel at h
    split at h
    · rename_i body' hp
      cases h
      exact peel_spec (n := n) hp
    · cases h

theorem peel_lets {Γ : Ctx} {a : Ty} : ∀ (n : Nat) (body : Tm (natCtx n Γ) a), peel n (lets n body) = some body
  | 0, _ => rfl
  | n + 1, body => by
    show (match peel n (lets n (.let_ .free body)) with
      | some (.let_ (a := .nat) .free body) => some body
      | _ => none) = some body
    rw [peel_lets n]

/-- How many private number bindings lead the term. -/
def chainLen {Γ : Ctx} {a : Ty} : Tm Γ a → Nat
  | .let_ (a := .nat) .free body => chainLen body + 1
  | _ => 0

/-- A term with no body under one private number binding has none under more. -/
theorem peel_succ_none {Γ : Ctx} {a : Ty} {e : Tm Γ a} (h : peel 1 e = none) :
    ∀ n : Nat, peel (n + 1) e = none
  | 0 => h
  | n + 1 => (peel_succ (n := n + 1)).trans (peel_succ_none h n ▸ rfl)

/-- A variable under `n` unknowns: an unknown, by its depth, or a variable of the outer context. -/
def varSplit {Γ : Ctx} : (n : Nat) → Var (natCtx n Γ) .nat → Nat ⊕ Var Γ .nat
  | 0, x => .inr x
  | _ + 1, .here => .inl 0
  | n + 1, .there x => match varSplit n x with
    | .inl j => .inl (j + 1)
    | .inr y => .inr y

/-- The number a value denotes, `0` when it isn't a total number. Used only where the atom's read
makes the value total, or where its coefficient is zero. -/
def numD {a : Ty} (u : Val a) : Nat := u.num?.getD 0

/-- The numbers of the unknowns, by depth. -/
def numAt {Γ : Ctx} : (n : Nat) → Env (natCtx n Γ) → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, .cons u _, 0 => numD u
  | n + 1, .cons _ δ, j + 1 => numAt n δ j

/-- The outer environment under `n` unknowns. -/
def outer {Γ : Ctx} : (n : Nat) → Env (natCtx n Γ) → Env Γ
  | 0, δ => δ
  | n + 1, .cons _ δ => outer n δ

theorem varSplit_there {Γ : Ctx} {n : Nat} {x : Var (natCtx n Γ) .nat} :
    varSplit (n + 1) (.there x) = match varSplit n x with
      | .inl j => .inl (j + 1)
      | .inr y => .inr y := rfl

theorem varSplit_inr {Γ : Ctx} :
    ∀ {n : Nat} {δ : Env (natCtx n Γ)} {x : Var (natCtx n Γ) .nat} {y : Var Γ .nat},
      varSplit n x = .inr y → δ.get x = (outer n δ).get y
  | 0, _, _, _, h => by cases h; rfl
  | _ + 1, .cons _ _, .here, _, h => by cases h
  | n + 1, .cons _ δ, .there x, y, h => by
    rw [varSplit_there] at h
    cases hx : varSplit n x with
    | inl _ => rw [hx] at h; cases h
    | inr y' => rw [hx] at h; cases h; exact varSplit_inr (δ := δ) hx

theorem varSplit_inl {Γ : Ctx} :
    ∀ {n : Nat} {δ : Env (natCtx n Γ)} {x : Var (natCtx n Γ) .nat} {j : Nat},
      varSplit n x = .inl j → j < n ∧ numD (δ.get x) = numAt n δ j
  | 0, _, _, _, h => by cases h
  | n + 1, .cons _ _, .here, _, h => by cases h; exact ⟨Nat.succ_pos n, rfl⟩
  | n + 1, .cons _ δ, .there x, j, h => by
    rw [varSplit_there] at h
    cases hx : varSplit n x with
    | inl i =>
      rw [hx] at h; cases h
      obtain ⟨hl, he⟩ := varSplit_inl (δ := δ) hx
      exact ⟨Nat.succ_lt_succ hl, he⟩
    | inr _ => rw [hx] at h; cases h

/-- **Derivation under the bindings**: the body derives the value at an environment that extends
the outer one with one approximation per unknown. -/
theorem derives_lets {Γ : Ctx} {a : Ty} {ρ : Env Γ} {v : Val a} :
    ∀ {n : Nat} {body : Tm (natCtx n Γ) a}, Derives ρ (lets n body) v →
      ∃ δ : Env (natCtx n Γ), outer n δ = ρ ∧ Derives δ body v
  | 0, _, h => ⟨_, rfl, h⟩
  | n + 1, body, h => by
    obtain ⟨δ, hδ, hd⟩ := derives_lets (n := n) h
    obtain ⟨u, _, hb⟩ := Derives.let_iff.mp hd
    exact ⟨.cons u δ, hδ, hb⟩

/-! ### Coefficient rows -/

/-- The row `f` with `c` added at depth `j`. -/
def upd (f : Nat → Int) (j : Nat) (c : Int) : Nat → Int := fun i => if i = j then c + f i else f i

/-- `Σ_{j < n} f j · v j`. -/
def dot : Nat → (Nat → Int) → (Nat → Nat) → Int
  | 0, _, _ => 0
  | n + 1, f, v => f n * v n + dot n f v

theorem dot_upd_ge {f : Nat → Int} {j : Nat} {c : Int} {v : Nat → Nat} :
    ∀ {n : Nat}, n ≤ j → dot n (upd f j c) v = dot n f v
  | 0, _ => rfl
  | n + 1, h => by
    show upd f j c n * v n + dot n (upd f j c) v = f n * v n + dot n f v
    have hn : n ≠ j := fun he => absurd h (by rw [he]; exact Nat.not_succ_le_self j)
    rw [dot_upd_ge (Nat.le_of_succ_le h)]
    unfold upd
    rw [ite_eq_right hn]

theorem dot_upd {f : Nat → Int} {j : Nat} {c : Int} {v : Nat → Nat} :
    ∀ {n : Nat}, j < n → dot n (upd f j c) v = c * v j + dot n f v
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h => by
    show upd f j c n * v n + dot n (upd f j c) v = c * v j + (f n * v n + dot n f v)
    by_cases hn : n = j
    · subst hn
      rw [dot_upd_ge (Nat.le_refl n)]
      unfold upd
      rw [ite_eq_left rfl, Int.add_mul, Int.add_assoc]
    · have hj : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun he => hn he.symm)
      rw [dot_upd hj]
      unfold upd
      rw [ite_eq_right hn, Int.add_left_comm]

theorem dot_zero {v : Nat → Nat} : ∀ {n : Nat}, dot n (fun _ => 0) v = 0
  | 0 => rfl
  | n + 1 => by
    show 0 * (v n : Int) + dot n (fun _ => 0) v = 0
    rw [dot_zero, Int.zero_mul, Int.add_zero]

theorem dot_lin {f g : Nat → Int} {l : Int} {v : Nat → Nat} :
    ∀ {n : Nat}, dot n (fun j => l * f j + g j) v = l * dot n f v + dot n g v
  | 0 => by show (0 : Int) = l * 0 + 0; rw [Int.mul_zero, Int.add_zero]
  | n + 1 => by
    show (l * f n + g n) * v n + dot n (fun j => l * f j + g j) v =
      l * (f n * v n + dot n f v) + (g n * v n + dot n g v)
    rw [dot_lin, Int.add_mul, Int.mul_add, Int.mul_assoc]
    simp only [Int.add_assoc, Int.add_left_comm]

theorem dot_nonneg {f : Nat → Int} {v : Nat → Nat} :
    ∀ {n : Nat}, (∀ j, j < n → 0 ≤ f j) → 0 ≤ dot n f v
  | 0, _ => Int.le_refl 0
  | n + 1, h => Int.add_nonneg (Int.mul_nonneg (h n (Nat.lt_succ_self n)) (Int.natCast_nonneg _))
      (dot_nonneg fun j hj => h j (Nat.lt_succ_of_lt hj))

theorem dot_dvd {f : Nat → Int} {v : Nat → Nat} {d : Int} :
    ∀ {n : Nat}, (∀ j, j < n → d ∣ f j) → d ∣ dot n f v
  | 0, _ => Int.dvd_zero d
  | n + 1, h => Int.dvd_add (Int.dvd_trans (h n (Nat.lt_succ_self n)) (Int.dvd_mul_right _ _))
      (dot_dvd fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- How an atom over the unknowns reads, with the outer environment fixed: one coefficient per
unknown (by depth) and the sum of the other terms (`none` when one of their variables isn't a total
number). A term over an outer variable is read in `ρ`, never cancelled (L10). -/
structure SplitN where
  row : Nat → Int
  rest : Option Int

/-- The split of an atom's terms at `ρ` under `n` unknowns. -/
def splitN {Γ : Ctx} (n : Nat) (ρ : Env Γ) : List (Int × Var (natCtx n Γ) .nat) → SplitN
  | [] => ⟨fun _ => 0, some 0⟩
  | (c, x) :: ts =>
    let r := splitN n ρ ts
    match varSplit n x with
    | .inl j => ⟨upd r.row j c, r.rest⟩
    | .inr y => ⟨r.row, match (ρ.get y).num?, r.rest with
      | some m, some s => some (c * m + s)
      | _, _ => none⟩

/-- **The split is the atom's value**: where the atom's sum is defined at an extension `δ` of `ρ`,
the rest is defined and the sum is `row · y + rest`. An unknown with a non-zero coefficient was read,
so it is a total number. -/
theorem splitN_val {Γ : Ctx} {n : Nat} {ρ : Env Γ} {δ : Env (natCtx n Γ)} (hδ : outer n δ = ρ) :
    ∀ {ts : List (Int × Var (natCtx n Γ) .nat)} {s : Int}, linVal δ ts = some s →
      ∃ r, (splitN n ρ ts).rest = some r ∧ s = dot n (splitN n ρ ts).row (numAt n δ) + r
  | [], s, h => by
    cases h
    refine ⟨0, rfl, ?_⟩
    show (0 : Int) = dot n (fun _ => 0) (numAt n δ) + 0
    rw [dot_zero]; rfl
  | (c, x) :: ts, s, h => by
    unfold linVal at h
    cases hm : (δ.get x).num? with
    | none => rw [hm] at h; cases h
    | some m =>
      cases ht : linVal δ ts with
      | none => rw [hm, ht] at h; cases h
      | some t =>
        rw [hm, ht] at h; cases h
        obtain ⟨r, hr, ht'⟩ := splitN_val hδ ht
        cases hx : varSplit n x with
        | inl j =>
          obtain ⟨hj, he⟩ := varSplit_inl (δ := δ) hx
          have hmj : numAt n δ j = m := by rw [← he]; unfold numD; rw [hm]; rfl
          refine ⟨r, ?_, ?_⟩
          · show (match varSplit n x with
              | .inl j => (⟨upd (splitN n ρ ts).row j c, (splitN n ρ ts).rest⟩ : SplitN)
              | .inr y => ⟨(splitN n ρ ts).row, match (ρ.get y).num?, (splitN n ρ ts).rest with
                | some m, some s => some (c * m + s)
                | _, _ => none⟩).rest = some r
            rw [hx]; exact hr
          · show c * (m : Int) + t = dot n (match varSplit n x with
              | .inl j => (⟨upd (splitN n ρ ts).row j c, (splitN n ρ ts).rest⟩ : SplitN)
              | .inr y => ⟨(splitN n ρ ts).row, match (ρ.get y).num?, (splitN n ρ ts).rest with
                | some m, some s => some (c * m + s)
                | _, _ => none⟩).row (numAt n δ) + r
            rw [hx]
            show c * (m : Int) + t = dot n (upd (splitN n ρ ts).row j c) (numAt n δ) + r
            rw [dot_upd hj, hmj, ht', Int.add_assoc]
        | inr y =>
          have hy : (ρ.get y).num? = some m := by rw [← hδ, ← varSplit_inr hx]; exact hm
          refine ⟨c * m + r, ?_, ?_⟩
          · show (match varSplit n x with
              | .inl j => (⟨upd (splitN n ρ ts).row j c, (splitN n ρ ts).rest⟩ : SplitN)
              | .inr y => ⟨(splitN n ρ ts).row, match (ρ.get y).num?, (splitN n ρ ts).rest with
                | some m, some s => some (c * m + s)
                | _, _ => none⟩).rest = some (c * m + r)
            rw [hx]
            show (match (ρ.get y).num?, (splitN n ρ ts).rest with
              | some m, some s => some (c * m + s) | _, _ => none) = some (c * m + r)
            rw [hy, hr]
          · show c * (m : Int) + t = dot n (match varSplit n x with
              | .inl j => (⟨upd (splitN n ρ ts).row j c, (splitN n ρ ts).rest⟩ : SplitN)
              | .inr y => ⟨(splitN n ρ ts).row, match (ρ.get y).num?, (splitN n ρ ts).rest with
                | some m, some s => some (c * m + s)
                | _, _ => none⟩).row (numAt n δ) + (c * m + r)
            rw [hx]
            show c * (m : Int) + t = dot n (splitN n ρ ts).row (numAt n δ) + (c * m + r)
            rw [ht', Int.add_left_comm]

/-! ### The check of a refutation -/

/-- `p j` for every `j < n`. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec {p : Nat → Bool} : ∀ {n : Nat}, allBelow p n = true → ∀ j, j < n → p j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    have h' : (p n && allBelow p n) = true := h
    cases hp : p n with
    | false => rw [hp] at h'; cases h'
    | true =>
      rw [hp] at h'
      cases Nat.lt_or_ge j n with
      | inl hl => exact allBelow_spec h' j hl
      | inr hg =>
        have : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
        rw [this]; exact hp

theorem allBelow_intro {p : Nat → Bool} : ∀ {n : Nat}, (∀ j, j < n → p j = true) → allBelow p n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (p n && allBelow p n) = true
    rw [h n (Nat.lt_succ_self n), allBelow_intro fun j hj => h j (Nat.lt_succ_of_lt hj)]; rfl

/-- The relation of an atom admits the multiplier (K4): any for `=`, a non-negative one for `≤`. -/
def admits : Rel → Int → Bool
  | .eq, _ => true
  | .le, l => decide (0 ≤ l)

/-- A multiplied atom keeps its sign: `l·(s + k) ≤ 0`. -/
theorem admits_mul {rel : Rel} {l s : Int} (ha : admits rel l = true) (ht : rel.test s = true) :
    l * s ≤ 0 := by
  cases rel with
  | eq =>
    have : s = 0 := of_decide_eq_true ht
    rw [this, Int.mul_zero]; exact Int.le_refl 0
  | le =>
    exact Int.mul_nonpos_of_nonneg_of_nonpos (of_decide_eq_true ha) (of_decide_eq_true ht)

/-- **The combination** of the leading atoms with the multipliers, one per atom in order:
`(A, K)` with `Σ lᵢ·(atomᵢ) = A · y + K`. An atom with multiplier `0` is skipped: it is left out of
the refutation and its operands need not decode (K4). `none` when the lists differ in length, a
multiplier isn't admitted, or a used atom has an outer operand that doesn't decode. -/
def combineN {Γ : Ctx} (n : Nat) (ρ : Env Γ) :
    List (Atom (natCtx n Γ)) → List Int → Option ((Nat → Int) × Int)
  | [], [] => some (fun _ => 0, 0)
  | c :: cs, l :: ls =>
    match combineN n ρ cs ls with
    | none => none
    | some (A, K) =>
      if l = 0 then some (A, K)
      else if admits c.rel l then
        match (splitN n ρ c.ts).rest with
        | some r => some (fun j => l * (splitN n ρ c.ts).row j + A j, l * (r + c.k) + K)
        | none => none
      else none
  | _, _ => none

/-- **The check of a refutation over `n` unknowns** (K5, K9): the combination is `A · y + K ≤ 0`
with every `A j ≥ 0` and `K > 0`, false at every vector of natural numbers. One pass. -/
def refutesN {Γ : Ctx} (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) (ls : List Int) :
    Bool :=
  match combineN n ρ cs ls with
  | some (A, K) => allBelow (fun j => decide (0 ≤ A j)) n && decide (0 < K)
  | none => false

/-- Where every atom holds at an extension of `ρ`, the combination is `≤ 0` there. -/
theorem combineN_le {Γ : Ctx} {n : Nat} {ρ : Env Γ} {δ : Env (natCtx n Γ)} (hδ : outer n δ = ρ) :
    ∀ {cs : List (Atom (natCtx n Γ))} {ls : List Int} {A : Nat → Int} {K : Int},
      combineN n ρ cs ls = some (A, K) → (∀ c ∈ cs, c.Holds δ) → dot n A (numAt n δ) + K ≤ 0
  | [], [], A, K, h, _ => by
    cases h; rw [dot_zero]; exact Int.le_refl 0
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | c :: cs, l :: ls, A, K, h, hall => by
    unfold combineN at h
    cases hc : combineN n ρ cs ls with
    | none => rw [hc] at h; cases h
    | some p =>
      obtain ⟨A', K'⟩ := p
      rw [hc] at h
      dsimp only at h
      have ih := combineN_le hδ hc (fun d hd => hall d (.tail _ hd))
      by_cases hl : l = 0
      · rw [ite_eq_left hl] at h; cases h; exact ih
      · rw [ite_eq_right hl] at h
        cases ha : admits c.rel l with
        | false => rw [ha] at h; cases h
        | true =>
          rw [ite_eq_left ha] at h
          have hh := hall c (.head _)
          unfold Atom.Holds Atom.tm at hh
          obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp hh
          obtain ⟨r, hr, hsr⟩ := splitN_val hδ hs
          rw [hr] at h; cases h
          have hm := admits_mul ha ht
          rw [hsr] at hm
          rw [dot_lin]
          have heq : l * dot n (splitN n ρ c.ts).row (numAt n δ) + dot n A' (numAt n δ) +
              (l * (r + c.k) + K') =
              l * (dot n (splitN n ρ c.ts).row (numAt n δ) + r + c.k) + (dot n A' (numAt n δ) + K') := by
            rw [Int.mul_add, Int.mul_add, Int.mul_add]
            simp only [Int.add_assoc, Int.add_left_comm]
          rw [heq]
          exact Int.add_nonpos hm ih

/-- **B5: the checked refutation is sound.** Where it passes, the leading atoms don't all hold at
any extension of `ρ`: any values of the unknowns, `⊥` and incomplete numbers included. -/
theorem refutesN_sound {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}
    {ls : List Int} (h : refutesN n ρ cs ls = true) {δ : Env (natCtx n Γ)} (hδ : outer n δ = ρ) :
    ¬ ∀ c ∈ cs, c.Holds δ := by
  intro hall
  unfold refutesN at h
  cases hc : combineN n ρ cs ls with
  | none => rw [hc] at h; cases h
  | some p =>
    obtain ⟨A, K⟩ := p
    rw [hc] at h
    dsimp only at h
    cases hA : allBelow (fun j => decide (0 ≤ A j)) n with
    | false => rw [hA] at h; cases h
    | true =>
    rw [hA] at h
    have hK : 0 < K := of_decide_eq_true h
    have hle := combineN_le hδ hc hall
    have h1 : 0 ≤ dot n A (numAt n δ) := dot_nonneg fun j hj => of_decide_eq_true (allBelow_spec hA j hj)
    exact absurd (Int.lt_of_lt_of_le (Int.add_pos_of_nonneg_of_pos h1 hK) hle) (Int.lt_irrefl 0)

/-- **A2's check of two unknowns, as the instance `n = 2`** (B5): `z` is the innermost binding
(depth `0`), `y` the next (depth `1`). -/
abbrev refutes {Γ : Ctx} (ρ : Env Γ) (cs : List (Atom (.nat :: .nat :: Γ))) (ls : List Int) : Bool :=
  refutesN 2 ρ cs ls

/-- **J5 (A2), derived**: where A2's check passes, the leading atoms don't all hold at any value of
`y` and `z`, `⊥` and incomplete numbers included. -/
theorem refutes_sound {Γ : Ctx} {ρ : Env Γ} {cs : List (Atom (.nat :: .nat :: Γ))} {ls : List Int}
    (h : refutes ρ cs ls = true) (u w : Val .nat) : ¬ ∀ c ∈ cs, c.Holds (.cons w (.cons u ρ)) :=
  refutesN_sound (n := 2) h (δ := .cons w (.cons u ρ)) rfl

/-- No atoms, no refutation. -/
theorem refutesN_nil {Γ : Ctx} {n : Nat} {ρ : Env Γ} : ∀ ls : List Int,
    refutesN n ρ ([] : List (Atom (natCtx n Γ))) ls = false
  | [] => by
    show (allBelow (fun _ => decide ((0 : Int) ≤ 0)) n && decide ((0 : Int) < 0)) = false
    exact Bool.and_false _
  | _ :: _ => rfl

/-! ## A3.4: divisibility (K8) -/

/-- The `i`-th element of a list. -/
def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nth? xs i

theorem mem_of_nth? {α : Type} : ∀ {l : List α} {i : Nat} {x : α}, nth? l i = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact .head _
  | _ :: xs, i + 1, _, h => .tail _ (mem_of_nth? (l := xs) (i := i) h)

/-- **The check of a divisibility certificate** (K8): the `i`-th leading atom is an equality whose
outer operands decode, `d` divides each of its coefficients on the unknowns, and `d` doesn't divide
its constant (the rest plus `k`). -/
def parityOk {Γ : Ctx} (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) (i : Nat) (d : Int) :
    Bool :=
  match nth? cs i with
  | some c => match c.rel, (splitN n ρ c.ts).rest with
    | .eq, some r =>
      allBelow (fun j => decide ((splitN n ρ c.ts).row j % d = 0)) n && !decide ((r + c.k) % d = 0)
    | _, _ => false
  | none => false

/-- **B4: the divisibility rule's exclusion.** Where the check passes, the leading atoms don't all
hold at any extension of `ρ`. -/
theorem parityOk_sound {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {i : Nat}
    {d : Int} (h : parityOk n ρ cs i d = true) {δ : Env (natCtx n Γ)} (hδ : outer n δ = ρ) :
    ¬ ∀ c ∈ cs, c.Holds δ := by
  intro hall
  unfold parityOk at h
  cases hn : nth? cs i with
  | none => rw [hn] at h; cases h
  | some c =>
    rw [hn] at h
    dsimp only at h
    have hh := hall c (mem_of_nth? hn)
    unfold Atom.Holds Atom.tm at hh
    obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp hh
    obtain ⟨r, hr, hsr⟩ := splitN_val hδ hs
    rw [hr] at h
    cases hrel : c.rel with
    | le => rw [hrel] at h; cases h
    | eq =>
      rw [hrel] at h ht
      dsimp only at h
      cases hrow' : allBelow (fun j => decide ((splitN n ρ c.ts).row j % d = 0)) n with
      | false => rw [hrow'] at h; cases h
      | true =>
      rw [hrow'] at h
      have hrow : ∀ j, j < n → (splitN n ρ c.ts).row j % d = 0 :=
        fun j hj => of_decide_eq_true (allBelow_spec hrow' j hj)
      have hk : ¬ (r + c.k) % d = 0 := fun he => by
        rw [decide_eq_true he] at h; exact absurd h (by decide)
      have hz : s + c.k = 0 := of_decide_eq_true ht
      have hd : d ∣ dot n (splitN n ρ c.ts).row (numAt n δ) :=
        dot_dvd fun j hj => Int.dvd_of_emod_eq_zero (hrow j hj)
      apply hk
      apply Int.emod_eq_zero_of_dvd
      have : r + c.k = -(dot n (splitN n ρ c.ts).row (numAt n δ)) := by
        rw [hsr, Int.add_assoc] at hz
        exact (Int.neg_eq_of_add_eq_zero hz).symm
      rw [this]
      exact Int.dvd_neg.mpr hd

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
      have h' : srcLin ρ c = .ok b := by unfold srcLin; rw [hr]; exact (ite_eq_left hre).trans h
      obtain ⟨n, hn, hb⟩ := (srcLin_truth h' u).mp hc
      have : numD u = n := by unfold numD; rw [hn]; rfl
      rw [this]; exact hb
    | false =>
      rw [hre] at h
      unfold Atom.Holds Atom.tm at hc
      obtain ⟨s', hs', ht⟩ := Derives.atom_one_iff.mp hc
      rw [split_noread u hre hr] at hs'; cases hs'
      dsimp only at h
      rw [ite_eq_right Bool.false_ne_true, ite_eq_left ht] at h; cases h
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

/-- Where A1's bounds procedure passes, so does this one: an atom `srcLin` translates, `srcLinB`
translates the same way. -/
theorem jointEmptyB_of_jointEmpty {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a}
    (h : jointEmpty ρ body = true) : jointEmptyB ρ body = true := by
  have hb : ∀ {cs : List (Atom (.nat :: Γ))} {bs : List Lin}, bounds ρ cs = some bs →
      boundsB ρ cs = some bs := by
    intro cs
    induction cs with
    | nil => intro bs h; exact h
    | cons c cs ih =>
      intro bs h
      unfold bounds at h
      cases hc : srcLin ρ c with
      | error _ => rw [hc] at h; cases h
      | ok b =>
        cases hcs : bounds ρ cs with
        | none => rw [hc, hcs] at h; cases h
        | some bs' =>
          rw [hc, hcs] at h; cases h
          show (match srcLinB ρ c, boundsB ρ cs with
            | .ok b, some bs => some (b :: bs) | _, _ => none) = some (b :: bs')
          rw [srcLinB_of_srcLin hc, ih hcs]
  unfold jointEmpty at h
  unfold jointEmptyB
  split at h
  · cases h
  · rename_i c cs hlead
    cases hbs : bounds ρ (c :: cs) with
    | none => rw [hbs] at h; cases h
    | some bs => rw [hbs] at h; rw [hlead, hb hbs]; exact h

/-- The premise of A1's joint rule. -/
theorem guardJoint_premise {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleA .guardJoint ρ e) : (∀ c ∈ leadAtoms e, c.Holds ρ) → False := by
  cases h with
  | guardJoint h => exact h

end Cleap.Bridge.AbsCases
