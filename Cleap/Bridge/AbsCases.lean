import Cleap.Bridge.AbsRules
import Cleap.Bridge.NegTable

/-!
# Cleap.Bridge.AbsCases: one extended library of absence rules (steps A2, A3, A4)

doc/TASK-A2.md (P1–P9, J1–J5); doc/TASK-A3.md (K1–K11, B1–B5); doc/TASK-A4.md (T1–T12, B1–B3);
doc/reports/REPORT-A2.md, doc/reports/REPORT-A3.md, doc/reports/REPORT-A4.md; doc/DESIGN.md D43.

Step A2 added the rules whose certificate depends on the value of a private unknown (the case
split), projections read through bindings, choice under a binding, and a checked linear refutation
for two unknowns. It stated them over a transitional certificate that embedded A1's (`base`) and
restated A1's structural rules beside it. Step A3 makes this **one certificate language**:

* **A3.1, one library, one recursion** (K1). `CertX` has one constructor per rule, A1's and A2's
  together, and `AbsRuleX` one structural recursion over the trees; the exclusion of every rule is
  proved once (`AbsRuleX.excl`, B2), with invariance under public agreement (`invariantX`). The
  exclusion lemma of each structural rule is A1's (`choice_excl`, `guardBody_excl`, …), used here and
  not restated. A1's two leaves of NEG4 (`guardAtom`, `guardProjAtom`) stay leaves, so the old leaf
  conversions keep their names; `guardProj` is their generalisation (A2.2).
* **Admissibility is defined by a checker** (K5). `checkX c ρ e` checks a given certificate at `ρ`;
  a universal premise (every value of an unknown, every successor, every environment) is checked by
  a procedure (`jointEmptyB`, `refutesN`, `parityOk`) and never by enumeration. `checkX_sound` is
  the only theorem a search relies on: the search (`absCertP?`) proposes a tree and returns it only
  if `checkX` accepts it, so any procedure may propose (K7), and a tree found by hand is as
  admissible as one found by the search.
* **A3.2, embeddings** (K2, B1). Step R2's certificates (`Cert`, `AbsRuleA`, `AdmA`) stay as the
  source of a translation (its rule library `libA` was retired in step A5). `Cert.toX` embeds them:
  roots (`Root.toX`), scope and printed text are kept, the meaning is kept in both directions (`absRuleA_iff_toX`), and an admissible old certificate is
  admissible (`AdmA.toX`). The converse fails, by design (K3): the extended library declares more
  trees admissible (a wider `Adm`, listed in the report).
* **A3.3, the linear checker's limits** (K4–K7). Multipliers on `≤` are non-negative, on `=` of either
  sign; a zero multiplier leaves its atom out of the refutation (its operands need not decode) and
  leaves the program unchanged: the atom's guard is still demanded where the program runs. The
  proposer of pairs is exact for refutations supported on one atom (`findRefutN_exact`, B3), and
  claims nothing beyond: outside that fragment an empty result is "no certificate found". A second
  proposer, Fourier–Motzkin elimination (`fmProposer`), is untrusted like the first.
* **A3.4, divisibility** (K8). `parity`: an equality whose coefficients on the unknowns have a common
  divisor that doesn't divide the constant (`parityOk_sound`, B4). Linear combination isn't
  stretched to cover it.
* **A3.5, the vector form** (K9). `freeN n ls`: `n` private number unknowns in an explicit order
  (`lets`, the innermost unknown at depth `0`), the atoms in the order of the leading guard chain, one
  coefficient row per atom, checked in one pass (`refutesN`, `refutesN_sound`, B5). A2's two-unknown
  check is its instance (`refutes := refutesN 2`, `AbsRuleX.free2`).
* **A2.5** The bounds of a private binding with an atom that doesn't read the unknown, decided at the
  environment before the meet (`srcLinB`, P9); refusal (`constant`, a foreign runtime ID) stays apart
  from falsity (an outer operand that doesn't decode).

The extended library as a `RuleLib` is `libX`. Step A4 gives it a search directed by the table:

* **A4.1, A4.2, root-directed and value-free** (T1, T2). `findAtX P hints r ρ e` looks for a
  certificate whose root is `r` (the hints first, then the candidates for `r`), and returns it only
  where `checkX` accepts it; subproofs come from the fixed library, so a root the table disables may
  appear below the top (and the printed tree names it). `rsX P hints : RootSearch libX` uses it both
  for the value-facing check and for the value-free absence search, and `ckX` is
  `TableChecker.ofRootSearch (rsX P hints)`: the enabled roots tried in table order, never a first
  tree filtered by its root. Exactness is per root and per input (`findAtX_exact`, T8): the
  nullary roots and `letFree` (whose subtree procedures are complete for their fragment) are exact;
  `guardBody`, `choice`, `letCases`, `caseZero`, `caseSucc`, `pairFst`, `pairSnd`, `freeN` and
  `parity` are not, so an empty result with one of them enabled is "no certificate found".
* **A4.5, support two** (T10, B3). `findRefutN_support2`: if some multiplier list with at most two
  non-zero entries satisfies `refutesN`, the pair proposer finds a refutation, for any number of
  unknowns. Constructive (`ratioMax`, `two_rows`). Three rows (A3's T1) and divisibility stay outside.
* **T9** `compatA` adapted a checker of R2's library to this one; retired with that library in step A5
  (a supplied checker is stated over this library).

## The rule inventory (A4.6, T12; generated since step A5)

The inventory of the library behind `#logic_neg_table` is data since step A5 (Z1): `rowsX` here
(one or more rows per root, a total function of the root; `guardJoint` has two, top level and
bounds under `letFree`), the value rules' `ValRule.rowsVal`, together `ValRule.inventoryXV`. Each
row's exactness is the root's `exactKindX`, the decision the search reads (`rowsX_spec`).
`#logic_rule_inventory` checks the rows against the constructors of `CertX` and `ValCert` and prints
the table; the checked-in copy is the `#guard_msgs` in `Cleap/Bridge/A5Tests.lean`.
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
    rw [if_neg hn]

theorem dot_upd {f : Nat → Int} {j : Nat} {c : Int} {v : Nat → Nat} :
    ∀ {n : Nat}, j < n → dot n (upd f j c) v = c * v j + dot n f v
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h => by
    show upd f j c n * v n + dot n (upd f j c) v = c * v j + (f n * v n + dot n f v)
    by_cases hn : n = j
    · subst hn
      rw [dot_upd_ge (Nat.le_refl n)]
      unfold upd
      rw [if_pos rfl, Int.add_mul, Int.add_assoc]
    · have hj : j < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun he => hn he.symm)
      rw [dot_upd hj]
      unfold upd
      rw [if_neg hn, Int.add_left_comm]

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
      · rw [if_pos hl] at h; cases h; exact ih
      · rw [if_neg hl] at h
        cases ha : admits c.rel l with
        | false => rw [ha] at h; cases h
        | true =>
          rw [if_pos ha] at h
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

/-! ## A3.1: one certificate language -/

/-- **The certificate of an absence, extended** (K1): one constructor per rule of A1 and A2, and the
rules of A3. The structural rules (`choice`, `guardBody`, `letFree`, the case rules, the pair rules)
appear once. -/
inductive CertX where
  /-- NEG4's leaf: a false atom on number variables. -/
  | guardAtom
  /-- NEG4's leaf: a false atom on the first field of a pair. -/
  | guardProjAtom
  /-- **A2.2** (P4): a false atom read through a chain of projections bound by `let`. -/
  | guardProj
  /-- L2: `failed`. -/
  | fail
  /-- L3: a choice whose two alternatives are absent. -/
  | choice (l r : CertX)
  /-- L4: leading atoms jointly unsatisfiable. -/
  | guardJoint
  /-- A guard in front of an absent body. -/
  | guardBody (c : CertX)
  /-- L5: one certificate for every value of a private unknown. -/
  | letFree (c : CertX)
  /-- **A2.1** (P1): a private number unknown, a subtree at zero and one for every successor. -/
  | letCases (cz cs : CertX)
  /-- L7: a match on a number variable whose value is zero. -/
  | caseZero (c : CertX)
  /-- L7: a match on a number variable whose value is a successor. -/
  | caseSucc (c : CertX)
  /-- L6: a pair whose first component has no total result. -/
  | pairFst (c : CertX)
  /-- L6: a pair whose second component has no total result. -/
  | pairSnd (c : CertX)
  /-- **A3.5** (K9): `n` private number unknowns, the leading atoms refuted by the multipliers, one
  per atom in order. -/
  | freeN (n : Nat) (ls : List Int)
  /-- **A3.4** (K8): `n` private number unknowns, the `i`-th leading atom an equality that `d`
  refutes by divisibility. -/
  | parity (n i : Nat) (d : Int)
  deriving DecidableEq, Repr

/-- **The root of an extended certificate**: the name of the rule at the top. -/
inductive RootX where
  | guardAtom
  | guardProjAtom
  | guardProj
  | fail
  | choice
  | guardJoint
  | guardBody
  | letFree
  | letCases
  | caseZero
  | caseSucc
  | pairFst
  | pairSnd
  | freeN
  | parity
  deriving DecidableEq, Repr

def CertX.root : CertX → RootX
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom
  | .guardProj => .guardProj
  | .fail => .fail
  | .choice _ _ => .choice
  | .guardJoint => .guardJoint
  | .guardBody _ => .guardBody
  | .letFree _ => .letFree
  | .letCases _ _ => .letCases
  | .caseZero _ => .caseZero
  | .caseSucc _ => .caseSucc
  | .pairFst _ => .pairFst
  | .pairSnd _ => .pairSnd
  | .freeN _ _ => .freeN
  | .parity _ _ _ => .parity

/-- The user-visible label of a root. -/
def RootX.label : RootX → String
  | .guardAtom => "guardAtom"
  | .guardProjAtom => "guardProjAtom"
  | .guardProj => "guardProj"
  | .fail => "fail"
  | .choice => "choice"
  | .guardJoint => "guardJoint"
  | .guardBody => "guardBody"
  | .letFree => "letFree"
  | .letCases => "letCases"
  | .caseZero => "caseZero"
  | .caseSucc => "caseSucc"
  | .pairFst => "pairFst"
  | .pairSnd => "pairSnd"
  | .freeN => "freeN"
  | .parity => "parity"

/-- Every root of the extended library, in the order of its constructors. -/
def RootX.all : List RootX :=
  [.guardAtom, .guardProjAtom, .guardProj, .fail, .choice, .guardJoint, .guardBody, .letFree,
    .letCases, .caseZero, .caseSucc, .pairFst, .pairSnd, .freeN, .parity]

theorem RootX.mem_all (r : RootX) : r ∈ RootX.all := by cases r <;> decide

/-- The roots used anywhere in a certificate, top first. -/
def CertX.roots : CertX → List RootX
  | .choice l r => .choice :: (l.roots ++ r.roots)
  | .guardBody c => .guardBody :: c.roots
  | .letFree c => .letFree :: c.roots
  | .letCases cz cs => .letCases :: (cz.roots ++ cs.roots)
  | .caseZero c => .caseZero :: c.roots
  | .caseSucc c => .caseSucc :: c.roots
  | .pairFst c => .pairFst :: c.roots
  | .pairSnd c => .pairSnd :: c.roots
  | c => [c.root]

/-- **The printed form of a certificate**, a function of the certificate alone: the tree of rule
names; the case split with its two subtrees labelled; a refutation with its multipliers, one per
leading atom in order; a divisibility certificate with its atom and divisor. -/
def CertX.text : CertX → String
  | .choice l r => s!"choice({l.text}, {r.text})"
  | .guardBody c => s!"guardBody({c.text})"
  | .letFree c => s!"letFree({c.text})"
  | .letCases cz cs => s!"letCases(zero: {cz.text}, succ: {cs.text})"
  | .caseZero c => s!"caseZero({c.text})"
  | .caseSucc c => s!"caseSucc({c.text})"
  | .pairFst c => s!"pairFst({c.text})"
  | .pairSnd c => s!"pairSnd({c.text})"
  | .freeN n ls => s!"free{n}(multipliers {ls})"
  | .parity n i d => s!"parity{n}(atom {i}, divisor {d})"
  | c => c.root.label

/-- **The rules of absence, one library** (K1), indexed by the extended certificate. -/
inductive AbsRuleX : {Γ : Ctx} → {a : Ty} → CertX → Env Γ → Tm Γ a → Prop where
  /-- NEG4's rule: a guard whose atom is false in `ρ`. -/
  | guardAtom {Γ : Ctx} {a : Ty} {ρ : Env Γ} {rel : Rel} {ts : List (Int × Var Γ .nat)} {k : Int}
      {e : Tm Γ a} :
      (∀ s, linVal ρ ts = some s → rel.test (s + k) = false) →
      AbsRuleX .guardAtom ρ (.guard (.atom rel ts k) e)
  /-- NEG4's rule (G4): a false atom on the first field of a pair variable. -/
  | guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel} {x : Var Γ (.pair b c)}
      {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) →
      AbsRuleX .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)
  /-- **A2.2.** A guard whose condition is a chain of projections bound by `let` and then an atom,
  false at the chain's environment. -/
  | guardProj {Γ Δ : Ctx} {a : Ty} {ρ : Env Γ} (ch : Proj Γ Δ) {rel : Rel}
      {ts : List (Int × Var Δ .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false) →
      AbsRuleX .guardProj ρ (.guard (ch.tm (.atom rel ts k)) e)
  | fail {Γ : Ctx} {a : Ty} {ρ : Env Γ} : AbsRuleX .fail ρ (.failed : Tm Γ a)
  | choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {c₁ c₂ : CertX} :
      AbsRuleX c₁ ρ e₁ → AbsRuleX c₂ ρ e₂ → AbsRuleX (.choice c₁ c₂) ρ (.choice e₁ e₂)
  | guardJoint {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} :
      ((∀ c ∈ leadAtoms e, c.Holds ρ) → False) → AbsRuleX .guardJoint ρ e
  | guardBody {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {e : Tm Γ a} {c : CertX} :
      AbsRuleX c ρ e → AbsRuleX (.guardBody c) ρ (.guard g e)
  | letFree {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : CertX} :
      (∀ u : Val b, AbsRuleX c (.cons u ρ) body) → AbsRuleX (.letFree c) ρ (.let_ .free body)
  /-- **A2.1.** A case split on a private number unknown: the body absent at `y = 0` with `cz`, and
  at `y = succ w` with `cs`, uniformly in `w`. No subtree for `⊥`: the proof covers it (K10). -/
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
  /-- **A3.5.** `n` private number unknowns whose body's leading atoms the multipliers refute. The
term is a variable index with the shape as a premise (`peel`), so that inversion on any term
works. -/
  | freeN {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n : Nat} {e : Tm Γ a} {body : Tm (natCtx n Γ) a}
      {ls : List Int} :
      peel n e = some body → refutesN n ρ (leadAtoms body) ls = true → AbsRuleX (.freeN n ls) ρ e
  /-- **A3.4.** `n` private number unknowns, a leading equality refuted by divisibility. -/
  | parity {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n i : Nat} {d : Int} {e : Tm Γ a}
      {body : Tm (natCtx n Γ) a} :
      peel n e = some body → parityOk n ρ (leadAtoms body) i d = true →
      AbsRuleX (.parity n i d) ρ e

/-! ## The exclusion of each rule, proved once (B2) -/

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
the zero subtree excludes (K10). -/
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

/-- **A3.5.** A refuted joint store excludes every total value, at every vector of values of the
unknowns. -/
theorem freeN_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n : Nat} {body : Tm (natCtx n Γ) a}
    {ls : List Int} (h : refutesN n ρ (leadAtoms body) ls = true) : Excl ρ (lets n body) := by
  intro v hv hd
  obtain ⟨δ, hδ, hb⟩ := derives_lets hd
  exact refutesN_sound h hδ (leadAtoms_holds hv hb)

/-- **A3.4.** An equality refuted by divisibility excludes every total value. -/
theorem parity_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n i : Nat} {d : Int}
    {body : Tm (natCtx n Γ) a} (h : parityOk n ρ (leadAtoms body) i d = true) :
    Excl ρ (lets n body) := by
  intro v hv hd
  obtain ⟨δ, hδ, hb⟩ := derives_lets hd
  exact parityOk_sound h hδ (leadAtoms_holds hv hb)

/-- **B2: the exclusion of every rule of the library**, one induction: no total value is derived. -/
theorem AbsRuleX.excl {Γ : Ctx} {a : Ty} {c : CertX} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleX c ρ e) : Excl ρ e := by
  induction h with
  | guardAtom hf => exact fun _ hv => (AbsRule.guardAtom hf).excl hv
  | guardProjAtom hf => exact fun _ hv => (AbsRule.guardProjAtom hf).excl hv
  | guardProj ch hf => exact guardProj_excl ch hf
  | fail => exact fail_excl
  | choice _ _ ih₁ ih₂ => exact choice_excl ih₁ ih₂
  | guardJoint h => exact fun _ hv hd => h (leadAtoms_holds hv hd)
  | guardBody _ ih => exact guardBody_excl ih
  | letFree _ ih => exact letFree_excl ih
  | letCases _ _ ihz ihs => exact letCases_excl ihz ihs
  | caseZero hx _ ih => exact caseZero_excl hx ih
  | caseSucc hx _ ih => exact caseSucc_excl hx ih
  | pairFst _ ih => exact pairFst_excl ih
  | pairSnd _ ih => exact pairSnd_excl ih
  | freeN hp h => exact (peel_spec hp) ▸ freeN_excl h
  | parity hp h => exact (peel_spec hp) ▸ parity_excl h

/-- **B2, invariance under public agreement**: every rule at a public input depends only on the
input. -/
theorem invariantX {a : Ty} (c : CertX) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleX c (envAt p ρ) body) :=
  fun _ τ hag h => show AbsRuleX c (.cons (gval (τ (.prog p))) .nil) body from
    (hag _ (mem_iface_prog p)) ▸ h

/-- **J1**: the case-split rule, invariant, for every pair of subtrees. -/
theorem letCases_invariant {a : Ty} (cz cs : CertX) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleX (.letCases cz cs) (envAt p ρ) body) :=
  invariantX _ body p

/-! ## Derived rules -/

/-- **B5: A2's two-unknown rule, derived** as the instance `n = 2` of `freeN`. -/
theorem AbsRuleX.free2 {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: .nat :: Γ) a}
    {ls : List Int} (h : refutes ρ (leadAtoms body) ls = true) :
    AbsRuleX (.freeN 2 ls) ρ (.let_ .free (.let_ .free body)) :=
  .freeN (n := 2) rfl h

/-- **J2.** One certificate for every value gives the case split with that certificate twice. -/
theorem letCases_of_uniform {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {c : CertX}
    (h : ∀ u, AbsRuleX c (.cons u ρ) body) : AbsRuleX (.letCases c c) ρ (.let_ .free body) :=
  .letCases (h _) (fun _ => h _)

/-- **J3.** NEG4's `guardProjAtom` is the chain of one first projection. -/
theorem guardProj_of_guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel}
    {x : Var Γ (.pair b c)} {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a}
    (hf : ∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) :
    AbsRuleX .guardProj ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e) :=
  .guardProj (.fst x .nil) hf

/-- **J3**, from the leaf: a certificate `guardProjAtom` gives `guardProj`. -/
theorem guardProj_of_leaf {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel}
    {x : Var Γ (.pair b c)} {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a}
    (h : AbsRuleX .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)) :
    AbsRuleX .guardProj ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e) := by
  cases h with
  | guardProjAtom hf => exact guardProj_of_guardProjAtom hf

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

/-! ## The checker of a given certificate (K5) -/

/-- **Closure under the structural rules** of a predicate on certificates and terms: what the
structural checker below needs of the property it establishes. -/
structure Closed {Δ : Ctx} (R : ∀ {b : Ty}, CertX → Tm Δ b → Prop) : Prop where
  fail : ∀ {b : Ty}, R .fail (.failed : Tm Δ b)
  choice : ∀ {b : Ty} {c₁ c₂ : CertX} {e₁ e₂ : Tm Δ b}, R c₁ e₁ → R c₂ e₂ →
    R (.choice c₁ c₂) (.choice e₁ e₂)
  guardBody : ∀ {b : Ty} {c : CertX} {g : Tm Δ .bit} {e : Tm Δ b}, R c e → R (.guardBody c) (.guard g e)
  pairFst : ∀ {b b' : Ty} {c : CertX} {e₁ : Tm Δ b} {e₂ : Tm Δ b'}, R c e₁ → R (.pairFst c) (.pair e₁ e₂)
  pairSnd : ∀ {b b' : Ty} {c : CertX} {e₁ : Tm Δ b} {e₂ : Tm Δ b'}, R c e₂ → R (.pairSnd c) (.pair e₁ e₂)

/-- **The structural part of a check**, over any context: failure and the structural rules that
don't bind; anything else goes to `leaf`. Used where a premise quantifies over environments (every
value of an unknown, every successor, every environment), so that the check is the same recursion in
each mode. -/
def checkG {Δ : Ctx} (leaf : CertX → (b : Ty) → Tm Δ b → Bool) : CertX → {a : Ty} → Tm Δ a → Bool
  | .fail, _, .failed => true
  | .choice l r, _, .choice e₁ e₂ => checkG leaf l e₁ && checkG leaf r e₂
  | .guardBody c, _, .guard _ e => checkG leaf c e
  | .pairFst c, _, .pair e₁ _ => checkG leaf c e₁
  | .pairSnd c, _, .pair _ e₂ => checkG leaf c e₂
  | c, a, e => leaf c a e

theorem checkG_sound {Δ : Ctx} {R : ∀ {b : Ty}, CertX → Tm Δ b → Prop} (hR : Closed R)
    {leaf : CertX → (b : Ty) → Tm Δ b → Bool}
    (hleaf : ∀ {c : CertX} {b : Ty} {e : Tm Δ b}, leaf c b e = true → R c e) :
    ∀ {c : CertX} {a : Ty} {e : Tm Δ a}, checkG leaf c e = true → R c e := by
  intro c a e h
  fun_induction checkG leaf c e with
  | case1 => exact hR.fail
  | case2 =>
    rename_i ih₁ ih₂
    simp only [Bool.and_eq_true] at h
    exact hR.choice (ih₁ h.1) (ih₂ h.2)
  | case3 => rename_i ih; exact hR.guardBody (ih h)
  | case4 => rename_i ih; exact hR.pairFst (ih h)
  | case5 => rename_i ih; exact hR.pairSnd (ih h)
  | case6 => exact hleaf h

/-- The check of a certificate valid at **every** environment: failure and the structural rules. -/
def checkIndep {Δ : Ctx} {a : Ty} (c : CertX) (e : Tm Δ a) : Bool := checkG (fun _ _ _ => false) c e

theorem closed_indep {Δ : Ctx} : Closed (Δ := Δ) (fun c e => ∀ ρ, AbsRuleX c ρ e) where
  fail := fun _ => .fail
  choice := fun h₁ h₂ ρ => .choice (h₁ ρ) (h₂ ρ)
  guardBody := fun h ρ => .guardBody (h ρ)
  pairFst := fun h ρ => .pairFst (h ρ)
  pairSnd := fun h ρ => .pairSnd (h ρ)

theorem checkIndep_sound {Δ : Ctx} {a : Ty} {c : CertX} {e : Tm Δ a} (h : checkIndep c e = true) :
    ∀ ρ, AbsRuleX c ρ e :=
  checkG_sound (R := fun c e => ∀ ρ, AbsRuleX c ρ e) (leaf := fun _ _ _ => false) closed_indep
    (fun hl => by cases hl) h

/-- A leaf at every value of the innermost binding: the bounds procedure (`jointEmptyB`). -/
def leafAll {Γ : Ctx} (ρ : Env Γ) : CertX → (b : Ty) → Tm (.nat :: Γ) b → Bool
  | .guardJoint, _, e => jointEmptyB ρ e
  | _, _, _ => false

/-- The check of a certificate valid at **every** value of the innermost binding (L5's premise). -/
def checkAll {Γ : Ctx} {a : Ty} (ρ : Env Γ) (c : CertX) (e : Tm (.nat :: Γ) a) : Bool :=
  checkG (leafAll ρ) c e

theorem closed_all {Γ : Ctx} (ρ : Env Γ) :
    Closed (Δ := .nat :: Γ) (fun c e => ∀ u, AbsRuleX c (.cons u ρ) e) where
  fail := fun _ => .fail
  choice := fun h₁ h₂ u => .choice (h₁ u) (h₂ u)
  guardBody := fun h u => .guardBody (h u)
  pairFst := fun h u => .pairFst (h u)
  pairSnd := fun h u => .pairSnd (h u)

theorem checkAll_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {c : CertX} {e : Tm (.nat :: Γ) a}
    (h : checkAll ρ c e = true) : ∀ u, AbsRuleX c (.cons u ρ) e := by
  refine checkG_sound (R := fun c e => ∀ u, AbsRuleX c (.cons u ρ) e) (closed_all ρ) ?_ h
  intro c b e hl
  unfold leafAll at hl
  split at hl
  · exact fun u => .guardJoint (guardJoint_premise (jointEmptyB_sound hl u))
  · cases hl

/-- A leaf at every successor value of the innermost binding: a match on it selects its successor
branch, which must then hold at every environment; or the bounds procedure. -/
def leafSucc {Γ : Ctx} (ρ : Env Γ) : CertX → (b : Ty) → Tm (.nat :: Γ) b → Bool
  | .caseSucc c, _, .caseNat (.var .here) _ f => checkIndep c f
  | .guardJoint, _, e => jointEmptyB ρ e
  | _, _, _ => false

/-- The check of a certificate valid at **every** successor value of the innermost binding
(A2.1's successor premise; it covers every tail, incomplete ones included, K10). -/
def checkSucc {Γ : Ctx} {a : Ty} (ρ : Env Γ) (c : CertX) (e : Tm (.nat :: Γ) a) : Bool :=
  checkG (leafSucc ρ) c e

theorem closed_succ {Γ : Ctx} (ρ : Env Γ) :
    Closed (Δ := .nat :: Γ) (fun c e => ∀ w, AbsRuleX c (.cons (.succ w) ρ) e) where
  fail := fun _ => .fail
  choice := fun h₁ h₂ u => .choice (h₁ u) (h₂ u)
  guardBody := fun h u => .guardBody (h u)
  pairFst := fun h u => .pairFst (h u)
  pairSnd := fun h u => .pairSnd (h u)

theorem checkSucc_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {c : CertX} {e : Tm (.nat :: Γ) a}
    (h : checkSucc ρ c e = true) : ∀ w, AbsRuleX c (.cons (.succ w) ρ) e := by
  refine checkG_sound (R := fun c e => ∀ w, AbsRuleX c (.cons (.succ w) ρ) e) (closed_succ ρ) ?_ h
  intro c b e hl
  unfold leafSucc at hl
  split at hl
  · exact fun w => .caseSucc rfl (checkIndep_sound hl _)
  · exact fun w => .guardJoint (guardJoint_premise (jointEmptyB_sound hl _))
  · cases hl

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

/-- Whether some atom of the list is false at `ρ`: the premise of the joint rule, decided. -/
def anyFalse {Γ : Ctx} (ρ : Env Γ) : List (Atom Γ) → Bool
  | [] => false
  | c :: cs => !c.holds? ρ || anyFalse ρ cs

theorem anyFalse_sound {Γ : Ctx} {ρ : Env Γ} :
    ∀ {cs : List (Atom Γ)}, anyFalse ρ cs = true → (∀ c ∈ cs, c.Holds ρ) → False
  | [], h, _ => by cases h
  | c :: cs, h, hall => by
    have h' : (!c.holds? ρ || anyFalse ρ cs) = true := h
    cases hc : c.holds? ρ with
    | false =>
      rw [Atom.holds?_iff.mpr (hall c (.head _))] at hc; cases hc
    | true =>
      rw [hc] at h'
      exact anyFalse_sound h' (fun d hd => hall d (.tail _ hd))

theorem anyFalse_complete {Γ : Ctx} {ρ : Env Γ} :
    ∀ {cs : List (Atom Γ)}, anyFalse ρ cs = false → ∀ c ∈ cs, c.Holds ρ
  | [], _, _, hm => nomatch hm
  | c :: cs, h, d, hd => by
    have h' : (!c.holds? ρ || anyFalse ρ cs) = false := h
    cases hc : c.holds? ρ with
    | false => rw [hc] at h'; cases h'
    | true =>
      rw [hc] at h'
      cases hd with
      | head => exact Atom.holds?_iff.mp hc
      | tail _ hd => exact anyFalse_complete h' d hd

/-- NEG4's head check on number variables. -/
def atomHead {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Bool
  | .atom rel ts k => atomFalse ρ rel ts k
  | _ => false

/-- NEG4's head check on the first field of a pair. -/
def projAtomHead {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Bool
  | .let_ (.fst (.var x)) (.atom rel ts k) => atomFalse (.cons (fstVal (ρ.get x)) ρ) rel ts k
  | _ => false

/-- L5's premise for a binder of any type: by the bounds procedure for a number, else valid at
every environment. -/
def checkLet {Γ : Ctx} {a b : Ty} (ρ : Env Γ) (c : CertX) (body : Tm (b :: Γ) a) : Bool :=
  match b, body with
  | .nat, body => checkAll ρ c body
  | _, body => checkIndep c body

theorem checkLet_sound {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {c : CertX} {body : Tm (b :: Γ) a}
    (h : checkLet ρ c body = true) : ∀ u, AbsRuleX c (.cons u ρ) body := by
  unfold checkLet at h
  split at h
  · exact checkAll_sound h
  · exact fun u => checkIndep_sound h _

/-- **The checker of a given certificate at `ρ`** (K5): structural recursion on the certificate.
Admissibility in the extended library is this check; it doesn't depend on how the certificate was
found. -/
def checkX : CertX → {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Bool
  | .guardAtom, _, _, ρ, e => match e with
    | .guard g _ => atomHead ρ g
    | _ => false
  | .guardProjAtom, _, _, ρ, e => match e with
    | .guard g _ => projAtomHead ρ g
    | _ => false
  | .guardProj, _, _, ρ, e => match e with
    | .guard g _ => projFalse ρ g
    | _ => false
  | .fail, _, _, _, e => match e with
    | .failed => true
    | _ => false
  | .choice l r, _, _, ρ, e => match e with
    | .choice e₁ e₂ => checkX l ρ e₁ && checkX r ρ e₂
    | _ => false
  | .guardJoint, _, _, ρ, e => anyFalse ρ (leadAtoms e)
  | .guardBody c, _, _, ρ, e => match e with
    | .guard _ e => checkX c ρ e
    | _ => false
  | .letFree c, _, _, ρ, e => match e with
    | .let_ .free body => checkLet ρ c body
    | _ => false
  | .letCases cz cs, _, _, ρ, e => match e with
    | .let_ (a := .nat) .free body => checkX cz (.cons .nzero ρ) body && checkSucc ρ cs body
    | _ => false
  | .caseZero c, _, _, ρ, e => match e with
    | .caseNat (.var x) z _ => match ρ.get x with
      | .nzero => checkX c ρ z
      | _ => false
    | _ => false
  | .caseSucc c, _, _, ρ, e => match e with
    | .caseNat (.var x) _ f => match ρ.get x with
      | .succ u => checkX c (.cons u ρ) f
      | _ => false
    | _ => false
  | .pairFst c, _, _, ρ, e => match e with
    | .pair e₁ _ => checkX c ρ e₁
    | _ => false
  | .pairSnd c, _, _, ρ, e => match e with
    | .pair _ e₂ => checkX c ρ e₂
    | _ => false
  | .freeN n ls, _, _, ρ, e => match peel n e with
    | some body => refutesN n ρ (leadAtoms body) ls
    | none => false
  | .parity n i d, _, _, ρ, e => match peel n e with
    | some body => parityOk n ρ (leadAtoms body) i d
    | none => false

/-- **The checker is sound** (B2): the relation holds at an accepted certificate. -/
theorem checkX_sound : ∀ {c : CertX} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a},
    checkX c ρ e = true → AbsRuleX c ρ e := by
  intro c
  induction c with
  | guardAtom =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    rename_i g e
    unfold atomHead at h
    split at h
    · exact .guardAtom (atomFalse_spec h)
    · cases h
  | guardProjAtom =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    rename_i g e
    unfold projAtomHead at h
    split at h
    · exact .guardProjAtom (atomFalse_spec h)
    · cases h
  | guardProj =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    obtain ⟨Δ, ch, rel, ts, k, rfl, hf⟩ := projFalse_sound h
    exact .guardProj ch hf
  | fail =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    exact .fail
  | choice l r ihl ihr =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX, Bool.and_eq_true] at h <;> try exact absurd h Bool.false_ne_true
    exact .choice (ihl h.1) (ihr h.2)
  | guardJoint =>
    intro Γ a ρ e h
    exact .guardJoint (anyFalse_sound h)
  | guardBody c ih =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    exact .guardBody (ih h)
  | letFree c ih =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    rename_i e₁ body
    cases e₁ <;> simp only at h <;> try cases h
    exact .letFree (checkLet_sound h)
  | letCases cz cs ihz ihs =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    rename_i b e₁ body
    cases b <;> cases e₁ <;> simp only [Bool.and_eq_true] at h <;> try exact absurd h Bool.false_ne_true
    exact .letCases (ihz h.1) (checkSucc_sound h.2)
  | caseZero c ih =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    rename_i s z f
    cases s <;> simp only at h <;> try cases h
    rename_i x
    cases hx : ρ.get x <;> rw [hx] at h <;> try cases h
    exact .caseZero hx (ih h)
  | caseSucc c ih =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    rename_i s z f
    cases s <;> simp only at h <;> try cases h
    rename_i x
    cases hx : ρ.get x <;> rw [hx] at h <;> try cases h
    exact .caseSucc hx (ih h)
  | pairFst c ih =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    exact .pairFst (ih h)
  | pairSnd c ih =>
    intro Γ a ρ e h
    cases e <;> simp only [checkX] at h <;> try cases h
    exact .pairSnd (ih h)
  | freeN n ls =>
    intro Γ a ρ e h
    unfold checkX at h
    split at h
    · rename_i body hp
      exact .freeN hp h
    · cases h
  | parity n i d =>
    intro Γ a ρ e h
    unfold checkX at h
    split at h
    · rename_i body hp
      exact .parity hp h
    · cases h

/-! ## A3.2: embeddings from R2's library (K2, B1) -/

/-- **The embedding of a root.** -/
def _root_.Cleap.Bridge.AbsRules.Root.toX : Root → RootX
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom
  | .fail => .fail
  | .choice => .choice
  | .guardJoint => .guardJoint
  | .guardBody => .guardBody
  | .letFree => .letFree
  | .caseZero => .caseZero
  | .caseSucc => .caseSucc
  | .pairFst => .pairFst
  | .pairSnd => .pairSnd

/-- **The embedding of a certificate**: each rule of A1's library to the rule of the same name. -/
def _root_.Cleap.Bridge.AbsRules.Cert.toX : Cert → CertX
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom
  | .fail => .fail
  | .choice l r => .choice l.toX r.toX
  | .guardJoint => .guardJoint
  | .guardBody c => .guardBody c.toX
  | .letFree c => .letFree c.toX
  | .caseZero c => .caseZero c.toX
  | .caseSucc c => .caseSucc c.toX
  | .pairFst c => .pairFst c.toX
  | .pairSnd c => .pairSnd c.toX

/-- **B1, roots**: the embedding commutes with the root. -/
theorem toX_root : ∀ c : Cert, c.toX.root = c.root.toX := by
  intro c; cases c <;> rfl

/-- **B1, labels**: a root keeps its label. -/
theorem toX_label : ∀ r : Root, r.toX.label = r.label := by
  intro r; cases r <;> rfl

/-- **B1, the roots used**: the embedding commutes with the list of roots in a tree. -/
theorem toX_roots : ∀ c : Cert, c.toX.roots = c.roots.map Root.toX
  | .guardAtom | .guardProjAtom | .fail | .guardJoint => rfl
  | .choice l r => by
    show RootX.choice :: (l.toX.roots ++ r.toX.roots) = RootX.choice :: (l.roots ++ r.roots).map Root.toX
    rw [toX_roots l, toX_roots r, List.map_append]
  | .guardBody c | .letFree c | .caseZero c | .caseSucc c | .pairFst c | .pairSnd c => by
    simp only [Cert.toX, CertX.roots, Cert.roots, List.map_cons, toX_roots c]; rfl

/-- **B1, printed explanations**: an old certificate prints the same through the embedding. -/
theorem toX_text : ∀ c : Cert, c.toX.text = c.text
  | .guardAtom | .guardProjAtom | .fail | .guardJoint => rfl
  | .choice l r => by
    show s!"choice({l.toX.text}, {r.toX.text})" = s!"choice({l.text}, {r.text})"
    rw [toX_text l, toX_text r]
  | .guardBody c => by show s!"guardBody({c.toX.text})" = s!"guardBody({c.text})"; rw [toX_text c]
  | .letFree c => by show s!"letFree({c.toX.text})" = s!"letFree({c.text})"; rw [toX_text c]
  | .caseZero c => by show s!"caseZero({c.toX.text})" = s!"caseZero({c.text})"; rw [toX_text c]
  | .caseSucc c => by show s!"caseSucc({c.toX.text})" = s!"caseSucc({c.text})"; rw [toX_text c]
  | .pairFst c => by show s!"pairFst({c.toX.text})" = s!"pairFst({c.text})"; rw [toX_text c]
  | .pairSnd c => by show s!"pairSnd({c.toX.text})" = s!"pairSnd({c.text})"; rw [toX_text c]

/-- **B1, meaning, one direction**: an old proof is a proof of the embedded certificate. -/
theorem _root_.Cleap.Bridge.AbsRules.AbsRuleA.toX {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} (h : AbsRuleA c ρ e) :
    AbsRuleX c.toX ρ e := by
  induction h with
  | guardAtom hf => exact .guardAtom hf
  | guardProjAtom hf => exact .guardProjAtom hf
  | fail => exact .fail
  | choice _ _ ih₁ ih₂ => exact .choice ih₁ ih₂
  | guardJoint h => exact .guardJoint h
  | guardBody _ ih => exact .guardBody ih
  | letFree _ ih => exact .letFree ih
  | caseZero hx _ ih => exact .caseZero hx ih
  | caseSucc hx _ ih => exact .caseSucc hx ih
  | pairFst _ ih => exact .pairFst ih
  | pairSnd _ ih => exact .pairSnd ih

/-- **B1, meaning, the other direction**: a proof of an embedded certificate is an old proof. -/
theorem AbsRuleX.ofToX : ∀ {c : Cert} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a},
    AbsRuleX c.toX ρ e → AbsRuleA c ρ e := by
  intro c
  induction c with
  | guardAtom => intro _ _ _ _ h; cases h with | guardAtom hf => exact .guardAtom hf
  | guardProjAtom => intro _ _ _ _ h; cases h with | guardProjAtom hf => exact .guardProjAtom hf
  | fail => intro _ _ _ _ h; cases h with | fail => exact .fail
  | choice l r ihl ihr => intro _ _ _ _ h; cases h with | choice h₁ h₂ => exact .choice (ihl h₁) (ihr h₂)
  | guardJoint => intro _ _ _ _ h; cases h with | guardJoint h => exact .guardJoint h
  | guardBody c ih => intro _ _ _ _ h; cases h with | guardBody h => exact .guardBody (ih h)
  | letFree c ih => intro _ _ _ _ h; cases h with | letFree h => exact .letFree fun u => ih (h u)
  | caseZero c ih => intro _ _ _ _ h; cases h with | caseZero hx h => exact .caseZero hx (ih h)
  | caseSucc c ih => intro _ _ _ _ h; cases h with | caseSucc hx h => exact .caseSucc hx (ih h)
  | pairFst c ih => intro _ _ _ _ h; cases h with | pairFst h => exact .pairFst (ih h)
  | pairSnd c ih => intro _ _ _ _ h; cases h with | pairSnd h => exact .pairSnd (ih h)

/-- **B1, the meaning of every old certificate is kept.** -/
theorem absRuleA_iff_toX {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} :
    AbsRuleA c ρ e ↔ AbsRuleX c.toX ρ e :=
  ⟨AbsRuleA.toX, AbsRuleX.ofToX⟩

/-- **B1, admissibility where claimed**: an admissible old certificate is admissible in the extended
library. (The converse fails: the extended library admits more, K3.) -/
theorem _root_.Cleap.Bridge.AbsRules.AdmA.toX {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} (h : AdmA c ρ e) :
    checkX c.toX ρ e = true := by
  induction h with
  | guardAtom hf => exact atomFalse_of hf
  | guardProjAtom hf => exact atomFalse_of hf
  | fail => rfl
  | choice _ _ ih₁ ih₂ =>
    show (checkX _ _ _ && checkX _ _ _) = true
    rw [ih₁, ih₂]; rfl
  | guardJoint h =>
    show anyFalse _ _ = true
    cases ha : anyFalse _ _ with
    | true => rfl
    | false => exact absurd (anyFalse_complete ha) h
  | guardBody _ ih => exact ih
  | letFree hj => exact jointEmptyB_of_jointEmpty hj
  | caseZero hx _ ih => simp only [Cert.toX, checkX, hx]; exact ih
  | caseSucc hx _ ih => simp only [Cert.toX, checkX, hx]; exact ih
  | pairFst _ ih => exact ih
  | pairSnd _ ih => exact ih

/-- **J2**, from A1's rule: where `letFree c` applies, so does `letCases c c`, embedded. -/
theorem letCases_of_letFree {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {c : Cert}
    (h : AbsRuleA (.letFree c) ρ (.let_ .free body)) :
    AbsRuleX (.letCases c.toX c.toX) ρ (.let_ .free body) := by
  cases h with
  | letFree h => exact letCases_of_uniform (fun u => (h u).toX)

/-- **The old leaf conversions**, kept: NEG4's named rules are the leaves of the extended library. -/
theorem absRuleN_iff_absRuleX {Γ : Ctx} {a : Ty} {n : AbsName} {ρ : Env Γ} {e : Tm Γ a} :
    AbsRuleN n ρ e ↔ AbsRuleX n.leaf.toX ρ e :=
  Cleap.Bridge.AbsRules.absRuleN_iff_absRuleA.trans absRuleA_iff_toX

/-! ## Proposers and the search (K6, K7) -/

/-- What a proposer of multipliers sees of a leading atom at `ρ`: its coefficients on the unknowns
(by depth), its constant (the rest plus `k`, if the outer operands decode) and its relation. -/
structure Row where
  coeffs : List Int
  const : Option Int
  rel : Rel
  deriving Repr

/-- The rows of the leading atoms under `n` unknowns. -/
def rowsOf {Γ : Ctx} (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) : List Row :=
  cs.map fun c => ⟨(List.range n).map (splitN n ρ c.ts).row, (splitN n ρ c.ts).rest.map (· + c.k), c.rel⟩

/-- **A proposer** (K7): from the number of unknowns and the rows, candidate multiplier lists, one
entry per atom. Untrusted: whatever it proposes is checked by `refutesN`. -/
abbrev Proposer : Type := Nat → List Row → List (List Int)

/-- `l` at `i`, `0` elsewhere, in a list of length `m`. -/
def unit : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | m + 1, 0, l => l :: List.replicate m 0
  | m + 1, i + 1, l => 0 :: unit m i l

/-- The vector with `v` at `i`, `v'` at `j`, `0` elsewhere. -/
def vecAt (n i j : Nat) (v v' : Int) : List Int :=
  (List.range n).map fun k => if k = i then v else if k = j then v' else 0

/-- **The proposer of single atoms and pairs** (A2's candidates, over any number of unknowns): each
atom alone with either sign; each pair of atoms with multipliers that cancel one unknown (the
absolute values of the other atom's coefficients, or `1`), with every sign. A small fixed family,
not a solver. -/
def pairProposer : Proposer := fun _ rows =>
  let m := rows.length
  let idx := List.range m
  let singles := idx.flatMap fun i => [unit m i 1, unit m i (-1)]
  let pairs := idx.flatMap fun i => idx.flatMap fun j =>
    if i < j then
      let ri := rows.getD i ⟨[], none, .le⟩
      let rj := rows.getD j ⟨[], none, .le⟩
      let ai : List Int := 1 :: rj.coeffs.map fun c => (c.natAbs : Int)
      let aj : List Int := 1 :: ri.coeffs.map fun c => (c.natAbs : Int)
      ai.flatMap fun x => aj.flatMap fun y =>
        [vecAt m i j x y, vecAt m i j x (-y), vecAt m i j (-x) y, vecAt m i j (-x) (-y)]
    else []
  singles ++ pairs

/-- A row of Fourier–Motzkin elimination: `co · y + k ≤ 0`, obtained from the atoms with the
multipliers `mult`. -/
structure FMRow where
  co : List Int
  k : Int
  mult : List Int

/-- `a · x + b · y`, entrywise. -/
def lin2 (a : Int) (xs : List Int) (b : Int) (ys : List Int) : List Int :=
  List.zipWith (fun x y => a * x + b * y) xs ys

/-- One elimination step on the unknown at depth `j`: rows with a zero coefficient stay; each pair
of a positive and a negative coefficient is combined to cancel it. -/
def fmStep (j : Nat) (rows : List FMRow) : List FMRow :=
  let zero := rows.filter fun r => r.co.getD j 0 = 0
  let pos := rows.filter fun r => 0 < r.co.getD j 0
  let neg := rows.filter fun r => r.co.getD j 0 < 0
  zero ++ pos.flatMap fun p => neg.map fun q =>
    let a := p.co.getD j 0
    let b := (q.co.getD j 0).natAbs
    ⟨lin2 b p.co a q.co, b * p.k + a * q.k, lin2 b p.mult a q.mult⟩

/-- **Fourier–Motzkin elimination as a proposer** (K7). Each leading atom whose constant decodes is a
row (an equality two rows, of both signs); each unknown `y_j ≥ 0` a row with no multipliers. After
eliminating every unknown, a row `k ≤ 0` with `k > 0` proposes its multipliers. Untrusted; complete
in principle for the rational relaxation, which `refutesN`'s form decides, but not proved here. -/
def fmProposer : Proposer := fun n rows =>
  let m := rows.length
  let atomRows := (List.range m).flatMap fun i =>
    match rows.getD i ⟨[], none, .le⟩ with
    | ⟨co, some k, .le⟩ => [⟨co, k, unit m i 1⟩]
    | ⟨co, some k, .eq⟩ => [⟨co, k, unit m i 1⟩, ⟨co.map (- ·), -k, unit m i (-1)⟩]
    | _ => []
  let nonneg : List FMRow := (List.range n).map fun j => ⟨unit n j (-1), 0, List.replicate m 0⟩
  let final := (List.range n).foldl (fun rs j => fmStep j rs) (atomRows ++ nonneg)
  (final.filter fun r => 0 < r.k).map (·.mult)

/-- A supplied certificate as a proposer: one multiplier list. -/
def supplied (ls : List Int) : Proposer := fun _ _ => [ls]

/-- The proposers one after the other. -/
def Proposer.orElse (p q : Proposer) : Proposer := fun n rows => p n rows ++ q n rows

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

theorem firstOk_isSome {p : List Int → Bool} :
    ∀ {ls : List (List Int)} {l : List Int}, l ∈ ls → p l = true → (firstOk p ls).isSome
  | [], _, hm, _ => nomatch hm
  | l' :: ls, l, hm, hp => by
    unfold firstOk
    cases hp' : p l' with
    | true => rfl
    | false =>
      rw [if_neg Bool.false_ne_true]
      cases hm with
      | head => rw [hp'] at hp; cases hp
      | tail _ hm => exact firstOk_isSome hm hp

/-- The search for a refutation of `n` unknowns among a proposer's candidates. -/
def findRefutN {Γ : Ctx} (P : Proposer) (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) :
    Option (List Int) :=
  firstOk (refutesN n ρ cs) (P n (rowsOf n ρ cs))

theorem findRefutN_spec {Γ : Ctx} {P : Proposer} {n : Nat} {ρ : Env Γ}
    {cs : List (Atom (natCtx n Γ))} {ls : List Int} (h : findRefutN P n ρ cs = some ls) :
    refutesN n ρ cs ls = true :=
  firstOk_spec h

/-- The divisor a leading equality proposes: the greatest common divisor of its coefficients on the
unknowns. -/
def gcdOf (cs : List Int) : Int := (cs.foldl (fun g c => Nat.gcd g c.natAbs) 0 : Nat)

/-- The search for a divisibility certificate: the first leading equality whose coefficients' common
divisor doesn't divide its constant. -/
def findParity {Γ : Ctx} (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) :
    Option (Nat × Int) :=
  ((List.range cs.length).map fun i =>
      (i, gcdOf ((rowsOf n ρ cs).getD i ⟨[], none, .le⟩).coeffs)).find? fun (i, d) =>
    parityOk n ρ cs i d

/-- A certificate at every environment: failure and the structural rules (a proposer). -/
def indepP {Γ : Ctx} {a : Ty} : Tm Γ a → Option CertX
  | .failed => some .fail
  | .choice e₁ e₂ => match indepP e₁, indepP e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard _ e => (indepP e).map .guardBody
  | .pair e₁ e₂ => match indepP e₁ with
    | some c => some (.pairFst c)
    | none => (indepP e₂).map .pairSnd
  | _ => none

/-- A certificate at every value of the innermost binding (a proposer), over any context, with the
joint test `jt`. -/
def uniG {Δ : Ctx} {a : Ty} (jt : (b : Ty) → Tm Δ b → Bool) : Tm Δ a → Option CertX
  | .failed => some .fail
  | .choice e₁ e₂ => match uniG jt e₁, uniG jt e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => if jt _ (.guard g e) then some .guardJoint else (uniG jt e).map .guardBody
  | .pair e₁ e₂ => match uniG jt e₁ with
    | some c => some (.pairFst c)
    | none => (uniG jt e₂).map .pairSnd
  | _ => none

/-- A certificate at every value of the innermost binding (a proposer). -/
def uniP {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm (.nat :: Γ) a) : Option CertX :=
  uniG (fun _ e => jointEmptyB ρ e) e

/-- The successor side of a case split (a proposer), over any context: a choice and a guard are
followed, anything else goes to `leaf`. -/
def succG {Δ : Ctx} {a : Ty} (leaf : (b : Ty) → Tm Δ b → Option CertX) : Tm Δ a → Option CertX
  | .choice e₁ e₂ => match succG leaf e₁, succG leaf e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match leaf _ (.guard g e) with
    | some c => some c
    | none => (succG leaf e).map .guardBody
  | e => leaf _ e

/-- A leaf of the successor side: a match on `y` selects its successor branch, which must then hold
at every environment; anything else needs a certificate for every value. -/
def succLeafP {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm (.nat :: Γ) a → Option CertX
  | .caseNat (.var .here) _ f => (indepP f).map .caseSucc
  | e => uniP ρ e

/-- The successor side of A2.1 (a proposer). -/
def succP {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm (.nat :: Γ) a) : Option CertX :=
  succG (fun _ e => succLeafP ρ e) e

/-- The head rules on a guard's condition (a proposer): NEG4's two, then a chain of projections. -/
def headP {Γ : Ctx} {a : Ty} (ρ : Env Γ) (g : Tm Γ a) : Option CertX :=
  if atomHead ρ g then some .guardAtom
  else if projAtomHead ρ g then some .guardProjAtom
  else if projFalse ρ g then some .guardProj
  else none

/-- A refutation of the leading chain of private number bindings, when there are at least two:
linear (with the proposer), then divisibility. -/
def chainP {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  let n := chainLen e
  if n < 2 then none else
  match peel n e with
  | some body => match findRefutN P n ρ (leadAtoms body) with
    | some ls => some (.freeN n ls)
    | none => (findParity n ρ (leadAtoms body)).map fun (i, d) => .parity n i d
  | none => none

/-- **The proposal of a certificate** (untrusted): by the term's head, in A2's order. A private number
binding is tried, in order, by A1's bounds procedure, as a chain of unknowns (`freeN`, `parity`),
uniformly, and by cases. -/
def propose {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) : Tm Γ a → Option CertX
  | .failed => some .fail
  | .choice e₁ e₂ => match propose P ρ e₁, propose P ρ e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match headP ρ g with
    | some c => some c
    | none => match propose P ρ e with
      | some c => some (.guardBody c)
      | none => if anyFalse ρ (leadAtoms (.guard g e)) then some .guardJoint else none
  | .let_ (a := .nat) .free body =>
    if jointEmpty ρ body then some (.letFree .guardJoint) else
    match chainP P ρ (.let_ .free body) with
    | some c => some c
    | none => match uniP ρ body with
      | some c => some (.letFree c)
      | none => match propose P (.cons .nzero ρ) body, succP ρ body with
        | some cz, some cs => some (.letCases cz cs)
        | _, _ => none
  | .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (propose P ρ z).map .caseZero
    | .succ u => (propose P (.cons u ρ) f).map .caseSucc
    | _ => none
  | .pair e₁ e₂ => match propose P ρ e₁ with
    | some c => some (.pairFst c)
    | none => (propose P ρ e₂).map .pairSnd
  | _ => none

/-- **The search with a proposer**: the proposal, returned only if the checker accepts it. `none` is
*no certificate found* (P7), never *not absent*. -/
def absCertP? {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  match propose P ρ e with
  | some c => if checkX c ρ e then some c else none
  | none => none

theorem absCertP?_check {Γ : Ctx} {a : Ty} {P : Proposer} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertP? P ρ e = some c) : checkX c ρ e = true := by
  unfold absCertP? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- **The search** (A2's proposer of single atoms and pairs). -/
def absCertX? {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Option CertX := absCertP? pairProposer ρ e

/-- **The search is sound**: the relation holds at the certificate it returns. -/
theorem absCertX?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertX? ρ e = some c) : AbsRuleX c ρ e :=
  checkX_sound (absCertP?_check h)

theorem absCertX?_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    (h : absCertX? ρ e = some c) : Excl ρ e :=
  (absCertX?_sound h).excl

/-! ## A3.3: what the proposer of pairs finds exactly (K6, B3) -/

/-- Zero multipliers combine to nothing. -/
theorem combineN_zeros {Γ : Ctx} {n : Nat} {ρ : Env Γ} :
    ∀ cs : List (Atom (natCtx n Γ)),
      combineN n ρ cs (List.replicate cs.length 0) = some ((fun _ => 0 : Nat → Int), (0 : Int))
  | [] => rfl
  | c :: cs => by
    show (match combineN n ρ cs (List.replicate cs.length 0) with
      | none => none
      | some (A, K) =>
        if (0 : Int) = 0 then some (A, K)
        else if admits c.rel 0 then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => 0 * (splitN n ρ c.ts).row j + A j, 0 * (r + c.k) + K)
          | none => none
        else none) = some ((fun _ => 0 : Nat → Int), (0 : Int))
    rw [combineN_zeros cs]
    rfl

/-- Zero multipliers refute nothing. -/
theorem refutesN_zeros {Γ : Ctx} {n : Nat} {ρ : Env Γ} (cs : List (Atom (natCtx n Γ))) :
    refutesN n ρ cs (List.replicate cs.length 0) = false := by
  unfold refutesN
  rw [combineN_zeros cs]
  simp only [Int.lt_irrefl, decide_false, Bool.and_false]

/-- An atom with multiplier `0` is left out of the refutation. -/
theorem refutesN_skip {Γ : Ctx} {n : Nat} {ρ : Env Γ} (c : Atom (natCtx n Γ))
    (cs : List (Atom (natCtx n Γ))) (ls : List Int) :
    refutesN n ρ (c :: cs) (0 :: ls) = refutesN n ρ cs ls := by
  unfold refutesN
  show (match (match combineN n ρ cs ls with
      | none => none
      | some (A, K) =>
        if (0 : Int) = 0 then some (A, K)
        else if admits c.rel 0 then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => 0 * (splitN n ρ c.ts).row j + A j, 0 * (r + c.k) + K)
          | none => none
        else none) with
    | some (A, K) => allBelow (fun j => decide (0 ≤ A j)) n && decide (0 < K)
    | none => false) = _
  cases combineN n ρ cs ls <;> rfl

/-- The sign of a non-zero multiplier. -/
def sgn (l : Int) : Int := if 0 < l then 1 else -1

theorem lt_of_ne_not_pos {l : Int} (hl : l ≠ 0) (hp : ¬ 0 < l) : l < 0 :=
  Int.lt_iff_le_and_ne.mpr ⟨Int.not_lt.mp hp, hl⟩

theorem sgn_nonneg {l x : Int} (hl : l ≠ 0) (h : 0 ≤ l * x) : 0 ≤ sgn l * x := by
  unfold sgn
  by_cases hp : 0 < l
  · rw [if_pos hp, Int.one_mul]
    exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact h) hp
  · rw [if_neg hp, Int.neg_one_mul]
    have hn : 0 < -l := Int.neg_pos_of_neg (lt_of_ne_not_pos hl hp)
    apply Int.neg_nonneg_of_nonpos
    apply Int.le_of_mul_le_mul_left (a := -l) _ hn
    rw [Int.mul_zero, Int.neg_mul]
    exact Int.neg_nonpos_of_nonneg h

theorem sgn_pos {l x : Int} (hl : l ≠ 0) (h : 0 < l * x) : 0 < sgn l * x := by
  unfold sgn
  by_cases hp : 0 < l
  · rw [if_pos hp, Int.one_mul]
    exact Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero]; exact h) (Int.le_of_lt hp)
  · rw [if_neg hp, Int.neg_one_mul]
    have hn : 0 < -l := Int.neg_pos_of_neg (lt_of_ne_not_pos hl hp)
    apply Int.neg_pos_of_neg
    apply Int.lt_of_mul_lt_mul_left (a := -l) _ (Int.le_of_lt hn)
    rw [Int.mul_zero, Int.neg_mul]
    exact Int.neg_neg_of_pos h

theorem admits_sgn {rel : Rel} {l : Int} (hl : l ≠ 0) (h : admits rel l = true) :
    admits rel (sgn l) = true := by
  cases rel with
  | eq => rfl
  | le =>
    have h0 : 0 ≤ l := of_decide_eq_true h
    have hp : 0 < l := Int.lt_iff_le_and_ne.mpr ⟨h0, fun he => hl he.symm⟩
    unfold sgn; rw [if_pos hp]; rfl

/-- **A refutation supported on one atom has a unit multiplier**: the atom alone, with the sign of
its multiplier. -/
theorem refutesN_head_sgn {Γ : Ctx} {n : Nat} {ρ : Env Γ} {c : Atom (natCtx n Γ)}
    {cs : List (Atom (natCtx n Γ))} {l : Int}
    (h : refutesN n ρ (c :: cs) (l :: List.replicate cs.length 0) = true) :
    refutesN n ρ (c :: cs) (sgn l :: List.replicate cs.length 0) = true := by
  unfold refutesN combineN at h ⊢
  rw [combineN_zeros cs] at h ⊢
  dsimp only at h ⊢
  by_cases hl : l = 0
  · rw [if_pos hl] at h
    simp only [Int.lt_irrefl, decide_false, Bool.and_false] at h
    cases h
  · have hs : sgn l ≠ 0 := by unfold sgn; split <;> decide
    rw [if_neg hl] at h
    rw [if_neg hs]
    cases ha : admits c.rel l with
    | false => rw [ha] at h; cases h
    | true =>
      rw [if_pos ha] at h
      rw [if_pos (admits_sgn hl ha)]
      cases hr : (splitN n ρ c.ts).rest with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        dsimp only at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int.add_zero] at h ⊢
        exact ⟨allBelow_intro fun j hj =>
            decide_eq_true (sgn_nonneg hl (of_decide_eq_true (allBelow_spec h.1 j hj))),
          sgn_pos hl h.2⟩

theorem unit_ge : ∀ {m i : Nat} {l : Int}, m ≤ i → unit m i l = List.replicate m 0
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, i + 1, l, h => by
    show 0 :: unit m i l = 0 :: List.replicate m 0
    rw [unit_ge (Nat.le_of_succ_le_succ h)]

/-- **A refutation supported on the `i`-th atom has a unit multiplier there.** -/
theorem refutesN_unit_sgn {Γ : Ctx} {n : Nat} {ρ : Env Γ} {l : Int} :
    ∀ {cs : List (Atom (natCtx n Γ))} {i : Nat}, refutesN n ρ cs (unit cs.length i l) = true →
      i < cs.length ∧ refutesN n ρ cs (unit cs.length i (sgn l)) = true
  | [], _, h => by
    have hz := refutesN_zeros (n := n) (ρ := ρ) []
    exact absurd (hz.symm.trans h) Bool.false_ne_true
  | c :: cs, 0, h => ⟨Nat.succ_pos _, refutesN_head_sgn h⟩
  | c :: cs, i + 1, h => by
    have h' : refutesN n ρ (c :: cs) (0 :: unit cs.length i l) = true := h
    rw [refutesN_skip] at h'
    obtain ⟨hi, hs⟩ := refutesN_unit_sgn h'
    refine ⟨Nat.succ_lt_succ hi, ?_⟩
    show refutesN n ρ (c :: cs) (0 :: unit cs.length i (sgn l)) = true
    rw [refutesN_skip]; exact hs

/-- **B3 (K6): the proposer of pairs is exact for refutations supported on one atom.** If some
multiplier on one atom alone refutes the leading atoms, the search finds a refutation (perhaps
another one). Outside this fragment it claims nothing: an empty result there is "no certificate
found" (T1 is a refutation on three atoms that it misses). -/
theorem findRefutN_exact {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {i : Nat}
    {l : Int} (h : refutesN n ρ cs (unit cs.length i l) = true) :
    (findRefutN pairProposer n ρ cs).isSome := by
  obtain ⟨hi, hs⟩ := refutesN_unit_sgn h
  have hlen : (rowsOf n ρ cs).length = cs.length := List.length_map ..
  apply firstOk_isSome _ hs
  show unit cs.length i (sgn l) ∈ pairProposer n (rowsOf n ρ cs)
  unfold pairProposer
  dsimp only
  rw [hlen]
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold sgn
  split
  · exact .head _
  · exact .tail _ (.head _)

/-- **B3, the converse form**: where the search finds nothing, no multiplier on one atom alone
refutes the leading atoms. -/
theorem findRefutN_none {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}
    (h : findRefutN pairProposer n ρ cs = none) (i : Nat) (l : Int) :
    refutesN n ρ cs (unit cs.length i l) = false := by
  cases hr : refutesN n ρ cs (unit cs.length i l) with
  | false => rfl
  | true =>
    have := findRefutN_exact hr
    rw [h] at this
    cases this

/-! ## Support two (A4.5, T10)

The pair proposer is exact for refutations that use at most two atoms, over any number of unknowns.
The proof is constructive. Two rows `P·a + Q·b ≥ 0` (on every unknown), `P·c + Q·d > 0`, with
`P, Q > 0`: if one row refutes alone, a single is proposed. Otherwise, say `c > 0`; among the unknowns
where `a` is negative (so `b` is positive), `ratioMax` finds the one with the largest ratio
`-a k / b k` by a fold comparing fractions by cross multiplication (no division, no choice), and the
multipliers `(|b k|, |a k|)`, which `pairProposer` proposes, refute as well (`two_rows`). -/

/-- The index `k < n` with `a k < 0` that maximizes `-a k / b k`, the fractions compared by cross
multiplication (a finite fold; no division). -/
def ratioMax (a b : Nat → Int) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    match ratioMax a b n with
    | none => if a n < 0 then some n else none
    | some k => if a n < 0 ∧ (-a k) * b n < (-a n) * b k then some n else some k

theorem ratio_trans {at' bt ak bk am bm : Int} (hbt : 0 < bt) (hbk : 0 < bk) (hbm : 0 < bm)
    (h1 : (-at') * bk ≤ (-ak) * bt) (h2 : (-ak) * bm ≤ (-am) * bk) : (-at') * bm ≤ (-am) * bt := by
  have F1 : (-at') * bk * bm ≤ (-ak) * bt * bm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hbm)
  have F2 : (-ak) * bm * bt ≤ (-am) * bk * bt := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hbt)
  have hX : bk * ((-at') * bm) ≤ bk * ((-am) * bt) := by
    simp only [Int.neg_mul, Int.mul_neg] at F1 F2 ⊢
    simp only [Int.mul_comm, Int.mul_left_comm] at F1 F2 ⊢
    omega
  exact Int.le_of_mul_le_mul_left hX hbk

theorem ratioMax_none {a b : Nat → Int} : ∀ {n : Nat}, ratioMax a b n = none → ∀ t, t < n → 0 ≤ a t
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, h, t, ht => by
    unfold ratioMax at h
    cases hr : ratioMax a b n with
    | some k =>
      rw [hr] at h; dsimp only at h
      split at h <;> cases h
    | none =>
      rw [hr] at h; dsimp only at h
      by_cases han : a n < 0
      · rw [if_pos han] at h; cases h
      · cases Nat.lt_or_ge t n with
        | inl hl => exact ratioMax_none hr t hl
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this; omega

/-- `ratioMax` finds a maximal ratio among the unknowns where `a` is negative. -/
theorem ratioMax_some {a b : Nat → Int} :
    ∀ {n k : Nat}, (∀ t, t < n → a t < 0 → 0 < b t) → ratioMax a b n = some k →
      k < n ∧ a k < 0 ∧ ∀ t, t < n → a t < 0 → (-a t) * b k ≤ (-a k) * b t
  | 0, _, _, h => by cases h
  | n + 1, k, hb, h => by
    have hb' : ∀ t, t < n → a t < 0 → 0 < b t := fun t ht => hb t (Nat.lt_succ_of_lt ht)
    unfold ratioMax at h
    cases hr : ratioMax a b n with
    | none =>
      rw [hr] at h; dsimp only at h
      have hn := ratioMax_none hr
      by_cases han : a n < 0
      · rw [if_pos han] at h; cases h
        refine ⟨Nat.lt_succ_self _, han, fun t ht hat => ?_⟩
        cases Nat.lt_or_ge t n with
        | inl hl => have := hn t hl; omega
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this; exact Int.le_refl _
      · rw [if_neg han] at h; cases h
    | some k' =>
      rw [hr] at h; dsimp only at h
      obtain ⟨hk', hak', hmax⟩ := ratioMax_some hb' hr
      by_cases hc : a n < 0 ∧ (-a k') * b n < (-a n) * b k'
      · rw [if_pos hc] at h; cases h
        refine ⟨Nat.lt_succ_self _, hc.1, fun t ht hat => ?_⟩
        cases Nat.lt_or_ge t n with
        | inl hl =>
          exact ratio_trans (hb' t hl hat) (hb' k' hk' hak') (hb n (Nat.lt_succ_self _) hc.1)
            (hmax t hl hat) (Int.le_of_lt hc.2)
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this; exact Int.le_refl _
      · rw [if_neg hc] at h; cases h
        refine ⟨Nat.lt_succ_of_lt hk', hak', fun t ht hat => ?_⟩
        cases Nat.lt_or_ge t n with
        | inl hl => exact hmax t hl hat
        | inr hg =>
          have : t = n := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
          subst this
          exact Int.not_lt.mp fun hlt => hc ⟨hat, hlt⟩


theorem pos_of_mul_pos' {p x : Int} (hp : 0 < p) (h : 0 < p * x) : 0 < x :=
  Int.not_le.mp fun hx => Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp) hx) h

/-- **One row positive**: with `c > 0`, either the first row refutes alone, or the maximal ratio
gives multipliers `(b k, -a k)` that refute. -/
theorem one_side {n : Nat} {a b : Nat → Int} {c d P Q : Int} (hP : 0 < P) (hQ : 0 < Q)
    (H : ∀ t, t < n → 0 ≤ P * a t + Q * b t) (HK : 0 < P * c + Q * d) (hc : 0 < c) :
    (∀ t, t < n → 0 ≤ a t) ∨
      ∃ k, k < n ∧ a k < 0 ∧ 0 < b k ∧ (∀ t, t < n → 0 ≤ b k * a t + (-a k) * b t) ∧
        0 < b k * c + (-a k) * d := by
  have hb : ∀ t, t < n → a t < 0 → 0 < b t := by
    intro t ht hat
    have h1 := H t ht
    have h2 : P * a t < 0 := Int.mul_neg_of_pos_of_neg hP hat
    have h3 : 0 < Q * b t := by omega
    exact pos_of_mul_pos' hQ h3
  cases hr : ratioMax a b n with
  | none => exact .inl (ratioMax_none hr)
  | some k =>
    obtain ⟨hk, hak, hmax⟩ := ratioMax_some hb hr
    have hbk := hb k hk hak
    have Hk := H k hk
    refine .inr ⟨k, hk, hak, hbk, fun t ht => ?_, ?_⟩
    · by_cases hat : a t < 0
      · have := hmax t ht hat
        simp only [Int.neg_mul] at this ⊢
        simp only [Int.mul_comm] at this ⊢
        omega
      · by_cases hbt : 0 ≤ b t
        · have : 0 ≤ b k * a t := Int.mul_nonneg (Int.le_of_lt hbk) (by omega)
          have : 0 ≤ (-a k) * b t := Int.mul_nonneg (by omega) hbt
          omega
        · have Ht := H t ht
          have F1 : 0 ≤ b k * (P * a t + Q * b t) := Int.mul_nonneg (Int.le_of_lt hbk) Ht
          have F2 : 0 ≤ (-b t) * (P * a k + Q * b k) := Int.mul_nonneg (by omega) Hk
          have hX : 0 ≤ P * (b k * a t + (-a k) * b t) := by
            simp only [Int.mul_add, Int.neg_mul, Int.mul_neg] at F1 F2 ⊢
            simp only [Int.mul_comm, Int.mul_left_comm] at F1 F2 ⊢
            omega
          exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact hX) hP
    · by_cases hd : 0 ≤ d
      · have : 0 < b k * c := Int.mul_pos hbk hc
        have : 0 ≤ (-a k) * d := Int.mul_nonneg (by omega) hd
        omega
      · have F1 : 0 < b k * (P * c + Q * d) := Int.mul_pos hbk HK
        have F2 : 0 ≤ (-d) * (P * a k + Q * b k) := Int.mul_nonneg (by omega) Hk
        have hX : 0 < P * (b k * c + (-a k) * d) := by
          simp only [Int.mul_add, Int.neg_mul, Int.mul_neg] at F1 F2 ⊢
          simp only [Int.mul_comm, Int.mul_left_comm] at F1 F2 ⊢
          omega
        exact pos_of_mul_pos' hP hX

/-- **The two-row lemma**: a refutation by two rows with positive weights is a refutation by one row
alone, or by the weights `(|b k|, |a k|)` for some unknown `k`. -/
theorem two_rows {n : Nat} {a b : Nat → Int} {c d P Q : Int} (hP : 0 < P) (hQ : 0 < Q)
    (H : ∀ t, t < n → 0 ≤ P * a t + Q * b t) (HK : 0 < P * c + Q * d) :
    ((∀ t, t < n → 0 ≤ a t) ∧ 0 < c) ∨ ((∀ t, t < n → 0 ≤ b t) ∧ 0 < d) ∨
      ∃ k, k < n ∧ 0 < (b k).natAbs ∧ 0 < (a k).natAbs ∧
        (∀ t, t < n → 0 ≤ ((b k).natAbs : Int) * a t + ((a k).natAbs : Int) * b t) ∧
        0 < ((b k).natAbs : Int) * c + ((a k).natAbs : Int) * d := by
  by_cases hc : 0 < c
  · rcases one_side hP hQ H HK hc with h | ⟨k, hk, hak, hbk, Ht, HK'⟩
    · exact .inl ⟨h, hc⟩
    · refine .inr (.inr ⟨k, hk, by omega, by omega, ?_, ?_⟩)
      · have e1 : ((b k).natAbs : Int) = b k := Int.natAbs_of_nonneg (by omega)
        have e2 : ((a k).natAbs : Int) = -a k := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [e1, e2]; exact Ht
      · have e1 : ((b k).natAbs : Int) = b k := Int.natAbs_of_nonneg (by omega)
        have e2 : ((a k).natAbs : Int) = -a k := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [e1, e2]; exact HK'
  · have hPc : P * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hP) (by omega)
    have hQd : 0 < Q * d := by omega
    have hd : 0 < d := pos_of_mul_pos' hQ hQd
    have H' : ∀ t, t < n → 0 ≤ Q * b t + P * a t := fun t ht => by have := H t ht; omega
    rcases one_side (c := d) (d := c) hQ hP H' (by omega) hd with h | ⟨k, hk, hbk, hak, Ht, HK'⟩
    · exact .inr (.inl ⟨h, hd⟩)
    · refine .inr (.inr ⟨k, hk, by omega, by omega, fun t ht => ?_, ?_⟩)
      · have e1 : ((b k).natAbs : Int) = -b k := Int.ofNat_natAbs_of_nonpos (by omega)
        have e2 : ((a k).natAbs : Int) = a k := Int.natAbs_of_nonneg (by omega)
        rw [e1, e2]; have := Ht t ht; omega
      · have e1 : ((b k).natAbs : Int) = -b k := Int.ofNat_natAbs_of_nonpos (by omega)
        have e2 : ((a k).natAbs : Int) = a k := Int.natAbs_of_nonneg (by omega)
        rw [e1, e2]; omega

theorem combineN_cons_zero {Γ : Ctx} {n : Nat} {ρ : Env Γ} (c : Atom (natCtx n Γ))
    (cs : List (Atom (natCtx n Γ))) (ls : List Int) :
    combineN n ρ (c :: cs) (0 :: ls) = combineN n ρ cs ls := by
  show (match combineN n ρ cs ls with
      | none => none
      | some (A, K) =>
        if (0 : Int) = 0 then some (A, K)
        else if admits c.rel 0 then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => 0 * (splitN n ρ c.ts).row j + A j, 0 * (r + c.k) + K)
          | none => none
        else none) = _
  cases combineN n ρ cs ls <;> rfl

theorem combineN_cons_ne {Γ : Ctx} {n : Nat} {ρ : Env Γ} {c : Atom (natCtx n Γ)}
    {cs : List (Atom (natCtx n Γ))} {x : Int} {ls : List Int} (hx : x ≠ 0) {A : Nat → Int} {K : Int} :
    combineN n ρ (c :: cs) (x :: ls) = some (A, K) ↔
      ∃ A' K' r, combineN n ρ cs ls = some (A', K') ∧ admits c.rel x = true ∧
        (splitN n ρ c.ts).rest = some r ∧
        A = (fun j => x * (splitN n ρ c.ts).row j + A' j) ∧ K = x * (r + c.k) + K' := by
  show (match combineN n ρ cs ls with
      | none => none
      | some (A, K) =>
        if x = 0 then some (A, K)
        else if admits c.rel x then
          match (splitN n ρ c.ts).rest with
          | some r => some (fun j => x * (splitN n ρ c.ts).row j + A j, x * (r + c.k) + K)
          | none => none
        else none) = some (A, K) ↔ _
  cases hc : combineN n ρ cs ls with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, h, -⟩; cases h
  | some p =>
    obtain ⟨A', K'⟩ := p
    dsimp only
    rw [if_neg hx]
    cases ha : admits c.rel x with
    | false =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, -, h, -⟩; cases h
    | true =>
      rw [if_pos rfl]
      cases hr : (splitN n ρ c.ts).rest with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, -, -, h, -⟩; cases h
      | some r =>
        dsimp only
        constructor
        · intro h; cases h; exact ⟨A', K', r, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨A'', K'', r', h1, -, h3, rfl, rfl⟩
          cases h1; cases h3; rfl

/-- `refutesN` as a proposition about the combination. -/
theorem refutesN_iff {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {ls : List Int} :
    refutesN n ρ cs ls = true ↔
      ∃ A K, combineN n ρ cs ls = some (A, K) ∧ (∀ t, t < n → 0 ≤ A t) ∧ 0 < K := by
  unfold refutesN
  cases h : combineN n ρ cs ls with
  | none =>
    constructor
    · intro h'; cases h'
    · rintro ⟨_, _, h', -⟩; cases h'
  | some p =>
    obtain ⟨A, K⟩ := p
    dsimp only
    constructor
    · intro h'
      have h1 := (Bool.and_eq_true _ _).mp h'
      exact ⟨A, K, rfl, fun t ht => of_decide_eq_true (allBelow_spec h1.1 t ht), of_decide_eq_true h1.2⟩
    · rintro ⟨A', K', h', h1, h2⟩
      cases h'
      exact (Bool.and_eq_true _ _).mpr
        ⟨allBelow_intro fun t ht => decide_eq_true (h1 t ht), decide_eq_true h2⟩

/-- What one used atom contributes: admitted multiplier, decoded constant. -/
def Contrib {Γ : Ctx} (n : Nat) (ρ : Env Γ) (c : Atom (natCtx n Γ)) (x : Int) (A : Nat → Int)
    (K : Int) : Prop :=
  admits c.rel x = true ∧ ∃ r, (splitN n ρ c.ts).rest = some r ∧
    A = (fun j => x * (splitN n ρ c.ts).row j) ∧ K = x * (r + c.k)

/-- The combination of a unit multiplier list is the one atom's contribution. -/
theorem combineN_unit {Γ : Ctx} {n : Nat} {ρ : Env Γ} {y : Int} (hy : y ≠ 0) :
    ∀ {cs : List (Atom (natCtx n Γ))} {j : Nat} {d : Atom (natCtx n Γ)}, cs[j]? = some d →
      ∀ {A : Nat → Int} {K : Int},
        combineN n ρ cs (unit cs.length j y) = some (A, K) ↔ Contrib n ρ d y A K
  | [], _, _, h, _, _ => by cases h
  | c :: cs, 0, d, h, A, K => by
    cases h
    show combineN n ρ (c :: cs) (y :: List.replicate cs.length 0) = some (A, K) ↔ _
    rw [combineN_cons_ne hy, combineN_zeros]
    constructor
    · rintro ⟨A', K', r, h0, ha, hr, rfl, rfl⟩
      cases h0
      exact ⟨ha, r, hr, funext fun _ => Int.add_zero _, Int.add_zero _⟩
    · rintro ⟨ha, r, hr, rfl, rfl⟩
      exact ⟨_, _, r, rfl, ha, hr, funext fun _ => (Int.add_zero _).symm, (Int.add_zero _).symm⟩
  | c :: cs, j + 1, d, h, A, K => by
    show combineN n ρ (c :: cs) (0 :: unit cs.length j y) = some (A, K) ↔ _
    rw [combineN_cons_zero]
    exact combineN_unit hy (cs := cs) (j := j) h

theorem refutesN_unit_iff {Γ : Ctx} {n : Nat} {ρ : Env Γ} {y : Int} (hy : y ≠ 0)
    {cs : List (Atom (natCtx n Γ))} {j : Nat} {d : Atom (natCtx n Γ)} (hd : cs[j]? = some d) :
    refutesN n ρ cs (unit cs.length j y) = true ↔
      admits d.rel y = true ∧ ∃ s, (splitN n ρ d.ts).rest = some s ∧
        (∀ t, t < n → 0 ≤ y * (splitN n ρ d.ts).row t) ∧ 0 < y * (s + d.k) := by
  rw [refutesN_iff]
  constructor
  · rintro ⟨A, K, h, h1, h2⟩
    obtain ⟨ha, s, hs, rfl, rfl⟩ := (combineN_unit hy hd).mp h
    exact ⟨ha, s, hs, h1, h2⟩
  · rintro ⟨ha, s, hs, h1, h2⟩
    exact ⟨_, _, (combineN_unit hy hd).mpr ⟨ha, s, hs, rfl, rfl⟩, h1, h2⟩

/-- A refutation by two atoms, the first at the head: what each contributes. -/
theorem refutesN_pair_iff {Γ : Ctx} {n : Nat} {ρ : Env Γ} {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0)
    {c : Atom (natCtx n Γ)} {cs : List (Atom (natCtx n Γ))} {j : Nat} {d : Atom (natCtx n Γ)}
    (hd : cs[j]? = some d) :
    refutesN n ρ (c :: cs) (x :: unit cs.length j y) = true ↔
      admits c.rel x = true ∧ admits d.rel y = true ∧
      ∃ r s, (splitN n ρ c.ts).rest = some r ∧ (splitN n ρ d.ts).rest = some s ∧
        (∀ t, t < n → 0 ≤ x * (splitN n ρ c.ts).row t + y * (splitN n ρ d.ts).row t) ∧
        0 < x * (r + c.k) + y * (s + d.k) := by
  rw [refutesN_iff]
  constructor
  · rintro ⟨A, K, h, h1, h2⟩
    obtain ⟨A', K', r, h', ha, hr, rfl, rfl⟩ := (combineN_cons_ne hx).mp h
    obtain ⟨hb, s, hs, rfl, rfl⟩ := (combineN_unit hy hd).mp h'
    exact ⟨ha, hb, r, s, hr, hs, h1, h2⟩
  · rintro ⟨ha, hb, r, s, hr, hs, h1, h2⟩
    exact ⟨_, _, (combineN_cons_ne hx).mpr ⟨_, _, r, (combineN_unit hy hd).mpr ⟨hb, s, hs, rfl, rfl⟩,
      ha, hr, rfl, rfl⟩, h1, h2⟩


theorem ite_succ_eq {α : Type} (k j : Nat) (a b : α) :
    (if k + 1 = j + 1 then a else b) = (if k = j then a else b) := by
  by_cases h : k = j
  · rw [if_pos h, if_pos (congrArg (· + 1) h)]
  · rw [if_neg h, if_neg (fun e => h (Nat.succ.inj e))]

/-- `unit` as a map over the positions. -/
theorem unit_eq_map : ∀ (m j : Nat) (y : Int),
    unit m j y = (List.range m).map fun k => if k = j then y else 0
  | 0, _, _ => rfl
  | m + 1, 0, y => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, if_pos rfl]
    show y :: List.replicate m 0 = _
    congr 1
    have e : List.map ((fun k => if k = 0 then y else 0) ∘ Nat.succ) (List.range m) =
        List.map (fun _ => (0 : Int)) (List.range m) :=
      List.map_congr_left fun k _ => if_neg (t := y) (Nat.succ_ne_zero k)
    rw [e, List.map_const', List.length_range]
  | m + 1, j + 1, y => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, if_neg (Nat.zero_ne_add_one j)]
    show 0 :: unit m j y = _
    rw [unit_eq_map m j y]
    congr 1
    exact List.map_congr_left fun k _ => (ite_succ_eq k j y 0).symm

theorem vecAt_zero_succ (m j : Nat) (x y : Int) : vecAt (m + 1) 0 (j + 1) x y = x :: unit m j y := by
  unfold vecAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, if_pos rfl, unit_eq_map]
  congr 1
  exact List.map_congr_left fun k _ => by
    show (if k + 1 = 0 then x else if k + 1 = j + 1 then y else 0) = _
    rw [if_neg (Nat.succ_ne_zero k), ite_succ_eq]

theorem vecAt_succ (m i j : Nat) (x y : Int) :
    vecAt (m + 1) (i + 1) (j + 1) x y = 0 :: vecAt m i j x y := by
  unfold vecAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, if_neg (Nat.zero_ne_add_one i),
    if_neg (Nat.zero_ne_add_one j)]
  congr 1
  exact List.map_congr_left fun k _ => by
    show (if k + 1 = i + 1 then x else if k + 1 = j + 1 then y else 0) = _
    rw [ite_succ_eq, ite_succ_eq]

theorem countP_zero_all {p : Int → Bool} : ∀ {ls : List Int}, ls.countP p = 0 → ∀ b ∈ ls, p b = false
  | [], _, _, hb => nomatch hb
  | l :: ls, h, b, hb => by
    rw [List.countP_cons] at h
    cases hp : p l with
    | true => rw [if_pos hp] at h; omega
    | false =>
      rw [if_neg (by rw [hp]; exact Bool.false_ne_true), Nat.add_zero] at h
      cases hb with
      | head => exact hp
      | tail _ hb => exact countP_zero_all h b hb

/-- A list with at most one non-zero entry is all zeros or a unit vector. -/
theorem support_one : ∀ {ls : List Int}, ls.countP (· != 0) ≤ 1 →
    ls = List.replicate ls.length 0 ∨ ∃ j y, j < ls.length ∧ y ≠ 0 ∧ ls = unit ls.length j y
  | [], _ => .inl rfl
  | l :: ls, h => by
    rw [List.countP_cons] at h
    by_cases hl : l = 0
    · subst hl
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Nat.add_zero] at h
      rcases support_one h with e | ⟨j, y, hj, hy, e⟩
      · exact .inl (by rw [List.length_cons, List.replicate_succ, ← e])
      · exact .inr ⟨j + 1, y, Nat.succ_lt_succ hj, hy, by
          rw [List.length_cons]; show _ = 0 :: unit ls.length j y; rw [← e]⟩
    · have hp : (l != 0) = true := bne_iff_ne.mpr hl
      rw [if_pos hp] at h
      have h0 : ls.countP (· != 0) = 0 := by omega
      have e : ls = List.replicate ls.length 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun b hb => ?_⟩
        have h1 := countP_zero_all h0 b hb
        exact Decidable.byContradiction fun hb0 => by rw [bne_iff_ne.mpr hb0] at h1; cases h1
      exact .inr ⟨0, l, Nat.succ_pos _, hl, by
        rw [List.length_cons]; show _ = l :: List.replicate ls.length 0; rw [← e]⟩

/-- A list with at most two non-zero entries is all zeros, a unit vector, or a pair. -/
theorem support_two : ∀ {ls : List Int}, ls.countP (· != 0) ≤ 2 →
    ls = List.replicate ls.length 0 ∨ (∃ j y, ls = unit ls.length j y) ∨
      ∃ i j x y, i < j ∧ j < ls.length ∧ x ≠ 0 ∧ y ≠ 0 ∧ ls = vecAt ls.length i j x y
  | [], _ => .inl rfl
  | l :: ls, h => by
    rw [List.countP_cons] at h
    by_cases hl : l = 0
    · subst hl
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Nat.add_zero] at h
      rcases support_two h with e | ⟨j, y, e⟩ | ⟨i, j, x, y, hij, hj, hx, hy, e⟩
      · exact .inl (by rw [List.length_cons, List.replicate_succ, ← e])
      · exact .inr (.inl ⟨j + 1, y, by
          rw [List.length_cons]; show _ = 0 :: unit ls.length j y; rw [← e]⟩)
      · exact .inr (.inr ⟨i + 1, j + 1, x, y, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj, hx, hy, by
          rw [List.length_cons, vecAt_succ, ← e]⟩)
    · have hp : (l != 0) = true := bne_iff_ne.mpr hl
      rw [if_pos hp] at h
      rcases support_one (by omega : ls.countP (· != 0) ≤ 1) with e | ⟨j, y, hj, hy, e⟩
      · exact .inr (.inl ⟨0, l, by
          rw [List.length_cons]; show _ = l :: List.replicate ls.length 0; rw [← e]⟩)
      · exact .inr (.inr ⟨0, j + 1, l, y, Nat.succ_pos _, Nat.succ_lt_succ hj, hl, hy, by
          rw [List.length_cons, vecAt_zero_succ, ← e]⟩)

/-- A multiplier is its absolute value times its sign. -/
theorem mul_eq_natAbs_sgn (x u : Int) : x * u = (x.natAbs : Int) * (sgn x * u) := by
  unfold sgn
  by_cases hp : 0 < x
  · rw [if_pos hp, Int.one_mul, Int.natAbs_of_nonneg (Int.le_of_lt hp)]
  · rw [if_neg hp, Int.neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul_neg]

theorem natAbs_sgn_mul {x : Int} (u : Int) : (sgn x * u).natAbs = u.natAbs := by
  rw [Int.natAbs_mul]; unfold sgn; split <;> simp

theorem sgn_ne {x : Int} : sgn x ≠ 0 := by
  unfold sgn; split <;> decide

theorem sgn_mul_ne {x v : Int} (hv : 0 < v) : sgn x * v ≠ 0 := by
  unfold sgn; split
  · rw [Int.one_mul]; omega
  · rw [Int.neg_one_mul]; omega

theorem admits_sgn_mul {rel : Rel} {x v : Int} (hx : x ≠ 0) (ha : admits rel x = true) (hv : 0 ≤ v) :
    admits rel (sgn x * v) = true := by
  cases rel with
  | eq => rfl
  | le =>
    have h0 : 0 ≤ x := of_decide_eq_true ha
    have hp : 0 < x := by omega
    unfold sgn; rw [if_pos hp, Int.one_mul]; exact decide_eq_true hv

theorem rowsOf_coeffs {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {j : Nat}
    {d : Atom (natCtx n Γ)} (hd : cs[j]? = some d) (dflt : Row) :
    ((rowsOf n ρ cs).getD j dflt).coeffs = (List.range n).map (splitN n ρ d.ts).row := by
  unfold rowsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, hd]; rfl

theorem mem_absCoeffs {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))} {j k : Nat}
    {d : Atom (natCtx n Γ)} (hd : cs[j]? = some d) (dflt : Row) (hk : k < n) :
    (((splitN n ρ d.ts).row k).natAbs : Int) ∈
      ((rowsOf n ρ cs).getD j dflt).coeffs.map fun c => (c.natAbs : Int) := by
  rw [rowsOf_coeffs hd, List.map_map]
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

theorem combineN_length {Γ : Ctx} {n : Nat} {ρ : Env Γ} :
    ∀ {cs : List (Atom (natCtx n Γ))} {ls : List Int} {p : (Nat → Int) × Int},
      combineN n ρ cs ls = some p → ls.length = cs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | c :: cs, l :: ls, p, h => by
    unfold combineN at h
    cases hc : combineN n ρ cs ls with
    | none => rw [hc] at h; cases h
    | some q => simp only [List.length_cons, combineN_length hc]

/-- A refutation has one multiplier per atom. -/
theorem refutesN_length {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}
    {ls : List Int} (h : refutesN n ρ cs ls = true) : ls.length = cs.length := by
  obtain ⟨A, K, hc, -⟩ := refutesN_iff.mp h
  exact combineN_length hc

/-- The default row `pairProposer` reads past the end. -/
def row0 : Row := ⟨[], none, .le⟩

/-- **Two used atoms reduce to a candidate of `pairProposer`** (the step of T10). -/
theorem refutesN_pair_cand {Γ : Ctx} {n : Nat} {ρ : Env Γ} {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ {cs : List (Atom (natCtx n Γ))} {i j : Nat}, i < j → j < cs.length →
      refutesN n ρ cs (vecAt cs.length i j x y) = true →
      refutesN n ρ cs (unit cs.length i (sgn x)) = true ∨
      refutesN n ρ cs (unit cs.length j (sgn y)) = true ∨
      ∃ v w, v ∈ ((rowsOf n ρ cs).getD j row0).coeffs.map (fun c => (c.natAbs : Int)) ∧
        w ∈ ((rowsOf n ρ cs).getD i row0).coeffs.map (fun c => (c.natAbs : Int)) ∧
        refutesN n ρ cs (vecAt cs.length i j (sgn x * v) (sgn y * w)) = true
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, 0, hij, _, _ => absurd hij (Nat.not_lt_zero _)
  | c :: cs, i + 1, j + 1, hij, hj, h => by
    have hj' : j < cs.length := Nat.lt_of_succ_lt_succ hj
    rw [List.length_cons, vecAt_succ, refutesN_skip] at h
    rcases refutesN_pair_cand hx hy (Nat.lt_of_succ_lt_succ hij) hj' h with h1 | h2 | ⟨v, w, hv, hw, h3⟩
    · refine .inl ?_
      show refutesN n ρ (c :: cs) (0 :: unit cs.length i (sgn x)) = true
      rw [refutesN_skip]; exact h1
    · refine .inr (.inl ?_)
      show refutesN n ρ (c :: cs) (0 :: unit cs.length j (sgn y)) = true
      rw [refutesN_skip]; exact h2
    · refine .inr (.inr ⟨v, w, hv, hw, ?_⟩)
      rw [List.length_cons, vecAt_succ, refutesN_skip]; exact h3
  | c :: cs, 0, j + 1, _, hj, h => by
    have hj' : j < cs.length := Nat.lt_of_succ_lt_succ hj
    have hd : cs[j]? = some cs[j] := List.getElem?_eq_getElem hj'
    have hd' : (c :: cs)[j + 1]? = some cs[j] := hd
    have hc' : (c :: cs)[0]? = some c := rfl
    generalize cs[j] = d at hd hd'
    rw [List.length_cons, vecAt_zero_succ, refutesN_pair_iff hx hy hd] at h
    obtain ⟨ha, hb, r, s, hr, hs, H, HK⟩ := h
    -- the pure two-row problem, with the multipliers made positive
    have H' : ∀ t, t < n → 0 ≤ (x.natAbs : Int) * (sgn x * (splitN n ρ c.ts).row t) +
        (y.natAbs : Int) * (sgn y * (splitN n ρ d.ts).row t) := fun t ht => by
      rw [← mul_eq_natAbs_sgn x, ← mul_eq_natAbs_sgn y]; exact H t ht
    have HK' : 0 < (x.natAbs : Int) * (sgn x * (r + c.k)) + (y.natAbs : Int) * (sgn y * (s + d.k)) := by
      rw [← mul_eq_natAbs_sgn x, ← mul_eq_natAbs_sgn y]; exact HK
    have hP : 0 < (x.natAbs : Int) := by omega
    have hQ : 0 < (y.natAbs : Int) := by omega
    rcases two_rows hP hQ H' HK' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, hbk, hak, Ht, HK''⟩
    · exact .inl ((refutesN_unit_iff (cs := c :: cs) sgn_ne hc').mpr
        ⟨admits_sgn hx ha, r, hr, h1, h2⟩)
    · exact .inr (.inl ((refutesN_unit_iff (cs := c :: cs) sgn_ne hd').mpr
        ⟨admits_sgn hy hb, s, hs, h1, h2⟩))
    · rw [natAbs_sgn_mul] at hbk Ht HK''
      rw [natAbs_sgn_mul] at hak Ht HK''
      refine .inr (.inr ⟨_, _, mem_absCoeffs hd' row0 hk, mem_absCoeffs hc' row0 hk, ?_⟩)
      rw [List.length_cons, vecAt_zero_succ, refutesN_pair_iff (sgn_mul_ne (by omega)) (sgn_mul_ne (by omega)) hd]
      refine ⟨admits_sgn_mul hx ha (by omega), admits_sgn_mul hy hb (by omega), r, s, hr, hs,
        fun t ht => ?_, ?_⟩
      · have := Ht t ht
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at this ⊢
        exact this
      · simp only [Int.mul_assoc, Int.mul_comm] at HK'' ⊢
        exact HK''

/-- **B3 (T10): the proposer of pairs is exact for refutations supported on at most two atoms**,
over any number of unknowns. If some multiplier list with at most two non-zero entries refutes the
leading atoms, the search finds a refutation (perhaps another one). -/
theorem findRefutN_support2 {Γ : Ctx} {n : Nat} {ρ : Env Γ} {cs : List (Atom (natCtx n Γ))}
    {ls : List Int} (h : refutesN n ρ cs ls = true) (hs : ls.countP (· != 0) ≤ 2) :
    (findRefutN pairProposer n ρ cs).isSome := by
  have hlen := refutesN_length h
  have hrl : (rowsOf n ρ cs).length = cs.length := List.length_map ..
  rcases support_two hs with e | ⟨i, l, e⟩ | ⟨i, j, x, y, hij, hj, hx, hy, e⟩
  · rw [e, hlen, refutesN_zeros] at h; cases h
  · rw [e, hlen] at h; exact findRefutN_exact h
  · rw [e, hlen] at h
    rw [hlen] at hj
    rcases refutesN_pair_cand hx hy hij hj h with h1 | h2 | ⟨v, w, hv, hw, h3⟩
    · exact findRefutN_exact h1
    · exact findRefutN_exact h2
    · apply firstOk_isSome _ h3
      show _ ∈ pairProposer n (rowsOf n ρ cs)
      unfold pairProposer
      dsimp only
      rw [hrl]
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_trans hij hj), ?_⟩
      refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [if_pos hij]
      refine List.mem_flatMap.mpr ⟨v, .tail _ hv, ?_⟩
      refine List.mem_flatMap.mpr ⟨w, .tail _ hw, ?_⟩
      unfold sgn
      split <;> split <;> simp [Int.one_mul, Int.neg_one_mul]

/-! ## The extended library as a rule library -/

open Cleap.Bridge.NegTable (RuleLib TableChecker Table RootSearch)

/-- **The extended library** (K1, K5): its roots, its certificates, every scheme of scope
`noResult`, admissibility by the checker. -/
def libX : RuleLib where
  Root := RootX
  Cert := CertX
  root := CertX.root
  roots := CertX.roots
  label := RootX.label
  text := CertX.text
  scope _ := .noResult
  Adm c ρ e _ := checkX c ρ e = true
  excl h hv := (checkX_sound h).excl _ hv
  noResult _ h := (checkX_sound h).excl

instance : DecidableEq libX.Cert := inferInstanceAs (DecidableEq CertX)
instance : DecidableEq libX.Root := inferInstanceAs (DecidableEq RootX)
instance : Repr libX.Cert := inferInstanceAs (Repr CertX)

/-- **B1 at the level of the libraries**: the translation keeps each certificate's root (through the
root map), its label and its printed explanation; admissibility is `AdmA.toX` (H1). -/
theorem toX_embeds (c : Cert) :
    libX.root c.toX = c.root.toX ∧ libX.label (c.root.toX) = c.root.label ∧ libX.text c.toX = c.text :=
  ⟨toX_root c, toX_label c.root, toX_text c⟩

/-- The first supplied certificate with an enabled root that the checker accepts. -/
def firstHint {Γ : Ctx} {a : Ty} (tbl : Table RootX) (ρ : Env Γ) (e : Tm Γ a) :
    List CertX → Option CertX
  | [] => none
  | c :: cs => if c.root ∈ tbl.names ∧ checkX c ρ e = true then some c else firstHint tbl ρ e cs

theorem firstHint_sound {Γ : Ctx} {a : Ty} {tbl : Table RootX} {ρ : Env Γ} {e : Tm Γ a} :
    ∀ {cs : List CertX} {c : CertX}, firstHint tbl ρ e cs = some c →
      c.root ∈ tbl.names ∧ checkX c ρ e = true
  | [], _, h => by cases h
  | c' :: cs, c, h => by
    unfold firstHint at h
    split at h
    · rename_i hc; cases h; exact hc
    · exact firstHint_sound h

/-! ## A4.1, A4.2: the search directed by the enabled roots, value-free (step A4, T1, T2, T8)

The checker of the extended library asks each enabled root in table order for a certificate whose
root is that root (`findAtX`): it never takes one tree and filters its root. The subproofs come from
the fixed library (`absCertP?`, any root), so a disabled root may appear below the top, where the
printed explanation names it. The search reads no value: admissibility in the extended library
doesn't (every scheme has scope *no result*), so the value-facing search is this one (T3).

**Exactness is local** (T8, `exactRootX`; since step A5 per input, `exactKindX` and `exactAtX`). For the roots whose certificate is fixed by the root
(`guardAtom`, `guardProjAtom`, `guardProj`, `fail`, `guardJoint`) and for `letFree`, whose subtree is
decided exactly by the proposers of a certificate at every value (`uniP_complete`,
`indepP_complete`), an empty result proves that no certificate with that root is admissible. For the
structural roots the subproof comes from a search that isn't exact, and for `freeN` and `parity` the
candidates are a heuristic's: an empty result there is "no certificate found". -/

/-- The leaf of a check at every value with the joint test `jt` (`leafAll` at `jt := jointEmptyB ρ`). -/
def leafJ {Δ : Ctx} (jt : (b : Ty) → Tm Δ b → Bool) : CertX → (b : Ty) → Tm Δ b → Bool
  | .guardJoint, b, e => jt b e
  | _, _, _ => false

/-- A term that isn't a guard has no leading atoms. -/
theorem leadAtoms_eq_nil {Γ : Ctx} {a : Ty} {e : Tm Γ a} (h : ∀ g e', e ≠ .guard g e') :
    leadAtoms e = [] := by
  cases e with
  | guard g e' => exact absurd rfl (h g e')
  | _ => rfl

/-- The bounds procedure finds no contradiction without leading atoms. -/
theorem jointEmptyB_of_nil {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a}
    (h : leadAtoms e = []) : jointEmptyB ρ e = false := by
  unfold jointEmptyB
  rw [h]
  rfl

/-- **`uniG` proposes only certificates that check** at every value of the innermost binding. -/
theorem uniG_sound {Δ : Ctx} {jt : (b : Ty) → Tm Δ b → Bool} :
    ∀ {a : Ty} {e : Tm Δ a} {c : CertX}, uniG jt e = some c → checkG (leafJ jt) c e = true := by
  intro a e
  induction e with
  | failed => intro c h; cases h; rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    intro c h
    unfold uniG at h
    split at h
    · rename_i c₁ c₂ h₁ h₂
      cases h
      show (checkG (leafJ jt) c₁ e₁ && checkG (leafJ jt) c₂ e₂) = true
      rw [ih₁ h₁, ih₂ h₂]; rfl
    · cases h
  | guard g e ihg ih =>
    intro c h
    unfold uniG at h
    split at h
    · rename_i hj; cases h; exact hj
    · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih hc'
  | pair e₁ e₂ ih₁ ih₂ =>
    intro c h
    unfold uniG at h
    split at h
    · rename_i c' hc'; cases h; exact ih₁ hc'
    · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih₂ hc'
  | _ => intro c h; cases h

/-- **`uniG` is complete**: where it proposes nothing, no certificate checks at every value. -/
theorem uniG_complete {Δ : Ctx} {jt : (b : Ty) → Tm Δ b → Bool}
    (hjt : ∀ {b : Ty} {e : Tm Δ b}, (∀ g e', e ≠ .guard g e') → jt b e = false) :
    ∀ {a : Ty} {e : Tm Δ a}, uniG jt e = none → ∀ c, checkG (leafJ jt) c e = false := by
  intro a e
  induction e with
  | failed => intro h; cases h
  | choice e₁ e₂ ih₁ ih₂ =>
    intro h c
    have hn : jt _ (.choice e₁ e₂) = false := hjt (fun _ _ h => by cases h)
    cases c with
    | choice l r =>
      show (checkG (leafJ jt) l e₁ && checkG (leafJ jt) r e₂) = false
      unfold uniG at h
      cases h₁ : uniG jt e₁ with
      | none => rw [ih₁ hjt h₁ l]; rfl
      | some c₁ =>
        cases h₂ : uniG jt e₂ with
        | none => rw [ih₂ hjt h₂ r, Bool.and_false]
        | some c₂ => rw [h₁, h₂] at h; cases h
    | guardJoint => exact hn
    | _ => rfl
  | guard g e ihg ih =>
    intro h c
    unfold uniG at h
    split at h
    · cases h
    · rename_i hj
      have hn : uniG jt e = none := Option.map_eq_none_iff.mp h
      cases c with
      | guardBody c => exact ih hjt hn c
      | guardJoint => exact Bool.eq_false_iff.mpr hj
      | _ => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    intro h c
    have hn : jt _ (.pair e₁ e₂) = false := hjt (fun _ _ h => by cases h)
    unfold uniG at h
    split at h
    · cases h
    · rename_i h₁
      have h₂ : uniG jt e₂ = none := Option.map_eq_none_iff.mp h
      cases c with
      | pairFst c => exact ih₁ hjt h₁ c
      | pairSnd c => exact ih₂ hjt h₂ c
      | guardJoint => exact hn
      | _ => rfl
  | _ =>
    intro _ c
    cases c with
    | guardJoint => exact hjt (fun _ _ h => by cases h)
    | _ => rfl

/-- `leafAll` is the leaf at every value with the bounds procedure. -/
theorem checkAll_eq {Γ : Ctx} {a : Ty} (ρ : Env Γ) (c : CertX) (e : Tm (.nat :: Γ) a) :
    checkAll ρ c e = checkG (leafJ fun _ e => jointEmptyB ρ e) c e := by
  unfold checkAll
  congr 1
  funext c b e
  cases c <;> rfl

/-- **The proposal of a certificate at every value is sound** (L5's premise). -/
theorem uniP_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a} {c : CertX}
    (h : uniP ρ e = some c) : checkAll ρ c e = true := by
  rw [checkAll_eq]; exact uniG_sound h

/-- **… and complete**: where it proposes nothing, no certificate is valid by L5's check. -/
theorem uniP_complete {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a}
    (h : uniP ρ e = none) (c : CertX) : checkAll ρ c e = false := by
  rw [checkAll_eq]
  exact uniG_complete (fun hg => jointEmptyB_of_nil (leadAtoms_eq_nil hg)) h c

/-- `indepP` is `uniG` with a joint test that never passes. -/
theorem indepP_eq {Δ : Ctx} : ∀ {a : Ty} (e : Tm Δ a), indepP e = uniG (fun _ _ => false) e := by
  intro a e
  induction e with
  | failed => rfl
  | choice e₁ e₂ ih₁ ih₂ => unfold indepP uniG; rw [ih₁, ih₂]
  | guard g e _ ih => unfold indepP uniG; rw [ih]; rfl
  | pair e₁ e₂ ih₁ ih₂ => unfold indepP uniG; rw [ih₁, ih₂]
  | _ => rfl

theorem checkIndep_eq {Δ : Ctx} {a : Ty} (c : CertX) (e : Tm Δ a) :
    checkIndep c e = checkG (leafJ fun _ _ => false) c e := by
  unfold checkIndep
  congr 1
  funext c b e
  cases c <;> rfl

theorem indepP_sound {Δ : Ctx} {a : Ty} {e : Tm Δ a} {c : CertX} (h : indepP e = some c) :
    checkIndep c e = true := by
  rw [checkIndep_eq]; rw [indepP_eq] at h; exact uniG_sound h

theorem indepP_complete {Δ : Ctx} {a : Ty} {e : Tm Δ a} (h : indepP e = none) (c : CertX) :
    checkIndep c e = false := by
  rw [checkIndep_eq]; rw [indepP_eq] at h; exact uniG_complete (fun _ => rfl) h c

/-- L5's subtree proposed for a binder of any type, as `checkLet` checks it: by the bounds
procedure at every value for a number, else valid at every environment. -/
def letFreeP {Γ : Ctx} {a b : Ty} (ρ : Env Γ) (body : Tm (b :: Γ) a) : Option CertX :=
  match b, body with
  | .nat, body => uniP ρ body
  | _, body => indepP body

theorem letFreeP_sound {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : CertX}
    (h : letFreeP ρ body = some c) : checkLet ρ c body = true := by
  cases b with
  | nat => exact uniP_sound h
  | _ => exact indepP_sound h

theorem letFreeP_complete {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a}
    (h : letFreeP ρ body = none) (c : CertX) : checkLet ρ c body = false := by
  cases b with
  | nat => exact uniP_complete h c
  | _ => exact indepP_complete h c

/-- **A proposal function** (untrusted): a certificate for a term at an environment, or nothing. The
search for subproofs of the candidates (`candsAtW`) is parametrised by it: `propose P` (no summary)
or `proposeS P` (one leading-atom summary per proposal call, step A5 Z6). -/
abbrev PropFn : Type := {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Option CertX

/-- A proposal, returned only if the checker accepts it (`absCertP?` for any proposal function). -/
def checkedBy {Γ : Ctx} {a : Ty} (prop : PropFn) (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  match prop ρ e with
  | some c => if checkX c ρ e then some c else none
  | none => none

/-- **The candidates for a root** (T1): certificates whose root is `r`, the subproofs from the fixed
library (`checkedBy prop`: a proposal function, checked; any root). A chain of private numbers is tried at every
length, the whole chain first; the linear multipliers and the divisor are proposed as by
`chainP`. -/
def candsAtW {Γ : Ctx} {a : Ty} (prop : PropFn) (P : Proposer) (r : RootX) (ρ : Env Γ) (e : Tm Γ a) :
    List CertX :=
  match r with
  | .guardAtom => [.guardAtom]
  | .guardProjAtom => [.guardProjAtom]
  | .guardProj => [.guardProj]
  | .fail => [.fail]
  | .guardJoint => [.guardJoint]
  | .choice => match e with
    | .choice e₁ e₂ => match checkedBy prop ρ e₁, checkedBy prop ρ e₂ with
      | some c₁, some c₂ => [.choice c₁ c₂]
      | _, _ => []
    | _ => []
  | .guardBody => match e with
    | .guard _ e' => (checkedBy prop ρ e').toList.map .guardBody
    | _ => []
  | .letFree => match e with
    | .let_ .free body => (letFreeP ρ body).toList.map .letFree
    | _ => []
  | .letCases => match e with
    | .let_ (a := .nat) .free body => match prop (.cons .nzero ρ) body, succP ρ body with
      | some cz, some cs => [.letCases cz cs]
      | _, _ => []
    | _ => []
  | .caseZero => match e with
    | .caseNat (.var x) z _ => match ρ.get x with
      | .nzero => (checkedBy prop ρ z).toList.map .caseZero
      | _ => []
    | _ => []
  | .caseSucc => match e with
    | .caseNat (.var x) _ f => match ρ.get x with
      | .succ u => (checkedBy prop (.cons u ρ) f).toList.map .caseSucc
      | _ => []
    | _ => []
  | .pairFst => match e with
    | .pair e₁ _ => (checkedBy prop ρ e₁).toList.map .pairFst
    | _ => []
  | .pairSnd => match e with
    | .pair _ e₂ => (checkedBy prop ρ e₂).toList.map .pairSnd
    | _ => []
  | .freeN => (List.range (chainLen e + 1)).reverse.filterMap fun n =>
      match peel n e with
      | some body => (findRefutN P n ρ (leadAtoms body)).map (.freeN n)
      | none => none
  | .parity => (List.range (chainLen e + 1)).reverse.filterMap fun n =>
      match peel n e with
      | some body => (findParity n ρ (leadAtoms body)).map fun (i, d) => .parity n i d
      | none => none


/-- **The candidates for a root** with `propose P` for the subproofs (no summary): the reference
search of steps A3 and A4. -/
def candsAt {Γ : Ctx} {a : Ty} (P : Proposer) (r : RootX) (ρ : Env Γ) (e : Tm Γ a) : List CertX :=
  candsAtW (fun ρ e => propose P ρ e) P r ρ e

/-- **The search for one root** (T1, T2): the supplied certificates with that root, then the
candidates; the first with that root that the checker accepts. Value-free. -/
def findAtX {Γ : Ctx} {a : Ty} (P : Proposer) (hints : List CertX) (r : RootX) (ρ : Env Γ)
    (e : Tm Γ a) : Option CertX :=
  (hints ++ candsAt P r ρ e).find? fun c => c.root == r && checkX c ρ e

/-- **B1, soundness**: the certificate has the requested root and checks. -/
theorem findAtX_sound {Γ : Ctx} {a : Ty} {P : Proposer} {hints : List CertX} {r : RootX}
    {ρ : Env Γ} {e : Tm Γ a} {c : CertX} (h : findAtX P hints r ρ e = some c) :
    c.root = r ∧ checkX c ρ e = true := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp

/-- **The roots where the search is exact** (T8). -/
def exactRootX : RootX → Bool
  | .guardAtom | .guardProjAtom | .guardProj | .fail | .guardJoint | .letFree => true
  | _ => false

/-- A certificate with a root whose certificate is fixed by the root is that certificate. -/
theorem eq_of_root_nullary {Γ : Ctx} {a : Ty} {P : Proposer} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    {r : RootX} (hc : c.root = r)
    (hr : r = .guardAtom ∨ r = .guardProjAtom ∨ r = .guardProj ∨ r = .fail ∨ r = .guardJoint) :
    c ∈ candsAt (Γ := Γ) (a := a) P r ρ e := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases c <;> cases hc <;> exact .head _

/-- **B1, exactness within the stated fragment** (T8): at a root where the search is exact, an empty
result means that no certificate with that root checks. -/
theorem findAtX_exact {Γ : Ctx} {a : Ty} {P : Proposer} {hints : List CertX} {r : RootX}
    {ρ : Env Γ} {e : Tm Γ a} (hx : exactRootX r = true) (h : findAtX P hints r ρ e = none)
    (c : CertX) (hc : c.root = r) : checkX c ρ e = false := by
  have hno := List.find?_eq_none.mp h
  have hcand : ∀ c', c' ∈ candsAt P r ρ e → c'.root = r → checkX c' ρ e = false := by
    intro c' hm hr'
    have := hno c' (List.mem_append_right _ hm)
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at this
    exact Bool.eq_false_iff.mpr (this hr')
  cases r with
  | guardAtom => exact hcand c (eq_of_root_nullary hc (.inl rfl)) hc
  | guardProjAtom => exact hcand c (eq_of_root_nullary hc (.inr (.inl rfl))) hc
  | guardProj => exact hcand c (eq_of_root_nullary hc (.inr (.inr (.inl rfl)))) hc
  | fail => exact hcand c (eq_of_root_nullary hc (.inr (.inr (.inr (.inl rfl))))) hc
  | guardJoint => exact hcand c (eq_of_root_nullary hc (.inr (.inr (.inr (.inr rfl))))) hc
  | letFree =>
    cases c with
    | letFree c' =>
      cases e with
      | let_ e₁ body =>
        cases e₁ with
        | free =>
          show checkLet ρ c' body = false
          cases hl : letFreeP ρ body with
          | none => exact letFreeP_complete hl c'
          | some c₁ =>
            have hm : CertX.letFree c₁ ∈ candsAt P .letFree ρ (.let_ .free body) := by
              show CertX.letFree c₁ ∈ (letFreeP ρ body).toList.map CertX.letFree
              rw [hl]; exact .head _
            have h1 := hcand _ hm rfl
            have h2 : checkLet ρ c₁ body = true := letFreeP_sound hl
            have h3 : checkX (.letFree c₁) ρ (.let_ .free body) = checkLet ρ c₁ body := rfl
            rw [h3, h2] at h1; cases h1
        | _ => rfl
      | _ => rfl
    | _ => cases hc
  | _ => cases hx

/-! ## A5.2: exactness at this input (Z2)

`freeN` is exact at an input where every peeled body has at most two leading atoms: the support-two
lemma (T10 of A4) then makes a proposer complete for every refutation there, since a refutation has
one multiplier per row. The bound counts rows, not unknowns: with three necessary rows an empty
search says nothing about satisfiability. -/

/-- A proposer complete for refutations with at most two non-zero multipliers (A4's T10 property). -/
def SupportTwo (P : Proposer) : Prop :=
  ∀ (Γ : Ctx) (n : Nat) (ρ : Env Γ) (cs : List (Atom (natCtx n Γ))) (ls : List Int),
    refutesN n ρ cs ls = true → ls.countP (· != 0) ≤ 2 → (findRefutN P n ρ cs).isSome

/-- The pair proposer has the property (`findRefutN_support2`). -/
theorem pairProposer_two : SupportTwo pairProposer := fun _ _ _ _ _ h hs => findRefutN_support2 h hs

/-- Every body under the leading private number bindings has at most two leading atoms. -/
def rowsLeTwo {Γ : Ctx} {a : Ty} (e : Tm Γ a) : Bool :=
  (List.range (chainLen e + 1)).all fun n => match peel n e with
    | some body => decide ((leadAtoms body).length ≤ 2)
    | none => true

theorem chainLen_lets {Γ : Ctx} {a : Ty} : ∀ (n : Nat) (body : Tm (natCtx n Γ) a),
    chainLen (lets n body) = n + chainLen body
  | 0, _ => (Nat.zero_add _).symm
  | n + 1, body => by
    show chainLen (lets n (.let_ .free body)) = _
    rw [chainLen_lets n]
    show n + (chainLen body + 1) = n + 1 + chainLen body
    omega

theorem le_chainLen_of_peel {Γ : Ctx} {a : Ty} {n : Nat} {e : Tm Γ a} {body : Tm (natCtx n Γ) a}
    (h : peel n e = some body) : n ≤ chainLen e := by
  rw [peel_spec h, chainLen_lets]; exact Nat.le_add_right _ _

/-- **The kind of exactness of a root's search** (Z1, Z2): one decision, read both by the search
(`exactAtX`) and by the published inventory (A5.1). -/
inductive ExactKind where
  /-- An empty result is exact at every input. -/
  | always
  /-- Exact where every peeled body has at most two leading atoms, given a proposer with
  `SupportTwo` (the bound counts rows, not unknowns). -/
  | withinTwoRows
  /-- Never claimed: an empty result is "no certificate found". -/
  | never
  deriving DecidableEq, Repr

/-- The kind of exactness of each root's search. -/
def exactKindX : RootX → ExactKind
  | .guardAtom | .guardProjAtom | .guardProj | .fail | .guardJoint | .letFree => .always
  | .freeN => .withinTwoRows
  | .choice | .guardBody | .letCases | .caseZero | .caseSucc | .pairFst | .pairSnd | .parity => .never

/-- A4's exact roots are the roots of kind `always`. -/
theorem exactRootX_iff (r : RootX) : exactRootX r = true ↔ exactKindX r = .always := by
  cases r <;> decide

/-- **Exactness of a root's search at this input** (Z2), from its kind. `two`: the proposer has
`SupportTwo`. -/
def exactAtX {Γ : Ctx} {a : Ty} (two : Bool) (r : RootX) (e : Tm Γ a) : Bool :=
  match exactKindX r with
  | .always => true
  | .withinTwoRows => two && rowsLeTwo e
  | .never => false

/-- The text of a kind of exactness, as the inventory prints it (A5.1). -/
def ExactKind.text : ExactKind → String
  | .always => "exact at every input"
  | .withinTwoRows => "exact where every peeled body has at most two leading atoms (support two: rows, not unknowns)"
  | .never => "never claimed: an empty result is \"no certificate found\""

/-! ## A5.1: the published inventory (Z1)

One row per rule, keyed by root: `rowsX` is a total function of the root (a new root without rows
does not compile) and every row's exactness is `(exactKindX r).text` (`rowX`), the decision the
search reads. `#logic_rule_inventory` checks the rows against the constructors of `CertX` and prints
the table; the checked-in copy is in `Cleap/Bridge/A5Tests.lean`. -/

open Cleap.Bridge.NegTable (RuleRow) in
/-- A row of the extended library, its exactness from the root. -/
def rowX (r : RootX) (ctor : Lean.Name) (applies printed demand evidence : String) : RuleRow RootX :=
  { root := r, ctor, applies, printed, demand, evidence, exact := (exactKindX r).text }

open Cleap.Bridge.NegTable (RuleRow) in
/-- **The rules of the extended library, by root** (Z1). `guardJoint` has two rules: at the top
level it reads atoms closed at the environment; under `letFree` it is the bounds procedure on the
bound unknown. -/
def rowsX : RootX → List (RuleRow RootX)
  | .guardAtom => [rowX .guardAtom ``CertX.guardAtom "anywhere" "guardAtom"
      "`atom &> e`, the atom false at the environment (an outer operand that doesn't decode counts as false)"
      "leaf: a false guard atom, so `atom &> e` has no output"]
  | .guardProjAtom => [rowX .guardProjAtom ``CertX.guardProjAtom "anywhere" "guardProjAtom"
      "`(let y := x.1; atom) &> e`, the atom false at the first field of `x`"
      "leaf: a false atom on a first field, so the guarded term has no output"]
  | .guardProj => [rowX .guardProj ``CertX.guardProj "anywhere" "guardProj"
      "a guard whose condition is a chain of `let`-bound projections then an atom, false at the chain's environment"
      "leaf: a false atom after the projection chain, so the guarded term has no output"]
  | .fail => [rowX .fail ``CertX.fail "anywhere" "fail"
      "`failed`"
      "leaf: `failed` has no output"]
  | .choice => [rowX .choice ``CertX.choice "anywhere" "choice(l, r)"
      "`e₁ ? e₂`, both subtrees accepted"
      "no output of either branch gives no output of the choice"]
  | .guardJoint => [
      rowX .guardJoint ``CertX.guardJoint "top level" "guardJoint"
        "some atom of the leading guard chain is false at the environment (`anyFalse`)"
        "leaf: one false atom of the chain, so the chain fails",
      rowX .guardJoint ``CertX.guardJoint "under `letFree` (bounds only)" "letFree(…guardJoint…)"
        "the leading atoms on the bound unknown have an empty set of values (`jointEmptyB`); atoms that don't read the unknown decided first"
        "leaf at every value of the bound unknown: no value passes the chain"]
  | .guardBody => [rowX .guardBody ``CertX.guardBody "anywhere" "guardBody(c)"
      "`g &> e`, the subtree accepted for `e`"
      "no output of the body gives no output behind the guard (`g` still demanded where the program runs)"]
  | .letFree => [rowX .letFree ``CertX.letFree "anywhere" "letFree(c)"
      "`let y := free; body`, `c` valid at every value of `y` (`checkAll` on a number, `checkIndep` on another type)"
      "no output at every value of the unknown gives no output of the binding"]
  | .letCases => [rowX .letCases ``CertX.letCases "anywhere" "letCases(zero: cz, succ: cs)"
      "`let y := free; body` on a number, `cz` at `y = 0` and `cs` at every successor (`checkSucc`)"
      "no output at zero and at every successor gives no output of the binding"]
  | .caseZero => [rowX .caseZero ``CertX.caseZero "anywhere" "caseZero(c)"
      "a match on a number variable whose value at the environment is zero, `c` for the zero branch"
      "no output of the zero branch gives no output of the match"]
  | .caseSucc => [rowX .caseSucc ``CertX.caseSucc "anywhere" "caseSucc(c)"
      "a match on a number variable whose value at the environment is a successor, `c` for the successor branch"
      "no output of the successor branch gives no output of the match"]
  | .pairFst => [rowX .pairFst ``CertX.pairFst "anywhere" "pairFst(c)"
      "`(e₁, e₂)`, `c` for `e₁`"
      "no output of the first component gives no total output of the pair"]
  | .pairSnd => [rowX .pairSnd ``CertX.pairSnd "anywhere" "pairSnd(c)"
      "`(e₁, e₂)`, `c` for `e₂`"
      "no output of the second component gives no total output of the pair"]
  | .freeN => [rowX .freeN ``CertX.freeN "anywhere" "free{n}(multipliers ls)"
      "`n` private number unknowns, the leading atoms refuted by `ls` (`refutesN`: `≤` with non-negative, `=` with any multiplier; combined coefficients `≥ 0`, constant `> 0`)"
      "a contradictory combination of the leading atoms: no values of the unknowns pass the guard chain"]
  | .parity => [rowX .parity ``CertX.parity "anywhere" "parity{n}(atom i, divisor d)"
      "`n` private number unknowns, the `i`-th leading atom an equality whose coefficients `d` divides and whose constant it doesn't"
      "an equality with no integer solution: no values of the unknowns pass the guard chain"]

/-- Every row's root is its key, and its exactness is the root's (Z1, Z2: one decision). -/
theorem rowsX_spec (r : RootX) : ∀ x ∈ rowsX r, x.root = r ∧ x.exact = (exactKindX r).text := by
  cases r <;> intro x hx <;> simp only [rowsX, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    first | (subst hx; exact ⟨rfl, rfl⟩) | (rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩)

/-- **Exactness at this input** (Z2, extends `findAtX_exact`): at a root whose search is exact here,
an empty result means that no certificate with that root checks. -/
theorem findAtX_exactAt {Γ : Ctx} {a : Ty} {P : Proposer} {two : Bool} (htwo : two = true → SupportTwo P)
    {hints : List CertX} {r : RootX} {ρ : Env Γ} {e : Tm Γ a} (hx : exactAtX two r e = true)
    (h : findAtX P hints r ρ e = none) (c : CertX) (hc : c.root = r) : checkX c ρ e = false := by
  cases r with
  | freeN =>
    have h2 : two = true ∧ rowsLeTwo e = true := by
      simp only [exactAtX, exactKindX, Bool.and_eq_true] at hx; exact hx
    have hP := htwo h2.1
    cases c with
    | freeN n ls =>
      cases hcx : checkX (.freeN n ls) ρ e with
      | false => rfl
      | true =>
        exfalso
        have hcx' := hcx
        simp only [checkX] at hcx'
        cases hp : peel n e with
        | none => rw [hp] at hcx'; cases hcx'
        | some body =>
          rw [hp] at hcx'
          have hn := le_chainLen_of_peel hp
          have hrow : (leadAtoms body).length ≤ 2 := by
            have := List.all_eq_true.mp h2.2 n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
            rw [hp] at this; exact of_decide_eq_true this
          have hlen := refutesN_length hcx'
          have hcnt : ls.countP (· != 0) ≤ 2 :=
            Nat.le_trans (List.countP_le_length) (hlen ▸ hrow)
          obtain ⟨ls', hls'⟩ := Option.isSome_iff_exists.mp (hP _ _ _ _ _ hcx' hcnt)
          have hm : CertX.freeN n ls' ∈ candsAt P .freeN ρ e := by
            show CertX.freeN n ls' ∈ (List.range (chainLen e + 1)).reverse.filterMap fun n =>
              match peel n e with
              | some body => (findRefutN P n ρ (leadAtoms body)).map (.freeN n)
              | none => none
            refine List.mem_filterMap.mpr ⟨n, List.mem_reverse.mpr
              (List.mem_range.mpr (Nat.lt_succ_of_le hn)), ?_⟩
            rw [hp]; simp only [hls', Option.map_some]
          have hck : checkX (.freeN n ls') ρ e = true := by
            simp only [checkX]; rw [hp]; exact findRefutN_spec hls'
          have hno := List.find?_eq_none.mp h (.freeN n ls') (List.mem_append_right _ hm)
          simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hno
          exact hno rfl hck
    | _ => cases hc
  | guardAtom => exact findAtX_exact rfl h c hc
  | guardProjAtom => exact findAtX_exact rfl h c hc
  | guardProj => exact findAtX_exact rfl h c hc
  | fail => exact findAtX_exact rfl h c hc
  | guardJoint => exact findAtX_exact rfl h c hc
  | letFree => exact findAtX_exact rfl h c hc
  | _ => cases hx

/-! ## A5.5: one leading-atom summary per proposal call (Z6)

`propose` decides, at each guard of a chain of leading atoms, the head rules (`headP`), then the
body, then whether any leading atom is false (`anyFalse`): on a chain of `n` atoms it rescans each
suffix, `n(n+1)/2` atom inspections for the fallback alone. `proposeS` computes the first false
leading atom of the chain once (`AbsRules.firstFalse`, step R4.5's summary) and carries it down the
chain (`some ff`: `ff` is the first false leading atom of the current term), where it inspects no
atom again. The summary lives within one proposal call: it starts empty (`none`) at every call and
at every subterm that isn't the rest of the chain (a choice, a pair, a binding, a case). The
checker's replay (`checkX`) never reads it: a candidate is checked from scratch, so a wrong summary
could lose a certificate and never let a wrong one through. `proposeS_eq`: with a summary that agrees with the
chain, `proposeS` returns what `propose` returns, certificate included; so the replies with sharing
on and off are equal (`findAtXS_eq`), and test T6 compares them as data. The root requests of one
listing share one summary (`listAtX`, step A6); a summary is not carried to another environment. -/

/-- **The proposal with one leading-atom summary per call** (Z6). `s = some ff`: `ff` is the index
of the first false leading atom of the term (`none`: every leading atom holds); `s = none`: not
computed. Same order of explanations as `propose`: head, body, joint. -/
def proposeS {Γ : Ctx} {a : Ty} (P : Proposer) (ρ : Env Γ) :
    Option (Option Nat) → Tm Γ a → Option CertX
  | _, .failed => some .fail
  | _, .choice e₁ e₂ => match proposeS P ρ none e₁, proposeS P ρ none e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | s, .guard g e => match g with
    | .atom rel ts k =>
      let ff := match s with
        | some ff => ff
        | none => AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e))
      match ff with
      | some 0 => some .guardAtom
      | some (j + 1) => match proposeS P ρ (some (some j)) e with
        | some c => some (.guardBody c)
        | none => some .guardJoint
      | none => (proposeS P ρ (some none) e).map .guardBody
    | g => match headP ρ g with
      | some c => some c
      | none => match proposeS P ρ none e with
        | some c => some (.guardBody c)
        | none => if anyFalse ρ (leadAtoms (.guard g e)) then some .guardJoint else none
  | _, .let_ (a := .nat) .free body =>
    if jointEmpty ρ body then some (.letFree .guardJoint) else
    match chainP P ρ (.let_ .free body) with
    | some c => some c
    | none => match uniP ρ body with
      | some c => some (.letFree c)
      | none => match proposeS P (.cons .nzero ρ) none body, succP ρ body with
        | some cz, some cs => some (.letCases cz cs)
        | _, _ => none
  | _, .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (proposeS P ρ none z).map .caseZero
    | .succ u => (proposeS P (.cons u ρ) none f).map .caseSucc
    | _ => none
  | _, .pair e₁ e₂ => match proposeS P ρ none e₁ with
    | some c => some (.pairFst c)
    | none => (proposeS P ρ none e₂).map .pairSnd
  | _, _ => none

theorem anyFalse_eq_firstFalse {Γ : Ctx} (ρ : Env Γ) :
    ∀ cs : List (Atom Γ), anyFalse ρ cs = (AbsRules.firstFalse ρ cs).isSome
  | [] => rfl
  | c :: cs => by
    unfold anyFalse AbsRules.firstFalse
    cases h : c.holds? ρ <;> simp [anyFalse_eq_firstFalse ρ cs]

/-- A summary that agrees with the chain: the first false leading atom of the term. -/
def SummaryOk {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (s : Option (Option Nat)) : Prop :=
  ∀ ff, s = some ff → ff = AbsRules.firstFalse ρ (leadAtoms e)

theorem SummaryOk.none {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} : SummaryOk ρ e none :=
  fun _ h => nomatch h

theorem firstFalse_guard {Γ : Ctx} {a : Ty} (ρ : Env Γ) (rel : Rel) (ts : List (Int × Var Γ .nat))
    (k : Int) (e : Tm Γ a) :
    AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e)) =
      if Atom.holds? ρ ⟨rel, ts, k⟩ then (AbsRules.firstFalse ρ (leadAtoms e)).map (· + 1)
      else some 0 := rfl

/-- **Z6: the summarised proposal returns what the proposal returns**, certificate included, given a
summary that agrees with the chain. -/
theorem proposeS_eq {P : Proposer} {Γ : Ctx} {a : Ty} (e : Tm Γ a) :
    ∀ (ρ : Env Γ) (s : Option (Option Nat)), SummaryOk ρ e s → proposeS P ρ s e = propose P ρ e := by
  induction e with
  | failed => intro _ _ _; rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    intro ρ _ _
    simp only [proposeS, propose, ih₁ ρ none .none, ih₂ ρ none .none]
  | guard g e _ ih =>
    intro ρ s hs
    cases g with
    | atom rel ts k =>
      -- the summary, read or computed, is the chain's first false atom
      have key : proposeS P ρ s (.guard (.atom rel ts k) e) =
          proposeS P ρ none (.guard (.atom rel ts k) e) := by
        cases s with
        | none => rfl
        | some ff => obtain rfl := hs ff rfl; rfl
      rw [key]
      simp only [proposeS]
      rw [firstFalse_guard]
      have hhead : headP ρ (Tm.atom rel ts k) =
          if Atom.holds? ρ ⟨rel, ts, k⟩ then none else some .guardAtom := by
        simp only [headP, atomHead, projAtomHead, projFalse, AbsRules.atomFalse_eq]
        cases Atom.holds? ρ ⟨rel, ts, k⟩ <;> rfl
      simp only [propose, hhead]
      cases hh : Atom.holds? ρ ⟨rel, ts, k⟩ with
      | false => rfl
      | true =>
        simp only [if_true]
        have hany : anyFalse ρ (leadAtoms (.guard (.atom rel ts k) e)) =
            (AbsRules.firstFalse ρ (leadAtoms e)).isSome := by
          rw [anyFalse_eq_firstFalse, firstFalse_guard, hh]
          show (Option.map (fun x => x + 1) (AbsRules.firstFalse ρ (leadAtoms e))).isSome = _
          cases AbsRules.firstFalse ρ (leadAtoms e) <;> rfl
        rw [hany]
        cases hf : AbsRules.firstFalse ρ (leadAtoms e) with
        | none =>
          simp only [Option.map_none, ih ρ (some none) (fun ff h => by cases h; exact hf.symm)]
          cases propose P ρ e <;> rfl
        | some j =>
          simp only [Option.map_some, ih ρ (some (some j)) (fun ff h => by cases h; exact hf.symm)]
          cases propose P ρ e <;> rfl
    | _ =>
      simp only [proposeS, propose, ih ρ none .none]
  | @let_ _ t _ e₁ body _ ihb =>
    intro ρ _ _
    cases t <;> cases e₁ <;> first | rfl | simp only [proposeS, propose, ihb _ none .none]
  | caseNat sc z f _ ihz ihf =>
    intro ρ _ _
    cases sc with
    | var x =>
      simp only [proposeS, propose]
      cases ρ.get x with
      | nzero => simp only [ihz ρ none .none]
      | succ u => simp only [ihf _ none .none]
      | bot => rfl
    | _ => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    intro ρ _ _
    simp only [proposeS, propose, ih₁ ρ none .none, ih₂ ρ none .none]
  | _ => intro _ _ _; rfl

/-- The proposal function of one call: with the leading-atom summary (`share`) or without. -/
def proposeWith (share : Bool) (P : Proposer) : PropFn :=
  fun ρ e => if share then proposeS P ρ none e else propose P ρ e

theorem proposeWith_eq (share : Bool) (P : Proposer) {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) :
    proposeWith share P ρ e = propose P ρ e := by
  cases share
  · rfl
  · exact proposeS_eq e ρ none .none

/-- **The search for one root, with sharing on or off** (Z6): `findAtX` with `proposeWith share`
for the subproofs; the check of each candidate is `checkX`, which reads no summary. -/
def findAtXS {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (r : RootX)
    (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  (hints ++ candsAtW (proposeWith share P) P r ρ e).find? fun c => c.root == r && checkX c ρ e

/-- **Z6: the reply doesn't depend on sharing**: with sharing on or off the search returns what
`findAtX` returns. -/
theorem findAtXS_eq {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (r : RootX)
    (ρ : Env Γ) (e : Tm Γ a) : findAtXS share P hints r ρ e = findAtX P hints r ρ e := by
  have hp : @proposeWith share P = fun {Γ} {a} (ρ : Env Γ) (e : Tm Γ a) => propose P ρ e := by
    funext Γ a ρ e; exact proposeWith_eq share P ρ e
  unfold findAtXS findAtX candsAt
  rw [hp]

/-! ## A6.5: one leading-atom summary for the root requests of a listing (Z9)

At a term that starts with a guard on an atom, three roots depend on the chain of leading atoms:
the false head (`guardAtom`), a false leading atom (`guardJoint`), and the body, whose own chain is
the rest (`guardBody`). `listAtX` computes the first false atom once, when it is first read, and
answers each from it: a root that the summary excludes has no candidate, so nothing is replayed for
it. Every candidate that is proposed is still checked by `checkX`, which reads no summary. The
summary belongs to one term and environment, as `AbsRules.firstFalse_agree` allows; below a binder,
at a field or in a branch, a new one is computed. -/

/-- **The candidates for a root, given the summary of the chain** (Z9). -/
def candsAtL {Γ : Ctx} {a : Ty} (P : Proposer) (ff : Thunk (Option Nat)) (r : RootX) (ρ : Env Γ)
    (e : Tm Γ a) : List CertX :=
  match r, e with
  | .guardAtom, .guard (.atom ..) _ => if ff.get == some 0 then [.guardAtom] else []
  | .guardJoint, .guard (.atom ..) _ => if ff.get.isSome then [.guardJoint] else []
  | .guardBody, .guard (.atom ..) e' =>
    -- The summary of the rest: the chain's, one shorter; unknown below a false head.
    let s : Option (Option Nat) := match ff.get with
      | some 0 => none
      | some (j + 1) => some (some j)
      | none => some none
    match proposeS P ρ s e' with
    | some c => if checkX c ρ e' then [.guardBody c] else []
    | none => []
  | r, e => candsAtW (proposeWith true P) P r ρ e

/-- **The root requests of one listing** (Z9): one summary, each candidate checked from scratch. -/
def listAtX {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (ρ : Env Γ)
    (e : Tm Γ a) : NegTable.Requests libX a :=
  if share then
    let ff : Thunk (Option Nat) := .mk fun _ => AbsRules.firstFalse ρ (leadAtoms e)
    ⟨fun r _ => (hints ++ candsAtL P ff r ρ e).find? fun c => c.root == r && checkX c ρ e⟩
  else ⟨fun r _ => findAtXS false P hints r ρ e⟩

/-- A candidate the checker refuses changes no search. -/
theorem find?_append_refused {α : Type} {p : α → Bool} {xs : List α} {c : α} (h : p c = false) :
    (xs ++ [c]).find? p = (xs ++ []).find? p := by
  rw [List.find?_append, List.find?_append]
  simp only [List.find?_cons, h, List.find?_nil]

/-- **Z9: a listing with one summary returns what the separate root requests return.** -/
theorem listAtX_eq {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (ρ : Env Γ)
    (e : Tm Γ a) (r : RootX) (v : Val a) :
    (listAtX share P hints ρ e).find r v = findAtXS share P hints r ρ e := by
  cases share with
  | false => rfl
  | true =>
    show (hints ++ candsAtL P _ r ρ e).find? _ = (hints ++ candsAtW (proposeWith true P) P r ρ e).find? _
    cases e with
    | guard g e' =>
      cases g with
      | atom rel ts k =>
        have hh : ∀ b, Atom.holds? ρ ⟨rel, ts, k⟩ = b →
            checkX .guardAtom ρ (.guard (.atom rel ts k) e') = !b := fun b hb => by
          show atomFalse ρ rel ts k = _
          rw [AbsRules.atomFalse_eq, hb]
        cases r with
        | guardAtom =>
          show (hints ++ if AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e')) == some 0
            then [CertX.guardAtom] else []).find? _ = (hints ++ [CertX.guardAtom]).find? _
          rw [firstFalse_guard]
          cases hb : Atom.holds? ρ ⟨rel, ts, k⟩ with
          | false => rfl
          | true =>
            have : ((if true = true then (AbsRules.firstFalse ρ (leadAtoms e')).map (· + 1) else some 0)
                == some 0) = false := by
              cases AbsRules.firstFalse ρ (leadAtoms e') <;> rfl
            rw [this]
            refine (find?_append_refused ?_).symm
            rw [hh true hb]; rfl
        | guardJoint =>
          show (hints ++ if (AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e'))).isSome
            then [CertX.guardJoint] else []).find? _ = (hints ++ [CertX.guardJoint]).find? _
          rw [← anyFalse_eq_firstFalse]
          cases hb : anyFalse ρ (leadAtoms (.guard (.atom rel ts k) e')) with
          | true => rfl
          | false =>
            refine (find?_append_refused ?_).symm
            show (_ && anyFalse ρ (leadAtoms (.guard (.atom rel ts k) e'))) = false
            rw [hb, Bool.and_false]
        | guardBody =>
          have hs : ∀ s, SummaryOk ρ e' s → (match proposeS P ρ s e' with
              | some c => if checkX c ρ e' then [CertX.guardBody c] else []
              | none => []) = candsAtW (proposeWith true P) P .guardBody ρ (.guard (.atom rel ts k) e') := by
            intro s hs
            show _ = (match proposeWith true P ρ e' with
              | some c => if checkX c ρ e' then some c else none
              | none => none).toList.map CertX.guardBody
            rw [proposeWith_eq, proposeS_eq e' ρ s hs]
            cases propose P ρ e' with
            | none => rfl
            | some c => cases hc : checkX c ρ e' <;> simp [hc]
          congr 2
          refine hs _ ?_
          show SummaryOk ρ e' (match AbsRules.firstFalse ρ (leadAtoms (.guard (.atom rel ts k) e')) with
            | some 0 => none | some (j + 1) => some (some j) | none => some none)
          rw [firstFalse_guard]
          cases Atom.holds? ρ ⟨rel, ts, k⟩ with
          | false => exact .none
          | true =>
            intro ff h
            cases hf : AbsRules.firstFalse ρ (leadAtoms e') <;> rw [hf] at h <;> cases h <;> rfl
        | _ => rfl
      | _ => cases r <;> rfl
    | _ => cases r <;> rfl

/-- A support-two witness, if supplied, read as the hypothesis of `findAtX_exactAt`. -/
theorem SupportTwo.ofOption {P : Proposer} : (two : Option (PLift (SupportTwo P))) →
    two.isSome = true → SupportTwo P
  | some w, _ => w.down

/-- The witness for the proposer of pairs (support-two lemma `findRefutN_support2`). -/
def pairTwo : Option (PLift (SupportTwo pairProposer)) := some ⟨pairProposer_two⟩

/-- **The search by root of the extended library** (T1, T2, T3): the absence search is `findAtX`;
the value-facing search is the same search, since admissibility doesn't read the value (T3: derived
from the absence search). -/
def rsX (P : Proposer) (hints : List CertX := []) (two : Option (PLift (SupportTwo P)) := none)
    (share : Bool := true) : RootSearch libX where
  name := if two.isSome then "rsX (extended library by enabled root; freeN exact within two leading atoms)"
    else "rsX (extended library by enabled root)"
  find r ρ e _ := findAtXS share P hints r ρ e
  find_sound h := findAtX_sound ((findAtXS_eq ..).symm.trans h)
  findExact r _ e _ := exactAtX two.isSome r e
  find_exact hx h c hc hadm := by
    have := findAtX_exactAt (SupportTwo.ofOption two) hx ((findAtXS_eq ..).symm.trans h) c hc
    have h' : checkX c _ _ = true := hadm
    rw [this] at h'; cases h'
  abs r ρ e := findAtXS share P hints r ρ e
  abs_sound h :=
    have h := (findAtXS_eq ..).symm.trans h
    ⟨(findAtX_sound h).1, rfl, fun _ => (findAtX_sound h).2⟩
  requests ρ e := listAtX share P hints ρ e
  requests_eq ρ e r v := listAtX_eq share P hints ρ e r v
  absExact r _ e := exactAtX two.isSome r e
  abs_exact hx h c hc _ hall := by
    have := findAtX_exactAt (SupportTwo.ofOption two) hx ((findAtXS_eq ..).symm.trans h) c hc
    have h' : checkX c _ _ = true := hall .bot
    rw [this] at h'; cases h'

/-- **The checker of the extended library for a table** (T1, T8): directed by the enabled roots in
table order; supplied certificates first at each root; exact where every enabled root's search is
(`exactAtX`: without a support-two witness, `freeN` is never exact). -/
def ckX (P : Proposer) (hints : List CertX := []) : TableChecker libX :=
  .ofRootSearch (rsX P hints)

/-! ## NEG4's leaves (Z4: exactness transfers only at the leaves)

Step A1's library and its checkers were retired in step A5 (with the adapter `compatA` of step A4's
T9); the translation `Cert.toX` and `AdmA.toX` (H1) stay. -/

/-- **NEG4's two leaves are checked exactly**: a leaf rule holds iff its certificate checks. -/
theorem checkX_leaf_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (n : AbsName) :
    checkX n.leaf.toX ρ e = true ↔ AbsRuleN n ρ e := by
  refine ⟨fun h => absRuleN_iff_absRuleX.mpr (checkX_sound h), fun h => ?_⟩
  have hx := absRuleN_iff_absRuleX.mp h
  cases n with
  | guardAtom =>
    cases hx with
    | guardAtom hf => exact atomFalse_of hf
  | guardProjAtom =>
    cases hx with
    | guardProjAtom hf => exact atomFalse_of hf

end Cleap.Bridge.AbsCases
