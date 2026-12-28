import Cleap.Bridge.M159Confirm

/-!
# Cleap.Bridge.M166Guards: a guard's row without its zeros, made from the guard (step M166, an experiment)

doc/TASK-LEAN-AFTER-1258.md M166; doc/reports/REPORT-M166.md. Step M150's packed check still makes each row of the request with all its zeros, and then leaves them out: one pass over the unknowns for each term of a guard, and one more. Here the terms of the guard are put together directly.

* `gather`: the terms of a guard at their places, added up, without zeros. `gather_eq`: **it is today's row, packed**, for any terms: a position twice, out of order, terms that cancel, public positions.
* `atomThin`, `thinRows`: an inequality gives one row and an equation two, as `atomCons` and `system` have them (`thinRows_eq`).
* `checkRows`: step M150's packed check on such rows. `checkRows_eq`: **it is `check`**, with the same first wrong line and reason.
* `#m166_confirm`, `#m166_always`: private confirmation commands with it, with step M159's rule and without. The evidence and the theorem are today's.

**No rule, table or public command reads this module.**
-/

namespace Cleap.Bridge.M166Guards

open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.AbsRules (Atom leadAtoms)
open Cleap.Bridge.LeastPoint (Con addAt coefs coefs_length pubSum atomCons atomsCons system system_length valueCons valueSystem valueSystem_length)
open Cleap.Bridge.SumFibre (numIx ixs)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M150Sparse

/-! ## One guard -/

theorem pack_addAt (c : Int) : ∀ (i k : Nat) (ds : List Int), i < ds.length → pack k (addAt i c ds) = place (k + i) c id (pack k ds)
  | _, _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, k, d :: ds, _ => by
    show put k (c + d) (pack (k + 1) ds) = place k c id (put k d (pack (k + 1) ds))
    by_cases hd : d = 0
    · rw [put_zero hd, hd, Int.add_zero, place_first fun p hp => pack_above p hp]; rfl
    · rw [put_other hd]
      unfold place
      rw [show Nat.blt k k = false from Bool.eq_false_iff.mpr fun e => Nat.lt_irrefl k (Nat.blt_eq.mp e), Nat.beq_refl]
      rfl
  | i + 1, k, d :: ds, h => by
    show put k d (pack (k + 1) (addAt i c ds)) = place (k + (i + 1)) c id (put k d (pack (k + 1) ds))
    rw [pack_addAt c i (k + 1) ds (Nat.lt_of_succ_lt_succ h), show k + (i + 1) = k + 1 + i by omega]
    by_cases hd : d = 0
    · rw [put_zero hd, put_zero hd]
    · rw [put_other hd, put_other hd]
      conv => rhs; unfold place
      rw [show Nat.blt (k + 1 + i) k = false from Bool.eq_false_iff.mpr fun e => by have := Nat.blt_eq.mp e; omega,
        show Nat.beq (k + 1 + i) k = false from Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega]
      rfl

theorem addAt_out (c : Int) : ∀ (i : Nat) (ds : List Int), ds.length ≤ i → addAt i c ds = ds
  | 0, [], _ | _ + 1, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, d :: ds, h => congrArg (d :: ·) (addAt_out c i ds (Nat.le_of_succ_le_succ h))

/-- **The terms of a guard put together**: each at its place, added to what is there. Zeros are left out, and so are the public positions, from `n` on. -/
def gather (n : Nat) : List (Int × Nat) → Terms
  | [] => []
  | (c, i) :: ts => bif Nat.blt i n then place i c id (gather n ts) else gather n ts

/-- **It is the row of today without its zeros.** -/
theorem gather_eq (n : Nat) : ∀ ts, gather n ts = pack 0 (coefs n ts)
  | [] => (pack_zeros n 0).symm
  | (c, i) :: ts => by
    show (bif Nat.blt i n then place i c id (gather n ts) else gather n ts) = pack 0 (addAt i c (coefs n ts))
    rw [gather_eq n ts]
    cases h : Nat.blt i n with
    | true => rw [pack_addAt c i 0 _ (by rw [coefs_length]; exact Nat.blt_eq.mp h), Nat.zero_add]; rfl
    | false => rw [addAt_out c i _ (by rw [coefs_length]; exact Nat.le_of_not_lt fun e => by rw [Nat.blt_eq.mpr e] at h; cases h)]; rfl

/-- Every coefficient with the other sign. -/
def flip (ts : Terms) : Terms := ts.map fun p => (p.1, -p.2)

theorem flip_pack : ∀ (cs : List Int) (i : Nat), flip (pack i cs) = pack i (cs.map (-·))
  | [], _ => rfl
  | c :: cs, i => by
    show flip (put i c (pack (i + 1) cs)) = put i (-c) (pack (i + 1) (cs.map (-·)))
    rw [← flip_pack cs (i + 1)]
    by_cases hc : c = 0
    · rw [put_zero hc, put_zero (by rw [hc]; rfl)]
    · rw [put_other hc, put_other (by omega)]; rfl

/-- The row that a constraint is, without its zeros. -/
def thinCon (c : Con) : Thin := (pack 0 c.cs, c.k)

/-- `atomCons`, without zeros: one row for an inequality, two for an equation. -/
def atomThin {Δ : Ctx} (n : Nat) (pub : Nat → Int) (a : Atom Δ) : List Thin :=
  let ts := gather n (ixs a.ts)
  let k := pubSum n pub (ixs a.ts) + a.k
  match a.rel with
  | .le => [(ts, k)]
  | .eq => [(ts, k), (flip ts, -k)]

theorem atomThin_eq {Δ : Ctx} (n : Nat) (pub : Nat → Int) (g : Nat) (a : Atom Δ) : atomThin n pub a = (atomCons n pub g a).map thinCon := by
  unfold atomThin atomCons
  dsimp only
  rw [gather_eq]
  cases a.rel with
  | le => rfl
  | eq => rw [flip_pack]; rfl

/-! ## The guards of a body -/

def atomsThin {Δ : Ctx} (n : Nat) (pub : Nat → Int) : List (Atom Δ) → List Thin
  | [] => []
  | a :: bs => atomThin n pub a ++ atomsThin n pub bs

theorem atomsThin_eq {Δ : Ctx} (n : Nat) (pub : Nat → Int) : ∀ (g : Nat) (bs : List (Atom Δ)), atomsThin n pub bs = (atomsCons n pub g bs).map thinCon
  | _, [] => rfl
  | g, a :: bs => by
    show atomThin n pub a ++ atomsThin n pub bs = (atomCons n pub g a ++ atomsCons n pub (g + 1) bs).map thinCon
    rw [List.map_append, atomThin_eq n pub g, atomsThin_eq n pub (g + 1) bs]

/-- `system`, without zeros. -/
def thinRows (pub : Nat → Int) : Nat → {Δ : Ctx} → {c : Ty} → Tm Δ c → Nat × List Thin
  | n, _, _, .let_ (a := .nat) .free body => thinRows pub (n + 1) body
  | n, _, _, e => (n, atomsThin n pub (leadAtoms e))

/-- **These are the rows of today, packed.** -/
theorem thinRows_eq (pub : Nat → Int) (n : Nat) {Δ : Ctx} {c : Ty} (e : Tm Δ c) : thinRows pub n e = ((system pub n e).1, (system pub n e).2.map thinCon) := by
  fun_induction system pub n e with
  | case1 n Δ c body ih => rw [thinRows]; exact ih
  | case2 n Δ c e h => rw [thinRows, atomsThin_eq n pub 1]; exact h

/-! ## The check on such rows -/

/-- `thinFind`, where the rows of the request have no zeros already. -/
def rowFind (n : Nat) (rs : List Thin) (ls : List ThinLine) (before : Nat) : Src → Except Why Thin
  | .row i => match rs[i]? with
    | some t => .ok t
    | none => .error (.noRow i)
  | .line i => match ls[i]? with
    | some l => if i < before then .ok l.says else .error (.notEarlier i)
    | none => .error (.notEarlier i)
  | .unknown j => if j < n then .ok ([(j, -1)], 0) else .error (.noUnknown j)

def rowFirst (n : Nat) (rs : List Thin) (all : List ThinLine) : Nat → List ThinLine → Option Refused
  | _, [] => none
  | i, l :: ls => match thinWrong n (rowFind n rs all i) l with
    | some w => some (.line i w)
    | none => rowFirst n rs all (i + 1) ls

def rowCheck (n : Nat) (rs : List Thin) (E : ThinDerivation) : Option Refused :=
  match rowFirst n rs E.lines 0 E.lines with
  | some r => some r
  | none => match rowFind n rs E.lines E.lines.length E.last with
    | .error w => some (.last w)
    | .ok r => (thinEnds r).map .last

section
variable {n : Nat} {gs : List Con} {scan : List Int → Option Terms}

theorem rowFind_eq (hs : Scans n scan) (h : ∀ g ∈ gs, g.cs.length = n) (ls : List ThinLine) (b : Nat) (s : Src) : rowFind n (gs.map thinCon) ls b s = thinFind scan n gs ls b s := by
  cases s with
  | line | unknown => rfl
  | row i =>
    dsimp only [rowFind, thinFind]
    rw [List.getElem?_map]
    cases hg : gs[i]? with
    | none => rfl
    | some g =>
      dsimp only [Option.map]
      rw [hs, ite_eq_left (h g (List.mem_of_getElem? hg))]; rfl

theorem rowFirst_eq (hs : Scans n scan) (h : ∀ g ∈ gs, g.cs.length = n) (all : List ThinLine) : ∀ (i : Nat) (ls : List ThinLine), rowFirst n (gs.map thinCon) all i ls = thinFirst scan n gs all i ls
  | _, [] => rfl
  | i, l :: ls => by
    unfold rowFirst thinFirst
    rw [show rowFind n (gs.map thinCon) all i = thinFind scan n gs all i from funext (rowFind_eq hs h all i), rowFirst_eq hs h all (i + 1) ls]
    rfl

theorem rowCheck_eq (hs : Scans n scan) (h : ∀ g ∈ gs, g.cs.length = n) (E : ThinDerivation) : rowCheck n (gs.map thinCon) E = checkWith scan n gs E := by
  unfold rowCheck checkWith
  rw [rowFirst_eq hs h, rowFind_eq hs h]
  rfl
end

/-- Step M150's packed check, on rows without zeros. A line of another width is refused anyway, and today's `check` says why. -/
def checkRowsWith (scan : List Int → Option Terms) (n : Nat) (rs : List Thin) (D : Derivation) (today : Option Refused) : Option Refused :=
  match thinLines scan D.lines with
  | some ls => rowCheck n rs ⟨ls, D.last⟩
  | none => today

theorem checkRowsWith_eq {n : Nat} {gs : List Con} {scan : List Int → Option Terms} (hs : Scans n scan) (h : ∀ g ∈ gs, g.cs.length = n) (D : Derivation) :
    checkRowsWith scan n (gs.map thinCon) D (check n gs D) = check n gs D := by
  unfold checkRowsWith
  split
  · rename_i ls hl
    obtain ⟨rfl, hw⟩ := thinLines_some hs hl
    rw [rowCheck_eq hs h]; exact checkWith_eq hs hw
  · rfl

section
variable {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (D : Derivation)

/-- The guards, for the kernel. -/
noncomputable def checkGuardRows : Option Refused :=
  let s := thinRows (numIx ρ) 0 e
  checkRowsWith (scanFast s.1) s.1 s.2 D (check (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 D)

/-- The guards and the equation of a value. The equation's rows are today's, packed: there are two. -/
noncomputable def checkValueRows : Option Refused :=
  let s := thinRows (numIx ρ) 0 e
  checkRowsWith (scanFast s.1) s.1 (s.2 ++ (valueCons ρ e v).map thinCon) D (check (valueSystem ρ e v).1 (valueSystem ρ e v).2 D)

/-- **It is today's check.** -/
theorem checkGuardRows_eq : checkGuardRows ρ e D = check (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 D := by
  unfold checkGuardRows
  rw [thinRows_eq]
  exact checkRowsWith_eq (scanFast_ok _) system_length D

theorem checkValueRows_eq : checkValueRows ρ e v D = check (valueSystem ρ e v).1 (valueSystem ρ e v).2 D := by
  unfold checkValueRows
  rw [thinRows_eq]
  dsimp only
  rw [← List.map_append]
  exact checkRowsWith_eq (gs := (valueSystem ρ e v).2) (scanFast_ok _) valueSystem_length D
end

/-! ## In a confirmation command -/

section
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
variable {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence)

/-- `Evidence.ok`, where the rows of a derivation are made without zeros. Other evidence is checked as today. -/
noncomputable def okRows : Evidence → Bool
  | .guards D => (checkGuardRows ρ e D).isNone
  | .value D => (checkValueRows ρ e v D).isNone
  | w => w.ok ρ e v

theorem okRows_eq : okRows ρ e v w = w.ok ρ e v := by
  cases w with
  | rule | sum => rfl
  | guards => exact congrArg Option.isNone (checkGuardRows_eq ..)
  | value => exact congrArg Option.isNone (checkValueRows_eq ..)

/-- `confirm` and `confirmAny`, for the kernel. -/
noncomputable def confirmRows : Bool := decide (w.root ∈ tbl.names) && okRows ρ e v w
noncomputable def confirmRowsAny : Bool := decide (w.scope = .noResult) && confirmRows tbl ρ e .bot w

theorem confirmRows_eq : confirmRows tbl ρ e v w = confirm tbl ρ e v w := by unfold confirmRows confirm; rw [okRows_eq]
theorem confirmRowsAny_eq : confirmRowsAny tbl ρ e w = confirmAny tbl ρ e w := by unfold confirmRowsAny confirmAny; rw [confirmRows_eq]

variable {tbl ρ e v w}

/-- So what it accepts is accepted today. -/
theorem confirm_of_rows (h : confirmRows tbl ρ e v w = true) : confirm tbl ρ e v w = true := (confirmRows_eq ..).symm.trans h
theorem confirmAny_of_rows (h : confirmRowsAny tbl ρ e w = true) : confirmAny tbl ρ e w = true := (confirmRowsAny_eq ..).symm.trans h
end

open Lean Meta Elab
open Cleap.Bridge.GraphGen (atomically)
open Cleap.Bridge.M159Confirm (Check runWith packs)

/-- By the check above. The proof says that today's check accepts. -/
def rowsCheck : Check := fun r w => do
  let stmt ← mkEq (← r.at_ ``confirmRows ``confirmRowsAny w) (mkConst ``Bool.true)
  match ← M128Verdict.auxLemma stmt (← mkEqRefl (mkConst ``Bool.true)) with
  | .accepted ok => return .accepted (← mkAppM (if r.point?.isSome then ``confirm_of_rows else ``confirmAny_of_rows) #[ok])
  | v => return v

/-- With step M159's rule: evidence with few zeros is checked as today. -/
def pickedRows : Check := fun r w => if packs w then rowsCheck r w else M19Confirm.checked r w

def rowsCmd : Name := .mkSimple "#m166_confirm"

/-- `#m166_confirm ans [by w] as name`: `#logic_neg_confirm`, where the kernel makes the rows of the guards without their zeros, if at least half of the numbers in the evidence are 0. Experimental (step M166). -/
syntax (name := m166Confirm) "#m166_confirm " term:max (&" by " term:max)? " as " ident : command

@[command_elab m166Confirm]
def elabM166Confirm : Command.CommandElab := fun stx =>
  atomically (runWith rowsCmd pickedRows ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

def alwaysCmd : Name := .mkSimple "#m166_always"

/-- `#m166_always ans [by w] as name`: the same without the rule. Every derivation is checked on rows without zeros, also a dense one. Experimental (step M166). -/
syntax (name := m166Always) "#m166_always " term:max (&" by " term:max)? " as " ident : command

@[command_elab m166Always]
def elabM166Always : Command.CommandElab := fun stx =>
  atomically (runWith alwaysCmd rowsCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

end Cleap.Bridge.M166Guards
