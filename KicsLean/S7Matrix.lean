import KicsLean.AliasMatrix
import KicsLean.IntervalCloser
theorem CleapLibraryModule.KicsLean.S7Matrix.runtime : True := trivial

/-!
# KicsLean.S7Matrix: the column mismatch and the matrix through the witness stream (step S7)

doc/TASK-S7.md S7.0 (Z1, I1), S7.2 (I2) and S7.4 (I3, I4; general statements in
`KicsLean.Canonize`: `AtomLog.expand_getElem`, `AtomLog.expand_repeat`).

* **Z1, the mismatch.** With M1's map (`x` opened, `y` aliased to `x`), a log with one post on
  `x.0` and one on `y.0` has two raw columns and one canonical column: both references have the
  representative `x.0`. Both posts pass admission through representatives, so the mismatch is
  reachable by an admitted log, and a canonical model of length one meets a raw column list of
  length two.
* **The matrix through the witness stream.** Each case of step S6 (M1 to M7) as a term, run through
  the indexed runner `searchIStages` with the reference schedule (interval closer), indices 0 to 5,
  no stopping. A row (`runv`) shows the witness stream (index, fuel, log length, model), the last
  round's refusals, and the last round's candidates (`some m` for a witnessed one). The terms of M3
  and M6 alias after the post; M6 probes the same guard again under the alias.
-/

namespace KicsLean.S7

open DecisionMap Linear KicsLean.S6

/-! ## Z1: the column mismatch -/

/-- The log of Z1: one post on `x.0`, one on `y.0`. -/
def lg : AtomLog := [(g1, at2 x0), (g2, at2 y0)]

/-- **Z1.** Two raw columns, one canonical column. -/
theorem z1 : lg.cols.length = 2 ∧ (lg.canonize D_M1).cols.length = 1 := by decide

/-- Both posts of Z1 pass admission through representatives. -/
theorem z1_admitted : (at2 x0).refsOK S6ctx D_M1 = true ∧ (at2 y0).refsOK S6ctx D_M1 = true := by
  decide

/-! ## The terms -/

/-- M3: open `x`, post on `x.0`, then alias `x` and `y`. -/
def tM3 : N.L := .guard g0 (.bind [(x, .ctor 1 1)]) (.guard g1 (.atom (at2 x0))
  (.guard (.prog [5]) (.bind [(x, .alias y)]) .zero))
/-- M4: open `x` and alias first, then post on `x.0`. -/
def tM4 : N.L := .guard g0 (.bind [(x, .ctor 1 1), (x, .alias y)]) (.guard g1 (.atom (at2 x0)) .zero)
/-- M6: open both, post on `x.0`, alias `x` and `y`, probe the same guard again. -/
def tM6 : N.L := .guard g0 (.bind [(x, .ctor 1 1), (y, .ctor 1 1)]) (.guard g1 (.atom (at2 x0))
  (.guard (.prog [5]) (.bind [(x, .alias y)]) (.guard g1 (.atom (at2 x0)) .zero)))
/-- Z1 as a term: M1's map, posts on `x.0` and on `y.0`. -/
def tZ : N.L := .guard g0 (.bind [(x, .ctor 1 1), (x, .alias y)])
  (.guard g1 (.atom (at2 x0)) (.guard g2 (.atom (at2 y0)) .zero))

/-- A row of the matrix: the witness stream (index, fuel, log length, model), the last round's
refusals and the last round's candidates (`some m` for a witnessed one). -/
def runv (t : N.L) : List (Nat × Nat × Nat × List Int) × List (ID × RefusalReason) ×
    List (Option (List Int)) :=
  let r := searchIStages S6ctx 5 (refSchedule intervalCloser) false (fun _ _ => t) [0, 1, 2, 3, 4, 5]
    IRounds.start
  (r.witnesses.map (fun w => (w.1, w.2.1, w.2.2.answer.branch.log.length,
      match w.2.2.label with
      | .witnessed m => m
      | .unresolved => [])),
    r.last.refused.map (fun q => (q.key, q.reason)),
    r.last.candidates.map fun c => match c.label with
      | .witnessed m => some m
      | .unresolved => none)

/-! ## I1 and I2: the matrix before and after the switch

I1 was pinned before the switch (S7.0); the rows are kept here as data, and the `#guard`s pin I2,
the rows after it. Each row is `runv` of the case's term.

| Case | Before the switch (I1) | After the switch (I2) |
| --- | --- | --- |
| M1 | no witness; `g1` refused as a dead field | witnessed from index 3, `[0]` |
| M2 | no witness; `g1` refused as a dead field | witnessed from index 3, `[0]` |
| M3 | witnessed from index 4, `[0]` | the same |
| M4 | witnessed from index 3, `[0]` | the same |
| M5 | no witness; `g1` refused as a dead field | the same |
| M6 | witnessed from index 4, `[0, 0]` (the raw column `x.0` and the store's private column `y.0`) | witnessed from index 4, `[0]` (one canonical column, `y.0`) |
| M7 | witnessed at index 5, `[0, 1, 0]` | the same |
| Z1 | no witness; `g2` (on `y.0`) refused as a dead field | witnessed from index 4, `[0, 0]`: two raw columns read from one canonical column |
-/

/-- The rows before the switch (I1), as pinned by S7.0. -/
def beforeSwitch : List (List (Nat × Nat × Nat × List Int) × List (ID × RefusalReason) ×
    List (Option (List Int))) :=
  [([], [(g1, .deadField)], []),
   ([], [(g1, .deadField)], []),
   ([(4, 16, 1, [0]), (5, 32, 1, [0])], [], [some [0]]),
   ([(3, 8, 1, [0]), (4, 16, 1, [0]), (5, 32, 1, [0])], [], [some [0]]),
   ([], [(g1, .deadField)], []),
   ([(4, 16, 1, [0, 0]), (5, 32, 1, [0, 0])], [], [some [0, 0]]),
   ([(5, 32, 2, [0, 1, 0])], [], [some [0, 1, 0]]),
   ([], [(g2, .deadField)], [])]

#guard runv tM1 == ([(3, 8, 1, [0]), (4, 16, 1, [0]), (5, 32, 1, [0])], [], [some [0]])
#guard runv tM2 == ([(3, 8, 1, [0]), (4, 16, 1, [0]), (5, 32, 1, [0])], [], [some [0]])
#guard runv tM3 == ([(4, 16, 1, [0]), (5, 32, 1, [0])], [], [some [0]])
#guard runv tM4 == ([(3, 8, 1, [0]), (4, 16, 1, [0]), (5, 32, 1, [0])], [], [some [0]])
#guard runv tM5 == ([], [(g1, .deadField)], [])
#guard runv tM6 == ([(4, 16, 1, [0]), (5, 32, 1, [0])], [], [some [0]])
#guard runv tM7 == ([(5, 32, 2, [0, 1, 0])], [], [some [0, 1, 0]])
#guard runv tZ == ([(4, 16, 2, [0, 0]), (5, 32, 2, [0, 0])], [], [some [0, 0]])

-- The rows that changed: M1, M2, M6 and Z1.
#guard (([tM1, tM2, tM3, tM4, tM5, tM6, tM7, tZ].map runv).zip beforeSwitch).map
  (fun p => p.1 == p.2) == [false, false, true, true, true, false, true, false]

/-! ## I3 and I4: the raw order and repeated columns (S7.4)

The canonical columns are the representatives of the raw ones, in the order `nubID` gives them,
which need not be the raw order: in `tI3` the raw columns are `[x.0, z, y]` and the canonical
ones `[z, x.0]` (`y`'s representative is `x.0`). The witness is the expansion (`AtomLog.expand`):
the raw vector `[0, 1, 0]`, in the raw order, where the canonical model is `[1, 0]`. The general
statements are `AtomLog.expand_getElem` (I3) and `AtomLog.expand_repeat` (I4). -/

/-- A third number root `z`, beside `x` and `y`. -/
def z : ID := .prog [5]
def g3 : ID := .prog [6]
def ctx3 : TypingCtx := fun p => if p = [0] ∨ p = [1] ∨ p = [5] then some (.data .nat) else none
/-- The atom `i ≥ 1`. -/
def ge1 (i : ID) : LinAtom := ⟨[(i, -1)], 1, .le⟩
/-- The atom `i ≤ 0`. -/
def le0 (i : ID) : LinAtom := ⟨[(i, 1)], 0, .le⟩

/-- I3: `x =:= succ _`, `y =:= x.0`, then `y ≤ 0`, `z ≥ 1`, `x.0 ≤ 0`. -/
def tI3 : N.L := .guard g0 (.bind [(x, .ctor 1 1), (y, .alias x0)])
  (.guard g1 (.atom (le0 y)) (.guard g2 (.atom (ge1 z)) (.guard g3 (.atom (le0 x0)) .zero)))
/-- I4: M1's map, then `x.0 ≥ 1` and `y.0 ≤ 2`: the raw columns `y.0` and `x.0` share the
representative `x.0`. -/
def tI4 : N.L := .guard g0 (.bind [(x, .ctor 1 1), (x, .alias y)])
  (.guard g1 (.atom (ge1 x0)) (.guard g2 (.atom (at2 y0)) .zero))

/-- A witness row with the raw and canonical columns: (index, raw columns, canonical columns,
witnessed vector), and the last round's refusals. -/
def runc (S : TypingCtx) (t : N.L) : List (Nat × List ID × List ID × List Int) ×
    List (ID × RefusalReason) :=
  let r := searchIStages S 5 (refSchedule intervalCloser) false (fun _ _ => t) [0, 1, 2, 3, 4, 5]
    IRounds.start
  (r.witnesses.map (fun w => (w.1, w.2.2.answer.branch.log.cols, w.2.2.answer.branch.clog.cols,
      match w.2.2.label with
      | .witnessed m => m
      | .unresolved => [])),
    r.last.refused.map (fun q => (q.key, q.reason)))

-- I3. Canonical columns `[z, x.0]` against raw `[x.0, z, y]`; the witness `[0, 1, 0]` is in
-- the raw order (`x.0 = 0`, `z = 1`, `y = 0`).
#guard runc ctx3 tI3 == ([(5, [x0, z, y], [z, x0], [0, 1, 0])], [])

/-- **I3, by the column map**: raw column `k` reads canonical column `colMap[k]`. -/
theorem i3_colMap :
    AtomLog.colMap [(y, .alias x0), (x, .ctor 1 1)] [(g3, le0 x0), (g2, ge1 z), (g1, le0 y)] =
      [1, 0, 1] ∧
    AtomLog.expand [(y, .alias x0), (x, .ctor 1 1)] [(g3, le0 x0), (g2, ge1 z), (g1, le0 y)]
      [1, 0] = [0, 1, 0] := by decide

-- I4. Two raw columns, one canonical column; both raw entries equal (`1`).
#guard runc S6ctx tI4 ==
  ([(4, [y0, x0], [x0], [1, 1]), (5, [y0, x0], [x0], [1, 1])], [])

end KicsLean.S7
