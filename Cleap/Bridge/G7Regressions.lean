import Cleap.Bridge.G5Query
import Cleap.Bridge.Binder

/-!
# Cleap.Bridge.G7Regressions: the private extension's three conditions, permanently (step G7.5)

doc/TASK-G7.md G7.5, H4, I4, T1–T3; Fable's ruling on the G7 plan. The extension rule of step G5
(`Cleap.Bridge.Graph.graphCovers_of_readers_ext`) takes the extension relation `PubExt`, whose three
premises are stated apart (H4): **agreement** on the public footprint (`agree`), **monotonicity of
earlier observations** (`earlier`), **admissibility at the end** (`dom`).

* **T1** (moved here from `Cleap/Bridge/G5Query.lean`, unchanged): the witness cannot be chosen
  before the answer (`not_witnessFirst`), and the extension that changes the public root is refused
  (`t3_refused`). They keep their names, in `Cleap.Bridge.G5Query`.
* **I4** is `Cleap.Bridge.Graph.PubExt.earlier_of_agree` (step G5, kept under its name, Fable's
  ruling): with only public earlier readers, agreement gives monotonicity. The generators use it and
  do not merge the premises (`realises_priv`); `i4_le` instantiates it on G5's example.
* **T2**: an extension that keeps the public input and changes a private number an earlier reader
  observed: agreement and admissibility hold, monotonicity alone fails. The earlier reader is the
  whole environment of G5's example (`envN`: `x` on `[0]`, `y` on `[1]`), whose context includes the
  private number; so I4 does not apply there (its premise `EnvReads` of the interface fails), which is
  what a second private unknown needs (REPORT-G5 F2).
* **T3**: an unfinished public input (an observation cut at fuel 0) refined to a numeral by the
  extension: monotonicity and admissibility hold (environment refinement allows it), agreement alone
  fails.
-/

open Cleap.Tests (N)
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives Le Env)
open Cleap.Bridge.Graph (Dom iface PubExt EnvReads)
open Cleap.Bridge.PairEnvKit (HoleScalar upd base)
open Cleap.Bridge.G5Query

/-! ## T1: moved from `Cleap/Bridge/G5Query.lean`, unchanged -/

namespace Cleap.Bridge.G5Query

/-- **T2.** Refuted at `x = 2`: E1's order cannot be swapped. -/
theorem not_witnessFirst : ¬ WitnessFirst 2 := fun ⟨σ, _, _, h⟩ =>
  t1_none σ ⟨candRep_of_lateRep (h _ graph_2), candRep_of_lateRep (h _ graph_3)⟩

/-- **T3, the real premise refuses the mutant's extension**: `σ₁` does not agree with `σ₂` on the
public root. -/
theorem t3_refused : ¬ PubExt (iface [0]) (Dom le.ctx (iface [0])) pubN 0 σ₂ 0 σ₁ := fun h => by
  have e := h.agree (.prog [0]) (List.mem_singleton_self _)
  exact absurd e (by decide)

end Cleap.Bridge.G5Query

namespace Cleap.Bridge.G7Regressions

/-! ## I4: agreement gives monotonicity, with only public earlier readers -/

/-- **I4 on G5's example**: the public environment reads only the interface, so agreement gives
the earlier observations (`PubExt.earlier_of_agree`). -/
theorem i4_le {n₀ n : Nat} {σ₀ σ : Valuation} (h : (iface [0]).Agree σ₀ σ) :
    Env.Le (pubN n₀ σ₀) (pubN n σ) :=
  Cleap.Bridge.Graph.PubExt.earlier_of_agree pubN_reads h

/-! ## T2: monotonicity alone refuses -/

/-- A valuation with `x` on `[0]` and `y` on `[1]`, canonical. -/
def σxy (x y : Nat) : Valuation :=
  Valuation.ofRoots (upd (upd (base le.ctx) [0] (HoleScalar.gr (α := Cleap.Std.N.L) (nN x))) [1]
    (HoleScalar.gr (α := Cleap.Std.N.L) (nN y)))

theorem σxy_dom (x y : Nat) : Dom le.ctx (iface [0]) (σxy x y) :=
  ⟨Cleap.Bridge.PairEnvKit.ok_ofRoots (Cleap.Bridge.PairEnvKit.rootsTyped_upd
      (Cleap.Bridge.PairEnvKit.rootsTyped_upd (Cleap.Bridge.PairEnvKit.rootsTyped_base _) (by decide)
        (HoleScalar.gr_matches _)) (by decide) (HoleScalar.gr_matches _)),
    Cleap.Bridge.Graph.canonOn_ofRoots _ _⟩

theorem envN_σxy (n x y : Nat) : envN n (σxy x y) = .cons (Val.ofNat y) (.cons (Val.ofNat x) .nil) := by
  show Env.cons (Cleap.Bridge.PairEnv.valOf (σxy x y) _)
    (Env.cons (Cleap.Bridge.PairEnv.valOf (σxy x y) _) .nil) = _
  rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := Cleap.Std.N.L) (u := nN y) rfl,
    Cleap.Bridge.PairEnvKit.valOf_hole (α := Cleap.Std.N.L) (u := nN x) rfl,
    Cleap.Bridge.PairRoute.enc_ofVal, Cleap.Bridge.PairRoute.enc_ofVal]

/-- **T2**: from `x = 2, y = 1` to `x = 2, y = 3`, with the earlier reader `envN` (it observed
`y`): the public input is kept (agreement), the end is in the domain (admissibility), but the
private number the earlier reader observed changed: monotonicity alone fails, so `PubExt` refuses. -/
theorem t2 : (iface [0]).Agree (σxy 2 1) (σxy 2 3) ∧ Dom le.ctx (iface [0]) (σxy 2 3) ∧
    ¬ Env.Le (envN 0 (σxy 2 1)) (envN 0 (σxy 2 3)) ∧
    ¬ PubExt (iface [0]) (Dom le.ctx (iface [0])) envN 0 (σxy 2 1) 0 (σxy 2 3) := by
  have hag : (iface [0]).Agree (σxy 2 1) (σxy 2 3) := Cleap.Bridge.Graph.ofRoots_congr (by
    intro q hq
    rw [List.mem_singleton.mp hq]
    rfl)
  have hle : ¬ Env.Le (envN 0 (σxy 2 1)) (envN 0 (σxy 2 3)) := by
    intro h
    have e := h .nat .here
    rw [envN_σxy, envN_σxy] at e
    exact absurd (Cleap.Bridge.Graph.Val.ofNat_injective ((Total.ofNat 1).le_eq e)) (by decide)
  exact ⟨hag, σxy_dom 2 3, hle, fun h => hle h.earlier⟩

/-! ## T3: agreement alone refuses -/

/-- An earlier reader whose observation is cut at fuel 0 (unfinished: `⊥`), and reads `x` after. -/
def pubCut : Nat → Valuation → Env [.nat] := fun n σ => if n = 0 then .cons .bot .nil else pubN n σ

/-- **T3**: from `x = 2` observed unfinished (fuel 0) to `x = 3` at fuel 1: the unfinished
observation is refined to a numeral (monotonicity holds), the end is in the domain (admissibility),
but the public input changed: agreement alone fails, so `PubExt` refuses. -/
theorem t3 : Env.Le (pubCut 0 (σxy 2 0)) (pubCut 1 (σxy 3 0)) ∧ Dom le.ctx (iface [0]) (σxy 3 0) ∧
    ¬ (iface [0]).Agree (σxy 2 0) (σxy 3 0) ∧
    ¬ PubExt (iface [0]) (Dom le.ctx (iface [0])) pubCut 0 (σxy 2 0) 1 (σxy 3 0) := by
  have hle : Env.Le (pubCut 0 (σxy 2 0)) (pubCut 1 (σxy 3 0)) := by
    show Env.Le (Env.cons .bot .nil) (Env.cons _ .nil)
    exact Cleap.Source.Env.Le.cons .bot (fun _ x => by cases x)
  have hag : ¬ (iface [0]).Agree (σxy 2 0) (σxy 3 0) := fun h => by
    have e := h (.prog [0]) (List.mem_singleton_self _)
    unfold σxy at e
    rw [Cleap.Bridge.Graph.ofRoots_prog, Cleap.Bridge.Graph.ofRoots_prog] at e
    exact absurd e (by decide)
  exact ⟨hle, σxy_dom 3 0, hag, fun h => hag h.agree⟩

end Cleap.Bridge.G7Regressions

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G5Query.not_witnessFirst' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.not_witnessFirst
/--
info: 'Cleap.Bridge.G5Query.t3_refused' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Query.t3_refused
/--
info: 'Cleap.Bridge.G7Regressions.t2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G7Regressions.t2 -- pin
/--
info: 'Cleap.Bridge.G7Regressions.t3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G7Regressions.t3 -- pin
/--
info: 'Cleap.Bridge.G7Regressions.i4_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G7Regressions.i4_le -- pin
