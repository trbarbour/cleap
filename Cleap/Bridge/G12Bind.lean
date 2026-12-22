import Cleap.Bridge.G12Read
import KicsLean.Sorts
library_module bridge

/-!
# Cleap.Bridge.G12Bind: one description of a query's private bindings (step G12.3)

doc/TASK-G12.md Y5. A query's private bindings are described **once**, as data (`List Binding`), read
off the lifted program `q.L` before the source term is reduced: for each binding the name it has in
the source (its origin), its class (free, deterministic, choice, undefined, or other), and for a
choice the tree of its binary decisions with the root reserved for each (`Shape`).

The two routes of the graph read the bindings in their own ways, with their own proofs. What they share
is `Realises S ks t`: the open term `t` begins with bindings of the described kinds, on the described
roots, typed so by the query's typing context `S`. Each kind says what the binding **means**, not how a
route recognised it:

* `free p`: the unknown, held at the root `p`;
* `det`: a deterministic term (`DetT`), which reserves nothing;
* `undef s`: every alternative of `s` fails, so the binding derives only `⊥` (`BindKind.Reads.undef`,
  the premise of `sread_undef`);
* `choice s`: a choice with the tree `s`;
* `other`: nothing is claimed.

`Cleap.Bridge.G12Agree` proves `Realises` from the joint route's telescope and states what the two graphs
have in common; `#logic_graph_bindings q` emits the description and its proof for one query.
-/

namespace Cleap.Bridge.Bindings

open Cleap.Source
open KicsLean (TypingCtx Site)
open Cleap.Bridge.DetBind (DetT)
open Cleap.Bridge.GraphRead (Undef)

/-- **The tree of a choice** (Y5): a deterministic alternative, one that fails, or a binary decision on
the root `root`. -/
inductive Shape where
  | det
  | failed
  | node (root : List Nat) (left right : Shape)
  /-- An alternative the description does not read (a call, a guard): nothing is claimed of it. -/
  | other
  deriving DecidableEq, Repr, Inhabited

/-- Whether every alternative fails (Y2). -/
def Shape.fails : Shape → Bool
  | .det | .other => false
  | .failed => true
  | .node _ l r => l.fails && r.fails

/-- The roots reserved for the tree, one for each binary decision, on every path. -/
def Shape.roots : Shape → List (List Nat)
  | .node p l r => p :: (l.roots ++ r.roots)
  | _ => []

/-- **A binding's class** (Y5). -/
inductive BindKind where
  | free (root : List Nat)
  | det
  | undef (tree : Shape)
  | choice (tree : Shape)
  | other
  deriving DecidableEq, Repr, Inhabited

/-- The class of a choice with the tree `s`: undefined when every alternative fails. -/
def BindKind.ofShape (s : Shape) : BindKind := if s.fails then .undef s else .choice s

/-- The roots a binding reserves. -/
def BindKind.roots : BindKind → List (List Nat)
  | .free p => [p]
  | .undef s | .choice s => s.roots
  | _ => []

/-- **A private binding of a query**: its name in the source, and its class. -/
structure Binding where
  origin : String
  kind : BindKind
  deriving DecidableEq, Repr, Inhabited

/-- The kinds of a description, in binding order. -/
def kinds (bs : List Binding) : List BindKind := bs.map Binding.kind

/-- The roots a description reserves, in binding order. -/
def roots : List BindKind → List (List Nat)
  | [] => []
  | k :: ks => k.roots ++ roots ks

/-- What a tree says of a term. -/
def Shape.Reads (S : TypingCtx) {Γ : Ctx} {a : Ty} : Shape → Tm Γ a → Prop
  | .det, e => ∃ f, DetT e f
  | .failed, e => ∀ ρ, Undef ρ e
  | .node p l r, e => ∃ ea eb, e = .choice ea eb ∧ S p = some .branch ∧ l.Reads S ea ∧ r.Reads S eb
  | .other, _ => True

/-- What a class says of a binding's term. -/
def BindKind.Reads (S : TypingCtx) {Γ : Ctx} {a : Ty} : BindKind → Tm Γ a → Prop
  | .free p, e => e = .free ∧ ∃ c, S p = some (.data c)
  | .det, e => ∃ f, DetT e f
  | .undef s, e => s.fails = true ∧ s.Reads S e
  | .choice s, e => s.fails = false ∧ s.Reads S e
  | .other, _ => True

/-- **A term begins with the described bindings** (Y5), outermost first. -/
def Realises (S : TypingCtx) : List BindKind → {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | [], _, _, _ => True
  | k :: ks, Γ, a, t => ∃ (b : Ty) (e : Tm Γ b) (t' : Tm (b :: Γ) a),
      t = .let_ e t' ∧ k.Reads S e ∧ Realises S ks t'

/-- **A tree all of whose alternatives fail derives only the undefined value.** -/
theorem Shape.Reads.undef {S : TypingCtx} {Γ : Ctx} {a : Ty} : {s : Shape} → {e : Tm Γ a} →
    s.fails = true → s.Reads S e → ∀ ρ, Undef ρ e
  | .det, _, h, _, _ | .other, _, h, _, _ => by cases h
  | .failed, _, _, h, ρ => h ρ
  | .node _ l r, _, h, ⟨_, _, he, _, hl, hr⟩, ρ => by
    subst he
    have h' : l.fails = true ∧ r.fails = true := Bool.and_eq_true_iff.mp h
    exact Cleap.Bridge.GraphRead.undef_choice (hl.undef h'.1 ρ) (hr.undef h'.2 ρ)

/-- **An undefined binding of the description is read by `sread_undef`**: the readable graph's rule
applies to it, whatever route described it. -/
theorem BindKind.Reads.undef {S : TypingCtx} {Γ : Ctx} {a : Ty} {s : Shape} {e : Tm Γ a}
    (h : (BindKind.undef s).Reads S e) (ρ : Env Γ) : Undef ρ e :=
  Shape.Reads.undef h.1 h.2 ρ

/-- A choice of the description has the class its tree gives. -/
theorem BindKind.reads_ofShape {S : TypingCtx} {Γ : Ctx} {a : Ty} {s : Shape} {e : Tm Γ a}
    (h : s.Reads S e) : (BindKind.ofShape s).Reads S e := by
  unfold BindKind.ofShape
  cases hs : s.fails with
  | true => exact ⟨hs, h⟩
  | false => exact ⟨hs, h⟩

end Cleap.Bridge.Bindings
