{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19F, closed cases. The answers were written by hand. The counts of nodes and
-- constraints are Agda's own, recorded here.
module CA19F.Controls where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Link.Places using (Curried; apply)
open import Link.Read using (Envᴸ)
open import Meaning.Demand hiding (join)
open import Search.Certificate using (Certificate)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (tied; changeᴸ; changeᴱ) renaming (tree to tree-of)
open import CA11H.Linked using (source-of; certified)
open import CA15E.Prune
open import CA15E.Sound using (nodes)
open import CA18B.Syntax using (at; up; _⊕_; same-term)
import CA18B.Payment as Payment
open import CA19F.Program
open import CA19F.Client
open import CA19F.Right hiding (answers-right; told-right; outcome-right)
open import CA19F.ClientRight using (answers-right; told-right; outcome-right)
open import CA19F.Queries

private variable
  Δ : Ctx

------------------------------------------------------------------------
-- 1. Which queries get a package

Handed : {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} → Offer e f → Set
Handed (checked _)  = ⊤
Handed (ordinary _) = ⊥

the : {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) → Handed o → Package e f
the (checked p)  _ = p
the (ordinary _) ()

handed : Handed change-offer × Handed fee-offer × Handed bundle-offer × Handed weighed-offer × Handed wider-offer × Handed unpaid-offer
handed = tt , tt , tt , tt , tt , tt

not-handed : (area-offer ≡ ordinary "a number is not a sum of variables and units")
           × (drawn-offer ≡ ordinary "the target is a number that the query draws")
           × (free-offer ≡ ordinary "no test is at the end")
           × (redrawn-offer ≡ ordinary "a number is not a sum of variables and units")
           × (forgiving-offer ≡ ordinary "the test is not of a subtraction")
not-handed = refl , refl , refl , refl , refl

-- What was read, for the query with a draw that depends on another
bundle-read : Package.program (the bundle-offer tt) ≡
  draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there here)))
  (draw upToᴱ upToᴸ (εˢ ▹ˢ at here)
  (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there here)))
  (test ((at (there (there here)) ⊕ up (at (there here) ⊕ at (there here))) ⊕ (at here ⊕ (at here ⊕ at here)))
        (at (there (there here)) ⊕ at (there here)) (at here))))
bundle-read = refl

------------------------------------------------------------------------
-- 2. The same query and two numbers of coins, asked with its package. `x` at most 2, `y` at
-- most `x`, `z` at most 2, and `x + 2y + 1 + 3z` is paid.

module Bundle (b t c : Nat) where
  given : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
  given = ((tt , numᴸ b) , numᴸ t) , numᴸ c

  quickly : Nat → List (Nat × Nat) × Told
  quickly m = ask-quick 99 m bundle-offer [] given
  wholly : Nat → Outcome (Nat × Nat)
  wholly m = ask 99 m bundle-offer [] given
  reference-nodes : Nat → Nat
  reference-nodes m = nodes m [] (tree bundle-offer [] given)

work : Route → Nat → Nat × Nat
work (hints-for n P) m = visits (report-at 99 m n P) , looked (report-at 99 m n P)
work plain           m = 0 , 0

pays-seven : (Bundle.quickly 2 7 2 6 ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
           × (work (route bundle-offer [] (Bundle.given 2 7 2)) 6 ≡ (61 , 53)) × (Bundle.reference-nodes 2 7 2 6 ≡ 133)
pays-seven = refl , refl , refl

-- Thirteen is the most. Fourteen is refuted before any draw.
pays-thirteen : Bundle.quickly 2 13 2 6 ≡ ((4 , 2) ∷ [] , it-is exhausted)
pays-thirteen = refl

too-much : (Bundle.quickly 2 14 2 6 ≡ ([] , it-is exhausted)) × (fst (work (route bundle-offer [] (Bundle.given 2 14 2)) 6) ≡ 0) × (Bundle.reference-nodes 2 14 2 6 ≡ 116)
too-much = refl , refl , refl

-- Cut: the quick way says that it doesn't know, and the whole one finds the reference's status.
cut-first : (Bundle.quickly 2 14 2 3 ≡ ([] , not-known)) × (Bundle.wholly 2 14 2 3 ≡ outcome [] cut)
cut-first = refl , refl

-- `y` is `x + 1 + 2(x + 1)`, and `x + y` is paid. With one more unit there is no way.
weighed-pays : (ask-quick 99 4 weighed-offer [] ((tt , numᴸ 4) , numᴸ 11) ≡ ((2 , 9) ∷ [] , it-is exhausted))
             × (fst (ask-quick 99 4 weighed-offer [] ((tt , numᴸ 4) , numᴸ 12)) ≡ [])
weighed-pays = refl , refl

------------------------------------------------------------------------
-- 3. The landed query. The offer has CA18B's guard, the solver gets its keys in its order,
-- and the report is the same. The outcome has the certificate for the generated term.

module _ (t b c : Nat) where
  coins : Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
  coins = ((tt , numᴸ t) , numᴸ b) , numᴸ c

  offered-certified : (k m : Nat) → Certificate {nat ⊗ nat} (source-of tied t b c) (tree-of tied t b c) m (ask k m change-offer (left []) coins)
  offered-certified k m = subst (Certificate {nat ⊗ nat} (source-of tied t b c) (tree-of tied t b c) m) (sym (outcome-right k m change-offer (left []) coins)) (certified tied t b c m)

point-of : Route → Maybe (Nat × Point)
point-of (hints-for n P) = just (n , P)
point-of plain           = nothing

same-guard : (t b c : Nat) → at-test (Package.program (the change-offer tt)) (left []) (coins t b c)
                           ≡ point (at (there here) ⊕ (at here ⊕ at here)) (right (right (left []))) (Payment.numbers t b c) (pairᴸ (Payment.ones b) (Payment.twos c))
same-guard t b c = refl

landed-point : Point
landed-point = at-test (Package.program (the change-offer tt)) (left []) (coins 4 4 2)

same-keys : keys-of landed-point ≡ Payment.keys-of 4 2
same-keys = refl

same-report : report-at 99 6 4 landed-point ≡ Payment.pruned 4 4 2 99 6
same-report = refl

------------------------------------------------------------------------
-- 4. A wider context. An unused parameter and an unused draw move every reference by one or
-- more. The answers are those of `change`.

wider-pays : (u : Nat) → List (Nat × Nat) × Told
wider-pays u = ask-quick 99 6 wider-offer [] ((((tt , numᴸ 4) , numᴸ u) , numᴸ 4) , numᴸ 2)

wider-same : (wider-pays 0 ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted)) × (fst (wider-pays 3) ≡ fst (wider-pays 0))
wider-same = refl , refl

-- The unused draw costs the quick status: its keys count as open, though the tree doesn't
-- have them. The whole outcome is right all the same.
unused-open : (wider-pays 3 ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , not-known))
            × (ask 99 6 wider-offer [] ((((tt , numᴸ 4) , numᴸ 3) , numᴸ 4) , numᴸ 2) ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted)
unused-open = refl , refl

------------------------------------------------------------------------
-- 5. A tree that hides its target. `unpaid` never pays, so its tree fits both targets, for
-- every supply and all arguments. Only the source term tells them apart.

unpaid-program : Program (∅ ▸ nat ▸ nat)
unpaid-program = Package.program (the unpaid-offer tt)

right-target wrong-target : Var (∅ ▸ nat ▸ nat) nat
right-target = there here
wrong-target = here

target-read : Package.owed (the unpaid-offer tt) ≡ right-target
target-read = refl

both-fit : (s : Supply) (γ : Envᴸ (∅ ▸ nat ▸ nat))
         → (apply _ (unpaidᴸ s) γ ≡ run unpaid-program right-target s γ) × (apply _ (unpaidᴸ s) γ ≡ run unpaid-program wrong-target s γ)
both-fit s γ = refl , refl

private
  true-isn't-false : true ≡ false → ⊥
  true-isn't-false ()

one-term : unpaidᴱ ≡ exp unpaid-program wrong-target → ⊥
one-term e = true-isn't-false (cong (same-term unpaidᴱ) e)

------------------------------------------------------------------------
-- 6. The ordinary search: a query without a package, and one with a target that is a
-- choice when it is asked.

area-pays : ask 99 5 area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3) ≡ outcome ((2 , 2) ∷ []) exhausted
area-pays = refl

either-of : Natᴸ
either-of = choiceᴺ (true ∷ []) (numᴸ 9) (numᴸ 8)

open-target : (route change-offer (left []) (((tt , either-of) , numᴸ 4) , numᴸ 2) ≡ plain)
            × (ask 99 9 change-offer (left []) (((tt , either-of) , numᴸ 4) , numᴸ 2) ≡ outcome ((4 , 2) ∷ []) exhausted)
open-target = refl , refl
