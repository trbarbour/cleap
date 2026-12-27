{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27C, what runs: a private combiner for quick replies of CA19F's client on one
-- query with one fuel, at two solver budgets. A reply carries the proof that it is right for
-- the ordinary search with that fuel. So the type has the fuel, and two replies with
-- different fuels can't be combined.
module CA27C.Use where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime hiding (run)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Client using (Offer; tree; ask-quick)
open import CA19F.ClientRight using (Right; answers-right; told-right)

-- A quick reply about the search of `T` with the fuel `m`
record Reply (T : Tree (Nat × Nat)) (m : Nat) : Set where
  constructor reply
  field
    list       : List (Nat × Nat)
    told       : Told
    list-right : list ≡ answers (search m [] T)
    is-right   : Right told (search m [] T)
open Reply public

-- The first status, or else the second. The second one isn't computed if the first is known.
either : Told → Told → Told
either (it-is s) _ = it-is s
either not-known u = u

module _ {T : Tree (Nat × Nat)} {m : Nat} where

  either-right : (t u : Told) → Right t (search m [] T) → Right u (search m [] T) → Right (either t u) (search m [] T)
  either-right (it-is s) u p q = p
  either-right not-known u p q = q

  -- The list is the first one's. The second one's is the same, so it isn't read.
  combine : Reply T m → Reply T m → Reply T m
  combine (reply xs t p q) b = reply xs (either t (told b)) p (either-right t (told b) q (is-right b))

  -- Two replies never contradict each other.
  no-conflict : (a b : Reply T m) (s u : Status) → told a ≡ it-is s → told b ≡ it-is u → s ≡ u
  no-conflict a b s u e e′ = trans (known-right a s e) (sym (known-right b u e′))
    where
    known-right : (a : Reply T m) (s : Status) → told a ≡ it-is s → s ≡ status (search m [] T)
    known-right (reply _ .(it-is s) _ q) s refl = q

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

  private
    -- The client's result is an argument, so that it is asked once and not for each field.
    kept : {m : Nat} (q : List (Nat × Nat) × Told) → fst q ≡ answers (search m [] (tree o s γ)) → Right (snd q) (search m [] (tree o s γ)) → Reply (tree o s γ) m
    kept (xs , t) p q = reply xs t p q

    both-of : {m : Nat} → Reply (tree o s γ) m → Reply (tree o s γ) m → Reply (tree o s γ) m × (Told × Told)
    both-of a b = combine a b , told a , told b

  asked : (k m : Nat) → Reply (tree o s γ) m
  asked k m = kept (ask-quick k m o s γ) (answers-right k m o s γ) (told-right k m o s γ)

  -- Three ways to spend two budgets. `early` asks with the second budget only if the first
  -- doesn't tell. `single` gives both to one search.
  early : (k l m : Nat) → Reply (tree o s γ) m
  early k l m = combine (asked k m) (asked l m)

  single : (k l m : Nat) → Reply (tree o s γ) m
  single k l m = asked (k + l) m

  -- Both are asked, whatever they say, and each status is kept beside the combined reply.
  both-asked : (k l m : Nat) → Reply (tree o s γ) m × (Told × Told)
  both-asked k l m = both-of (asked k m) (asked l m)
