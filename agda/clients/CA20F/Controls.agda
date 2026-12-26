{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F, closed cases. The answers were written by hand. The counts of keys, nodes
-- and constraints are Agda's own, recorded here.
module CA20F.Controls where

open import Kics.Base
open import Kics.Bag using (trans; sym; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Examples using (upToᴱ; upToᴸ)
open import Link.Places using (apply)
open import Link.Read using (Envᴸ)
open import Meaning.Demand hiding (join)
open import Search.Programs using (numᴸ)
open import CA15E.Prune hiding (finish)
open import CA18B.Hints using (size; key; items; bits)
open import CA18B.Syntax using (at; _⊕_)
open import CA18B.Justified using (Known-key)
open import CA19F.Package using (Package; Offer; checked; ordinary; Route; hints-for; plain; route; tree; report-at)
open import CA19F.Program
open import CA19F.Queries using (wider; widerᴱ; widerᴸ; wider-offer; weighed-offer; weighed-inᴱ; weighed-inᴸ; area-offer; drawn-offer; free-offer)
open import CA19F.Controls using (the)
open import CA20F.Support
open import CA20F.Enough using (Tells)
open import CA20F.Judge
open import CA20F.Use
open import CA20F.Queries

------------------------------------------------------------------------
-- 1. The three queries, and both equations of their packages. `wider` draws `w` for
-- nothing. `carried` draws it for the answer. In `weighed-in` the second draw is computed
-- from the first, and repeats its keys.

wider-program carried-program : Program (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
wider-program   = Package.program (the wider-offer tt)
carried-program = Package.program (the carried-offer tt)

weighed-program : Program (∅ ▸ nat ▸ nat)
weighed-program = Package.program (the weighed-offer tt)

carried-read : carried-program ≡
  draw upToᴱ upToᴸ (εˢ ▹ˢ at (there here))
  (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there (there here))))
  (draw upToᴱ upToᴸ (εˢ ▹ˢ at (there (there here)))
  (test (at (there (there here)) ⊕ (at here ⊕ at here)) (at (there (there here))) (at (there here)))))
carried-read = refl

-- The target of each, and the source term
terms : (widerᴱ ≡ exp wider-program (there (there (there here)))) × (carriedᴱ ≡ exp carried-program (there (there (there here))))
      × (weighed-inᴱ ≡ exp weighed-program here)
terms = refl , refl , refl

-- The lifted program, for every supply and all lifted arguments
trees : ((s : Supply) (γ : Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)) → (apply _ (widerᴸ s) γ ≡ run wider-program (there (there (there here))) s γ)
                                                        × (apply _ (carriedᴸ s) γ ≡ run carried-program (there (there (there here))) s γ))
      × ((s : Supply) (γ : Envᴸ (∅ ▸ nat ▸ nat)) → apply _ (weighed-inᴸ s) γ ≡ run weighed-program here s γ)
trees = (λ s γ → refl , refl) , λ s γ → refl

------------------------------------------------------------------------
-- 2. The keys: how many there are, and how many are read to find them

four : (t u b c : Nat) → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
four t u b c = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c
two : (b t : Nat) → Envᴸ (∅ ▸ nat ▸ nat)
two b t = (tt , numᴸ b) , numᴸ t

record Counted : Set where
  constructor counted
  field
    sum-read sum-keys draws-read draws-keys : Nat

counts : Point → Counted
counts P = counted (size (read (Point.numbers P) (items (Point.sum P)))) (size (support P)) (size (keysᴱ (Point.scope P) (Point.numbers P))) (size (keys-of P))

wider-at carried-at : (t u b c : Nat) → Point
wider-at   t u b c = at-test wider-program [] (four t u b c)
carried-at t u b c = at-test carried-program [] (four t u b c)
weighed-at : (b t : Nat) → Point
weighed-at b t = at-test weighed-program [] (two b t)

-- The sum doesn't read `w`, and it reads `y` once though it comes twice.
wider-keys : counts (wider-at 4 3 4 2) ≡ counted 6 6 9 9
wider-keys = refl

-- Four keys, met twenty-eight times
weighed-keys : counts (weighed-at 4 11) ≡ counted 28 4 28 4
weighed-keys = refl

------------------------------------------------------------------------
-- 3. The same nodes, constraints and answers as with the keys of all draws

work : {n : Nat} → Report n (Nat × Nat) → Nat × Nat
work R = visits R , looked R

wider-work : (work (report-on 99 6 4 (wider-at 4 3 4 2)) ≡ (30 , 32)) × (work (report-at 99 6 4 (wider-at 4 3 4 2)) ≡ (30 , 32))
wider-work = refl , refl

-- Behind the guard of `carried` the search opens `w`. With all keys the solver is told of
-- each of its choices, for nothing.
carried-work : (work (report-on 99 6 2 (carried-at 2 3 2 1)) ≡ (23 , 14)) × (work (report-at 99 6 2 (carried-at 2 3 2 1)) ≡ (23 , 26))
carried-work = refl , refl

------------------------------------------------------------------------
-- 4. The status by each kind of evidence. For `wider` fuel 6 is all that the reference
-- uses. Counting `w` asks for 9.

wider-asked : Evidence → List (Nat × Nat) × Verdict
wider-asked v = ask-quick 99 6 v wider-offer [] (four 4 3 4 2)

wider-says : (wider-asked none      ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , unknown no-evidence))
           × (wider-asked all-draws ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , unknown too-little-fuel))
           × (wider-asked the-sum's ≡ ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ [] , it-is exhausted))
wider-says = refl , refl , refl

-- Settled, it is the reference's with each.
wider-settled : (v : Evidence) → ask 99 6 v wider-offer [] (four 4 3 4 2) ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted
wider-settled none      = refl
wider-settled all-draws = refl
wider-settled the-sum's = refl

weighed-says : (ask-quick 99 4 all-draws weighed-offer [] (two 4 11) ≡ ((2 , 9) ∷ [] , it-is exhausted))
             × (ask-quick 99 4 the-sum's weighed-offer [] (two 4 11) ≡ ((2 , 9) ∷ [] , it-is exhausted))
weighed-says = refl , refl

-- A price that counts a repeated key each time that it is met is right, and useless.
each-time : judge (just (read (Point.numbers (weighed-at 4 11)) (items (Point.sum (weighed-at 4 11))))) (report-on 99 4 11 (weighed-at 4 11)) ≡ unknown too-little-fuel
each-time = refl

------------------------------------------------------------------------
-- 5. "A bit that the sum doesn't use costs nothing." As a rule for the whole search it is
-- wrong. `carried` pays 2 with 2, and then opens `w`. The three keys of the sum have
-- fuel, and the reference is cut all the same.

unused-is-free : Nat → Point → Bool
unused-is-free m P = at-most (size (support P)) m

not-free : (unused-is-free 3 (carried-at 2 3 2 1) ≡ true) × (search 3 [] (tree carried-offer [] (four 2 3 2 1)) ≡ outcome ((2 , 3) ∷ []) cut)
not-free = refl , refl

-- The walk itself finds that, so the user is told, with any evidence.
carried-cut : (v : Evidence) → ask-quick 99 3 v carried-offer [] (four 2 3 2 1) ≡ ((2 , 3) ∷ [] , it-is cut)
carried-cut none      = refl
carried-cut all-draws = refl
carried-cut the-sum's = refl

-- Where a subtree is skipped the rule is right, and CA20F.Behind says why: the reference
-- doesn't get to `w` there. Nine can't be paid.
carried-skipped : (ask-quick 99 2 all-draws carried-offer [] (four 9 3 2 0) ≡ ([] , unknown too-little-fuel))
                × (ask-quick 99 2 the-sum's carried-offer [] (four 9 3 2 0) ≡ ([] , it-is exhausted))
                × (search 2 [] (tree carried-offer [] (four 9 3 2 0)) ≡ outcome [] exhausted)
carried-skipped = refl , refl , refl

------------------------------------------------------------------------
-- 6. Without a key that the sum does use. The answers stay, since they need nothing of the
-- keys. A constraint is lost, the search visits more, and the status is wrong.

but-first : List ID → List ID
but-first []       = []
but-first (_ ∷ ks) = ks

short : Point → List ID
short P = but-first (support P)

-- Eight is paid by all coins, and every bit is forced.
less-pruned : (found (report-with 99 6 (short (wider-at 8 0 4 2)) 8 (wider-at 8 0 4 2)) ≡ (4 , 2) ∷ [])
            × ((visits (report-with 99 6 (short (wider-at 8 0 4 2)) 8 (wider-at 8 0 4 2)) ≡ 9) × (visits (report-on 99 6 8 (wider-at 8 0 4 2)) ≡ 6))
less-pruned = refl , refl , refl

-- Nine is refuted at once. With fuel for five of the six keys the reference is cut.
wrong-status : (judge (just (short (wider-at 9 0 4 2))) (report-on 99 5 9 (wider-at 9 0 4 2)) ≡ it-is exhausted)
             × (judge (just (support (wider-at 9 0 4 2))) (report-on 99 5 9 (wider-at 9 0 4 2)) ≡ unknown too-little-fuel)
             × (search 5 [] (tree wider-offer [] (four 9 0 4 2)) ≡ outcome [] cut)
wrong-status = refl , refl , refl

-- One key of a repeated number is as bad.
wrong-repeated : (judge (just (short (weighed-at 4 1))) (report-on 99 3 1 (weighed-at 4 1)) ≡ it-is exhausted)
               × (search 3 [] (tree weighed-offer [] (two 4 1)) ≡ outcome [] cut)
wrong-repeated = refl , refl

------------------------------------------------------------------------
-- 7. The ordinary search, and the reasons. No key is asked for, and the status is known.

reasons : (area-offer ≡ ordinary "a number is not a sum of variables and units")
        × (drawn-offer ≡ ordinary "the target is a number that the query draws")
        × (free-offer ≡ ordinary "no test is at the end")
reasons = refl , refl , refl

ordinary-known : (v : Evidence) → ask-quick 99 5 v area-offer [] (((tt , numᴸ 4) , numᴸ 2) , numᴸ 3) ≡ ((2 , 2) ∷ [] , it-is exhausted)
ordinary-known v = refl

-- A sum without a key: nothing is announced, and there is nothing to skip.
no-keys : (support (wider-at 1 0 0 0) ≡ []) × (ask-quick 99 0 none wider-offer [] (four 1 0 0 0) ≡ ([] , it-is exhausted))
no-keys = refl , refl
