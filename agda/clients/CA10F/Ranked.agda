{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10F, first part: the study's own `ranked` and `rankedLast`, as the shared
-- registry has them, under three observers. The certificates hold at every fuel. The
-- tables are written by hand: status, order and multiplicity, at each fuel up to the
-- one that exhausts.
module CA10F.Ranked where

open import Kics.Base
open import Kics.Bag using (subst; from)
open import Kics.Source
open import Kics.Runtime
open import Kics.Supplies using (within)
open import Kics.Examples
open import Link.Certify
open import Link.Places
open import Link.Translate using (Tr; below; inᵗ)
open import Link.Correct using (closed-correct)
open import Meaning.Demand using (Ty; nat; _⊗_; Val; _yields_; Exp; ∅; _▸_; var; here; sucᵉ; call; ε; _▹_)
open import Link.Read using (Lifted; observe)
open import Search.Certificate
open import Translated using (coinᵗ; upToᵗ; rankedᵗ; rankedLastᵗ)
open import CA10F.Workload using (firstᴸ; secondᴸ; local-links)

------------------------------------------------------------------------
-- The declarations without the other field, and their translations

rank bounded : Nat
rank    = bind x ⇐ coin inn x
bounded = bind x ⇐ coin inn upTo (suc x)

unquoteDecl rankᴸ rankᴱ R-rank = certify local-links (quote rank) rankᴸ rankᴱ R-rank
unquoteDecl boundedᴸ boundedᴱ R-bounded = certify R-rank (quote bounded) boundedᴸ boundedᴱ R-bounded

data Observer : Set where
  whole-pair the-rank the-bounded : Observer

type : Observer → Ty
type whole-pair  = nat ⊗ nat
type the-rank    = nat
type the-bounded = nat

private
  drawn : (s : Supply) → Tr ∅ nat (call coinᴱ ε) (λ _ → coinᴸ (left s)) (below s)
  drawn s = call⁺ s (no-args⁺ (right s)) (coinᵗ (left s))

  above : (s : Supply) → Tr (∅ ▸ nat) nat (call upToᴱ (ε ▹ sucᵉ (var here))) (λ γ → upToᴸ (left s) (sucᴸ (snd γ))) (below s)
  above s = call⁺ s (one-arg⁺ (right s) (suc⁺ (left (right s)) (var⁺ (left (left (right s))) here))) (upToᵗ (left s))

  -- Both programs draw the rank at one place, and ask `upTo` at different ones.
  rank-of-ranked : Translates {∅} {nat} rankᴱ (λ s → firstᴸ (rankedᴸ s))
  rank-of-ranked s = bind⁺ s (drawn (left s)) (var⁺ (right s) here)

  rank-of-last : Translates {∅} {nat} rankᴱ (λ s → secondᴸ (rankedLastᴸ s))
  rank-of-last s = bind⁺ s (drawn (left s)) (var⁺ (right s) here)

  bounded-of-ranked : Translates {∅} {nat} boundedᴱ (λ s → secondᴸ (rankedᴸ s))
  bounded-of-ranked s = bind⁺ s (drawn (left s)) (inᵗ (within (false ∷ true ∷ []) (right s)) (above (left (right (right s)))))

  bounded-of-last : Translates {∅} {nat} boundedᴱ (λ s → firstᴸ (rankedLastᴸ s))
  bounded-of-last s = bind⁺ s (drawn (left s)) (inᵗ (within (false ∷ []) (right s)) (above (left (right s))))

------------------------------------------------------------------------
-- Two programs, three observers

data Order : Set where
  rank-first rank-last : Order

-- What the client looks at. `the-rank` and `the-bounded` never look at the other field.
program : (r : Order) (o : Observer) → Supply → Lifted (type o)
program rank-first whole-pair  = rankedᴸ
program rank-first the-rank    s = firstᴸ (rankedᴸ s)
program rank-first the-bounded s = secondᴸ (rankedᴸ s)
program rank-last  whole-pair  = rankedLastᴸ
program rank-last  the-rank    s = secondᴸ (rankedLastᴸ s)
program rank-last  the-bounded s = firstᴸ (rankedLastᴸ s)

source-of : (r : Order) (o : Observer) → Exp ∅ (type o)
source-of rank-first whole-pair  = rankedᴱ
source-of rank-last  whole-pair  = rankedLastᴱ
source-of r          the-rank    = rankᴱ
source-of r          the-bounded = boundedᴱ

tree : (r : Order) (o : Observer) → Tree (Val (type o))
tree r o = observe (type o) (program r o [])

result : (r : Order) (o : Observer) (fuel : Nat) → Outcome (Val (type o))
result r o fuel = search fuel [] (tree r o)

translated : (r : Order) (o : Observer) → Translates {∅} {type o} (source-of r o) (program r o)
translated rank-first whole-pair  = rankedᵗ
translated rank-first the-rank    = rank-of-ranked
translated rank-first the-bounded = bounded-of-ranked
translated rank-last  whole-pair  = rankedLastᵗ
translated rank-last  the-rank    = rank-of-last
translated rank-last  the-bounded = bounded-of-last

certified : (r : Order) (o : Observer) (fuel : Nat) → Certificate {type o} (source-of r o) (tree r o) fuel (result r o fuel)
certified r o = certificate (tree r o) (closed-correct (program r o) (translated r o []))

------------------------------------------------------------------------
-- Order and fuel, by hand

-- The rank is asked first, so it is the first choice on every path.
_ : result rank-first whole-pair 0 ≡ outcome [] cut
_ = refl
_ : result rank-first whole-pair 1 ≡ outcome [] cut
_ = refl
_ : result rank-first whole-pair 2 ≡ outcome ((0 , 1) ∷ (0 , 0) ∷ (1 , 2) ∷ []) cut
_ = refl
_ : result rank-first whole-pair 3 ≡ outcome ((0 , 1) ∷ (0 , 0) ∷ (1 , 2) ∷ (1 , 1) ∷ (1 , 0) ∷ []) exhausted
_ = refl

-- `upTo (suc x)` chooses before it asks for `x`, so another choice comes first. The
-- cuts at one fuel return other answers, and the bag of the exhausted runs is the same.
_ : result rank-last whole-pair 1 ≡ outcome [] cut
_ = refl
_ : result rank-last whole-pair 2 ≡ outcome ((1 , 0) ∷ (2 , 1) ∷ (0 , 0) ∷ []) cut
_ = refl
_ : result rank-last whole-pair 3 ≡ outcome ((1 , 0) ∷ (2 , 1) ∷ (0 , 0) ∷ (1 , 1) ∷ (0 , 1) ∷ []) exhausted
_ = refl

-- One field alone. The rank needs one choice, whichever field it is.
_ : (r : Order) → result r the-rank 1 ≡ outcome (0 ∷ 1 ∷ []) exhausted
_ = λ { rank-first → refl ; rank-last → refl }
_ : (r : Order) → result r the-rank 0 ≡ outcome [] cut
_ = λ { rank-first → refl ; rank-last → refl }

-- The other field needs as much as the pair does. Alone, it has the order of
-- `rankedLast` in both programs: in `ranked` the pair's observer had changed it.
_ : (r : Order) → result r the-bounded 1 ≡ outcome [] cut
_ = λ { rank-first → refl ; rank-last → refl }
_ : (r : Order) → result r the-bounded 2 ≡ outcome (1 ∷ 2 ∷ 0 ∷ []) cut
_ = λ { rank-first → refl ; rank-last → refl }
_ : (r : Order) → result r the-bounded 3 ≡ outcome (1 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ []) exhausted
_ = λ { rank-first → refl ; rank-last → refl }

------------------------------------------------------------------------
-- Sharing. Two fields that were looked at in two runs don't make pairs: 0 is a rank
-- and 2 is a bounded number, and no run of either program has them together.

apart-in-pairs : (0 ∈ answers (result rank-first the-rank 1)) × (2 ∈ answers (result rank-first the-bounded 3))
apart-in-pairs = inl refl , inr (inl refl)

private
  Other : Nat × Nat → Set
  Other (0 , 2) = ⊥
  Other _       = ⊤

  All : List (Nat × Nat) → Set
  All []       = ⊤
  All (p ∷ ps) = Other p × All ps

  in-all : {v : Nat × Nat} (ps : List (Nat × Nat)) → All ps → v ∈ ps → Other v
  in-all (p ∷ ps) (o , _) (inl e) = subst Other e o
  in-all (p ∷ ps) (_ , a) (inr m) = in-all ps a m

never-together : _yields_ {type whole-pair} rankedᴱ (0 , 2) → ⊥
never-together d = in-all (answers (result rank-first whole-pair 3)) (tt , tt , tt , tt , tt , tt) (from (complete (certified rank-first whole-pair 3) tt) d)
