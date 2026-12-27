{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B, closed cases, each computed by Agda: a chain at the fuel where it ends and
-- one below, a decision for a value, and the two ways to break the argument.
module CA27B.Controls where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; _⊗_; Exp)
open import Search.Programs using (numᴸ)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
open import CA18B.Hints using (size)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
import CA19F.Package as Draws
open import CA19F.Program using (keys-of)
open import CA19F.Queries using (change-offer; wider-offer; bundle-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; too-little-fuel)
open import CA20F.Support using (support)
open import CA20F.Use using (all-draws; the-sum's)
import CA20F.Use as Short
open import CA22L.Cost using (price)
open import CA25A.Queries using (shown-offer)

------------------------------------------------------------------------
-- How a case is read

three : Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat)
three a b c = ((tt , numᴸ a) , numᴸ b) , numᴸ c

four : Nat → Nat → Nat → Nat → Envᴸ (∅ ▸ nat ▸ nat ▸ nat ▸ nat)
four a b c d = three a b c , numᴸ d

prices : Decisions → Route → Nat × Nat
prices δ (hints-for _ P) = price (keys-of P) δ , price (support P) δ
prices δ plain           = 0 , 0

module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (k m : Nat) (o : Offer e f) (γ : Envᴸ Δ) where

  -- The status of the ordinary search, the two prices, and what is told: by CA19F, and by
  -- the shorter list with the evidence of all draws and with the sum's
  seen : Status × (Nat × Nat) × (Told × Verdict × Verdict)
  seen = status (search m [] (tree o [] γ)) , prices [] (route o [] γ) ,
    (snd (Draws.ask-quick k m o [] γ) , snd (Short.ask-quick k m all-draws o [] γ) , snd (Short.ask-quick k m the-sum's o [] γ))

all-know none-know only-the-sum's : Told × Verdict × Verdict
all-know       = told-is exhausted , it-is exhausted , it-is exhausted
none-know      = not-known , unknown too-little-fuel , unknown too-little-fuel
only-the-sum's = not-known , unknown too-little-fuel , it-is exhausted

------------------------------------------------------------------------
-- 1. Chains. `change` pays `x + (y + y)`, with `x` up to 2 and `y` up to 1: three keys.

at-the-price : seen 9 3 change-offer (three 4 2 1) ≡ (exhausted , (3 , 3) , all-know)
at-the-price = refl

below-the-price : seen 9 2 change-offer (three 4 2 1) ≡ (cut , (3 , 3) , none-know)
below-the-price = refl

-- No way pays 9. Everything is refuted early, and still the longest way has three keys.
unpayable : (seen 9 3 change-offer (three 9 2 1) ≡ (exhausted , (3 , 3) , all-know)) × (seen 9 2 change-offer (three 9 2 1) ≡ (cut , (3 , 3) , none-know))
unpayable = refl , refl

-- An unused draw between them has one key more, which no path asks for.
unused : seen 9 3 wider-offer (four 4 1 2 1) ≡ (exhausted , (4 , 3) , only-the-sum's)
unused = refl

------------------------------------------------------------------------
-- 2. A decision for a value. The key behind it is open and no path asks for it. So a
-- search that ends needn't have paid for it.

x₀ x₁ : ID
x₀ = false ∷ false ∷ []
x₁ = false ∷ true ∷ false ∷ false ∷ []

stopped : (status (search 1 ((x₀ , false) ∷ []) (tree change-offer [] (three 4 2 1))) ≡ exhausted) × (prices ((x₀ , false) ∷ []) (route change-offer [] (three 4 2 1)) ≡ (2 , 2))
stopped = refl , refl

-- After the other decision the path goes on, and fuel for one key is too little.
went-on : (status (search 1 ((x₀ , true) ∷ []) (tree change-offer [] (three 4 2 1))) ≡ cut) × (status (search 2 ((x₀ , true) ∷ []) (tree change-offer [] (three 4 2 1))) ≡ exhausted)
        × (prices ((x₀ , true) ∷ []) (route change-offer [] (three 4 2 1)) ≡ (2 , 2))
went-on = refl , refl , refl

------------------------------------------------------------------------
-- 3. A draw that depends on another one. `y` is up to `x`. With `x = 2` it has two keys
-- after one of `x`, and with `x = 1` the first of these after two of `x`. That makes four
-- keys, and no path asks for more than three. The search ends, and nobody knows it.

branching : seen 9 3 bundle-offer (three 2 0 0) ≡ (exhausted , (4 , 4) , none-know)
branching = refl

-- With `x` up to 1 one path has all keys, and everybody knows.
branching-less : seen 9 2 bundle-offer (three 1 0 0) ≡ (exhausted , (2 , 2) , all-know)
branching-less = refl

------------------------------------------------------------------------
-- 4. A draw behind the test. Only the pair reads `w`, and only after a payment. No way pays
-- 1, so no path asks for its key. The sum's keys aren't concerned.

behind-the-test : seen 9 2 shown-offer (three 1 1 2) ≡ (exhausted , (3 , 2) , only-the-sum's)
behind-the-test = refl
