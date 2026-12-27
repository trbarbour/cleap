{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27B: which numbers let one path ask for all their open keys, and the guard of
-- CA18B, whose path then asks for the open keys of its whole sum. The test itself never
-- stops the reading, because the generated subtraction reads on when too much is paid.
module CA27B.Numbers where

open import Kics.Base
open import Kics.Bag using (cong; subst)
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Kics.Examples using (upToᴸ)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat)
open import Search.Programs using (numᴸ)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA15E.Prune using (erase)
open import CA15E.Sound using (Each)
open import CA18B.Hints
open import CA18B.Justified using (Known-key; known-second)
open import CA20F.Support using (read; read-at)
open import CA27B.Path

private variable
  Γ : Ctx
  A : Set

------------------------------------------------------------------------
-- 1. Numbers

-- The path of `e` ends in a value, and what lies on the other sides has no open key.
Along  : Decisions → Assignment → Natᴸ → Set
AlongC : Bool → Decisions → Assignment → Natᴸ → Natᴸ → Set
Along δ e zeroᴸ           = ⊤
Along δ e (sucᴸ a)        = Along δ e a
Along δ e (choiceᴺ i l r) = AlongC (e i) δ e l r
Along δ e failᴺ           = ⊥
AlongC false δ e l r = Along δ e l × ((i : ID) → Known-key (keysᴺ r) i → Shut δ i)
AlongC true  δ e l r = Along δ e r × ((i : ID) → Known-key (keysᴺ l) i → Shut δ i)

numeral-keyless : (n : Nat) (i : ID) → Known-key (keysᴺ (numᴸ n)) i → ⊥
numeral-keyless zero    i (() , _)
numeral-keyless (suc n) i k = numeral-keyless n i k

numeral-along : (δ : Decisions) (e : Assignment) (n : Nat) → Along δ e (numᴸ n)
numeral-along δ e zero    = tt
numeral-along δ e (suc n) = numeral-along δ e n

-- The longest way through `upTo n` refuses every value but the last. The other side of
-- each choice is a numeral. The names of the keys don't matter.
upTo-along : (δ : Decisions) (e : Assignment) (n : Nat) (s : Supply) → ((i : ID) → Known-key (keysᴺ (upToᴸ s (numᴸ n))) i → e i ≡ true) → Along δ e (upToᴸ s (numᴸ n))
upTo-along δ e zero    s h = tt
upTo-along δ e (suc n) s h = subst (λ b → AlongC b δ e _ _) (sym′ (h s (inl tt , refl)))
  (upTo-along δ e n (left (right s)) (λ i k → h i (below i k)) , λ i k → ⊥-elim (numeral-keyless n i k))
  where
  sym′ : {a b : Bool} → a ≡ b → b ≡ a
  sym′ refl = refl
  rest = keysᴺ (upToᴸ (left (right s)) (numᴸ n))
  below : (i : ID) → Known-key rest i → Known-key (keysᴺ (upToᴸ s (numᴸ (suc n)))) i
  below i k = let x , p = known-second (keysᴺ (numᴸ n)) rest i k in inr x , p

------------------------------------------------------------------------
-- 2. The path that goes on wherever nothing is decided

right-if-open : Maybe Bool → Bool
right-if-open nothing  = true
right-if-open (just b) = b

go-on : Decisions → Assignment
go-on δ i = right-if-open (decided i δ)

go-on-agrees : (δ : Decisions) → Agrees δ (go-on δ)
go-on-agrees δ i b d = cong right-if-open d

-- No key of the number was decided for a value. Then the path goes to its end.
Unstopped : Decisions → Natᴸ → Set
Unstopped δ a = (i : ID) → Known-key (keysᴺ a) i → decided i δ ≡ just false → ⊥

upTo-goes-on : (δ : Decisions) (n : Nat) (s : Supply) → Unstopped δ (upToᴸ s (numᴸ n)) → Along δ (go-on δ) (upToᴸ s (numᴸ n))
upTo-goes-on δ n s h = upTo-along δ (go-on δ) n s λ i k → on (decided i δ) (h i k)
  where
  on : (d : Maybe Bool) → (d ≡ just false → ⊥) → right-if-open d ≡ true
  on nothing      n = refl
  on (just true)  n = refl
  on (just false) n = ⊥-elim (n refl)

------------------------------------------------------------------------
-- 3. The guard

Along-item : Decisions → Assignment → Envᴸ Γ → Item Γ → Set
Along-item δ e γ unit   = ⊤
Along-item δ e γ (at x) = Along δ e (valueᴸ x γ)

module _ (δ : Decisions) (e : Assignment) (γ : Envᴸ Γ) (ks : List ID) (T : Tree A) where

  private
    rest : Left → List (Item Γ) → Tree A
    rest o us = erase (items-tree γ ks T o us)
    here-on : Left → Natᴸ → List (Item Γ) → Tree A
    here-on o a us = erase (number-tree γ ks T o a us)

    -- What the path asks for behind a number, it asks for.
    behind : (a : Natᴸ) → Along δ e a → (us : List (Item Γ)) (i : ID) → ((o : Left) → Asks e (rest o us) i) → (o : Left) → Asks e (here-on o a us) i
    behind zeroᴸ           c us i h o = h o
    behind (sucᴸ a)        c us i h o = behind a c us i h (less-one o)
    behind (choiceᴺ j l r) c us i h o = inr (by (e j) c)
      where
      by : (b : Bool) → AlongC b δ e l r → AsksC b e (here-on o l us) (here-on o r us) i
      by false (c , _) = behind l c us i h o
      by true  (c , _) = behind r c us i h o

    -- It asks for the number's own open keys.
    its-own : (a : Natᴸ) → Along δ e a → (us : List (Item Γ)) (i : ID) → Known-key (keysᴺ a) i → Open δ i → (o : Left) → Asks e (here-on o a us) i
    its-own zeroᴸ           c us i (() , _) n o
    its-own (sucᴸ a)        c us i k n o = its-own a c us i k n (less-one o)
    its-own (choiceᴺ j l r) c us i (inl _ , p) n o = inl p
    its-own (choiceᴺ j l r) c us i (inr x , p) n o = inr (by (e j) c (in-either (keysᴺ l) (x , p)))
      where
      in-either : (js : List ID) {ls : List ID} → Known-key (js ++ ls) i → Known-key js i ⊎ Known-key ls i
      in-either []       k           = inr k
      in-either (_ ∷ js) (inl _ , p) = inl (inl tt , p)
      in-either (_ ∷ js) (inr x , p) = later (in-either js (x , p))
        where
        later : Known-key js i ⊎ _ → Known-key (_ ∷ js) i ⊎ _
        later (inl (x , p)) = inl (inr x , p)
        later (inr k)       = inr k
      by : (b : Bool) → AlongC b δ e l r → Known-key (keysᴺ l) i ⊎ Known-key (keysᴺ r) i → AsksC b e (here-on o l us) (here-on o r us) i
      by false (c , s) (inl k) = its-own l c us i k n o
      by false (c , s) (inr k) = ⊥-elim (s i k n)
      by true  (c , s) (inl k) = ⊥-elim (s i k n)
      by true  (c , s) (inr k) = its-own r c us i k n o

  -- One path asks for every open key of the sum, whatever is left to pay.
  sum-asked : (us : List (Item Γ)) → Each (Along-item δ e γ) us → (o : Left) → Asks-all e δ (rest o us) (read γ us)
  sum-asked []          _       o i (() , _) n
  sum-asked (unit ∷ us) (_ , h) o i k n = sum-asked us h (less-one o) i k n
  sum-asked (at x ∷ us) (c , h) o i k n = by (count γ x us) k
    where
    v = valueᴸ x γ
    later : Known-key (read γ us) i → Asks e (here-on o v us) i
    later k = behind v c us i (λ o → sum-asked us h o i k n) o
    split : (js : List ID) → ((k : Known-key js i) → Asks e (here-on o v us) i) → Known-key (js ++ read γ us) i → Asks e (here-on o v us) i
    split []       f k           = later k
    split (_ ∷ js) f (inl _ , p) = f (inl tt , p)
    split (_ ∷ js) f (inr y , p) = split js (λ { (y , p) → f (inr y , p) }) (y , p)
    by : (c : Nat) → Known-key (read-at γ c (keysᴺ v) (read γ us)) i → Asks e (here-on o v us) i
    by zero    k = split (keysᴺ v) (λ k → its-own v c us i k n o) k
    by (suc _) k = later k
