{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27P, blocks from elsewhere. Two blocks share a row of the request exactly if their
-- conditions together have a solution. So each pair is solved once. The answer is a proof
-- either way: a row that two blocks have, or that no row has two.
module CA27P.Apart where

open import Kics.Base
open import Kics.Bag using (to ; from ; sym ; trans ; cong ; subst)
open import CA13H.Language using (Val ; _⇔_)
open import CA13H.Store using (Store ; model ; model-in)
open import CA14C.Paths using (reflect)
open import CA14C.Program using (Bits ; Guards ; Sat ; satisfies)
open import CA15A.Solve using (store ; Member ; store-means)
open import CA15A.Translate using (row ; aged ; row-aged)
open import CA19B.Told using (satisfies-++)
open import CA27P.Merge using (put-if)
open import CA27P.Blocks

private variable
  X : Set

-- No row has two blocks.
At-most-one : List X → Set
At-most-one []           = ⊤
At-most-one (_ ∷ [])     = ⊤
At-most-one (_ ∷ _ ∷ _) = ⊥

Apart : (m : Nat) → List (Block m X) → Set
Apart m bs = (ρ : Bits m) → At-most-one (passing m bs ρ)

-- A row that two blocks have
record Shared (m : Nat) (bs : List (Block m X)) : Set where
  constructor shared-row
  field
    row-of-both : Bits m
    two-blocks  : At-most-one (passing m bs row-of-both) → ⊥
open Shared public

private
  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true b e = refl , e

  true-false : {b : Bool} → b ≡ true → b ≡ false → ⊥
  true-false {true}  p ()
  true-false {false} () q

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

  -- Something is there.
  Some : List X → Set
  Some []      = ⊥
  Some (_ ∷ _) = ⊤

  some-put : (b : Bool) (x : X) (xs : List X) → b ≡ true → Some (put-if b x xs)
  some-put true x xs e = tt

  some-more : (b : Bool) (x : X) (xs : List X) → Some xs → Some (put-if b x xs)
  some-more true  x xs s = tt
  some-more false x xs s = s

  two-there : (x : X) (xs : List X) → Some xs → At-most-one (x ∷ xs) → ⊥
  two-there x (_ ∷ _) s ()

  two-more : (b : Bool) (x : X) (xs : List X) → (At-most-one xs → ⊥) → At-most-one (put-if b x xs) → ⊥
  two-more true  x []       h _ = h tt
  two-more true  x (_ ∷ _)  h ()
  two-more false x xs       h o = h o

module _ (m : Nat) where

  -- A row with both conditions, or none has them
  Common : Guards m → Guards m → Set
  Common gs hs = Σ (Bits m) λ ρ → (satisfies m gs ρ ≡ true) × (satisfies m hs ρ ≡ true)

  common : (gs hs : Guards m) → Common gs hs ⊎ (Common gs hs → ⊥)
  common gs hs = by (store m (gs ++ hs)) λ ρ → store-means m (gs ++ hs) ρ
    where
    split : (ρ : Bits m) → satisfies m (gs ++ hs) ρ ≡ true → (satisfies m gs ρ ≡ true) × (satisfies m hs ρ ≡ true)
    split ρ e = both-true _ _ (trans (sym (satisfies-++ m gs hs ρ)) e)
    joined : (ρ : Bits m) → satisfies m gs ρ ≡ true → satisfies m hs ρ ≡ true → satisfies m (gs ++ hs) ρ ≡ true
    joined ρ p q = trans (satisfies-++ m gs hs ρ) (trans (cong (_&& satisfies m hs ρ) p) q)
    by : (s : Maybe (Store m)) → ((θ : Val m) → Member m s θ ⇔ Sat m (row m θ) (gs ++ hs)) → Common gs hs ⊎ (Common gs hs → ⊥)
    by nothing  h = inr λ (ρ , p , q) → snd (h (aged m ρ)) (to (reflect m (gs ++ hs) (row m (aged m ρ))) (trans (cong (satisfies m (gs ++ hs)) (row-aged m ρ)) (joined ρ p q)))
    by (just σ) h = inl (row m (model m σ) , split _ (from (reflect m (gs ++ hs) (row m (model m σ))) (fst (h (model m σ)) (model-in m σ))))

  -- Does the block share a row with one of the others?
  meets : (gs : Guards m) (bs : List (Block m X)) → (Σ (Bits m) λ ρ → (satisfies m gs ρ ≡ true) × Some (passing m bs ρ)) ⊎ ((ρ : Bits m) → satisfies m gs ρ ≡ true → passing m bs ρ ≡ [])
  meets gs []              = inr λ ρ _ → refl
  meets gs ((hs , x) ∷ bs) = by (common gs hs) (meets gs bs)
    where
    Met : List (Block m X) → Set
    Met cs = (Σ (Bits m) λ ρ → (satisfies m gs ρ ≡ true) × Some (passing m cs ρ)) ⊎ ((ρ : Bits m) → satisfies m gs ρ ≡ true → passing m cs ρ ≡ [])
    by : Common gs hs ⊎ (Common gs hs → ⊥) → Met bs → Met ((hs , x) ∷ bs)
    by (inl (ρ , p , q)) _                 = inl (ρ , p , some-put _ x _ q)
    by (inr n)           (inl (ρ , p , s)) = inl (ρ , p , some-more (satisfies m hs ρ) x _ s)
    by (inr n)           (inr h)           = inr λ ρ p → off ρ p (or-else (satisfies m hs ρ))
      where
      off : (ρ : Bits m) → satisfies m gs ρ ≡ true → (satisfies m hs ρ ≡ true) ⊎ (satisfies m hs ρ ≡ false) → put-if (satisfies m hs ρ) x (passing m bs ρ) ≡ []
      off ρ p (inl q) = ⊥-elim (n (ρ , p , q))
      off ρ p (inr q) = trans (cong (λ b → put-if b x (passing m bs ρ)) q) (h ρ p)

  checked : (bs : List (Block m X)) → Shared m bs ⊎ Apart m bs
  checked []              = inr λ ρ → tt
  checked ((gs , x) ∷ bs) = by (meets gs bs) (checked bs)
    where
    by : (Σ (Bits m) λ ρ → (satisfies m gs ρ ≡ true) × Some (passing m bs ρ)) ⊎ ((ρ : Bits m) → satisfies m gs ρ ≡ true → passing m bs ρ ≡ []) → Shared m bs ⊎ Apart m bs → Shared m ((gs , x) ∷ bs) ⊎ Apart m ((gs , x) ∷ bs)
    by (inl (ρ , p , s)) _       = inl (shared-row ρ (subst (λ b → At-most-one (put-if b x (passing m bs ρ)) → ⊥) (sym p) (two-there x _ s)))
    by (inr h) (inl (shared-row ρ t)) = inl (shared-row ρ (two-more (satisfies m gs ρ) x _ t))
    by (inr h) (inr a)           = inr λ ρ → at ρ (or-else (satisfies m gs ρ))
      where
      at : (ρ : Bits m) → (satisfies m gs ρ ≡ true) ⊎ (satisfies m gs ρ ≡ false) → At-most-one (put-if (satisfies m gs ρ) x (passing m bs ρ))
      at ρ (inl e) = subst (λ b → At-most-one (put-if b x (passing m bs ρ))) (sym e) (subst (λ xs → At-most-one (x ∷ xs)) (sym (h ρ e)) tt)
      at ρ (inr e) = subst (λ b → At-most-one (put-if b x (passing m bs ρ))) (sym e) (a ρ)
