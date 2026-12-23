{-# OPTIONS --safe --cubical-compatible #-}

-- The controls that doc/REVIEW-CA4A.md asks for beside the correspondences in
-- Translated: what the open rules say of a part of an answer, of several variables
-- and of the order of demands, and a recursion that uses one identity twice.
module Controls where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Supplies using (own; siblings; below-left)
open import Kics.Examples hiding (one)
open import Link.Statement
open import Link.States
open import Link.Follow
open import Link.Read
open import Link.Translate
open import Link.Correct
open import Link.Places
open import Translated
open import Meaning.Demand hiding (join)
open import Meaning.Approximation using (Some)
open import Meaning.Answers using (results; results≅)

------------------------------------------------------------------------
-- A part of an answer. All of `upTo (suc failure)` has no answer. Its outer
-- successor has one, and so the source has one derivation of it.

just-one : ⊤ ≅ tt ∈ (tt ∷ [])
just-one = iso (λ _ → inl refl) (λ _ → tt) (λ _ → refl) λ { (inl e) → cong inl (tt-prop refl e) ; (inr ()) }

outer-demand : Derivation [] (demand nat (upToFailedᴸ []) (sucᵖ ⊥ᵖ)) tt ≅ ⊤
outer-demand = flip≅ (snd (runAll (demand nat (upToFailedᴸ []) (sucᵖ ⊥ᵖ)))) ∘≅ flip≅ just-one

outer-source : Answer upToFailedᴱ [] tt (sucᵖ ⊥ᵖ) ≅ ⊤
outer-source = flip≅ (open-correct (upToFailedᵗ []) [] tt (λ i _ → refl) (λ i ()) (sucᵖ ⊥ᵖ) tt) ∘≅ outer-demand

-- To demand nothing is another thing than to demand an outer constructor.
skipped : Derivation [] (demand nat failᴺ ⊥ᵖ) tt
skipped = refl
not-skipped : (p : Natᵖ) → Some nat p → Derivation [] (demand nat failᴺ p) tt → ⊥
not-skipped ⊥ᵖ       ()
not-skipped zeroᵖ    _ ()
not-skipped (sucᵖ p) _ ()

no-whole : (v : Nat) → upToFailedᴱ yields v → ⊥
no-whole v d = from (results≅ upToFailedᴱ v) d

------------------------------------------------------------------------
-- Addition on two variables, for any two lifted numbers and any decisions of the
-- caller. The two numbers may share choices: the one premise on them is that
-- neither holds an identity below the supply of the call.

+-correct : (s : Supply) (n m : Natᴸ) (δ : Decisions) → Clear (below s) δ → Foreign (∅ ▸ nat ▸ nat) (below s) ((tt , n) , m)
          → (p : Natᵖ) → Some nat p → Derivation δ (demand nat ((s +ᴸ n) m) p) tt ≅ Answer +ᴱ δ ((tt , n) , m) p
+-correct s n m δ clear foreign = open-correct (+ᵗ s) δ ((tt , n) , m) clear foreign

-- One coin in both places, undecided and decided by the caller.
same-coin : Natᴸ
same-coin = coinᴸ (right [])

elsewhere : (i : ID) → below (left []) ∋ i → i ≡ right [] → ⊥
elsewhere i b e = siblings [] (subst (below (left []) ∋_) e b) (own (right []))

same-coin-foreign : Foreign (∅ ▸ nat ▸ nat) (below (left [])) ((tt , same-coin) , same-coin)
same-coin-foreign i (inl (inl ()))              b
same-coin-foreign i (inl (inr (inl e)))         b = elsewhere i b e
same-coin-foreign i (inl (inr (inr (inl ()))))  b
same-coin-foreign i (inl (inr (inr (inr ()))))  b
same-coin-foreign i (inr (inl e))               b = elsewhere i b e
same-coin-foreign i (inr (inr (inl ())))        b
same-coin-foreign i (inr (inr (inr ())))        b

-- `x + x` of that coin, for a caller that has decided nothing, and for one that has
-- decided the coin.
same-coin-sum : (p : Natᵖ) → Some nat p → Derivation [] (demand nat ((left [] +ᴸ same-coin) same-coin) p) tt ≅ Answer +ᴱ [] ((tt , same-coin) , same-coin) p
same-coin-sum = +-correct (left []) same-coin same-coin [] (λ _ _ → refl) same-coin-foreign

decided-sum : (b : Bool) (p : Natᵖ) → Some nat p → let δ = (ident (right []) , b) ∷ [] in
              Derivation δ (demand nat ((left [] +ᴸ same-coin) same-coin) p) tt ≅ Answer +ᴱ δ ((tt , same-coin) , same-coin) p
decided-sum b = +-correct (left []) same-coin same-coin _
  (λ i a → decided-other i (right []) b [] (elsewhere i a)) same-coin-foreign

------------------------------------------------------------------------
-- The two orders of two demands, on independent coins

i j : ID
i = ident (left [])
j = ident (right [])

left-coin right-coin : Natᴸ
left-coin  = coinᴸ (left [])
right-coin = coinᴸ (right [])

left-first right-first : Tree ⊤
left-first  = demand nat left-coin (wholeᴺ 0) >>=ᵀ λ _ → demand nat right-coin (wholeᴺ 1)
right-first = demand nat right-coin (wholeᴺ 1) >>=ᵀ λ _ → demand nat left-coin (wholeᴺ 0)

one-order : Derivation [] left-first tt
one-order = inl (inr refl)
other-order : Derivation [] right-first tt
other-order = inr (inl refl)

-- The final lists hold the decisions as they were made, the latest first.
one-list : final [] left-first one-order ≡ (j , true) ∷ (i , false) ∷ []
one-list = refl
other-list : final [] right-first other-order ≡ (i , false) ∷ (j , true) ∷ []
other-list = refl

lists-differ : final [] left-first one-order ≡ final [] right-first other-order → ⊥
lists-differ e = false≢true (sym (cong latest e))
  where
  latest : Decisions → Bool
  latest []            = false
  latest ((_ , b) ∷ _) = b

-- And every lookup agrees, here and for any two values, parts and states.
lookups-agree : final [] left-first one-order ≈ final [] right-first other-order
lookups-agree = snd (any-order nat nat left-coin right-coin (wholeᴺ 0) (wholeᴺ 1) []) one-order

-- With one coin in both places, 0 for the one and 1 for the other can't be had.
off-diagonal : Derivation [] (demand nat same-coin (wholeᴺ 0) >>=ᵀ λ _ → demand nat same-coin (wholeᴺ 1)) tt → ⊥
off-diagonal (inl ())
off-diagonal (inr ())

------------------------------------------------------------------------
-- A choice made at one step with the identity of the step before. `mutated` is the
-- generated `upTo` with the supply of the recursive call changed to its own.

mutated : Supply → Natᴸ → Natᴸ
mutated s zeroᴸ           = zeroᴸ
mutated s (sucᴸ n)        = choiceᴺ (ident s) (sucᴸ n) (mutated s n)
mutated s (choiceᴺ i l r) = choiceᴺ i (mutated s l) (mutated s r)
mutated s failᴺ           = failᴺ

mutatedTwo : Supply → Natᴸ
mutatedTwo s = mutated (left s) (sucᴸ (sucᴸ zeroᴸ))

-- The second choice goes right where the first one did, and 1 is lost.
_ : fst (runAll (observeNat (mutatedTwo []))) ≡ 2 ∷ 0 ∷ []
_ = refl

one-lost : Agrees upToTwoᴱ mutatedTwo observeNat → ⊥
one-lost f = absent (from (snd (runAll (observeNat (mutatedTwo [])))) (to (f 1) (to (results≅ upToTwoᴱ 1) (inr (inl refl)))))
  where
  absent : 1 ∈ (2 ∷ 0 ∷ []) → ⊥
  absent (inl e)       = subst (λ { (suc (suc _)) → ⊤ ; _ → ⊥ }) e tt
  absent (inr (inl e)) = subst (λ { zero → ⊤ ; (suc _) → ⊥ }) e tt

-- What the rule for recursion refuses: a step apart from all that follows it.
premise-fails : {zeros all : Supply → Region} → Steps (λ s → s) zeros at all → ⊥
premise-fails regions = Steps.fresh regions [] [] (Steps.step-in regions [] [] refl) refl

-- No other use of the rules gets around that, with any regions.
no-translation : (A : Region) → Tr ∅ nat upToTwoᴱ (λ _ → mutatedTwo []) A → ⊥
no-translation A t = one-lost (closed-correct mutatedTwo t)
