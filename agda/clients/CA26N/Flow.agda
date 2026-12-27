{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26N, the pairs one after the other. CA24N's product hands out an outcome, and there even
-- the first pair waits for the whole search. As a stream it waits for no more than its own record.
module CA26N.Flow where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Agreement using (encode ; encoded)
open import CA13A.Stream using (Stream ; yield ; done ; decode)
open import CA13I.Keys using (known)
open import CA20L.Priced
open import CA20L.Product using (pair)
open import CA22J.Flow using (Next ; placed)
open import CA22K.Condition using (trimmed ; walk-ret)
open import CA22K.Tests using (distinct)
open import CA23R.Streams using (Means ; in-turn ; placed-alone ; through ; through-means)
open import CA26N.Building
open import CA26N.Scoped

private variable
  A B : Set

module Flowing {A B : Set} (allowance : Nat) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where
  open Limited-pairs {A} {B} using (module InScope)
  open InScope allowance relevant δ u using (record-for ; serve ; scoped ; scopedC ; side)

  -- The ordinary search below one success
  below : A → Nat → Decisions → Status → Next (A × B) → Stream (A × B)
  below a n ε = through (λ _ _ b p next → yield (a , b) (next p)) n ε u

  at-success : Built B → Nat → Decisions → A → Status → Next (A × B) → Stream (A × B)
  at-success (fits _ r) n ε a p next = shareᴸ (select (λ _ b → a , b) n r) λ o → placed o p next
  at-success full       n ε a        = below a n ε

  flow  : Nat → (rel ε : Decisions) → Built B → Tree A → Status → Next (A × B) → Stream (A × B)
  flowC : Maybe Bool → Nat → (rel ε : Decisions) → Built B → ID → Tree A → Tree A → Status → Next (A × B) → Stream (A × B)
  into  : Bool → Nat → ID → Bool → (rel ε : Decisions) → Built B → Tree A → Status → Next (A × B) → Stream (A × B)
  flow n rel ε r (ret a)         = at-success r n ε a
  flow n rel ε r (choice i t t′) = flowC (decided i ε) n rel ε r i t t′
  flow n rel ε r fail            = λ p next → next p
  flowC (just false) n       rel ε r i t t′ = flow n rel ε r t
  flowC (just true)  n       rel ε r i t t′ = flow n rel ε r t′
  flowC nothing      zero    rel ε r i t t′ = λ p next → next cut
  flowC nothing      (suc n) rel ε r i t t′ = λ p next → shareᴸ (relevant i) λ c → into c n i false rel ε r t p λ q → into c n i true rel ε r t′ q next
  into true  n i b rel ε r t = flow n ((i , b) ∷ rel) ((i , b) ∷ ε) (record-for n ((i , b) ∷ rel)) t
  into false n i b rel ε r t = flow n rel ((i , b) ∷ ε) r t

  private
    below-means : (a : A) (n : Nat) (own ε : Decisions) → Means (below a n ε) (serve full n own ε a)
    below-means a n own ε p next = trans
      (through-means ε (λ _ _ b p next → yield (a , b) (next p)) (λ m o b → values m o (a , b)) (λ { m o b exhausted next → refl ; m o b cut next → refl }) n [] u p next)
      (cong (λ o → placed o p next) (trans (as-search []) (sym (as-search own))))
      where
      as-search : (own : Decisions) → walk (λ m o b → values m o (a , b)) n own ε u ≡ search n ε (u >>=ᵀ λ b → ret (a , b))
      as-search own = trans (walk-ret (a ,_) values n own ε u) (walk-search n own ε (u >>=ᵀ λ b → ret (a , b)))

  -- It is the outcome of the product, whatever the record in scope is.
  flow-means  : (n : Nat) (own rel ε : Decisions) (r : Built B) (t : Tree A) → Means (flow n rel ε r t) (scoped n own rel ε r t)
  flow-meansC : (d : Maybe Bool) (n : Nat) (own rel ε : Decisions) (r : Built B) (i : ID) (t t′ : Tree A) → Means (flowC d n rel ε r i t t′) (scopedC d n own rel ε r i t t′)
  into-means  : (c : Bool) (n : Nat) (i : ID) (b : Bool) (own rel ε : Decisions) (r : Built B) (t : Tree A) → Means (into c n i b rel ε r t) (side c n i b own rel ε r t)
  flow-means n own rel ε (fits _ r) (ret a)   = λ p next → refl
  flow-means n own rel ε full (ret a)         = below-means a n own ε
  flow-means n own rel ε r (choice i t t′)    = flow-meansC (decided i ε) n own rel ε r i t t′
  flow-means n own rel ε r fail               = λ { exhausted next → refl ; cut next → refl }
  flow-meansC (just false) n       own rel ε r i t t′ = flow-means n own rel ε r t
  flow-meansC (just true)  n       own rel ε r i t t′ = flow-means n own rel ε r t′
  flow-meansC nothing      zero    own rel ε r i t t′ = λ { exhausted next → refl ; cut next → refl }
  flow-meansC nothing      (suc n) own rel ε r i t t′ = in-turn (side (relevant i) n i false own rel ε r t) (side (relevant i) n i true own rel ε r t′)
    (into-means (relevant i) n i false own rel ε r t) (into-means (relevant i) n i true own rel ε r t′)
  into-means true  n i b own rel ε r t = flow-means n ((i , b) ∷ own) ((i , b) ∷ rel) ((i , b) ∷ ε) (record-for n ((i , b) ∷ rel)) t
  into-means false n i b own rel ε r t = flow-means n ((i , b) ∷ own) rel ((i , b) ∷ ε) r t

in-flow : {A B : Set} → Nat → Nat → Decisions → Tree A → Tree B → Stream (A × B)
in-flow {A} {B} allowance n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → start (λ i → known i ks) v
  where
  start : (ID → Bool) → Tree B → Stream (A × B)
  start relevant v = Flowing.flow allowance relevant δ v n [] δ (Limited-pairs.InScope.record-for {A} {B} allowance relevant δ v n []) t exhausted done

-- For all trees, allowances, fuel and decisions of the caller: the stream of the ordinary search
module _ {A B : Set} (allowance : Nat) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

  flow-search : in-flow allowance n δ t u ≡ encode (answers (search n δ (pair t u))) (status (search n δ (pair t u)))
  flow-search = trans (Flowing.flow-means allowance (λ i → known i (distinct v)) δ v n [] [] δ (Limited-pairs.InScope.record-for {A} {B} allowance (λ i → known i (distinct v)) δ v n []) t exhausted done)
    (trans (placed-alone (Limited-pairs.in-scope allowance n δ t u)) (cong (λ o → encode (answers o) (status o)) (limited-search allowance t u n δ)))
    where v = trimmed n δ u

  flow-decoded : decode (in-flow allowance n δ t u) ≡ search n δ (pair t u)
  flow-decoded = trans (cong decode flow-search) (encoded (answers (search n δ (pair t u))) (status (search n δ (pair t u))))
