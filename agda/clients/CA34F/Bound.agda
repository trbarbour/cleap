{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F, the inequality for sets of tuples. U and V are parts of P, and P has the sum of any three of
-- its tuples. T has some tuple o, and with it each o + u + u₀ that is also o + v + v₀, for u and u₀ in U and
-- v and v₀ in V. Then |U| times |V| is at most |P| times |T|.
--
-- The pairs (u , v) are sorted by the sum u + r + v, which is in P, for some fixed r in U. Two pairs with
-- the same sum have u + u₀ = v + v₀, so o + u + u₀ is in T, and it tells u. The sum then tells v. So no more
-- than |T| pairs have the same sum. Nothing has to be chosen: the first pair of a list serves as (u₀ , v₀).
module CA34F.Bound where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Val ; _⇔_)
open import CA15C.Finite using (Once ; size ; val-discrete)
open import CA34F.Third
open import CA34F.Fibres

-- T goes along with what the differences in U and in V have in common.
Follows : (j : Nat) → (Val j → Set) → (Val j → Set) → (Val j → Set) → Set
Follows j U V T = (o u u₀ v v₀ : Val j) → T o → U u → U u₀ → V v → V v₀ → sum j o v v₀ ≡ sum j o u u₀ → T (sum j o u u₀)

Listed : {j : Nat} → (Val j → Set) → List (Val j) → Set
Listed {j} P xs = Once xs × ((v : Val j) → v ∈ xs ⇔ P v)

module _ {j : Nat} {P U V T : Val j → Set} (ps us vs ts : List (Val j)) (hp : Listed P ps) (hu : Listed U us) (hv : Listed V vs) (ht : Listed T ts)
         (closed : Closed j P) (u-in : (v : Val j) → U v → P v) (v-in : (v : Val j) → V v → P v) (follows : Follows j U V T) (o : Val j) (o-in : T o) where

  private
    both : {u u′ v v′ : Val j} → u ≡ u′ → v ≡ v′ → _≡_ {A = Val j × Val j} (u , v) (u′ , v′)
    both refl refl = refl

    module From (r : Val j) (r-in : U r) where

      to : Val j × Val j → Val j
      to (u , v) = sum j u r v

      all : List (Val j × Val j)
      all = pairs us vs

      in-U : (x : Val j × Val j) → x ∈ all → U (fst x)
      in-U x m = fst (snd hu (fst x)) (fst (pairs-from us vs x m))

      in-V : (x : Val j × Val j) → x ∈ all → V (snd x)
      in-V x m = fst (snd hv (snd x)) (snd (pairs-from us vs x m))

      few : (p : Val j) → size (at-place (val-discrete j) to p all) ≤ size ts
      few p = by (at-place (val-discrete j) to p all) (there (val-discrete j) to p all) (there-apart (val-discrete j) to p all (pairs-apart us vs (apart us (fst hu)) (apart vs (fst hv))))
        where
        by : (xs : List (Val j × Val j)) → ((x : Val j × Val j) → x ∈ xs → (x ∈ all) × (to x ≡ p)) → Apart xs → size xs ≤ size ts
        by []                 _ _ = tt
        by xs@((u₀ , v₀) ∷ _) h a = into (val-discrete j) (λ x → sum j o (fst x) u₀) xs ts a in-T tells
          where
          second : (x : Val j × Val j) → x ∈ xs → sum j (fst x) r p ≡ snd x
          second (u , v) m = trans (cong (sum j u r) (sym (snd (h (u , v) m)))) (back j u r v)
          in-T : (x : Val j × Val j) → x ∈ xs → sum j o (fst x) u₀ ∈ ts
          in-T x@(u , v) m = snd (snd ht _) (follows o u u₀ v v₀ o-in (in-U x (fst (h x m))) (in-U (u₀ , v₀) (fst (h (u₀ , v₀) (inl refl))))
                                                     (in-V x (fst (h x m))) (in-V (u₀ , v₀) (fst (h (u₀ , v₀) (inl refl)))) same)
            where
            same : sum j o v v₀ ≡ sum j o u u₀
            same = trans (two (sym (second x m)) (sym (second (u₀ , v₀) (inl refl)))) (alike j o u u₀ r p)
              where
              two : {a a′ b b′ : Val j} → a ≡ a′ → b ≡ b′ → sum j o a b ≡ sum j o a′ b′
              two refl refl = refl
          tells : (x y : Val j × Val j) → x ∈ xs → y ∈ xs → sum j o (fst x) u₀ ≡ sum j o (fst y) u₀ → x ≡ y
          tells x y m n e = both first (trans (sym (second x m)) (trans (cong (λ u → sum j u r p) first) (second y n)))
            where
            first : fst x ≡ fst y
            first = trans (sym (middle j o (fst x) u₀)) (trans (cong (λ w → sum j o w u₀) e) (middle j o (fst y) u₀))

      bound : size us * size vs ≤ size ps * size ts
      bound = subst (_≤ size ps * size ts) (pairs-size us vs)
        (at-most-each (val-discrete j) to (size ts) ps all (λ x m → snd (snd hp (to x)) (closed (fst x) r (snd x) (u-in (fst x) (in-U x m)) (u-in r r-in) (v-in (snd x) (in-V x m)))) λ p _ → few p)

  product-bound : size us * size vs ≤ size ps * size ts
  product-bound = by us refl
    where
    by : (xs : List (Val j)) → us ≡ xs → size us * size vs ≤ size ps * size ts
    by []      e = subst (λ xs → size xs * size vs ≤ size ps * size ts) (sym e) tt
    by (r ∷ _) e = From.bound r (fst (snd hu r) (subst (r ∈_) (sym e) (inl refl)))
