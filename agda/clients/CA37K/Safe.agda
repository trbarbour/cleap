{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37K: the limits are safe, whatever is remembered. No choice of earlier blocks takes off more than what they hold (CA32D's `most-fits`), so it
-- doesn't matter where a choice comes from, or for which ledger it was made.
module CA37K.Safe where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import Kics.Bag using (Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (# ; _⊕_ ; arrange ; Means ; tested ; +-mono ; +-comm ; _≤ᵇ_ ; choose ; difference-least ; difference-covers ; ≤-cancel ; +-zero ; smaller-greatest)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Exact using (listing-as) renaming (module General to Members)
open import CA29D.Forest using (Family ; at ; module Sums)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Orders using (at-each ; at-in-order ; at-everyone ; name ; name-position ; singles-in-order)
open import CA30E.Plan using (Plan ; _⊹_ ; in-order ; position ; parts)
open import CA30R.Ledger
open import CA31D.Right using () renaming (module Tight to Two-tight)
open import CA31D.Two using (Near ; near ; possible ; discount-of)
open import CA32D.Many using (Choice ; kept ; gain ; lows ; overlaps ; with-many ; most-shared ; many-limits)
open import CA32D.Right using (module Upper ; discount-within)
open import CA32P.Right using (module Finish)
open import CA37K.Recall

private variable
  m n : Nat
  Y : Set

-- What holds for the noted choice and for the new one holds for the one that is used.
either : (P : Taken → Set) (old new : Taken) → P old → P new → P (better old new)
either P old new p q = by (worth new ≤ᵇ worth old)
  where
  by : (b : Bool) → P (choose b old new)
  by true  = p
  by false = q

private
  no-more : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  no-more a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  room : (a b c : Nat) → a + b ≤ c → a ≤ (c - b)
  room a b c l = ≤-cancel b a (c - b) (≤-trans (b + a) c (b + (c - b)) (subst (_≤ c) (+-comm a b) l) (difference-covers c b (c - b) (≤-refl (c - b))))

  -- `with-many` has a test before the gain is worked out.
  gain-within : (t : Ledger n) (as : List (Near n)) (best : Nat) → gain (possible t) as ≤ with-many t as best
  gain-within t as best with lows as ≤ᵇ best | tested (lows as) best
  ... | true  | l = ≤-trans (gain (possible t) as) (lows as) best (less (lows as) (overlaps (possible t) as)) l
    where
    less : (a b : Nat) → (a - b) ≤ a
    less a       zero    = ≤-refl a
    less zero    (suc b) = tt
    less (suc a) (suc b) = ≤-trans (a - b) a (suc a) (less a b) (one-less a)
      where
      one-less : (a : Nat) → a ≤ suc a
      one-less zero    = tt
      one-less (suc a) = one-less a
  ... | false | _ = second best (gain (possible t) as)
    where
    second : (a b : Nat) → b ≤ larger a b
    second a b = by (a ≤ᵇ b) (tested a b)
      where
      weaker : (b a : Nat) → suc b ≤ a → b ≤ a
      weaker zero    a       _ = tt
      weaker (suc b) zero    ()
      weaker (suc b) (suc a) p = weaker b a p
      by : (d : Bool) → Means a b d → b ≤ choose d b a
      by true  p = ≤-refl b
      by false p = weaker b a p

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where

  open Members d Shows listed meet meet-exact number number-right using (Some ; some-at ; union ; shared ; one-step ; no-members)
  open Sums meet number using (singles)
  open Two-tight d Shows listed meet meet-exact number number-right using (Sound)
  open Upper d Shows listed meet meet-exact number number-right using (most-fits ; many-enclosed)
  open Finish d Shows listed meet meet-exact number number-right using (Inside)

  module _ {n : Nat} (xs : Family X n) (which : Choice n) (t : Ledger n) (s : Sound xs t) where
    private
      N = each number xs

      members : {m : Nat} → Family (Var n) m → Family X m
      members = each (at xs)

      common : {m : Nat} → Family (Var n) m → Var n → Nat
      common ps x = size (fst (shared (members ps) (at xs x)))

    ------------------------------------------------------------------
    -- One block

    -- For any marks at all
    marks-fit : (bs : List Bool) (ps : Family (Var n) m) (x : Var n) → worth (valued t (near t ps x) bs) ≤ common ps x
    marks-fit bs ps x = ≤-trans (gain (possible t) (kept bs as)) (most-shared constant t ps x) (common ps x) (gain-within t (kept bs as) (discount-of t as)) (most-fits xs t s ps x constant)
      where
      as = near t ps x
      constant : Choice n
      constant _ _ = bs

    used-fits : (old : Note n) (ps : Family (Var n) m) (x : Var n) → larger (discount-of t (near t ps x)) (worth (used which t old (near t ps x))) ≤ common ps x
    used-fits old ps x = no-more (discount-of t as) (worth (used which t old as)) (common ps x)
      (≤-trans (discount-of t as) (most-shared which t ps x) (common ps x) (discount-within which t ps x) (most-fits xs t s ps x which))
      (either (λ c → worth c ≤ common ps x) (valued t as (again old old as)) (valued t as (which (possible t) as)) (marks-fit (again old old as) ps x) (marks-fit (which (possible t) as) ps x))
      where as = near t ps x

    ------------------------------------------------------------------
    -- All blocks, as in CA32D.Right, where the parts of this proof are private

    private
      next-member : (ps : Family (Var n) m) (x : Var n) (us : List A) → Listing d (Some {suc m} (members ps , at xs x)) us → (e : Nat) →
                    size us + (e + common ps x) ≡ (size (fst (union (members ps))) + e) + number (at xs x)
      next-member ps x us U e = trans (arrange (size us ∷ e ∷ common ps x ∷ []) (# 0 ⊕ (# 1 ⊕ # 2)) (# 1 ⊕ (# 0 ⊕ # 2)) refl)
          (trans (cong (e +_) (one-step (members ps) (at xs x) us U)) (arrange (size (fst (union (members ps))) ∷ e ∷ number (at xs x) ∷ []) (# 1 ⊕ (# 0 ⊕ # 2)) ((# 0 ⊕ # 1) ⊕ # 2) refl))

    -- The union and what is taken off are no more than all blocks one by one.
    along-fits : (whole : Memory n) (ps : Family (Var n) m) (M : Family (Var n × Note n) m) (us : List A) → Listing d (Some (members ps)) us →
                 size us + saved (along which t whole ps M) ≤ singles (members ps)
    along-fits {m = zero}  whole _        _       us U = subst (λ k → k + 0 ≤ 0) (sym (no-members us U)) tt
    along-fits {m = suc m} whole (ps , x) (M , r) us U =
      ≤-trans (size us + (E + B)) (size us + (E + K)) (singles (members ps) + number (at xs x))
        (+-mono (size us) (size us) (E + B) (E + K) (≤-refl (size us)) (+-mono E E B K (≤-refl E) (used-fits (for-one whole x r) ps x)))
        (subst (_≤ singles (members ps) + number (at xs x)) (sym (next-member ps x us U E))
          (+-mono (size V + E) (singles (members ps)) (number (at xs x)) (number (at xs x)) (along-fits whole ps M V (snd (union (members ps)))) (≤-refl (number (at xs x)))))
      where
      E = saved (along which t whole ps M)
      B = larger (discount-of t (near t ps x)) (worth (used which t (for-one whole x r) (near t ps x)))
      K = common ps x
      V = fst (union (members ps))

    private
      same-family : {k : Nat} (xs ys : Family Y k) → ((i : Var k) → at xs i ≡ at ys i) → xs ≡ ys
      same-family {k = zero}  _        _        h = refl
      same-family {k = suc k} (xs , x) (ys , y) h = joined (same-family xs ys (λ i → h (inr i))) (h (inl tt))
        where
        joined : {xs ys : Family _ k} {x y : _} → xs ≡ ys → x ≡ y → (xs , x) ≡ (ys , y)
        joined refl refl = refl

      all-singles : {k : Nat} (xs : Family X k) → parts (each number xs) ≡ singles xs
      all-singles {zero}  _        = refl
      all-singles {suc k} (xs , x) = cong (_+ number x) (all-singles xs)

      member-of : (P : Plan 0 n) (v : Var (0 ⊹ n)) → at (members (in-order P (everyone n))) v ≡ at xs (name P v)
      member-of P v = at-each (at xs) (in-order P (everyone n)) v

      in-any-order : (P : Plan 0 n) (us : List A) → Listing d (Some xs) us → Listing d (Some (members (in-order P (everyone n)))) us
      in-any-order P us = listing-as d us λ a →
          (λ s → let i , p = fst (some-at xs a) s in snd (some-at (members ps) a) (position P i , subst (λ x → Shows x a) (sym (trans (member-of P (position P i)) (cong (at xs) (name-position P i)))) p))
        , (λ s → let v , p = fst (some-at (members ps) a) s in snd (some-at xs a) (name P v , subst (λ x → Shows x a) (member-of P v) p))
        where ps = in-order P (everyone n)

      all-parts : (P : Plan 0 n) → singles (members (in-order P (everyone n))) ≡ parts N
      all-parts P = trans (cong singles (same-family (members (in-order P (everyone n))) (in-order P xs) λ v → trans (member-of P v) (sym (at-in-order P xs v))))
        (trans (singles-in-order meet number P xs) (sym (all-singles xs)))

    module _ (us : List A) (U : Listing d (Some xs) us) where

      -- **Any memory at all**
      SAFE : (M : Memory n) → Inside (between (recalled which N M t)) (size us)
      SAFE M = fst (many-enclosed xs which t s P us U)
             , room (size us) (saved (along which t M ps M)) (parts N) (subst (size us + saved (along which t M ps M) ≤_) (all-parts P) (along-fits M ps M us (in-any-order P us U)))
        where
        P  = planned t
        ps = in-order P (everyone n)

      -- With the best number beside it
      SAFE-TOO : (L : Look n) → Inside (between L) (size us) → Inside (between (looked which N L t)) (size us)
      SAFE-TOO (look-is (from-to l h) M) (p , q) = no-more l (lowest k) (size us) p (fst (SAFE M)) , smaller-greatest h (highest k) (size us) q (snd (SAFE M))
        where k = between (recalled which N M t)
