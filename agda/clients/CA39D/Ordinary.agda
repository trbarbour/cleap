{-# OPTIONS --safe --cubical-compatible #-}

module CA39D.Ordinary where

open import Kics.Base
open import Kics.Bag using (cong ; sym ; trans)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30R.Ledger using (pair-solved)
open import CA30R.Spend using (pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA33F.Tail using (Known ; known ; ledger ; beyond ; asked ; Asked ; plain ; wanted)
open import CA35F.Solved using (Solved ; solve-block ; number-of)
open import CA35F.Right using (number-right)
open import CA36D.Client using (module Regional)
open import CA37G.Packed using (meet-blocks ; counted)
open import CA39D.Store

private variable
  j n : Nat

amount : Maybe (Block j × Nat) → Nat
amount nothing = 0
amount (just c) = snd c

amount-right : (x : Block j) → amount (counted (solve-block x)) ≡ tuples x
amount-right {j} x = trans (by (solve-block x)) (number-right x)
  where
  by : (r : Maybe (Solved j)) → amount (counted r) ≡ number-of r
  by nothing = refl
  by (just _) = refl

module Client (xs : Family (Block j) n) (ns : Family Nat n) (period : Maybe Nat) where
  open For xs
  module C = Regional if-gaining 0 joint tuples xs ns upper-first period

  write : Known n → Var n → Var n → Nat → Known n
  write t a b v = known (pair-solved (ledger t) a b v) (beyond t) (asked t)

  save : Policy → Cache → Known n → (a b : Var n) → (u : Maybe Pair) →
         meet-blocks (at xs a) (at xs b) ≡ u → Known n × Cache
  save p r t a b nothing e = write t a b 0 , r
  save p r t a b (just c) e = write t a b (snd c) , put p (entry a b c e) r

  update : Policy → Cache → Known n → Asked n → Known n × Cache
  update off r t q = C.learn t q , r
  update p r t (plain (pair a b)) = save p r t a b (meet-blocks (at xs a) (at xs b)) refl
  update p r t q = C.learn t q , r

  -- CA35S.Probes.spend at zero probe budget. Cache is threaded only here.
  spend : Policy → Nat → C.State → Cache → C.State × Cache
  spend p zero s r = s , r
  spend p (suc g) s@(C.state (C.done _ _) _ _ _ _) r = s , r
  spend p (suc g) (C.state (C.waiting t k d q qs rs u _) z b m ps) r with update p r t q
  ... | t′ , r′ = spend p g (C.state (C.onward rs qs t′ k d u) z b m (q ∷ ps)) r′

  run : Policy → Nat → Hints n → C.State × Cache
  run p g zs = spend p g (C.opening zs 0) (cache [] 0 0)

  -- Updating the extra state does not change what goes into the ledger.
  pair-right : (p : Policy) (r : Cache) (t : Known n) (a b : Var n) →
               (u : Maybe Pair) (e : meet-blocks (at xs a) (at xs b) ≡ u) →
               fst (save p r t a b u e) ≡ C.learn t (plain (pair a b))
  pair-right p r t a b u e = trans (first u e)
    (cong (write t a b) (trans (sym (cong amount e)) (amount-right (joint (at xs a) (at xs b)))))
    where
    first : (v : Maybe Pair) (f : meet-blocks (at xs a) (at xs b) ≡ v) →
            fst (save p r t a b v f) ≡ write t a b (amount v)
    first nothing f = refl
    first (just c) f = refl

  learned : (p : Policy) (r : Cache) (t : Known n) (q : Asked n) →
            fst (update p r t q) ≡ C.learn t q
  learned off r t q = refl
  learned all r t (plain (pair a b)) = pair-right all r t a b _ refl
  learned (last k) r t (plain (pair a b)) = pair-right (last k) r t a b _ refl
  learned all r t (plain (triple _ _ _)) = refl
  learned (last k) r t (plain (triple _ _ _)) = refl
  learned all r t (wanted _ _ _ _ _) = refl
  learned (last k) r t (wanted _ _ _ _ _) = refl
