{-# OPTIONS --safe --cubical-compatible #-}

module CA39H.Compare where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller ; Means ; tested ; test-true ; smaller-greatest ; smaller-fits)
open import CA23F.Numbers using (≤-refl ; ≤-trans ; ≤-same)
open import CA30R.Ledger using (larger)
open import CA37G.Walk
import CA37G.Turns as T
import CA38D.Fewer as F
open import CA39H.Plan

module Comparison {X : Set} (meet : X → X → Maybe (X × Nat)) where
  open Walk meet
  open Watch meet
  open F using (level ; stopped)

  Ahead = F.Ahead meet
  turns = F.turns meet

  -- Arithmetic and payment lemmas from the private part of CA38D.Fewer.
  larger-up : (a b c : Nat) → a ≤ b → larger a c ≤ larger b c
  larger-up a b c l = by (a ≤ᵇ c) (tested a c) (b ≤ᵇ c) (tested b c)
    where
    up : (a : Nat) → a ≤ suc a
    up zero    = tt
    up (suc a) = up a
    by : (p : Bool) → Means a c p → (q : Bool) → Means b c q → choose p c a ≤ choose q c b
    by true  _ true  _ = ≤-refl c
    by true  _ false m = ≤-trans c (suc c) b (up c) m
    by false _ true  m = ≤-trans a b c l m
    by false _ false _ = l

  smaller-up : (a b c : Nat) → a ≤ b → smaller a c ≤ smaller b c
  smaller-up a b c l = smaller-greatest b c (smaller a c) (≤-trans (smaller a c) a b (fst fits) l) (snd fits)
    where fits = smaller-fits a c (smaller a c) (≤-refl (smaller a c))

  pays-up : (g : Nat) (W : Work) (l h p e : Nat) → p ≤ paid (go g W l h p e)
  pays-up zero    W         l h p e = ≤-refl p
  pays-up (suc g) (done s)  l h p e = ≤-refl p
  pays-up (suc g) (still W) l h p e with step W
  ... | solved-one x V = ≤-trans p (suc p) _ (up p) (pays-up g V l h (suc p) (x + e))
    where
    up : (a : Nat) → a ≤ suc a
    up zero    = tt
    up (suc a) = up a

  chain : (A B C : State) → Ahead A B → Ahead B C → Ahead A C
  chain A B C (stopped m p) (stopped _ q) = stopped m (≤-trans (paid A) (paid B) (paid C) p q)
  chain A B C (stopped m p) (level _ q _ _) = stopped m (subst (paid A ≤_) q p)
  chain A B C (level w p l h) (stopped m q) =
    stopped (≤-trans (high A) (high B) (low A) h (≤-trans (high B) (low B) (low A) m l))
      (subst (_≤ paid C) (sym p) q)
  chain A B C (level w p l h) (level v q b a) =
    level (trans w v) (trans p q) (≤-trans (low C) (low B) (low A) b l) (≤-trans (high A) (high B) (high C) h a)

  run : Nat → State → State
  run g s = go g (work s) (low s) (high s) (paid s) (empty s)

  record Read (l h : Nat) (s : State) : Set where
    constructor read-at
    field
      lo : low s ≡ larger l (lowest (work s))
      hi : high s ≡ smaller h (highest (work s))
  open Read

  final : (g : Nat) (W : Work) (l h p e : Nat) → Read l h (go g W l h p e)
  final zero W l h p e = read-at refl refl
  final (suc g) (done _) l h p e = read-at refl refl
  final (suc g) (still W) l h p e with step W
  ... | solved-one x V = final g V l h (suc p) (x + e)

  read : (g : Nat) (S : State) → Read (low S) (high S) (run g S)
  read g S = final g (work S) (low S) (high S) (paid S) (empty S)

  changed : (a b c d : Nat) → a ≡ b → c ≡ d → b ≤ d → a ≤ c
  changed a .a c .c refl refl p = p

  split : (g k : Nat) (S : State) → Ahead (turn k (turn g S)) (turn (g + k) S)
  split g k S@(state W l h p e) = first (h ≤ᵇ l) (tested h l)
    where
    A = run g S
    B = run k A
    C = run (g + k) S
    same = T.in-parts meet g k W l h p e (low A) (high A)
    w = T.same-work same
    q = T.same-paid same
    inside = T.narrower-go meet g W l h p e
    more-low : low C ≤ low B
    more-low = changed (low C) (larger l (lowest (work B))) (low B) (larger (low A) (lowest (work B)))
      (trans (lo (read (g + k) S)) (cong (λ v → larger l (lowest v)) (sym w))) (lo (read k A))
      (larger-up l (low A) (lowest (work B)) (fst inside))
    less-high : high B ≤ high C
    less-high = changed (high B) (smaller (high A) (highest (work B))) (high C) (smaller h (highest (work B)))
      (hi (read k A)) (trans (hi (read (g + k) S)) (cong (λ v → smaller h (highest v)) (sym w)))
      (smaller-up (high A) h (highest (work B)) (snd inside))
    second : (b : Bool) → Means (high A) (low A) b → Ahead (choose b A B) C
    second true m = stopped m (subst (paid A ≤_) q (pays-up k (work A) (low A) (high A) (paid A) (empty A)))
    second false _ = level w q more-low less-high
    first : (b : Bool) → Means h l b → Ahead (turn k (choose b S A)) (choose b S C)
    first true m = subst (λ V → Ahead V S) (sym (T.no-need meet k S m)) (stopped m (≤-refl p))
    first false _ = second (high A ≤ᵇ low A) (tested (high A) (low A))

  divided : (p : Plan) (S : State) → Ahead (turns (grants p) S) (turn (credit p) S)
  divided (last g) S = level refl refl (≤-refl (low (turn g S))) (≤-refl (high (turn g S)))
  divided (more g p) S = chain (turns (grants p) (turn g S)) (turn (credit p) (turn g S)) (turn (g + credit p) S)
    (divided p (turn g S)) (split g (credit p) S)

  stays : (gs : List Nat) (s : State) → high s ≤ low s → s ≡ turns gs s
  stays [] s h = refl
  stays (g ∷ gs) s h = trans (stays gs s h) (cong (turns gs) (sym (T.no-need meet g s h)))

  observed : (p : Plan) (s : State) → fst (observe p s) ≡ turns (grants p) s
  observed (last g) s with high s ≤ᵇ low s
  ... | true = refl
  ... | false = refl
  observed (more g p) s with high s ≤ᵇ low s | tested (high s) (low s)
  ... | true | m = stays (grants p) s m
  ... | false | _ = observed p (run g s)

  watching : (p : Plan) (S : State) → Ahead (fst (observe p S)) (turn (credit p) S)
  watching p S = subst (λ R → Ahead R (turn (credit p) S)) (sym (observed p S)) (divided p S)

  no-more : (A B : State) → Ahead A B → paid A ≤ paid B
  no-more A B (level _ p _ _) = ≤-same p
  no-more A B (stopped _ p) = p

  Inside : State → Nat → Set
  Inside A n = (low A ≤ n) × (n ≤ high A)

  Better : State → State → Set
  Better A B = (low B ≤ low A) × (high A ≤ high B) × (paid A ≤ paid B)

  no-wider : (A B : State) (n : Nat) → Ahead A B → Inside A n → Inside B n → Better A B
  no-wider A B n (level _ p l h) i j = l , h , ≤-same p
  no-wider A B n (stopped m p) (a , b) (c , d) =
    ≤-trans (low B) n (low A) c (≤-trans n (high A) (low A) b m) ,
    ≤-trans (high A) (low A) (high B) m (≤-trans (low A) n (high B) a d) , p
