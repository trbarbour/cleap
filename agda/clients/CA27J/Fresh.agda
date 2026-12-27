{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27J, a search from its beginning for each word that `Whole` allows. The tree is
-- made from the end of the word. While the word still has room, a transition without an
-- answer is a new choice. Where all that is held must be used up, it is a choice whose key
-- is decided already, or a failure. So the search is over just after the last letter.
module CA27J.Fresh where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item)
open import CA11J.Rounds
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in)
open import CA11J.RoundsStoresCertified using (opened-alike-in)
open import CA14G.Machine using (module Keep)
open import CA23C.Trace using (Trace; ended; going; silent; yields; add; trace; up-to; least)
open import CA24C.Exact using (notes-alike)
open import CA24C.Observed using (notes)
open import CA25K.Probing using (length)
open import CA27J.Words

private variable
  A X : Set

------------------------------------------------------------------------
-- What each transition does with c subtrees, so that none is left at the end

Plan : Word A → Nat → Set
Plan []            zero    = ⊤
Plan []            (suc c) = ⊥
Plan (_ ∷ w)       zero    = ⊥
Plan (just _ ∷ w)  (suc c) = Plan w c
Plan (nothing ∷ w) (suc c) = Plan w (suc (suc c)) ⊎ (Plan w (suc c) ⊎ Plan w c)

-- Hold as many as the word allows, but no more than there are letters.
plan : (c : Nat) (w : Word A) → Fine c w → Plan w (least c (length w))
plan zero    []            f = tt
plan (suc c) []            f = tt
plan (suc c) (just _ ∷ w)  f = plan c w f
plan (suc c) (nothing ∷ w) f = by c (length w) (plan (suc (suc c)) w f)
  where
  by : (c n : Nat) → Plan w (least (suc (suc c)) n) → Plan (nothing ∷ w) (suc (least c n))
  by zero    zero          p = inr (inr p)
  by zero    (suc zero)    p = inr (inl p)
  by zero    (suc (suc n)) p = inl p
  by (suc c) zero          p = inr (inr p)
  by (suc c) (suc n)       p = go c n p
    where
    go : (c n : Nat) → Plan w (suc (least (suc (suc c)) n)) → Plan (nothing ∷ w) (suc (suc (least c n)))
    go c n p = to (least-cases c n) p
      where
      least-cases : (c n : Nat) → (least (suc (suc c)) n ≡ suc (suc (least c n))) ⊎ ((least (suc (suc c)) n ≡ suc (least c n)) ⊎ (least (suc (suc c)) n ≡ least c n))
      least-cases c       zero          = inr (inr (sym (none c)))
        where
        none : (c : Nat) → least c zero ≡ zero
        none zero    = refl
        none (suc c) = refl
      least-cases zero    (suc zero)    = inr (inl refl)
      least-cases zero    (suc (suc n)) = inl refl
      least-cases (suc c) (suc n) with least-cases c n
      ... | inl e       = inl (cong suc e)
      ... | inr (inl e) = inr (inl (cong suc e))
      ... | inr (inr e) = inr (inr (cong suc e))
      to : {m : Nat} → (m ≡ suc (suc (least c n))) ⊎ ((m ≡ suc (least c n)) ⊎ (m ≡ least c n)) → Plan w (suc m) → Plan (nothing ∷ w) (suc (suc (least c n)))
      to (inl refl)       p = inl p
      to (inr (inl refl)) p = inr (inl p)
      to (inr (inr refl)) p = inr (inr p)

------------------------------------------------------------------------
-- The subtrees, for places at given depths. Each place is under the first choice.

Row : Set → Nat → Set
Row X zero    = ⊤
Row X (suc c) = X × Row X c

name : Nat → ID
name zero    = []
name (suc d) = false ∷ name d

trees : (w : Word A) (c : Nat) → Plan w c → Row Nat c → Row (Tree A) c
trees []            zero    p             ds       = tt
trees (just v ∷ w)  (suc c) p             (d , ds) = ret v , trees w c p ds
trees (nothing ∷ w) (suc c) (inl p)       (d , ds) = new-one (trees w (suc (suc c)) p (suc d , (suc d , ds)))
  where
  new-one : Row (Tree _) (suc (suc c)) → Row (Tree _) (suc c)
  new-one (l , (r , ts)) = choice (name d) l r , ts
trees (nothing ∷ w) (suc c) (inr (inl p)) (d , ds) = twice (trees w (suc c) p (d , ds))
  where
  twice : Row (Tree _) (suc c) → Row (Tree _) (suc c)
  twice (t , ts) = choice (name 0) t t , ts
trees (nothing ∷ w) (suc c) (inr (inr p)) (d , ds) = fail , trees w c p ds

-- The tree, and the limit of its first round.
tree-for : (w : Word A) → 2 ≤ length w → Fine 2 w → Tree A
tree-for w@(_ ∷ _ ∷ _) l f = root (trees w 2 (plan 2 w f) (1 , (1 , tt)))
  where
  root : Row (Tree _) 2 → Tree _
  root (l , (r , _)) = choice (name 0) l r

leaf-tree : Maybe A → Tree A
leaf-tree nothing  = fail
leaf-tree (just v) = ret v

limit : Word A → Nat
limit w = suc (length w)

------------------------------------------------------------------------
-- Its search

private
  Open : Nat → Decisions → Set
  Open d δ = (k : Nat) → d ≤ k → decided (name k) δ ≡ nothing

  Rooted : Decisions → Set
  Rooted δ = Σ Bool λ b → decided (name 0) δ ≡ just b

  below : (d k : Nat) → suc d ≤ k → d ≤ k
  below zero    k       l = tt
  below (suc d) (suc k) l = below d k l

  other-name : (k d : Nat) → suc d ≤ k → sameID (name k) (name d) ≡ false
  other-name (suc k) zero    l = refl
  other-name (suc k) (suc d) l = other-name k d l

  still-open : (d : Nat) (b : Bool) (δ : Decisions) → Open d δ → Open (suc d) ((name d , b) ∷ δ)
  still-open d b δ o k l with sameID (name k) (name d) | other-name k d l
  ... | .false | refl = o k (below d k l)

  still-rooted : (d : Nat) (b : Bool) (δ : Decisions) → 1 ≤ d → Rooted δ → Rooted ((name d , b) ∷ δ)
  still-rooted (suc d) b δ l r = r

  -- The items hold just these subtrees, with n as fuel at least.
  Ready : Nat → (c : Nat) → Row Nat c → Row (Tree A) c → List (Item A) → Set
  Ready n zero    ds       ts       []                = ⊤
  Ready n zero    ds       ts       (_ ∷ _)           = ⊥
  Ready n (suc c) ds       ts       []                = ⊥
  Ready n (suc c) (d , ds) (t , ts) (item m δ u ∷ p) = ((n ≤ m) × ((1 ≤ d) × (Open d δ × (Rooted δ × (u ≡ t))))) × Ready n c ds ts p

  less : (n c : Nat) (ds : Row Nat c) (ts : Row (Tree A) c) (p : List (Item A)) → Ready (suc n) c ds ts p → Ready n c ds ts p
  less n zero    ds       ts       []               r = r
  less n (suc c) (d , ds) (t , ts) (item m δ u ∷ p) ((l , r) , rs) = (below n m l , r) , less n c ds ts p rs

  -- One transition at a choice.
  new-choice : (m : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A)) (q : Nat) → decided i δ ≡ nothing
             → trace (suc q) (session (item (suc m) δ (choice i l r) ∷ p) []) ≡ silent (trace q (session (item m ((i , false) ∷ δ) l ∷ item m ((i , true) ∷ δ) r ∷ p) []))
  new-choice m δ i l r p q e = cong (λ d → after (paused (Keep.search′ 0 (Keep.advanceC d [] [] (suc m) δ i l r p)))) e
    where
    after : List _ × Session _ → Trace _
    after (vs , y) = add vs (trace q y)

  old-choice : (m : Nat) (δ : Decisions) (i : ID) (t : Tree A) (p : List (Item A)) (q : Nat) → (Σ Bool λ b → decided i δ ≡ just b)
             → trace (suc q) (session (item m δ (choice i t t) ∷ p) []) ≡ silent (trace q (session (item m δ t ∷ p) []))
  old-choice m δ i t p q (b , e) = trans (cong (λ d → after (paused (Keep.search′ 0 (Keep.advanceC d [] [] m δ i t t p)))) e) (by b)
    where
    after : List _ × Session _ → Trace _
    after (vs , y) = add vs (trace q y)
    by : (b : Bool) → after (paused (Keep.search′ 0 (Keep.advanceC (just b) [] [] m δ i t t p))) ≡ silent (trace q (session (item m δ t ∷ p) []))
    by false = refl
    by true  = refl

  at-0 : (l : Maybe A) (w : Word A) → up-to 0 (as-notes (l ∷ w)) ≡ going
  at-0 nothing  w = refl
  at-0 (just _) w = refl

  reads : (w : Word A) (c : Nat) (p : Plan w c) (ds : Row Nat c) (is : List (Item A)) → Ready (length w) c ds (trees w c p ds) is → (q : Nat) → trace q (session is []) ≡ up-to q (as-notes w)
  reads []            zero    p             ds       []               r q       = refl
  reads (l ∷ w)       (suc c) p             (d , ds) (item m δ t ∷ is) r zero    = sym (at-0 l w)
  reads (just v ∷ w)  (suc c) p             (d , ds) (item m δ .(ret v) ∷ is) ((_ , (_ , (_ , (_ , refl)))) , rs) (suc q) =
    cong (yields v) (reads w c p ds is (less (length w) c ds (trees w c p ds) is rs) q)
  reads (nothing ∷ w) (suc c) (inl p)       (d , ds) (item (suc m) δ .(choice (name d) _ _) ∷ is) ((l , (one , (o , (b , refl)))) , rs) (suc q) =
    trans (new-choice m δ (name d) _ _ is q (o d (≤-refl d)))
      (cong silent (reads w (suc (suc c)) p (suc d , (suc d , ds)) (item m ((name d , false) ∷ δ) _ ∷ item m ((name d , true) ∷ δ) _ ∷ is)
        ((l , (tt , (still-open d false δ o , (still-rooted d false δ one b , refl)))) , ((l , (tt , (still-open d true δ o , (still-rooted d true δ one b , refl)))) , less (length w) c ds _ is rs)) q))
  reads (nothing ∷ w) (suc c) (inr (inl p)) (d , ds) (item m δ .(choice (name 0) _ _) ∷ is) ((l , (one , (o , (b , refl)))) , rs) (suc q) =
    trans (old-choice m δ (name 0) _ is q b) (cong silent (reads w (suc c) p (d , ds) (item m δ _ ∷ is) ((below (length w) m l , (one , (o , (b , refl)))) , less (length w) c ds _ is rs) q))
  reads (nothing ∷ w) (suc c) (inr (inr p)) (d , ds) (item m δ .fail ∷ is) ((_ , (_ , (_ , (_ , refl)))) , rs) (suc q) =
    cong silent (reads w c p ds is (less (length w) c ds (trees w c p ds) is rs) q)

  under-root : (b : Bool) → Open 1 ((name 0 , b) ∷ [])
  under-root b (suc k) l = refl

module _ (h : Keeping) where

  -- The search from its beginning: a transition without an answer, and then the word.
  fresh : (w : Word A) → 2 ≤ length w → Fine 2 w → SessionIn h A
  fresh w l f = by-rounds-in h (limit w) (tree-for w l f)

  fresh-shows : (w : Word A) (l : 2 ≤ length w) (f : Fine 2 w) (q : Nat) → notes h q (fresh w l f) ≡ up-to q (as-notes (nothing ∷ w))
  fresh-shows w@(_ ∷ _ ∷ _) l f q = trans (notes-alike h q _ _ (opened-alike-in h (limit w) (tree-for w l f))) (by q)
    where
    n = length w
    by : (q : Nat) → trace q (by-rounds (limit w) (tree-for w l f)) ≡ up-to q (as-notes (nothing ∷ w))
    by zero    = refl
    by (suc q) = cong silent (reads w 2 (plan 2 w f) (1 , (1 , tt)) (item n ((name 0 , false) ∷ []) _ ∷ item n ((name 0 , true) ∷ []) _ ∷ [])
      ((≤-refl n , (tt , (under-root false , ((false , refl) , refl)))) , ((≤-refl n , (tt , (under-root true , ((true , refl) , refl)))) , tt)) q)

  -- The two words of one letter.
  leaf-shows : (l : Maybe A) (first q : Nat) → notes h q (by-rounds-in h first (leaf-tree l)) ≡ up-to q (as-notes (l ∷ []))
  leaf-shows l first q = trans (notes-alike h q _ _ (opened-alike-in h first (leaf-tree l))) (by l q)
    where
    by : (l : Maybe A) (q : Nat) → trace q (by-rounds first (leaf-tree l)) ≡ up-to q (as-notes (l ∷ []))
    by nothing  zero    = refl
    by nothing  (suc q) = refl
    by (just v) zero    = refl
    by (just v) (suc q) = refl
