{-# OPTIONS --safe --cubical-compatible #-}

module CA39L.Order where

open import Kics.Base
open import Kics.Bag using (trans; sym)
open import CA13H.Language using (Var)
open import CA30R.Ledger using (Ledger)
open import CA34H.Cliques using (apart)
open import CA35D.Right using (Picked; All-in)
open import CA36D.Regions
open import CA36D.Split using (Separate; Beyond)
open import CA39L.Separate using (all-separate)
open import CA39L.Evidence using (Clique)

private variable
  n : Nat
  A : Set

Sym : Ledger n → Set
Sym t = (i j : Var _) → apart t i j ≡ apart t j i

head-in : (x : A) (xs ms : List A) → Picked (x ∷ xs) ms → x ∈ ms
head-in x xs (m ∷ ms) (inl (e , _)) = inl e
head-in x xs (m ∷ ms) (inr p) = inr (head-in x xs ms p)

module _ (t : Ledger n) (s : Sym t) where
  V = Var n
  Row = List V

  -- No clique can straddle a concatenation of separated pieces.
  split : (g h xs : Row) → Beyond t g h → Clique t xs → Picked xs (h ++ g) →
    Picked xs h ⊎ Picked xs g
  split g h [] b c p = inl tt
  split g [] (x ∷ xs) b c p = inr p
  split g (i ∷ h) (x ∷ xs) b c p = go p
    where
    rest : Beyond t g h
    rest a d u v = b a d u (inr v)
    go : Picked (x ∷ xs) (i ∷ h ++ g) → Picked (x ∷ xs) (i ∷ h) ⊎ Picked (x ∷ xs) g
    go (inr q) with split g h (x ∷ xs) rest c q
    ... | inl r = inl (inr r)
    ... | inr r = inr r
    go (inl (refl , q)) = inl (inl (refl , keep xs (fst c) (split g h xs rest (snd c) q)))
      where
      no : true ≡ false → ⊥
      no ()
      keep : (ys : Row) → All-in (λ j → apart t j i ≡ false) ys →
        Picked ys h ⊎ Picked ys g → Picked ys h
      keep [] _ _ = tt
      keep (j ∷ ys) u (inl r) = r
      keep (j ∷ ys) (e , _) (inr r) with b j i (head-in j ys g r) (inl refl)
      ... | inl a = ⊥-elim (no (trans (sym a) e))
      ... | inr a = ⊥-elim (no (trans (sym a) (trans (s i j) e)))

  Tracks : Row → Row → Set
  Tracks ms g = (xs : Row) → Clique t xs → Picked xs g → Picked xs ms

  Each : Row → List Row → Set
  Each ms gs = (g : Row) → g ∈ gs → Tracks ms g

  record Trail (i : V) (ms : Row) (gs : List Row) (r : Grown n) : Set where
    constructor trail
    field
      h : Row
      hs : List Row
      shape : r ≡ grown (i ∷ h) hs
      comes : (a : V) → a ∈ h → Σ Row λ k → (k ∈ gs) × (a ∈ k)
      ordered : Tracks ms h
      others : Each ms hs

  grow-order : (i : V) (ms : Row) (gs : List Row) → Separate t gs → Each ms gs →
    Trail i ms gs (grow t i gs)
  grow-order i ms [] _ _ = trail [] [] refl (λ a ()) kept (λ g ())
    where
    kept : Tracks ms []
    kept [] _ p = tt
    kept (_ ∷ _) _ ()
  grow-order i ms (g ∷ gs) (away , r) e with grow t i gs | grow-order i ms gs r (λ k u → e k (inr u))
  ... | ._ | trail h hs refl from o old = by (from-all t i g)
    where
    further : (a : V) → a ∈ h → Σ Row λ k → (k ∈ (g ∷ gs)) × (a ∈ k)
    further a p = let k , u , v = from a p in k , inr u , v
    gap : Beyond t g h
    gap a b u v = let k , m , n = from b v in away k m a b u n
    joins : Tracks ms (h ++ g)
    joins xs c p with split g h xs gap c p
    ... | inl u = o xs c u
    ... | inr u = e g (inl refl) xs c u
    both : (a : V) → a ∈ (h ++ g) → Σ Row λ k → (k ∈ (g ∷ gs)) × (a ∈ k)
    both a p with either h g p
      where
      either : (ys zs : Row) → a ∈ (ys ++ zs) → (a ∈ ys) ⊎ (a ∈ zs)
      either [] zs p = inr p
      either (b ∷ ys) zs (inl u) = inl (inl u)
      either (b ∷ ys) zs (inr u) with either ys zs u
      ... | inl v = inl (inr v)
      ... | inr v = inr v
    ... | inl u = further a u
    ... | inr u = g , inl refl , u
    by : (b : Bool) → Trail i ms (g ∷ gs) (beside g b (grown (i ∷ h) hs))
    by true = trail h (g ∷ hs) refl further o λ { k (inl u) → e k (inl u) ; k (inr u) → old k u }
    by false = trail (h ++ g) hs refl both joins old

  regions-order : (ms : Row) → Each ms (regions-of t ms)
  regions-order [] g ()
  regions-order (i ∷ ms) with grow t i (regions-of t ms) | grow-order i ms (regions-of t ms) (all-separate t ms) (regions-order ms)
  ... | ._ | trail h hs refl from o old = final
    where
    final : Each (i ∷ ms) ((i ∷ h) ∷ hs)
    final g u [] c p = tt
    final ._ (inl refl) (x ∷ xs) c (inl (a , q)) = inl (a , o xs (snd c) q)
    final ._ (inl refl) (x ∷ xs) c (inr q) = inr (o (x ∷ xs) c q)
    final g (inr u) (x ∷ xs) c p = inr (old g u (x ∷ xs) c p)
