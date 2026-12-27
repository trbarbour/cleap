{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24D, what a path says of the source evidence. CA23C puts beside each answer of a
-- tree the path to it. CA11J's certificate gives each answer a derivation in the source
-- program. For a certified program the first is a function of the second (`path-of`), and
-- keeps any two derivations apart (`path-once`). So within one certified program different
-- paths mean different evidence, and equal paths the same.
--
-- The path is a projection. It has the sides taken, and neither what was demanded nor
-- which choices were new (CA24D.Controls).
module CA24D.Projection where

open import Kics.Base
open import Kics.Bag using (to; from; to-from; from-to; sym; trans; cong; subst)
open import Kics.Runtime
open import Meaning.Demand using (Val)
open import CA10J.Linked
open import CA11F.Machine using (onto)
open import CA11F.Meaning using (++-[])
open import CA17A.Order using (Success; successes; cost)
open import CA17A.Sorting using (map; sort)
open import CA17A.Words using (Word; mark; mark-sorted; word; word-once)
open import CA18A.Occurrences using (in-order)
open import CA19I.Stores using (Origin; origins)
open import CA23C.Origins using (Path; labelled)

private variable
  A B C : Set

map-map : (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
map-map f g []       = refl
map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

map-same : {f g : A → B} → ((x : A) → f x ≡ g x) → (xs : List A) → map f xs ≡ map g xs
map-same h []       = refl
map-same h (x ∷ xs) = trans (cong (_∷ _) (h x)) (cong (_ ∷_) (map-same h xs))

-- Turned round. A word has its first branch first, and a path has it last.
turned : Word → Path
turned w = onto w []

turned-once : (u w : Word) → turned u ≡ turned w → u ≡ w
turned-once u w e = trans (sym (back u)) (trans (cong turned e) (back w))
  where
  again : (u ys zs : List Bool) → onto (onto u ys) zs ≡ onto ys (u ++ zs)
  again []      ys zs = refl
  again (b ∷ u) ys zs = again u (b ∷ ys) zs
  back : (u : List Bool) → turned (turned u) ≡ u
  back u = trans (again u [] []) (++-[] u)

------------------------------------------------------------------------
-- The projection

module _ (p : Linked) where

  -- The derivation in the tree that belongs to a source derivation.
  in-tree : Origin p → Success [] (shape p)
  in-tree (v , y) = v , to (link p v) y

  path-of : Origin p → Path
  path-of o = turned (word [] (shape p) (in-tree o))

  label : Origin p → Path × Val (ty p)
  label o = path-of o , fst o

  in-tree-once : (o o′ : Origin p) → in-tree o ≡ in-tree o′ → o ≡ o′
  in-tree-once o o′ e = trans (sym (back o)) (trans (cong there e) (back o′))
    where
    there : Success [] (shape p) → Origin p
    there (v , d) = v , from (link p v) d
    back : (o : Origin p) → there (in-tree o) ≡ o
    back (v , y) = cong (v ,_) (from-to (link p v) y)

  path-once : (o o′ : Origin p) → path-of o ≡ path-of o′ → o ≡ o′
  path-once o o′ e = in-tree-once o o′ (word-once [] (shape p) (in-tree o) (in-tree o′) (turned-once _ _ e))

  label-once : (o o′ : Origin p) → label o ≡ label o′ → o ≡ o′
  label-once o o′ e = path-once o o′ (cong fst e)

------------------------------------------------------------------------
-- The answers of the labelled tree, in the order of the search, are the source evidence in
-- that order, projected

labelled-is : (p : Path) (t : Tree A) → labelled p t ≡ mark (λ w v → onto w p , v) t
labelled-is p (ret v)        = refl
labelled-is p (choice i l r) = both-sides (labelled-is (false ∷ p) l) (labelled-is (true ∷ p) r)
  where
  both-sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  both-sides refl refl = refl
labelled-is p fail           = refl

-- CA17A's order of the answers of any tree.
sorted-answers : (first : Nat) (t : Tree A) → List A
sorted-answers first t = map fst (sort (λ o → max first (cost [] t o)) (successes [] t))

projected : (p : Linked) (first : Nat) → sorted-answers first (labelled [] (shape p)) ≡ map (label p) (origins p first)
projected p first = trans (cong (sorted-answers first) (labelled-is [] t))
  (trans (mark-sorted (λ w v → turned w , v) (max first) [] t)
    (sym (trans (map-map (label p) _ (in-order first t)) (map-same there (in-order first t)))))
  where
  t = shape p
  there : (o : Success [] t) → label p (fst o , from (link p (fst o)) (snd o)) ≡ (turned (word [] t o) , fst o)
  there (v , d) = cong (λ d → turned (word [] t (v , d)) , v) (to-from (link p v) d)
