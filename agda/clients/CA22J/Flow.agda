{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22J, the same product as CA13A's stream, for a client that wants the first answers. The
-- runtime's `join` finishes both sides of a choice before it gives anything. Here a row of the
-- second tree is looked for when its first pair is asked for, and the greatest price of that tree
-- when the last row of the first answer is behind.
module CA22J.Flow where

open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done ; decode ; stream ; appended) renaming (walk to search-on)
open import CA13A.Agreement using (encode ; encoded ; decoded ; onto ; walk-appends ; appended-decodes)
open import CA20L.Priced using (Worker ; walk ; walkC)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue

private variable
  A B C X : Set

-- What comes next, given the status of all that lies before
Next : Set → Set
Next C = Status → Stream C

Flow : Set → Set → Set
Flow A C = Nat → Decisions → A → Status → Next C → Stream C

walk-on  : Flow A C → Nat → Decisions → Decisions → Tree A → Status → Next C → Stream C
walk-onC : Flow A C → Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Status → Next C → Stream C
walk-on h n own δ (ret a)        p next = h n own a p next
walk-on h n own δ (choice i l r) p next = walk-onC h (decided i δ) n own δ i l r p next
walk-on h n own δ fail           p next = next p
walk-onC h (just false) n       own δ i l r p next = walk-on h n own δ l p next
walk-onC h (just true)  n       own δ i l r p next = walk-on h n own δ r p next
walk-onC h nothing      zero    own δ i l r p next = next cut
walk-onC h nothing      (suc n) own δ i l r p next = walk-on h n ((i , false) ∷ own) ((i , false) ∷ δ) l p λ q → walk-on h n ((i , true) ∷ own) ((i , true) ∷ δ) r q next

serve-on  : (Nat → X → Status → Next C → Stream C) → Nat → Bool → List (Nat × X) → Status → Next C → Stream C
serve-onB : Bool → (Nat → X → Status → Next C → Stream C) → Nat → Bool → Nat → X → List (Nat × X) → Status → Next C → Stream C
serve-on use m over []             p next = next (both p (capped over))
serve-on use m over ((c , x) ∷ xs) p next = serve-onB (m < c) use m over c x xs p next
serve-onB true  use m over c x xs p next = serve-on use m over xs p next
serve-onB false use m over c x xs p next = use (m - c) x p λ q → serve-on use m over xs q next

flowing : (A × B → Tree C) → Nat → Decisions → Tree A → Tree B → Stream C
flowing k n δ t u =
  shareᴸ (offers with-way n 0 [] δ u) λ rs → shareᴸ (priciest n 0 δ u) λ g →
  walk-on (λ m own a → shareᴸ (own ++ δ) λ ε → serve-on (λ left x → search-on left (fst x ++ ε) (k (a , snd x))) m (m < g) rs) n [] δ t exhausted done

------------------------------------------------------------------------
-- An outcome, after the status `p` and before `next`

placed : Outcome C → Status → Next C → Stream C
placed o p next = onto p (encode (answers o) (status o)) next

private
  both-assoc : (p q r : Status) → both p (both q r) ≡ both (both p q) r
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  -- What comes next may be put in another form.
  next-same : (p : Status) (s : Stream C) {f g : Next C} → ((q : Status) → f q ≡ g q) → onto p s f ≡ onto p s g
  next-same p (yield v s) e = cong (yield v) (next-same p s e)
  next-same p (done q)    e = e (both p q)

  placed-join : (o q : Outcome C) (p : Status) (next : Next C) → placed (join o q) p next ≡ placed o p (λ r → placed q r next)
  placed-join (outcome xs s) (outcome ys t) p next = front xs
    where
    back : (ys : List _) → onto p (encode ys (both s t)) next ≡ onto (both p s) (encode ys t) next
    back []       = cong next (both-assoc p s t)
    back (y ∷ ys) = cong (yield y) (back ys)
    front : (xs : List _) → onto p (encode (xs ++ ys) (both s t)) next ≡ onto p (encode xs s) (λ r → onto r (encode ys t) next)
    front []       = back ys
    front (x ∷ xs) = cong (yield x) (front xs)

  search-placed : (n : Nat) (δ : Decisions) (t : Tree C) (p : Status) (next : Next C) → search-on n δ t p next ≡ placed (search n δ t) p next
  search-placed n δ t p next = trans (walk-appends n δ t p next)
    (cong (λ s → onto p s next) (trans (sym (decoded (appended n δ t))) (cong (λ o → encode (answers o) (status o)) (appended-decodes n δ t))))

  Placed : Flow A C → Worker A C → Set
  Placed h r = (n : Nat) (own : Decisions) (a : _) (p : Status) (next : Next _) → h n own a p next ≡ placed (r n own a) p next

  walk-placed  : (h : Flow A C) (r : Worker A C) → Placed h r → (n : Nat) (own δ : Decisions) (t : Tree A) (p : Status) (next : Next C) → walk-on h n own δ t p next ≡ placed (walk r n own δ t) p next
  walk-placedC : (d : Maybe Bool) (h : Flow A C) (r : Worker A C) → Placed h r → (n : Nat) (own δ : Decisions) (i : ID) (t u : Tree A) (p : Status) (next : Next C)
               → walk-onC h d n own δ i t u p next ≡ placed (walkC r d n own δ i t u) p next
  walk-placed h r e n own δ (ret a)        p         next = e n own a p next
  walk-placed h r e n own δ (choice i t u) p         next = walk-placedC (decided i δ) h r e n own δ i t u p next
  walk-placed h r e n own δ fail           exhausted next = refl
  walk-placed h r e n own δ fail           cut       next = refl
  walk-placedC (just false) h r e n       own δ i t u p         next = walk-placed h r e n own δ t p next
  walk-placedC (just true)  h r e n       own δ i t u p         next = walk-placed h r e n own δ u p next
  walk-placedC nothing      h r e zero    own δ i t u exhausted next = refl
  walk-placedC nothing      h r e zero    own δ i t u cut       next = refl
  walk-placedC nothing      h r e (suc n) own δ i t u p         next = trans (walk-placed h r e n _ _ t p _)
    (trans (next-same p (encode (answers L) (status L)) (λ q → walk-placed h r e n _ _ u q next)) (sym (placed-join L _ p next)))
    where L = walk r n ((i , false) ∷ own) ((i , false) ∷ δ) t

  serve-placed : (flow : Nat → X → Status → Next C → Stream C) (use : Nat → X → Outcome C)
               → ((m : Nat) (x : X) (p : Status) (next : Next C) → flow m x p next ≡ placed (use m x) p next)
               → (m : Nat) (over : Bool) (xs : List (Nat × X)) (p : Status) (next : Next C) → serve-on flow m over xs p next ≡ placed (serve use m (capped over) xs) p next
  serve-placed flow use e m over []             p next = refl
  serve-placed flow use e m over ((c , x) ∷ xs) p next = by (m < c)
    where
    by : (d : Bool) → serve-onB d flow m over c x xs p next ≡ placed (serveB d use m (capped over) c x xs) p next
    by true  = serve-placed flow use e m over xs p next
    by false = trans (e (m - c) x p _) (trans (next-same p (encode (answers O) (status O)) (λ q → serve-placed flow use e m over xs q next)) (sym (placed-join O _ p next)))
      where O = use (m - c) x

  ends : (s : Stream C) → onto exhausted s done ≡ s
  ends (yield v s) = cong (yield v) (ends s)
  ends (done p)    = refl

------------------------------------------------------------------------
-- The stream is that of the product, and so of the whole tree: the same answers one by one, and
-- the same status at the end.

flowing-is : (k : A × B → Tree C) (n : Nat) (δ : Decisions) (t : Tree A) (u : Tree B) → let o = continued (searching k) n δ t u in flowing k n δ t u ≡ encode (answers o) (status o)
flowing-is k n δ t u = trans
  (walk-placed _ (λ m own a → serve (λ left x → search left (fst x ++ (own ++ δ)) (k (a , snd x))) m (capped (m < priciest n 0 δ u)) (offers with-way n 0 [] δ u))
    (λ m own a p next → serve-placed _ (λ left x → search left (fst x ++ (own ++ δ)) (k (a , snd x))) (λ left x q later → search-placed left (fst x ++ (own ++ δ)) (k (a , snd x)) q later)
      m (m < priciest n 0 δ u) (offers with-way n 0 [] δ u) p next) n [] δ t exhausted done)
  (ends _)

flowing-right : (k : A × B → Tree C) (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) (δ : Decisions) → decode (flowing k n δ t u) ≡ search n δ (pair t u >>=ᵀ k)
flowing-right k t u s n δ = trans (cong decode (flowing-is k n δ t u)) (trans (encoded (answers o) (status o)) (continued-right (searching k) k (λ _ _ _ _ → refl) t u s n δ))
  where o = continued (searching k) n δ t u

-- For a caller that has decided nothing it is CA13A's stream of the whole tree, cell by cell.
same-stream : (k : A × B → Tree C) (t : Tree A) (u : Tree B) → Separate t u → (n : Nat) → flowing k n [] t u ≡ stream n (pair t u >>=ᵀ k)
same-stream k t u s n = trans (flowing-is k n [] t u) (trans (cong (λ o → encode (answers o) (status o)) (continued-right (searching k) k (λ _ _ _ _ → refl) t u s n []))
  (sym (trans (search-placed n [] (pair t u >>=ᵀ k) exhausted done) (ends _))))
