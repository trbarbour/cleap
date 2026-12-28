{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32H, the theorems. A tree fits some blocks if it has what they give. Both ways to make a tree
-- give one that fits, and every change keeps it so. With any tree that fits, the rows are CA30H's and the
-- replies CA31T's, for any number of levels, any numbers and any cut. And a tree is small: it has fewer
-- than 2^d levels with both halves, whatever was asked. The levels that are passed and the blocks in its
-- lists have limits as well.
module CA32H.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; Decisions)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-mono ; +-suc ; +-zero ; +-assoc ; +-comm)
open import CA13H.Language using (Val)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA15A.Translate using (row)
open import CA15C.Finite using (size)
open import CA19B.Plan using (Plan ; tree)
open import CA22G.Exact using (_!_)
open import CA25F.Exact using (successes)
open import CA27P.Merge using (Solved ; Weighed ; Later ; weight ; labels ; aside ; going ; allows ; put-if)
open import CA29G.Route using (solved)
open import CA30H.Batch
open import CA31H.Chunks using (Blocks ; Chunk ; all-of ; flat ; one-more-than)
open import CA31T.Exact using (one-index-successes)
open import CA31T.Index using (Index) renaming (made to made-index)
open import CA31T.Readers using (led ; replies ; indexed-pages ; with-one-index)
open import CA32H.Levels
open import CA32H.Pages
open import CA32H.Size

private variable
  A B P Q R S X : Set

------------------------------------------------------------------------
-- 1. Batches that answer alike, whatever is asked

Alike : Batch Q R → Batch Q R → Set
Alike {Q = Q} b c = (qs : List Q) → b qs ≡ c qs

private
  two : {X Y Z : Set} (w : X → Y → Z) {x x′ : X} {y y′ : Y} → x ≡ x′ → y ≡ y′ → w x y ≡ w x′ y′
  two w refl refl = refl

  if-asked-alike : {b c : Batch Q R} → Alike b c → Alike (if-asked b) (if-asked c)
  if-asked-alike h []       = refl
  if-asked-alike h (q ∷ qs) = h (q ∷ qs)

divided-alike : (d : Q → P ⊎ S) {b b′ : Batch P R} {c c′ : Batch S R} → Alike b b′ → Alike c c′ → Alike (divided d b c) (divided d b′ c′)
divided-alike d h k qs = cong (onto d qs) (two (woven (map d qs)) (if-asked-alike h (lefts (map d qs))) (if-asked-alike k (rights (map d qs))))

------------------------------------------------------------------------
-- 2. Trees that fit

module _ {X : Set} where

  Fits : {d n r : Nat} → Halves X d n r → Val n → Left n r X → Set
  Fits         (end ys)      θ xs = ys ≡ xs
  Fits {n = n} (pass w b t)  θ xs = (w ≡ weight (going n θ false xs)) × Fits t (θ , b) (going n θ b xs)
  Fits {n = n} (halve w ys l h) θ xs = (ys ≡ xs) × (w ≡ weight (going n θ false xs)) × (Fits l (θ , false) (going n θ false xs) × Fits h (θ , true) (going n θ true xs))

  fits-root : (d n r : Nat) → Tree {X} d n r → Root {X} n r → Set
  fits-root d zero    r t (_ , xs) = Fits t tt xs
  fits-root d (suc n) r t R        = fits-root d n (suc r) t R

  first-fit : (d n r : Nat) (θ : Val n) (xs : Left n r X) → Fits (first-levels d n r θ xs) θ xs
  first-fit zero    n r       θ xs = refl
  first-fit (suc d) n zero    θ xs = refl
  first-fit (suc d) n (suc r) θ xs = refl , refl , first-fit d (suc n) r (θ , false) (going n θ false xs) , first-fit d (suc n) r (θ , true) (going n θ true xs)

  followed-fits : (d n r : Nat) (ks : List Nat) (θ : Val n) (xs : Left n r X) → Fits (followed d n r ks θ xs) θ xs
  followed-fits d n zero    ks       θ xs = refl
  followed-fits d n (suc r) []       θ xs = refl
  followed-fits d n (suc r) (_ ∷ []) θ xs = refl
  followed-fits d n (suc r) (i ∷ j ∷ ks) θ xs with lefts (map (below (weight (going n θ false xs))) (i ∷ j ∷ ks)) | rights (map (below (weight (going n θ false xs))) (i ∷ j ∷ ks))
  ... | ls | [] = refl , followed-fits d (suc n) r ls (θ , false) (going n θ false xs)
  ... | [] | k ∷ rs = refl , followed-fits d (suc n) r (k ∷ rs) (θ , true) (going n θ true xs)
  followed-fits zero    n (suc r) (i ∷ j ∷ ks) θ xs | l ∷ ls | k ∷ rs = refl
  followed-fits (suc d) n (suc r) (i ∷ j ∷ ks) θ xs | l ∷ ls | k ∷ rs = refl , refl , followed-fits d (suc n) r (l ∷ ls) (θ , false) (going n θ false xs) , followed-fits d (suc n) r (k ∷ rs) (θ , true) (going n θ true xs)

  lowered-fits : {d n r : Nat} (t : Halves X d n r) (θ : Val n) (xs : Left n r X) → Fits t θ xs → Fits (lowered t θ xs) θ xs
  lowered-fits         (end _)                   θ xs h           = h
  lowered-fits {n = n} (pass w b t)              θ xs (e , h)     = e , lowered-fits t (θ , b) (going n θ b xs) h
  lowered-fits         (halve {d = zero} w ys l r)  θ xs (h , _)     = h
  lowered-fits {n = n} (halve {d = suc d} w ys l r) θ xs (refl , e , h , k) = refl , e , lowered-fits l (θ , false) (going n θ false xs) h , lowered-fits r (θ , true) (going n θ true xs) k

  updated-fits : {d n r : Nat} (t : Halves X d n r) (ks : List Nat) (θ : Val n) (xs : Left n r X) → Fits t θ xs → Fits (updated t ks θ xs) θ xs
  updated-fits {d} {n} {r} (end _) ks θ xs refl = followed-fits d n r ks θ xs
  updated-fits {d} {n} {suc r} (pass w false t) ks θ xs (e , h) with lefts (map (below w) ks) | rights (map (below w) ks)
  ... | []     | []     = e , h
  ... | l ∷ ls | []     = e , updated-fits t (l ∷ ls) (θ , false) (going n θ false xs) h
  updated-fits {zero}  {n} {suc r} (pass w false t) ks θ xs (e , h) | [] | k ∷ rs = refl
  updated-fits {suc d} {n} {suc r} (pass w false t) ks θ xs (e , h) | [] | k ∷ rs =
    refl , e , lowered-fits (updated t [] (θ , false) (going n θ false xs)) (θ , false) (going n θ false xs) (updated-fits t [] (θ , false) (going n θ false xs) h) , followed-fits d (suc n) r (k ∷ rs) (θ , true) (going n θ true xs)
  updated-fits {zero}  {n} {suc r} (pass w false t) ks θ xs (e , h) | l ∷ ls | k ∷ rs = refl
  updated-fits {suc d} {n} {suc r} (pass w false t) ks θ xs (e , h) | l ∷ ls | k ∷ rs =
    refl , e , lowered-fits (updated t (l ∷ ls) (θ , false) (going n θ false xs)) (θ , false) (going n θ false xs) (updated-fits t (l ∷ ls) (θ , false) (going n θ false xs) h) , followed-fits d (suc n) r (k ∷ rs) (θ , true) (going n θ true xs)
  updated-fits {d} {n} {suc r} (pass w true t) ks θ xs (e , h) with lefts (map (below w) ks) | rights (map (below w) ks)
  ... | []     | []     = e , h
  ... | []     | k ∷ rs = e , updated-fits t (k ∷ rs) (θ , true) (going n θ true xs) h
  updated-fits {zero}  {n} {suc r} (pass w true t) ks θ xs (e , h) | l ∷ ls | rs = refl
  updated-fits {suc d} {n} {suc r} (pass w true t) ks θ xs (e , h) | l ∷ ls | rs =
    refl , e , followed-fits d (suc n) r (l ∷ ls) (θ , false) (going n θ false xs) , lowered-fits (updated t rs (θ , true) (going n θ true xs)) (θ , true) (going n θ true xs) (updated-fits t rs (θ , true) (going n θ true xs) h)
  updated-fits {suc d} {n} {suc r} (halve w ys l r′) ks θ xs (refl , e , h , k) with lefts (map (below w) ks) | rights (map (below w) ks)
  ... | []     | []     = refl , e , h , k
  ... | j ∷ ls | []     = refl , e , updated-fits l (j ∷ ls) (θ , false) (going n θ false xs) h , k
  ... | []     | i ∷ rs = refl , e , h , updated-fits r′ (i ∷ rs) (θ , true) (going n θ true xs) k
  ... | j ∷ ls | i ∷ rs = refl , e , updated-fits l (j ∷ ls) (θ , false) (going n θ false xs) h , updated-fits r′ (i ∷ rs) (θ , true) (going n θ true xs) k

  top-fits : (d n r : Nat) (R : Root {X} n r) → fits-root d n r (top-levels {X} d n r R) R
  top-fits d zero    r (_ , xs) = first-fit d zero r tt xs
  top-fits d (suc n) r R        = top-fits d n (suc r) R

  none-fits : (d n r : Nat) (R : Root {X} n r) → fits-root d n r (no-levels {X} d n r R) R
  none-fits d zero    r (_ , _) = refl
  none-fits d (suc n) r R       = none-fits d n (suc r) R

  next-fits : (d n r : Nat) (R : Root {X} n r) (t : Tree {X} d n r) (ks : List Nat) → fits-root d n r t R → fits-root d n r (next-tree {X} d n r R t ks) R
  next-fits d zero    r (w , xs) t ks h with lefts (map (below w) ks)
  ... | []     = h
  ... | j ∷ js = updated-fits t (j ∷ js) tt xs h
  next-fits d (suc n) r R t ks h = next-fits d n (suc r) R t ks h

------------------------------------------------------------------------
-- 3. The rows, for any label, any continuation and any tree that fits

module _ {X R : Set} where

  through-right : {d n r : Nat} (t : Halves X d n r) (θ : Val n) (xs : Left n r X) (next : Final n r X R) → Fits t θ xs → Alike (through t θ xs next) (onward n r θ xs next)
  through-right         (end _)          θ xs next refl          ks = refl
  through-right {n = n} (pass _ false t) θ xs next (refl , h)       = divided-alike (below (weight (going n θ false xs))) (through-right t (θ , false) (going n θ false xs) next h) (λ _ → refl)
  through-right {n = n} (pass _ true t)  θ xs next (refl , h)       = divided-alike (below (weight (going n θ false xs))) (λ _ → refl) (through-right t (θ , true) (going n θ true xs) next h)
  through-right {n = n} (halve _ _ l r)  θ xs next (refl , refl , h , k)   = divided-alike (below (weight (going n θ false xs)))
    (through-right l (θ , false) (going n θ false xs) next h) (through-right r (θ , true) (going n θ true xs) next k)

  answers-right : (d n r : Nat) (bs : List (Solved n (Weighed (Carried n r X)))) (t : Tree {X} d n r) (next : Final n r X R) → fits-root d n r t (root n r bs)
                → Alike (answers d n r (root n r bs) t next) (picks n bs λ θ xs → onward n r θ xs next)
  answers-right d zero    r bs t next h = divided-alike (below (weight (labels bs))) (through-right t tt (labels bs) next h) (λ _ → refl)
  answers-right d (suc n) r bs t next h = answers-right d n (suc r) (map aside bs) t next h

rows-right : (d m : Nat) (bs : List (Solved m (Weighed X))) (t : Tree d m zero) → fits-root d m zero t (root m zero bs) → Alike (rows-from d m (root m zero bs) t) (rows-of m bs)
rows-right d m bs t = answers-right d m zero bs t λ θ → at-row (row m θ)

------------------------------------------------------------------------
-- 4. THE REPLIES. `d` may be 0, or more than there are requested keys.

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  module _ {d : Nat} (I : Index m ws δ p) (bs : Blocks m ws δ f p) where
    private
      All = root m zero bs

    replies-same : (t : Levels m ws δ f p d) → fits-root d m zero t All → (ks : List Nat) → replies-from m ws δ f p I All t ks ≡ replies m ws δ f p (Index.shared I) bs ks
    replies-same t h ks = cong (λ as → go (listed ks as)) (rows-right d m bs t h ks)
      where
      go : List _ → List _
      go rs = listed rs (own (led m ws δ f p (Index.shared I)) rs)

    steady-exact : (t : Levels m ws δ f p d) → fits-root d m zero t All → (cs : List (Chunk Nat)) → steady-pages m ws δ f p I All t cs ≡ indexed-pages m ws δ f p I bs cs
    steady-exact t h []       = refl
    steady-exact t h (c ∷ cs) = two _∷_ (replies-same t h (all-of c)) (steady-exact t h cs)

    -- Whatever tree a chunk leaves behind
    following-exact : (t : Levels m ws δ f p d) → fits-root d m zero t All → (js : List Nat) (cs : List (Chunk Nat)) → following-pages m ws δ f p I All t js cs ≡ indexed-pages m ws δ f p I bs cs
    following-exact t h js []       = refl
    following-exact t h js (c ∷ cs) = two _∷_ (replies-same t′ k (all-of c)) (following-exact t′ k (all-of c) cs)
      where
      t′ = next-tree d m zero All t (js ++ all-of c)
      k = next-fits d m zero All t (js ++ all-of c) h

  top-levels-exact : (d s : Nat) (ks : List Nat) → with-top-levels m ws δ f p d s ks ≡ with-one-index m ws δ f p s ks
  top-levels-exact d s ks = cong flat (steady-exact (made-index m ws δ p) bs (top-levels d m zero (root m zero bs)) (top-fits d m zero (root m zero bs)) (one-more-than s ks))
    where bs = solved m ws δ f p

  following-levels-exact : (d s : Nat) (ks : List Nat) → with-following-levels m ws δ f p d s ks ≡ with-one-index m ws δ f p s ks
  following-levels-exact d s ks = cong flat (following-exact (made-index m ws δ p) bs (no-levels d m zero (root m zero bs)) (none-fits d m zero (root m zero bs)) [] (one-more-than s ks))
    where bs = solved m ws δ f p

  -- So they are the search's own successes with these numbers.
  top-levels-successes : (d s : Nat) (ks : List Nat) → with-top-levels m ws δ f p d s ks ≡ map (successes m ws f δ (tree p) !_) ks
  top-levels-successes d s ks = trans (top-levels-exact d s ks) (one-index-successes m ws δ f p s ks)

  following-levels-successes : (d s : Nat) (ks : List Nat) → with-following-levels m ws δ f p d s ks ≡ map (successes m ws f δ (tree p) !_) ks
  following-levels-successes d s ks = trans (following-levels-exact d s ks) (one-index-successes m ws δ f p s ks)

------------------------------------------------------------------------
-- 5. HOW LARGE A TREE IS, without the index, the blocks' own contents and the replies

private
  one-more : (n : Nat) → n ≤ suc n
  one-more zero    = tt
  one-more (suc n) = one-more n

  times-mono : (d a b : Nat) → a ≤ b → times d a ≤ times d b
  times-mono zero    a b l = l
  times-mono (suc d) a b l = +-mono (times d a) (times d b) (times d a) (times d b) (times-mono d a b l) (times-mono d a b l)

  at-least : (d a : Nat) → a ≤ times d a
  at-least zero    a = ≤-refl a
  at-least (suc d) a = subst (_≤ times d a + times d a) (+-zero a) (+-mono a (times d a) 0 (times d a) (at-least d a) tt)

  times-suc : (d a : Nat) → suc (times d a) ≤ times d (suc a)
  times-suc zero    a = ≤-refl a
  times-suc (suc d) a = +-mono (suc (times d a)) (times d (suc a)) (times d a) (times d (suc a)) (times-suc d a) (times-mono d a (suc a) (one-more a))

module _ {X : Set} where

  -- By the type alone, so for every tree: fewer than 2^d, and also fewer than 2^r
  few-halvings : {d n r : Nat} (t : Halves X d n r) → (suc (halvings t) ≤ times d 1) × (suc (halvings t) ≤ times r 1)
  few-halvings {d} {r = r} (end _) = at-least d 1 , at-least r 1
  few-halvings {d} (pass {r = r} _ _ t) = fst (few-halvings t) , ≤-trans (suc (halvings t)) (times r 1) (times r 1 + times r 1) (snd (few-halvings t))
    (subst (_≤ times r 1 + times r 1) (+-zero (times r 1)) (+-mono (times r 1) (times r 1) 0 (times r 1) (≤-refl (times r 1)) tt))
  few-halvings (halve {d} {r = r} _ _ l h) = both d (fst (few-halvings l)) (fst (few-halvings h)) , both r (snd (few-halvings l)) (snd (few-halvings h))
    where
    both : (k : Nat) → suc (halvings l) ≤ times k 1 → suc (halvings h) ≤ times k 1 → suc (suc (halvings l + halvings h)) ≤ times k 1 + times k 1
    both k p q = subst (_≤ times k 1 + times k 1) (cong suc (+-suc (halvings l) (halvings h))) (+-mono (suc (halvings l)) (times k 1) (suc (halvings h)) (times k 1) p q)

  -- On each of at most 2^d ways, no more than there are requested keys
  few-passed : {d n r : Nat} (t : Halves X d n r) → passed t ≤ times d r
  few-passed         (end _)              = tt
  few-passed {d}     (pass {r = r} _ _ t) = ≤-trans (suc (passed t)) (suc (times d r)) (times d (suc r)) (few-passed t) (times-suc d r)
  few-passed (halve {d} {r = r} _ _ l h) = +-mono (passed l) (times d (suc r)) (passed h) (times d (suc r)) (side l) (side h)
    where
    side : {n : Nat} (t : Halves X d n r) → passed t ≤ times d (suc r)
    side t = ≤-trans (passed t) (times d r) (times d (suc r)) (few-passed t) (times-mono d r (suc r) (one-more r))

  going-fewer : (n : Nat) (θ : Val n) (b : Bool) (xs : List (Weighed (Later n X))) → size (going n θ b xs) ≤ size xs
  going-fewer n θ b []                 = tt
  going-fewer n θ b ((_ , h , x) ∷ xs) = by (allows n h θ b)
    where
    by : (c : Bool) → size (put-if c x (going n θ b xs)) ≤ suc (size xs)
    by true  = going-fewer n θ b xs
    by false = ≤-trans (size (going n θ b xs)) (size xs) (suc (size xs)) (going-fewer n θ b xs) (one-more (size xs))

module _ {X : Set} where

  private
    -- Every list in the tree has at most `z` blocks. There are fewer than 2^(d+1) lists.
    lists : {d n r : Nat} (t : Halves X d n r) (θ : Val n) (xs : Left n r X) (z : Nat) → Fits t θ xs → size xs ≤ z → entries t + z ≤ times d (z + z)
    lists {d} (end _) θ xs z refl l = ≤-trans (size xs + z) (z + z) (times d (z + z)) (+-mono (size xs) z z z l (≤-refl z)) (at-least d (z + z))
    lists {n = n} (pass _ b t) θ xs z (_ , h) l = lists t (θ , b) (going n θ b xs) z h (≤-trans (size (going n θ b xs)) (size xs) z (going-fewer n θ b xs) l)
    lists {n = n} (halve {d} _ ys l r) θ xs z (refl , _ , h , k) m =
      subst (_≤ times d (z + z) + times d (z + z)) (moved (size ys) (entries l) (entries r))
        (≤-trans (size ys + ((entries l + entries r) + z)) (z + ((entries l + entries r) + z)) (times d (z + z) + times d (z + z)) (+-mono (size ys) z _ _ m (≤-refl ((entries l + entries r) + z)))
          (subst (_≤ times d (z + z) + times d (z + z)) (paired (entries l) (entries r)) (+-mono (entries l + z) (times d (z + z)) (entries r + z) (times d (z + z)) (side false l h) (side true r k))))
      where
      side : (b : Bool) (t : Halves X d (suc n) _) → Fits t (θ , b) (going n θ b ys) → entries t + z ≤ times d (z + z)
      side b t h = lists t (θ , b) (going n θ b ys) z h (≤-trans (size (going n θ b ys)) (size ys) z (going-fewer n θ b ys) m)
      moved : (a b c : Nat) → a + ((b + c) + z) ≡ (a + (b + c)) + z
      moved a b c = sym (+-assoc a (b + c) z)
      paired : (a b : Nat) → (a + z) + (b + z) ≡ z + ((a + b) + z)
      paired a b = trans (cong (_+ (b + z)) (+-comm a z)) (trans (+-assoc z a (b + z)) (cong (z +_) (sym (+-assoc a b z))))

  -- Fewer than 2^(d+1) times as many as there are blocks, for every tree that fits them
  few-entries : {d n r : Nat} (t : Halves X d n r) (θ : Val n) (xs : Left n r X) → Fits t θ xs → entries t + size xs ≤ times d (size xs + size xs)
  few-entries t θ xs h = lists t θ xs (size xs) h (≤-refl (size xs))

  -- The same for the whole tree
  kept-halvings : (d n r : Nat) (t : Tree {X} d n r) → suc (measured halvings d n r t) ≤ times d 1
  kept-halvings d zero    r t = fst (few-halvings t)
  kept-halvings d (suc n) r t = kept-halvings d n (suc r) t

  kept-passed : (d n r : Nat) (t : Tree {X} d n r) → measured passed d n r t ≤ times d (n + r)
  kept-passed d zero    r t = few-passed t
  kept-passed d (suc n) r t = subst (λ k → measured passed d n (suc r) t ≤ times d k) (+-suc n r) (kept-passed d n (suc r) t)

  private
    size-map : {A B : Set} (g : A → B) (as : List A) → size (map g as) ≡ size as
    size-map g []       = refl
    size-map g (_ ∷ as) = cong suc (size-map g as)

  kept-entries : (d n r : Nat) (bs : List (Solved n (Weighed (Carried n r X)))) (t : Tree {X} d n r) → fits-root d n r t (root n r bs) → measured entries d n r t + size bs ≤ times d (size bs + size bs)
  kept-entries d zero    r bs t h = subst (λ k → entries t + k ≤ times d (k + k)) (size-map snd bs) (few-entries t tt (labels bs) h)
  kept-entries d (suc n) r bs t h = subst (λ k → measured entries d n (suc r) t + k ≤ times d (k + k)) (size-map aside bs) (kept-entries d n (suc r) (map aside bs) t h)
