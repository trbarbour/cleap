{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33H, the theorems.
--
-- * Whatever gives way, the tree fits its blocks. So the replies are those without any kept level, for
--   any numbers of levels, of earlier chunks and of uses that a half needs, and any cut.
-- * After each chunk, both halves of every kept level have the uses they need, counted in the window. So
--   what isn't used any more is gone, whatever was asked before.
-- * So the tree has no more kept levels than the window's numbers can use. CA32H's limits, which come from
--   the type of a tree and don't look at the window, hold as well.
module CA33H.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl ; Decisions)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-mono ; +-suc ; +-comm ; +-assoc)
open import CA13H.Language using (Val)
open import CA14C.Program using (Keys ; Bits ; map)
open import CA15C.Finite using (size)
open import CA19B.Plan using (Plan ; tree)
open import CA22G.Exact using (_!_)
open import CA25F.Exact using (successes)
open import CA27P.Merge using (weight ; going)
open import CA29G.Route using (solved)
open import CA30H.Batch using (lefts ; rights ; below)
open import CA31H.Chunks using (Blocks ; Chunk ; all-of ; flat ; one-more-than)
open import CA31T.Exact using (one-index-successes)
open import CA31T.Index using (Index) renaming (made to made-index)
open import CA31T.Readers using (indexed-pages ; with-one-index)
open import CA32H.Exact using (Fits ; fits-root ; lowered-fits ; none-fits ; replies-same ; kept-halvings)
open import CA32H.Levels
open import CA32H.Pages using (Levels ; replies-from)
open import CA32H.Size
open import CA33H.Pages
open import CA33H.Policy

private variable
  A B : Set

private
  two : {X Y Z : Set} (w : X → Y → Z) {x x′ : X} {y y′ : Y} → x ≡ x′ → y ≡ y′ → w x y ≡ w x′ y′
  two w refl refl = refl

------------------------------------------------------------------------
-- 1. Every change gives a tree that fits.

module _ {X : Set} where

  raised-fits : {d n r : Nat} (t : Halves X d n r) (θ : Val n) (xs : Left n r X) → Fits t θ xs → Fits (raised t) θ xs
  raised-fits         (end _)        θ xs h               = h
  raised-fits {n = n} (pass w b t)   θ xs (e , h)         = e , raised-fits t (θ , b) (going n θ b xs) h
  raised-fits {n = n} (halve w ys l r) θ xs (e , f , h , k) = e , f , raised-fits l (θ , false) (going n θ false xs) h , raised-fits r (θ , true) (going n θ true xs) k

  module _ (u : Nat) where

    grown-fits : (d n r : Nat) (ks : List Nat) (θ : Val n) (xs : Left n r X) → Fits (grown u d n r ks θ xs) θ xs
    grown-fits d n zero    ks θ xs = refl
    grown-fits d n (suc r) ks θ xs with lefts (map (below (weight (going n θ false xs))) ks) | rights (map (below (weight (going n θ false xs))) ks)
    ... | ls | rs with reaches u ls | reaches u rs
    grown-fits zero    n (suc r) ks θ xs | ls | rs | true  | true  = refl
    grown-fits (suc d) n (suc r) ks θ xs | ls | rs | true  | true  = refl , refl , grown-fits d (suc n) r ls (θ , false) (going n θ false xs) , grown-fits d (suc n) r rs (θ , true) (going n θ true xs)
    grown-fits d       n (suc r) ks θ xs | ls | rs | true  | false = refl , grown-fits d (suc n) r ls (θ , false) (going n θ false xs)
    grown-fits d       n (suc r) ks θ xs | ls | rs | false | true  = refl , grown-fits d (suc n) r rs (θ , true) (going n θ true xs)
    grown-fits d       n (suc r) ks θ xs | ls | rs | false | false = refl

    renewed-fits : {d n : Nat} (r : Nat) (t : Halves X d n r) (ks : List Nat) (θ : Val n) (xs : Left n r X) → Fits t θ xs → Fits (renewed u r t ks θ xs) θ xs
    renewed-fits {d} {n} r (end _) ks θ xs refl = grown-fits d n r ks θ xs
    renewed-fits {d} {n} (suc r) (pass w b t) ks θ xs (e , h) with lefts (map (below w) ks) | rights (map (below w) ks)
    ... | ls | rs with reaches u ls | reaches u rs
    renewed-fits {zero}  {n} (suc r) (pass w b t)     ks θ xs (e , h) | ls | rs | true | true = refl
    renewed-fits {suc d} {n} (suc r) (pass w false t) ks θ xs (e , h) | ls | rs | true | true =
      refl , e , renewed-fits r (lowered t (θ , false) (going n θ false xs)) ls (θ , false) (going n θ false xs) (lowered-fits t (θ , false) (going n θ false xs) h) , grown-fits d (suc n) r rs (θ , true) (going n θ true xs)
    renewed-fits {suc d} {n} (suc r) (pass w true t)  ks θ xs (e , h) | ls | rs | true | true =
      refl , e , grown-fits d (suc n) r ls (θ , false) (going n θ false xs) , renewed-fits r (lowered t (θ , true) (going n θ true xs)) rs (θ , true) (going n θ true xs) (lowered-fits t (θ , true) (going n θ true xs) h)
    renewed-fits {d} {n} (suc r) (pass w false t) ks θ xs (e , h) | ls | rs | true  | false = e , renewed-fits r t ls (θ , false) (going n θ false xs) h
    renewed-fits {d} {n} (suc r) (pass w true t)  ks θ xs (e , h) | ls | rs | true  | false = e , grown-fits d (suc n) r ls (θ , false) (going n θ false xs)
    renewed-fits {d} {n} (suc r) (pass w false t) ks θ xs (e , h) | ls | rs | false | true  = e , grown-fits d (suc n) r rs (θ , true) (going n θ true xs)
    renewed-fits {d} {n} (suc r) (pass w true t)  ks θ xs (e , h) | ls | rs | false | true  = e , renewed-fits r t rs (θ , true) (going n θ true xs) h
    renewed-fits {d} {n} (suc r) (pass w b t)     ks θ xs (e , h) | ls | rs | false | false = refl
    renewed-fits {suc d} {n} (suc r) (halve w ys l r′) ks θ xs (refl , e , h , k) with lefts (map (below w) ks) | rights (map (below w) ks)
    ... | ls | rs with reaches u ls | reaches u rs
    ... | true  | true  = refl , e , renewed-fits r l ls (θ , false) (going n θ false xs) h , renewed-fits r r′ rs (θ , true) (going n θ true xs) k
    ... | true  | false = e , renewed-fits r (raised l) ls (θ , false) (going n θ false xs) (raised-fits l (θ , false) (going n θ false xs) h)
    ... | false | true  = e , renewed-fits r (raised r′) rs (θ , true) (going n θ true xs) (raised-fits r′ (θ , true) (going n θ true xs) k)
    ... | false | false = refl

    renewed-tree-fits : (d n r : Nat) (R : Root {X} n r) (t : Tree {X} d n r) (ks : List Nat) → fits-root d n r t R → fits-root d n r (renewed-tree u d n r R t ks) R
    renewed-tree-fits d zero    r (w , xs) t ks h = renewed-fits r t (lefts (map (below w) ks)) tt xs h
    renewed-tree-fits d (suc n) r R t ks h        = renewed-tree-fits d n (suc r) R t ks h

------------------------------------------------------------------------
-- 2. THE REPLIES

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- For every tree to begin with, every list of earlier numbers and every sequence of chunks
  replacing-exact : {d : Nat} (w u : Nat) (I : Index m ws δ p) (bs : Blocks m ws δ f p) (t : Levels m ws δ f p d) → fits-root d m zero t (root m zero bs) → (old : List (List Nat)) (cs : List (Chunk Nat)) →
                    replacing-pages m ws δ f p w u I (root m zero bs) t old cs ≡ indexed-pages m ws δ f p I bs cs
  replacing-exact w u I bs t h old []       = refl
  replacing-exact {d} w u I bs t h old (c ∷ cs) = two _∷_ (replies-same m ws δ f p I bs t′ k (all-of c)) (replacing-exact w u I bs t′ k (newest w (all-of c ∷ old)) cs)
    where
    t′ = renewed-tree u d m zero (root m zero bs) t (flat (all-of c ∷ old))
    k = renewed-tree-fits u d m zero (root m zero bs) t (flat (all-of c ∷ old)) h

  replacement-exact : (d w u s : Nat) (ks : List Nat) → with-replacement m ws δ f p d w u s ks ≡ with-one-index m ws δ f p s ks
  replacement-exact d w u s ks = cong flat (replacing-exact w u (made-index m ws δ p) bs (no-levels d m zero (root m zero bs)) (none-fits d m zero (root m zero bs)) [] (one-more-than s ks))
    where bs = solved m ws δ f p

  -- So they are the search's own successes with these numbers.
  replacement-successes : (d w u s : Nat) (ks : List Nat) → with-replacement m ws δ f p d w u s ks ≡ map (successes m ws f δ (tree p) !_) ks
  replacement-successes d w u s ks = trans (replacement-exact d w u s ks) (one-index-successes m ws δ f p s ks)

------------------------------------------------------------------------
-- 3. NOTHING IDLE IS KEPT.

-- Each half of a kept level has at least `u` of the numbers. A level that is passed has them on its side.
In-use : {X : Set} (u : Nat) {d n r : Nat} → Halves X d n r → List Nat → Set
In-use u (end _)          ks = ⊤
In-use u (pass w false t) ks = (reaches u (lefts (map (below w) ks)) ≡ true) × In-use u t (lefts (map (below w) ks))
In-use u (pass w true t)  ks = (reaches u (rights (map (below w) ks)) ≡ true) × In-use u t (rights (map (below w) ks))
In-use u (halve w _ l h)  ks = ((reaches u (lefts (map (below w) ks)) ≡ true) × (reaches u (rights (map (below w) ks)) ≡ true)) × (In-use u l (lefts (map (below w) ks)) × In-use u h (rights (map (below w) ks)))

module _ {X : Set} (u : Nat) where

  grown-used : (d n r : Nat) (ks : List Nat) (θ : Val n) (xs : Left n r X) → In-use u (grown u d n r ks θ xs) ks
  grown-used d n zero    ks θ xs = tt
  grown-used d n (suc r) ks θ xs with reaches u (lefts (map (below (weight (going n θ false xs))) ks)) in e | reaches u (rights (map (below (weight (going n θ false xs))) ks)) in f
  grown-used zero    n (suc r) ks θ xs | true  | true  = tt
  grown-used (suc d) n (suc r) ks θ xs | true  | true  = (e , f) , grown-used d (suc n) r _ (θ , false) (going n θ false xs) , grown-used d (suc n) r _ (θ , true) (going n θ true xs)
  grown-used d       n (suc r) ks θ xs | true  | false = e , grown-used d (suc n) r _ (θ , false) (going n θ false xs)
  grown-used d       n (suc r) ks θ xs | false | true  = f , grown-used d (suc n) r _ (θ , true) (going n θ true xs)
  grown-used d       n (suc r) ks θ xs | false | false = tt

  -- Whatever the old tree was
  renewed-used : {d n : Nat} (r : Nat) (t : Halves X d n r) (ks : List Nat) (θ : Val n) (xs : Left n r X) → In-use u (renewed u r t ks θ xs) ks
  renewed-used {d} {n} r (end ys) ks θ xs = grown-used d n r ks θ ys
  renewed-used {d} {n} (suc r) (pass w b t) ks θ xs with reaches u (lefts (map (below w) ks)) in e | reaches u (rights (map (below w) ks)) in f
  renewed-used {zero}  {n} (suc r) (pass w b t)     ks θ xs | true  | true  = tt
  renewed-used {suc d} {n} (suc r) (pass w false t) ks θ xs | true  | true  = (e , f) , renewed-used r (lowered t (θ , false) (going n θ false xs)) _ (θ , false) (going n θ false xs) , grown-used d (suc n) r _ (θ , true) (going n θ true xs)
  renewed-used {suc d} {n} (suc r) (pass w true t)  ks θ xs | true  | true  = (e , f) , grown-used d (suc n) r _ (θ , false) (going n θ false xs) , renewed-used r (lowered t (θ , true) (going n θ true xs)) _ (θ , true) (going n θ true xs)
  renewed-used {d} {n} (suc r) (pass w false t) ks θ xs | true  | false = e , renewed-used r t _ (θ , false) (going n θ false xs)
  renewed-used {d} {n} (suc r) (pass w true t)  ks θ xs | true  | false = e , grown-used d (suc n) r _ (θ , false) (going n θ false xs)
  renewed-used {d} {n} (suc r) (pass w false t) ks θ xs | false | true  = f , grown-used d (suc n) r _ (θ , true) (going n θ true xs)
  renewed-used {d} {n} (suc r) (pass w true t)  ks θ xs | false | true  = f , renewed-used r t _ (θ , true) (going n θ true xs)
  renewed-used {d} {n} (suc r) (pass w b t)     ks θ xs | false | false = tt
  renewed-used {suc d} {n} (suc r) (halve w ys l h) ks θ xs with reaches u (lefts (map (below w) ks)) in e | reaches u (rights (map (below w) ks)) in f
  ... | true  | true  = (e , f) , renewed-used r l _ (θ , false) (going n θ false ys) , renewed-used r h _ (θ , true) (going n θ true ys)
  ... | true  | false = e , renewed-used r (raised l) _ (θ , false) (going n θ false ys)
  ... | false | true  = f , renewed-used r (raised h) _ (θ , true) (going n θ true ys)
  ... | false | false = tt

  ----------------------------------------------------------------------
  -- 4. So there are few kept levels.

  private
    enough : (v : Nat) (ks : List Nat) → reaches v ks ≡ true → v ≤ size ks
    enough zero    ks       e = tt
    enough (suc v) []       ()
    enough (suc v) (_ ∷ ks) e = enough v ks e

    all-sides : (w : Nat) (ks : List Nat) → size (lefts (map (below w) ks)) + size (rights (map (below w) ks)) ≡ size ks
    all-sides w []       = refl
    all-sides w (k ∷ ks) with below w k
    ... | inl _ = cong suc (all-sides w ks)
    ... | inr _ = trans (+-suc (size (lefts (map (below w) ks))) (size (rights (map (below w) ks)))) (cong suc (all-sides w ks))

    side-left : (w : Nat) (ks : List Nat) → size (lefts (map (below w) ks)) ≤ size ks
    side-left w ks = subst (size (lefts (map (below w) ks)) ≤_) (all-sides w ks) (first (size (lefts (map (below w) ks))) (size (rights (map (below w) ks))))
      where
      first : (a b : Nat) → a ≤ a + b
      first zero    b = tt
      first (suc a) b = first a b

    side-right : (w : Nat) (ks : List Nat) → size (rights (map (below w) ks)) ≤ size ks
    side-right w ks = subst (size (rights (map (below w) ks)) ≤_) (all-sides w ks) (second (size (lefts (map (below w) ks))) (size (rights (map (below w) ks))))
      where
      second : (a b : Nat) → b ≤ a + b
      second a b = +-mono 0 a b b tt (≤-refl b)

  -- `u` for each way down the tree, and there is one more way than there are kept levels
  uses : Nat → Nat
  uses zero    = u
  uses (suc h) = uses h + u

  private
    uses-both : (a b : Nat) → uses a + uses b ≡ uses (suc (a + b))
    uses-both zero    b = +-comm u (uses b)
    uses-both (suc a) b = trans (moved (uses a) (uses b)) (cong (_+ u) (uses-both a b))
      where
      moved : (x y : Nat) → (x + u) + y ≡ (x + y) + u
      moved x y = trans (+-assoc x u y) (trans (cong (x +_) (+-comm u y)) (sym (+-assoc x y u)))

  few-ways : {d n r : Nat} (t : Halves X d n r) (ks : List Nat) → In-use u t ks → reaches u ks ≡ true → uses (halvings t) ≤ size ks
  few-ways (end _)          ks h             e = enough u ks e
  few-ways (pass w false t) ks (f , h)       e = ≤-trans (uses (halvings t)) (size (lefts (map (below w) ks))) (size ks) (few-ways t (lefts (map (below w) ks)) h f) (side-left w ks)
  few-ways (pass w true t)  ks (f , h)       e = ≤-trans (uses (halvings t)) (size (rights (map (below w) ks))) (size ks) (few-ways t (rights (map (below w) ks)) h f) (side-right w ks)
  few-ways (halve w _ l r)  ks ((f , g) , h , k) e = subst (_≤ size ks) (uses-both (halvings l) (halvings r)) (subst (uses (halvings l) + uses (halvings r) ≤_) (all-sides w ks)
    (+-mono (uses (halvings l)) (size (lefts (map (below w) ks))) (uses (halvings r)) (size (rights (map (below w) ks))) (few-ways l (lefts (map (below w) ks)) h f) (few-ways r (rights (map (below w) ks)) k g)))

  few-kept : {d n r : Nat} (t : Halves X d n r) (ks : List Nat) → In-use u t ks → (halvings t ≡ 0) ⊎ (uses (halvings t) ≤ size ks)
  few-kept t ks h with reaches u ks in e
  ... | true  = inr (few-ways t ks h e)
  ... | false = inl (none t h)
    where
    absurd : {B : Set} → reaches u ks ≡ true → B
    absurd g = by (trans (sym e) g)
      where
      by : {B : Set} → false ≡ true → B
      by ()
    more : (v : Nat) (is js : List Nat) → size is ≤ size js → reaches v is ≡ true → reaches v js ≡ true
    more zero    is       js       l g = refl
    more (suc v) []       js       l ()
    more (suc v) (_ ∷ is) []       ()
    more (suc v) (_ ∷ is) (_ ∷ js) l g = more v is js l g
    none : {d n r : Nat} (t : Halves X d n r) → In-use u t ks → halvings t ≡ 0
    none (end _)          h             = refl
    none (pass w false t) (f , _)       = absurd (more u (lefts (map (below w) ks)) ks (side-left w ks) f)
    none (pass w true t)  (f , _)       = absurd (more u (rights (map (below w) ks)) ks (side-right w ks) f)
    none (halve w _ _ _)  ((f , _) , _) = absurd (more u (lefts (map (below w) ks)) ks (side-left w ks) f)

  -- For the whole tree after a change, whatever it was before. `ks` is the window.
  few-after : (d n r : Nat) (R : Root {X} n r) (t : Tree {X} d n r) (ks : List Nat) → let h = measured halvings d n r (renewed-tree u d n r R t ks) in (h ≡ 0) ⊎ (uses h ≤ size ks)
  few-after d zero r (w , xs) t ks with few-kept (renewed u r t (lefts (map (below w) ks)) tt xs) (lefts (map (below w) ks)) (renewed-used r t (lefts (map (below w) ks)) tt xs)
  ... | inl e = inl e
  ... | inr l = inr (≤-trans (uses (halvings (renewed u r t (lefts (map (below w) ks)) tt xs))) (size (lefts (map (below w) ks))) (size ks) l (side-left w ks))
  few-after d (suc n) r R t ks = few-after d n (suc r) R t ks

  -- CA32H's limits, for any tree that fits: fewer than 2^d kept levels, and fewer than 2^(d+1) times the blocks in its lists
  by-type : (d n r : Nat) (R : Root {X} n r) (t : Tree {X} d n r) (ks : List Nat) → suc (measured halvings d n r (renewed-tree u d n r R t ks)) ≤ times d 1
  by-type d n r R t ks = kept-halvings d n r (renewed-tree u d n r R t ks)

-- No more than `w` lists of numbers are carried to the next chunk.
carried : {A : Set} (w : Nat) (old : List A) → size (newest w old) ≤ w
carried zero    old       = tt
carried (suc w) []        = tt
carried (suc w) (_ ∷ old) = carried w old
