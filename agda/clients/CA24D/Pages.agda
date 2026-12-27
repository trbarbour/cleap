{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24D, the pages of the labelled search, with either store. A client asks the search
-- of CA23C's labelled tree instead of the plain one. After any requests, each page has
--
--   erasure    the answers of the plain page, each with something beside it (`erased-page`)
--   evidence   the path of the very derivation that the certificate reads there
--              (`first-page`, `next-page`, CA19I.Stores.origin and origin₂)
--
-- Both hold on the second page too, so splitting a request keeps them.
module CA24D.Pages where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import CA10A.Answers using (founded; once)
open import CA10J.Linked
open import CA11F.Machine using (item; onto; length)
open import CA11F.Meaning using (++-assoc)
open import CA11J.Rounds hiding (serve-on)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores hiding (serve-on)
open import CA11J.RoundsStoresCertified
open import CA14G.Machine using (module Keep)
open import CA17A.Order using (readings)
open import CA17A.Served using (served-prefix)
open import CA17A.Sorting using (map; map-++)
open import CA17A.Words using (change; itemᶠ; waitingᶠ; searchᶠ; ask-change)
open import CA18A.Occurrences using (_‼_; place)
open import CA19I.Stores
open import CA23C.Origins using (Path; labelled)
open import CA24D.Projection

private variable
  A B : Set

------------------------------------------------------------------------
-- The search doesn't look at its answers, for requests

module _ (f : A → B) where

  changed : Session A → Session B
  changed (session ps ws) = session (map (itemᶠ f) ps) (map (waitingᶠ f) ws)

  changed-page : List A × Session A → List B × Session B
  changed-page (vs , x) = map f vs , changed x

  private
    onto-change : (vs ys : List A) → onto (map f vs) (map f ys) ≡ map f (onto vs ys)
    onto-change []       ys = refl
    onto-change (v ∷ vs) ys = onto-change vs (v ∷ ys)

    paused-change : (s : Keep.Search A) → paused (searchᶠ f s) ≡ changed-page (paused s)
    paused-change (Keep.search′ g (Keep.state vs ps ws)) = cong (_, session (map (itemᶠ f) ps) (map (waitingᶠ f) ws)) (onto-change vs [])

  more-changed : (r : Request) (x : Session A) → more r (changed x) ≡ changed-page (more r x)
  more-changed (k answers-within q) x@(session ps ws) = trans (more-is k q (changed x))
    (trans (cong paused (ask-change f by-one k q (resumed x))) (trans (paused-change (Keep.ask by-one k q (resumed x))) (cong changed-page (sym (more-is k q x)))))

  serve-changed : (rs : List Request) (x : Session A) → serve rs (changed x) ≡ changed-page (serve rs x)
  serve-changed []       x = refl
  serve-changed (r ∷ rs) x = trans (cong (CA11J.Rounds.serve-on rs) (more-changed r x)) (on (more r x))
    where
    on : (m : List A × Session A) → CA11J.Rounds.serve-on rs (changed-page m) ≡ changed-page (CA11J.Rounds.serve-on rs m)
    on (vs , y) = trans (cong (λ r → (map f vs ++ fst r) , snd r) (serve-changed rs y)) (cong (_, changed (snd (serve rs y))) (sym (map-++ f vs (fst (serve rs y)))))

erased-tree : (p : Path) (t : Tree A) → change snd (labelled p t) ≡ t
erased-tree p (ret v)        = refl
erased-tree p (choice i l r) = both-sides (erased-tree (false ∷ p) l) (erased-tree (true ∷ p) r)
  where
  both-sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
  both-sides refl refl = refl
erased-tree p fail           = refl

------------------------------------------------------------------------
-- Two pages of any tree, with either store

module _ (s : Keeping) (first : Nat) (t : Tree A) (rs rs′ : List Request) where

  -- What rs gave, and what rs′ gives that goes on from the session it left.
  first-of next-of : List A
  first-of = fst (serve-in s rs (by-rounds-in s first t))
  next-of  = fst (serve-in s rs′ (snd (serve-in s rs (by-rounds-in s first t))))

private
  -- They are those of the list.
  as-list : (s : Keeping) (first : Nat) (t : Tree A) (rs rs′ : List Request)
          → (first-of s first t rs rs′ ≡ fst (serve rs (by-rounds first t))) × (next-of s first t rs rs′ ≡ fst (serve rs′ (snd (serve rs (by-rounds first t)))))
  as-list s first t rs rs′ = fst one , fst (serve-alike s rs′ _ _ (snd one))
    where one = serve-alike s rs (by-rounds-in s first t) (by-rounds first t) (opened-alike-in s first t)

erased-page : (s : Keeping) (first : Nat) (t : Tree A) (rs rs′ : List Request)
            → (map snd (first-of s first (labelled [] t) rs rs′) ≡ first-of s first t rs rs′) × (map snd (next-of s first (labelled [] t) rs rs′) ≡ next-of s first t rs rs′)
erased-page {A} s first t rs rs′ =
  trans (cong (map snd) (fst here)) (trans (sym (cong fst one)) (sym (fst there))) ,
  trans (cong (map snd) (snd here)) (trans (sym (cong fst (serve-changed snd rs′ (snd (serve rs x))))) (trans (cong (λ m → fst (serve rs′ (snd m))) (sym one)) (sym (snd there))))
  where
  here  = as-list s first (labelled [] t) rs rs′
  there = as-list s first t rs rs′
  x : Session (Path × A)
  x = by-rounds first (labelled [] t)
  one : serve rs (by-rounds first t) ≡ changed-page snd (serve rs x)
  one = trans (cong (λ t → serve rs (by-rounds first t)) (sym (erased-tree [] t))) (serve-changed snd rs x)

------------------------------------------------------------------------
-- Lists

drop : Nat → List A → List A
drop zero    xs       = xs
drop (suc n) []       = []
drop (suc n) (x ∷ xs) = drop n xs

drop-map : (f : A → B) (n : Nat) (xs : List A) → drop n (map f xs) ≡ map f (drop n xs)
drop-map f zero    xs       = refl
drop-map f (suc n) []       = refl
drop-map f (suc n) (x ∷ xs) = drop-map f n xs

drop-++ : (xs ys : List A) → drop (length xs) (xs ++ ys) ≡ ys
drop-++ []       ys = refl
drop-++ (x ∷ xs) ys = drop-++ xs ys

length-map : (f : A → B) (xs : List A) → length (map f xs) ≡ length xs
length-map f []       = refl
length-map f (x ∷ xs) = cong suc (length-map f xs)

private
  drop-at : (n k : Nat) (xs : List A) → drop n xs ‼ k ≡ xs ‼ (n + k)
  drop-at zero    k xs       = refl
  drop-at (suc n) k []       = refl
  drop-at (suc n) k (x ∷ xs) = drop-at n k xs

  behind : {a b : A} {as bs : List A} → a ∷ as ≡ b ∷ bs → (a ≡ b) × (as ≡ bs)
  behind {a = a} e = cong (λ { (x ∷ _) → x ; [] → a }) e , cong (λ { (_ ∷ xs) → xs ; [] → [] }) e

  joined : {a b : A} {as bs : List A} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
  joined refl refl = refl

  just-once : {a b : A} → just a ≡ just b → a ≡ b
  just-once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  -- What a list has at every place that a reader names begins with what the reader says.
  begins : {D : A → Set} (os : List (Σ A D)) (xs : List A) (r : (v : A) → v ∈ xs → D v)
         → ((v : A) (m : v ∈ xs) → os ‼ place xs m ≡ just (v , r v m)) → Σ (List (Σ A D)) λ more → os ≡ readings {D = D} xs r ++ more
  begins os       []       r h = os , refl
  begins []       (x ∷ xs) r h = none (h x (inl refl))
    where
    none : {Y X : Set} {x : X} → nothing ≡ just x → Y
    none ()
  begins (o ∷ os) (x ∷ xs) r h = let more , e = begins os xs (λ v m → r v (inr m)) (λ v m → h v (inr m)) in more , joined (just-once (h x (inl refl))) e

  -- Two beginnings of one list that are equally long are equal.
  as-long : (xs ys : List A) {more more′ : List A} → length xs ≡ length ys → xs ++ more ≡ ys ++ more′ → xs ≡ ys
  as-long []       []       l e = refl
  as-long []       (_ ∷ _)  () e
  as-long (_ ∷ _)  []       () e
  as-long (x ∷ xs) (y ∷ ys) l e = joined (fst (behind e)) (as-long xs ys (cong (λ { zero → zero ; (suc n) → n }) l) (snd (behind e)))

  readings-length : {D : A → Set} (xs : List A) (r : (v : A) → v ∈ xs → D v) → length (readings {D = D} xs r) ≡ length xs
  readings-length []       r = refl
  readings-length (x ∷ xs) r = cong suc (readings-length xs (λ v m → r v (inr m)))

------------------------------------------------------------------------
-- The evidence of a certified program

module _ (s : Keeping) (p : Linked) (first : Nat) (rs rs′ : List Request) where

  private
    t = shape p
    Evidence : Val (ty p) → Set
    Evidence = _yields_ {ty p} (source p)

    -- The labelled pages are a stretch of the projected evidence.
    whole : Σ (List (Path × Val (ty p))) λ more → map (label p) (origins p first)
          ≡ first-of s first (labelled [] t) rs rs′ ++ (next-of s first (labelled [] t) rs rs′ ++ more)
    whole = let more , e = served-prefix-in s first (labelled [] t) (rs ++ rs′) in
      more , trans (sym (projected p first)) (trans e (trans (cong (_++ more) (serve-in-++ s rs rs′ (by-rounds-in s first (labelled [] t))))
        (++-assoc (first-of s first (labelled [] t) rs rs′) (next-of s first (labelled [] t) rs rs′) more)))

    equally-long : (xs : List (Path × Val (ty p))) {ys : List (Val (ty p))} → map snd xs ≡ ys → length xs ≡ length ys
    equally-long xs e = trans (sym (length-map snd xs)) (cong length e)

  -- What the certificate reads, position by position.
  evidence₁ evidence₂ : List (Origin p)
  evidence₁ = readings {D = Evidence} (page₁ s p first rs rs′) (λ v m → snd (origin s p first rs m))
  evidence₂ = readings {D = Evidence} (page₂ s p first rs rs′) (λ v m → snd (origin₂ s p first rs rs′ m))

  first-page : first-of s first (labelled [] t) rs rs′ ≡ map (label p) evidence₁
  first-page = as-long _ _
    (trans (equally-long _ (fst (erased-page s first t rs rs′))) (sym (trans (length-map (label p) evidence₁) (readings-length _ _))))
    (trans (sym (snd whole)) (trans (cong (map (label p)) (snd at)) (map-++ (label p) evidence₁ (fst at))))
    where
    at = begins {D = Evidence} (origins p first) (page₁ s p first rs rs′) (λ v m → snd (origin s p first rs m)) (λ v m → certified-in s p first rs m)

  next-page : next-of s first (labelled [] t) rs rs′ ≡ map (label p) evidence₂
  next-page = as-long _ _
    (trans (equally-long _ (snd (erased-page s first t rs rs′))) (sym (trans (length-map (label p) evidence₂) (readings-length _ _))))
    (trans (sym rest-is) (trans (cong (map (label p)) (snd at)) (map-++ (label p) evidence₂ (fst at))))
    where
    n = length (page₁ s p first rs rs′)
    at = begins {D = Evidence} (drop n (origins p first)) (page₂ s p first rs rs′) (λ v m → snd (origin₂ s p first rs rs′ m))
      (λ v m → trans (drop-at n _ (origins p first)) (certified₂ s p first rs rs′ m))
    rest-is : map (label p) (drop n (origins p first)) ≡ next-of s first (labelled [] t) rs rs′ ++ fst whole
    rest-is = trans (sym (drop-map (label p) n (origins p first))) (trans (cong (drop n) (snd whole))
      (trans (cong (λ n → drop n (first-of s first (labelled [] t) rs rs′ ++ (next-of s first (labelled [] t) rs rs′ ++ fst whole))) (sym (equally-long _ (fst (erased-page s first t rs rs′)))))
        (drop-++ (first-of s first (labelled [] t) rs rs′) _)))

  -- Two answers of a session have the same path only if they are the same answer. So a
  -- reader of paths never takes two occurrences for one.
  one-place : {v w : Val (ty p)} (m : v ∈ answers (by-rounds-given-in s p first rs)) (n : w ∈ answers (by-rounds-given-in s p first rs))
            → path-of p (origin s p first rs m) ≡ path-of p (origin s p first rs n) → place _ m ≡ place _ n
  one-place m n e = by m n (path-once p _ _ e)
    where
    out = answers (by-rounds-given-in s p first rs)
    c   = answers-by-rounds-in s p first rs
    by : {v w : Val (ty p)} (m : v ∈ out) (n : w ∈ out) → _≡_ {A = Origin p} (v , founded c m) (w , founded c n) → place out m ≡ place out n
    by {v} {w} m n e = on (v , founded c m) (w , founded c n) e m n refl refl
      where
      on : (o o′ : Origin p) → o ≡ o′ → (m : fst o ∈ out) (n : fst o′ ∈ out) → founded c m ≡ snd o → founded c n ≡ snd o′ → place out m ≡ place out n
      on o .o refl m n d d′ = cong (place out) (once c m n (trans d (sym d′)))
