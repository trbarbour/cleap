{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28Q, the replies. Whatever was asked, dropped and forked before, and whatever the
-- limit is, each number gets the answer that CA25F's selection gives from the start. Coverage
-- isn't needed.
module CA28Q.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; sameID)
open import CA14C.Program using (Keys ; Bits)
open import CA14C.Project using () renaming (size to length)
open import CA18D.Word using (need ; shut ; shut-more ; open-keys ; open-keys-cong)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA20C.Partition using (Covers)
open import CA22G.Exact using (_!_)
open import CA22G.Success using (ladder)
open import CA22H.Exact using (tracks-start ; tracks-need)
open import CA22H.Index using (start)
open import CA23P.Exact using (marked-fits)
open import CA23P.Select using (from-index)
open import CA25F.Exact using (hits ; hits-size ; pick-list ; successes ; exact)
open import CA25F.Select using (Path ; Won ; kept ; total ; paths ; won-paths ; selected)
open import CA27G.Exact using (Holds ; Place-holds ; seat-holds ; winning-paths ; Sound ; sound ; opened-sound ; ask-sound)
open import CA27G.Index
open import CA28Q.Bounded
open import CA28Q.Forks

private variable
  A : Set

------------------------------------------------------------------------
-- 1. There is no success at or past the count of them

private
  -- CA25F's theorems ask that each path has the powers of its open keys. That premise has no
  -- public name, so it is read off a theorem that has it.
  Premise : {X Y : Set} → (X → Y) → Set
  Premise {X} _ = X

  Weighed : (m : Nat) → Keys m → Decisions → List (Path A) → Set
  Weighed m ws δ cs = Premise (hits-size m δ ws cs)

  along : (δ : Decisions) (r : Route) (j : ID) → shut (follow δ r) j ≡ (shut r j || shut δ j)
  along δ []            j = refl
  along δ ((i , b) ∷ r) j = trans (along ((i , b) ∷ δ) r j) (trans (cong (shut r j ||_) (shut-more i b δ j)) (trans (moved (shut r j) (sameID j i) (shut δ j)) (cong (_|| shut δ j) (sym (shut-more i b r j)))))
    where
    moved : (a b c : Bool) → (a || (b || c)) ≡ ((b || a) || c)
    moved true  true  c = refl
    moved true  false c = refl
    moved false true  c = refl
    moved false false c = refl

  weighed : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → Weighed m ws δ (paths m ws δ es)
  weighed m ws δ []                  = tt
  weighed m ws δ ((r , won v) ∷ es)  = cong (λ os → ladder (CA18D.Word.length os)) (open-keys-cong m _ _ (along δ r) ws) , weighed m ws δ es
  weighed m ws δ ((r , lost) ∷ es)   = weighed m ws δ es
  weighed m ws δ ((r , halted) ∷ es) = weighed m ws δ es

  outside : (xs : List A) (k : Nat) → (k < length xs) ≡ false → xs ! k ≡ nothing
  outside []       k       e = refl
  outside (x ∷ xs) zero    ()
  outside (x ∷ xs) (suc k) e = outside xs k e

past-end : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (k : Nat) → (k < total (won-paths m ws f δ t)) ≡ false → selected m ws f δ t k ≡ nothing
past-end m ws f δ t k e = trans (pick-list m δ ws _ w k) (outside (hits m δ ws _) k (trans (cong (k <_) (hits-size m δ ws _ w)) e))
  where w = weighed m ws δ (ends f δ t)

------------------------------------------------------------------------
-- 2. A part can be dropped anywhere: the index stands for the same paths

dropped-holds : (m : Nat) (fs : Bits m) (ws : Keys m) (bs : List Bool) (cs : List (Path A)) (t : Held A m fs) → Holds m fs ws cs t → Holds m fs ws cs (dropped m fs ws bs cs t)
dropped-place : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (b : Bool) (bs : List Bool) (cs : List (Path A)) (p : Place (Held A m fs)) → Place-holds m fs i is cs p → Place-holds m fs i is cs (dropped-at m fs i is b bs cs p)
dropped-holds m       fs           ws       []       cs t          h = seat-holds m fs ws (ready cs)
dropped-holds zero    _            _        (_ ∷ _)  cs c          h = h
dropped-holds (suc m) (false , fs) (_ , is) (b ∷ bs) cs t          h = dropped-holds m fs is (b ∷ bs) cs t h
dropped-holds (suc m) (true , fs)  (i , is) (b ∷ bs) cs (unread c) h = h
dropped-holds (suc m) (true , fs)  (i , is) (b ∷ bs) cs (read p)   h = dropped-place m fs i is b bs cs p h
dropped-place m fs i is b     bs cs (same s t)    (e , w , h) = e , w , dropped-holds m fs is bs _ t h
dropped-place m fs i is false bs cs (split s l r) (e , h , g) = e , dropped-holds m fs is bs _ l h , g
dropped-place m fs i is true  bs cs (split s l r) (e , h , g) = e , h , dropped-holds m fs is bs _ r g

------------------------------------------------------------------------
-- 3. One session. The two cases of a number, before and past the end, first.

request-in : {m : Nat} (S : Bounded A m) (k : Nat) → (k < Bounded.size S) ≡ true
           → request S k ≡ settled (room (adding (Bounded.index S) k) (Bounded.used S) (Bounded.limit S)) (adding (Bounded.index S) k) S (ask (Bounded.index S) k)
request-in S k e = cong (λ b → in-range b S k) e

request-out : {m : Nat} (S : Bounded A m) (k : Nat) → (k < Bounded.size S) ≡ false → request S k ≡ (nothing , S)
request-out S k e = cong (λ b → in-range b S k) e

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) where

  -- What each session of this request keeps to. The limit and the count of places aren't in it:
  -- no reply depends on them.
  Right : Bounded A m → Set
  Right (bounded _ cs s _ i) = (cs ≡ won-paths m ws f δ t) × ((s ≡ total (won-paths m ws f δ t)) × Sound m ws f δ t i)

  opened-right : (l : Nat) → Right (bounded-by l m ws f δ t)
  opened-right l = same-paths , cong total same-paths , opened-sound m ws f δ t
    where
    n = start m ws δ
    same-paths : winning (from-index f δ n t) ≡ won-paths m ws f δ t
    same-paths = winning-paths m ws δ _ (ends f δ t) (marked-fits m ws f δ n _ t (tracks-start m ws δ) (cong ladder (tracks-need m ws δ n (tracks-start m ws δ))))

  request-right : (S : Bounded A m) → Right S → (k : Nat) → (fst (request S k) ≡ selected m ws f δ t k) × Right (snd (request S k))
  request-right (bounded l cs s u i) (p , q , g) k = go (k < s) refl
    where
    S = bounded l cs s u i
    kept-or-not : (r : Room) (n : Nat) → (fst (settled r n S (ask i k)) ≡ selected m ws f δ t k) × Right (snd (settled r n S (ask i k)))
    kept-or-not fits        n = fst (ask-sound m ws f δ t i g k) , p , q , snd (ask-sound m ws f δ t i g k)
    kept-or-not nothing-new n = fst (ask-sound m ws f δ t i g k) , p , q , g
    kept-or-not full        n = fst (ask-sound m ws f δ t i g k) , p , q , g
    go : (b : Bool) → (k < s) ≡ b → (fst (request S k) ≡ selected m ws f δ t k) × Right (snd (request S k))
    go true  e = subst (λ r → (fst r ≡ selected m ws f δ t k) × Right (snd r)) (sym (request-in S k e)) (kept-or-not (room (adding i k) u l) (adding i k))
    go false e = subst (λ r → (fst r ≡ selected m ws f δ t k) × Right (snd r)) (sym (request-out S k e)) (sym (past-end m ws f δ t k (trans (cong (k <_) (sym q)) e)) , p , q , g)

  evict-right : (bs : List Bool) (S : Bounded A m) → Right S → Right (evict bs S)
  evict-right bs (bounded l cs s u _) (p , q , sound fs h marks holds) =
    p , q , sound fs _ marks (subst (λ ds → Holds m fs ws ds (dropped m fs ws bs cs h)) p (dropped-holds m fs ws bs cs h (subst (λ ds → Holds m fs ws ds h) (sym p) holds)))

------------------------------------------------------------------------
-- 4. A tree of steps. The replies are those of selections from the start, one for each number.

  from-the-start : Forks → List (Maybe (Won m A))
  from-the-start none                            = []
  from-the-start (number k then below beside rest) = selected m ws f δ t k ∷ (from-the-start below ++ from-the-start rest)
  from-the-start (drop _ then below beside rest)   = from-the-start below ++ from-the-start rest

  replies-right : (F : Forks) (S : Bounded A m) → Right S → replies F S ≡ from-the-start F
  replies-right none                             S g = refl
  replies-right (number k then below beside rest) S g = joined (fst now) (two (replies-right below _ (snd now)) (replies-right rest S g))
    where
    now = request-right S g k
    two : {xs xs′ ys ys′ : List (Maybe (Won m A))} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
    two refl refl = refl
    joined : {x y : Maybe (Won m A)} {xs ys : List (Maybe (Won m A))} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
    joined refl refl = refl
  replies-right (drop bs then below beside rest) S g = two (replies-right below _ (evict-right bs S g)) (replies-right rest S g)
    where
    two : {xs xs′ ys ys′ : List (Maybe (Won m A))} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
    two refl refl = refl

  -- For every limit and every tree
  as-fresh : (l : Nat) (F : Forks) → replies F (bounded-by l m ws f δ t) ≡ from-the-start F
  as-fresh l F = replies-right F _ (opened-right l)

  -- So two limits, or two trees with the same numbers, can't be told apart.
  same-at-all-limits : (l l′ : Nat) (F : Forks) → replies F (bounded-by l m ws f δ t) ≡ replies F (bounded-by l′ m ws f δ t)
  same-at-all-limits l l′ F = trans (as-fresh l F) (sym (as-fresh l′ F))

  -- With coverage: the k-th row of CA24L's table that won
  from-table : Covers m ws δ t → (S : Bounded A m) → Right S → (k : Nat) → fst (request S k) ≡ successes m ws f δ t ! k
  from-table h S g k = trans (fst (request-right S g k)) (exact m ws f δ t h k)
