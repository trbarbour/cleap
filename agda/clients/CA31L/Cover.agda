{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31L, when one index can serve for another one. `t ⊑ u` says that `u` has read every
-- place that `t` has. Then no number needs more new places from `u` than from `t` (`cheaper`).
-- A number only adds places (`grows`), so its index serves for the one before it. Of two
-- extensions of one index neither need serve for the other. The first one, asked the second
-- number too, serves for both (`rebuilt`), and has no more places than the two that it replaces
-- have beyond the index that they share (`rebuilt-few`).
module CA31L.Cover where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions ; _≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-assoc ; +-comm ; +-mono)
open import CA14C.Program using (Keys ; Bits)
open import CA25F.Select using (Path ; kept ; total)
open import CA27G.Index
open import CA27G.Exact using (undrawn)
open import CA28Q.Bounded using (opens ; adds ; adds-at ; in-one ; places-in ; dropped ; dropped-at ; Bounded ; bounded ; bounded-by ; adding ; request ; evict ; settled ; room ; Room)
open import CA28Q.Bound using (find-adds ; adds-few ; adds-few-at)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The order

Below    : (m : Nat) (fs : Bits m) → Held A m fs → Held A m fs → Set
Below-at : (m : Nat) (fs : Bits m) → Place (Held A m fs) → Place (Held A m fs) → Set
Below zero    _            _          _          = ⊤
Below (suc m) (false , fs) t          u          = Below m fs t u
Below (suc m) (true , fs)  (unread _) _          = ⊤
Below (suc m) (true , fs)  (read p)   (unread _) = ⊥
Below (suc m) (true , fs)  (read p)   (read q)   = Below-at m fs p q
Below-at m fs (same s t)    (same s′ u)     = (s ≡ s′) × Below m fs t u
Below-at m fs (same _ _)    (split _ _ _)   = ⊥
Below-at m fs (split _ _ _) (same _ _)      = ⊥
Below-at m fs (split s l r) (split s′ l′ r′) = (s ≡ s′) × (Below m fs l l′ × Below m fs r r′)

itself    : (m : Nat) (fs : Bits m) (t : Held A m fs) → Below m fs t t
itself-at : (m : Nat) (fs : Bits m) (p : Place (Held A m fs)) → Below-at m fs p p
itself zero    _            t          = tt
itself (suc m) (false , fs) t          = itself m fs t
itself (suc m) (true , fs)  (unread _) = tt
itself (suc m) (true , fs)  (read p)   = itself-at m fs p
itself-at m fs (same s t)    = refl , itself m fs t
itself-at m fs (split s l r) = refl , itself m fs l , itself m fs r

onward    : (m : Nat) (fs : Bits m) (t u v : Held A m fs) → Below m fs t u → Below m fs u v → Below m fs t v
onward-at : (m : Nat) (fs : Bits m) (p q r : Place (Held A m fs)) → Below-at m fs p q → Below-at m fs q r → Below-at m fs p r
onward zero    _            t          u          v          h g = tt
onward (suc m) (false , fs) t          u          v          h g = onward m fs t u v h g
onward (suc m) (true , fs)  (unread _) u          v          h g = tt
onward (suc m) (true , fs)  (read p)   (unread _) v          () g
onward (suc m) (true , fs)  (read p)   (read q)   (unread _) h ()
onward (suc m) (true , fs)  (read p)   (read q)   (read r)   h g = onward-at m fs p q r h g
onward-at m fs (same _ t)    (same _ u)    (same _ v)    (e , h) (d , g) = trans e d , onward m fs t u v h g
onward-at m fs (same _ _)    (same _ _)    (split _ _ _) h ()
onward-at m fs (same _ _)    (split _ _ _) r             () g
onward-at m fs (split _ _ _) (same _ _)    r             () g
onward-at m fs (split _ _ _) (split _ _ _) (same _ _)    h ()
onward-at m fs (split _ l r) (split _ l′ r′) (split _ l″ r″) (e , h , j) (d , g , k) = trans e d , onward m fs l l′ l″ h g , onward m fs r r′ r″ j k

-- An index that has more needs no more for any number.
cheaper    : (m : Nat) (fs : Bits m) (t u : Held A m fs) → Below m fs t u → (k : Nat) → adds m fs u k ≤ adds m fs t k
cheaper-at : (m : Nat) (fs : Bits m) (p q : Place (Held A m fs)) → Below-at m fs p q → (k : Nat) → adds-at m fs q k ≤ adds-at m fs p k
cheaper zero    _            t          u          h k = tt
cheaper (suc m) (false , fs) t          u          h k = cheaper m fs t u h k
cheaper (suc m) (true , fs)  (unread _) u          h k = adds-few (suc m) (true , fs) u k
cheaper (suc m) (true , fs)  (read p)   (unread _) () k
cheaper (suc m) (true , fs)  (read p)   (read q)   h k = cheaper-at m fs p q h k
cheaper-at m fs (same s t)    (same .s u)      (refl , h)     k = by (k < s)
  where
  by : (b : Bool) → in-one b m fs s u u k ≤ in-one b m fs s t t k
  by true  = cheaper m fs t u h k
  by false = cheaper m fs t u h (k - s)
cheaper-at m fs (same _ _)    (split _ _ _)    ()             k
cheaper-at m fs (split _ _ _) (same _ _)       ()             k
cheaper-at m fs (split s l r) (split .s l′ r′) (refl , h , g) k = by (k < s)
  where
  by : (b : Bool) → in-one b m fs s l′ r′ k ≤ in-one b m fs s l r k
  by true  = cheaper m fs l l′ h k
  by false = cheaper m fs r r′ g (k - s)

------------------------------------------------------------------------
-- 2. A number only adds places.

grows    : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (t : Held A m fs) (k : Nat) → Below m fs t (snd (find m fs ε ws t k))
grows-at : (m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (p : Place (Held A m fs)) (k : Nat) → Below (suc m) (true , fs) (read p) (snd (at-place m fs ε i is p k))
grows zero    _            ε _        t          k = tt
grows (suc m) (false , fs) ε (i , is) t          k = grows m fs ε is t k
grows (suc m) (true , fs)  ε (i , is) (unread _) k = tt
grows (suc m) (true , fs)  ε (i , is) (read p)   k = grows-at m fs ε i is p k
grows-at m fs ε i is (same s t) k = by (k < s)
  where
  by : (b : Bool) → Below (suc m) (true , fs) (read (same s t)) (snd (in-same b m fs ε i is s t k))
  by true  = refl , grows m fs ((i , false) ∷ ε) is t k
  by false = refl , grows m fs ((i , true) ∷ ε) is t (k - s)
grows-at m fs ε i is (split s l r) k = by (k < s)
  where
  by : (b : Bool) → Below (suc m) (true , fs) (read (split s l r)) (snd (in-split b m fs ε i is s l r k))
  by true  = refl , grows m fs ((i , false) ∷ ε) is l k , itself m fs r
  by false = refl , itself m fs l , grows m fs ((i , true) ∷ ε) is r (k - s)

------------------------------------------------------------------------
-- 3. The places of an index are those that its paths ask for: two sides where some path drew
-- the key, and one for both bits elsewhere. So where two indexes of one request have both read
-- a place, they have read the same.

Shape    : (m : Nat) (fs : Bits m) → Keys m → List (Path A) → Held A m fs → Set
Shape-at : (m : Nat) (fs : Bits m) → ID → Keys m → List (Path A) → Place (Held A m fs) → Set
Shape zero    _            _        cs c          = content c ≡ cs
Shape (suc m) (false , fs) (i , is) cs t          = Shape m fs is cs t
Shape (suc m) (true , fs)  (i , is) cs (unread c) = content c ≡ cs
Shape (suc m) (true , fs)  (i , is) cs (read p)   = Shape-at m fs i is cs p
Shape-at m fs i is cs (same s t)    = (drawn i cs ≡ false) × ((s ≡ total (kept i false cs)) × Shape m fs is (kept i false cs) t)
Shape-at m fs i is cs (split s l r) = (drawn i cs ≡ true) × ((s ≡ total (kept i false cs)) × (Shape m fs is (kept i false cs) l × Shape m fs is (kept i true cs) r))

seat-shape : (m : Nat) (fs : Bits m) (ws : Keys m) (c : Cell A) → Shape m fs ws (content c) (seat m fs c)
seat-shape zero    _            _        c = refl
seat-shape (suc m) (true , fs)  _        c = refl
seat-shape (suc m) (false , fs) (_ , is) c = seat-shape m fs is c

seat-below : (m : Nat) (fs : Bits m) (c : Cell A) (u : Held A m fs) → Below m fs (seat m fs c) u
seat-below zero    _            c u = tt
seat-below (suc m) (true , fs)  c u = tt
seat-below (suc m) (false , fs) c u = seat-below m fs c u

look-shape : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) → Shape-at m fs i is cs (look m fs i cs)
look-shape {A} m fs i is cs = by (drawn i cs) refl
  where
  by : (b : Bool) → drawn i cs ≡ b → Shape-at m fs i is cs (look-at b m fs i cs)
  by true  e = e , refl , seat-shape m fs is (ready (kept i false cs)) , seat-shape m fs is (later i true cs)
  by false e = e , cong total (sym F) , subst (λ ds → Shape m fs is ds (seat m fs (ready (halved cs)))) (sym F) (seat-shape m fs is (ready (halved cs)))
    where
    F : kept i false cs ≡ halved cs
    F = undrawn i false cs e

find-shape  : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) → Shape m fs ws cs t → (k : Nat) → Shape m fs ws cs (snd (find m fs ε ws t k))
place-shape : (m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (cs : List (Path A)) (p : Place (Held A m fs)) → Shape-at m fs i is cs p → (k : Nat)
            → Shape (suc m) (true , fs) (i , is) cs (snd (at-place m fs ε i is p k))
find-shape zero    _            ε _        cs c          h k = h
find-shape (suc m) (false , fs) ε (i , is) cs t          h k = find-shape m fs ε is cs t h k
find-shape (suc m) (true , fs)  ε (i , is) cs (unread c) h k = subst (λ ds → Shape (suc m) (true , fs) (i , is) ds (snd (at-place m fs ε i is (look m fs i (content c)) k))) h (place-shape m fs ε i is (content c) _ (look-shape m fs i is (content c)) k)
find-shape (suc m) (true , fs)  ε (i , is) cs (read p)   h k = place-shape m fs ε i is cs p h k
place-shape m fs ε i is cs (same s t) (d , e , h) k = by (k < s)
  where
  by : (b : Bool) → Shape (suc m) (true , fs) (i , is) cs (snd (in-same b m fs ε i is s t k))
  by true  = d , e , find-shape m fs ((i , false) ∷ ε) is (kept i false cs) t h k
  by false = d , e , find-shape m fs ((i , true) ∷ ε) is (kept i false cs) t h (k - s)
place-shape m fs ε i is cs (split s l r) (d , e , h , g) k = by (k < s)
  where
  by : (b : Bool) → Shape (suc m) (true , fs) (i , is) cs (snd (in-split b m fs ε i is s l r k))
  by true  = d , e , find-shape m fs ((i , false) ∷ ε) is (kept i false cs) l h k , g
  by false = d , e , h , find-shape m fs ((i , true) ∷ ε) is (kept i true cs) r g (k - s)

dropped-shape    : (m : Nat) (fs : Bits m) (ws : Keys m) (bs : List Bool) (cs : List (Path A)) (t : Held A m fs) → Shape m fs ws cs t → Shape m fs ws cs (dropped m fs ws bs cs t)
dropped-shape-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (b : Bool) (bs : List Bool) (cs : List (Path A)) (p : Place (Held A m fs)) → Shape-at m fs i is cs p → Shape-at m fs i is cs (dropped-at m fs i is b bs cs p)
dropped-shape m       fs           ws       []       cs t          h = seat-shape m fs ws (ready cs)
dropped-shape zero    _            _        (_ ∷ _)  cs c          h = h
dropped-shape (suc m) (false , fs) (_ , is) (b ∷ bs) cs t          h = dropped-shape m fs is (b ∷ bs) cs t h
dropped-shape (suc m) (true , fs)  (i , is) (b ∷ bs) cs (unread c) h = h
dropped-shape (suc m) (true , fs)  (i , is) (b ∷ bs) cs (read p)   h = dropped-shape-at m fs i is b bs cs p h
dropped-shape-at m fs i is b     bs cs (same s t)    (d , e , h)     = d , e , dropped-shape m fs is bs (kept i false cs) t h
dropped-shape-at m fs i is false bs cs (split s l r) (d , e , h , g) = d , e , dropped-shape m fs is bs (kept i false cs) l h , g
dropped-shape-at m fs i is true  bs cs (split s l r) (d , e , h , g) = d , e , h , dropped-shape m fs is bs (kept i true cs) r g

private
  clash : {b : Bool} {X : Set} → b ≡ false → b ≡ true → X
  clash refl ()

-- A place that is read for the first time is in each index that has read it.
look-below : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) (q : Place (Held A m fs)) → Shape-at m fs i is cs q → Below-at m fs (look m fs i cs) q
look-below {A} m fs i is cs q h = by (drawn i cs) refl q h
  where
  by : (b : Bool) → drawn i cs ≡ b → (q : Place (Held A m fs)) → Shape-at m fs i is cs q → Below-at m fs (look-at b m fs i cs) q
  by false e (same s u)    (_ , g , _) = trans (cong total (sym (undrawn i false cs e))) (sym g) , seat-below m fs (ready (halved cs)) u
  by false e (split _ _ _) (d , _)     = clash e d
  by true  e (same _ _)    (d , _)     = clash d e
  by true  e (split s l r) (_ , g , _) = sym g , seat-below m fs (ready (kept i false cs)) l , seat-below m fs (later i true cs) r

-- The same number asked of both keeps the order.
together    : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) (t u : Held A m fs) → Shape m fs ws cs t → Shape m fs ws cs u → Below m fs t u → (k : Nat)
            → Below m fs (snd (find m fs ε ws t k)) (snd (find m fs ε ws u k))
together-at : (m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (cs : List (Path A)) (p q : Place (Held A m fs)) → Shape-at m fs i is cs p → Shape-at m fs i is cs q → Below-at m fs p q → (k : Nat)
            → Below (suc m) (true , fs) (snd (at-place m fs ε i is p k)) (snd (at-place m fs ε i is q k))
together zero    _            ε _        cs t          u          g h l  k = tt
together (suc m) (false , fs) ε (i , is) cs t          u          g h l  k = together m fs ε is cs t u g h l k
together (suc m) (true , fs)  ε (i , is) cs (unread c) (unread d) g h l  k =
  subst (λ ds → Below (suc m) (true , fs) (snd (at-place m fs ε i is (look m fs i (content c)) k)) (snd (at-place m fs ε i is (look m fs i ds) k))) (trans g (sym h)) (itself (suc m) (true , fs) (snd (at-place m fs ε i is (look m fs i (content c)) k)))
together (suc m) (true , fs)  ε (i , is) cs (unread c) (read q)   g h l  k =
  subst (λ ds → Below (suc m) (true , fs) (snd (at-place m fs ε i is (look m fs i ds) k)) (snd (at-place m fs ε i is q k))) (sym g) (together-at m fs ε i is cs (look m fs i cs) q (look-shape m fs i is cs) h (look-below m fs i is cs q h) k)
together (suc m) (true , fs)  ε (i , is) cs (read p)   (unread _) g h () k
together (suc m) (true , fs)  ε (i , is) cs (read p)   (read q)   g h l  k = together-at m fs ε i is cs p q g h l k
together-at m fs ε i is cs (same s t) (same .s u) (_ , _ , g) (_ , _ , h) (refl , l) k = by (k < s)
  where
  by : (b : Bool) → Below (suc m) (true , fs) (snd (in-same b m fs ε i is s t k)) (snd (in-same b m fs ε i is s u k))
  by true  = refl , together m fs ((i , false) ∷ ε) is (kept i false cs) t u g h l k
  by false = refl , together m fs ((i , true) ∷ ε) is (kept i false cs) t u g h l (k - s)
together-at m fs ε i is cs (same _ _)    (split _ _ _) g h () k
together-at m fs ε i is cs (split _ _ _) (same _ _)    g h () k
together-at m fs ε i is cs (split s l r) (split .s l′ r′) (_ , _ , g , j) (_ , _ , h , n) (refl , a , b) k = by (k < s)
  where
  by : (c : Bool) → Below (suc m) (true , fs) (snd (in-split c m fs ε i is s l r k)) (snd (in-split c m fs ε i is s l′ r′ k))
  by true  = refl , together m fs ((i , false) ∷ ε) is (kept i false cs) l l′ g h a k , b
  by false = refl , a , together m fs ((i , true) ∷ ε) is (kept i true cs) r r′ j n b (k - s)

------------------------------------------------------------------------
-- 4. Two extensions of one index

module _ (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) (h : Shape m fs ws cs t) (j k : Nat) where

  private
    asked : Held A m fs → Nat → Held A m fs
    asked u n = snd (find m fs ε ws u n)

    P : Held A m fs → Nat
    P = places-in m fs

  -- Ask the first one the second number too. It then serves for both.
  rebuilt : Below m fs (asked t j) (asked (asked t j) k) × Below m fs (asked t k) (asked (asked t j) k)
  rebuilt = grows m fs ε ws (asked t j) k , together m fs ε ws cs t (asked t j) h (find-shape m fs ε ws cs t h j) (grows m fs ε ws t j) k

  -- With the index that they share, it has no more places than both extensions together.
  rebuilt-few : P (asked (asked t j) k) + P t ≤ P (asked t j) + P (asked t k)
  rebuilt-few = subst (λ n → n + P t ≤ P (asked t j) + P (asked t k)) (sym (find-adds m fs ε ws (asked t j) k))
    (subst (λ n → (adds m fs (asked t j) k + P (asked t j)) + P t ≤ P (asked t j) + n) (sym (find-adds m fs ε ws t k))
      (subst (_≤ P (asked t j) + (adds m fs t k + P t)) (sym (trans (cong (_+ P t) (+-comm (adds m fs (asked t j) k) (P (asked t j)))) (+-assoc (P (asked t j)) (adds m fs (asked t j) k) (P t))))
        (+-mono (P (asked t j)) (P (asked t j)) (adds m fs (asked t j) k + P t) (adds m fs t k + P t) (≤-refl (P (asked t j)))
          (+-mono (adds m fs (asked t j) k) (adds m fs t k) (P t) (P t) (cheaper m fs t (asked t j) (grows m fs ε ws t j) k) (≤-refl (P t))))))

------------------------------------------------------------------------
-- 5. For CA28Q's indexes with a limit

-- The second index has the request and the paths of the first one, and all of its places.
data Serves {A : Set} {m : Nat} : Bounded A m → Bounded A m → Set where
  serves : {l l′ s u u′ : Nat} {cs : List (Path A)} {ws : Keys m} {δ : Decisions} {fs : Bits m} (t v : Held A m fs) → Below m fs t v
         → Serves (bounded l cs s u (session ws δ fs t)) (bounded l′ cs s u′ (session ws δ fs v))

serves-cheaper : {m : Nat} (S E : Bounded A m) → Serves S E → (k : Nat) → adding (Bounded.index E) k ≤ adding (Bounded.index S) k
serves-cheaper {m = m} _ _ (serves {fs = fs} t v h) k = cheaper m fs t v h k

request-serves : {m : Nat} (S : Bounded A m) (k l : Nat) → Serves S (snd (request (bounded l (Bounded.found S) (Bounded.size S) (Bounded.used S) (Bounded.index S)) k))
request-serves {A} {m} S@(bounded l₀ cs s u i@(session ws δ fs t)) k l = by (k < s)
  where
  L : Bounded A m
  L = bounded l cs s u i
  E = snd (find m fs δ ws t k)
  n = adds m fs t k
  settles : (r : Room) → Serves S (snd (settled r n L (ask i k)))
  settles Room.nothing-new = serves t t (itself m fs t)
  settles Room.fits        = serves t E (grows m fs δ ws t k)
  settles Room.full        = serves t t (itself m fs t)
  by : (b : Bool) → Serves S (snd (CA28Q.Bounded.in-range b L k))
  by false = serves t t (itself m fs t)
  by true  = settles (room n u l)

-- Any index of a request that has no place yet is served by each one with the same paths.
nothing-serves : {m : Nat} (l l′ s u u′ : Nat) (cs : List (Path A)) (ws : Keys m) (δ : Decisions) (fs : Bits m) (c : Cell A) (v : Held A m fs)
               → Serves (bounded l cs s u (session ws δ fs (seat m fs c))) (bounded l′ cs s u′ (session ws δ fs v))
nothing-serves {m = m} l l′ s u u′ cs ws δ fs c v = serves (seat m fs c) v (seat-below m fs c v)
