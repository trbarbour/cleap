{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35L, the way of a wish across versions of an index. CA34L's normal form depends on what
-- was read: a way that leads into an unread place stops there, with one 0 for all that it still
-- said. Once that place is read, the way has to lead on, and the old form no longer says where.
--
-- So here a way is noted down with nothing lost: 0 at each key that no path has drawn, as in the
-- normal form, and from the first unread place on just what was asked (`noted`).
--   Two versions of one question never disagree about a key: if no path draws it in the one,
--     none draws it in the other (`kinds-agree`).
--   So a noted way means in any version what the wish meant (`carried`, `carried-drops`).
--   An old normal form is still right after an extension exactly if the place where it stopped
--     is still unread, or if the wish ended with that bit and named the side 0, or a key that
--     no path draws (`reusable`, `only-if`).
--   Noted ways need no normal form to be compared: if each of them gives up a place, then the
--     part common to them (CA33L's rule) gives it up (`all-give`), and nothing else
--     (`only-all-give`).
module CA35L.Noted where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Decisions)
open import CA14C.Program using (Keys ; Bits)
open import CA25F.Select using (Path ; kept)
open import CA27G.Exact using (Holds ; Place-holds ; look-holds)
open import CA27G.Index
open import CA28Q.Bounded using (dropped ; dropped-at)
open import CA33L.Bound using (_inside_)
open import CA33S.Shared using (Parts ; Reads)
open import CA34L.Normal hiding (all-give ; only-all-give)
import CA34L.Normal as Normal

private variable
  A : Set

private
  differ : {X : Set} → true ≡ false → X
  differ ()

------------------------------------------------------------------------
-- 1. What is noted

noted    : (m : Nat) (fs : Bits m) → Held A m fs → List Bool → List Bool
noted-at : (m : Nat) (fs : Bits m) → Place (Held A m fs) → Bool → List Bool → List Bool
noted m       fs           t          []       = []
noted zero    _            c          (_ ∷ _)  = false ∷ []
noted (suc m) (false , fs) t          (b ∷ bs) = noted m fs t (b ∷ bs)
noted (suc m) (true , fs)  (unread _) (b ∷ bs) = b ∷ bs
noted (suc m) (true , fs)  (read p)   (b ∷ bs) = noted-at m fs p b bs
noted-at m fs (same _ t)    _     bs = false ∷ noted m fs t bs
noted-at m fs (split _ l _) false bs = false ∷ noted m fs l bs
noted-at m fs (split _ _ r) true  bs = true ∷ noted m fs r bs

-- A key that is decided takes no bit.
past-noted : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs : List Bool) → noted (suc m) (false , fs) t bs ≡ noted m fs t bs
past-noted m fs t []       = refl
past-noted m fs t (_ ∷ _) = refl

past-normal : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs : List Bool) → normal (suc m) (false , fs) t bs ≡ normal m fs t bs
past-normal m fs t []       = refl
past-normal m fs t (_ ∷ _) = refl

------------------------------------------------------------------------
-- 2. Two indexes agree if at each place that both have read they say the same of its key:
-- either no path has drawn it, or some path has.

Agree    : (m : Nat) (fs : Bits m) → (t t′ : Held A m fs) → Set
Agree-at : (m : Nat) (fs : Bits m) → (p p′ : Place (Held A m fs)) → Set
Agree zero    _            _          _           = ⊤
Agree (suc m) (false , fs) t          t′          = Agree m fs t t′
Agree (suc m) (true , fs)  (unread _) _           = ⊤
Agree (suc m) (true , fs)  (read _)   (unread _) = ⊤
Agree (suc m) (true , fs)  (read p)   (read p′)   = Agree-at m fs p p′
Agree-at m fs (same _ t)    (same _ t′)     = Agree m fs t t′
Agree-at m fs (split _ l r) (split _ l′ r′) = Agree m fs l l′ × Agree m fs r r′
Agree-at m fs (same _ _)    (split _ _ _)   = ⊥
Agree-at m fs (split _ _ _) (same _ _)      = ⊥

-- A noted way has in the other index the normal form of what was asked.
carried    : (m : Nat) (fs : Bits m) (t t′ : Held A m fs) → Agree m fs t t′ → (bs : List Bool) → normal m fs t′ (noted m fs t bs) ≡ normal m fs t′ bs
carried-at : (m : Nat) (fs : Bits m) (p p′ : Place (Held A m fs)) → Agree-at m fs p p′ → (b : Bool) (bs : List Bool) → normal (suc m) (true , fs) (read p′) (noted-at m fs p b bs) ≡ normal-at m fs p′ b bs
carried m       fs           t          t′         h []       = refl
carried zero    _            c          c′         h (_ ∷ _)  = refl
carried (suc m) (false , fs) t          t′         h (b ∷ bs) = trans (past-normal m fs t′ (noted m fs t (b ∷ bs))) (carried m fs t t′ h (b ∷ bs))
carried (suc m) (true , fs)  (unread _) t′         h (_ ∷ _)  = refl
carried (suc m) (true , fs)  (read p)   (unread _) h (b ∷ bs) = stops p b
  where
  stops : (p : Place (Held _ m fs)) (b : Bool) {c : Cell _} → normal (suc m) (true , fs) (unread c) (noted-at m fs p b bs) ≡ false ∷ []
  stops (same _ _)    _     = refl
  stops (split _ _ _) false = refl
  stops (split _ _ _) true  = refl
carried (suc m) (true , fs)  (read p)   (read p′)  h (b ∷ bs) = carried-at m fs p p′ h b bs
carried-at m fs (same _ t)    (same _ t′)     h       b     bs = cong (false ∷_) (carried m fs t t′ h bs)
carried-at m fs (split _ l _) (split _ l′ _)  (h , _) false bs = cong (false ∷_) (carried m fs l l′ h bs)
carried-at m fs (split _ _ r) (split _ _ r′)  (_ , h) true  bs = cong (true ∷_) (carried m fs r r′ h bs)
carried-at m fs (same _ _)    (split _ _ _)   ()
carried-at m fs (split _ _ _) (same _ _)      ()

agree-self : (m : Nat) (fs : Bits m) (t : Held A m fs) → Agree m fs t t
agree-self zero    _            c                    = tt
agree-self (suc m) (false , fs) t                    = agree-self m fs t
agree-self (suc m) (true , fs)  (unread _)           = tt
agree-self (suc m) (true , fs)  (read (same _ t))    = agree-self m fs t
agree-self (suc m) (true , fs)  (read (split _ l r)) = agree-self m fs l , agree-self m fs r

-- It drops what the wish drops.
carried-drops : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t t′ : Held A m fs) → Agree m fs t t′ → (bs : List Bool) → dropped m fs ws (noted m fs t bs) cs t′ ≡ dropped m fs ws bs cs t′
carried-drops m fs ws cs t t′ h bs = trans (sym (normal-same m fs ws cs t′ (noted m fs t bs))) (trans (cong (λ xs → dropped m fs ws xs cs t′) (carried m fs t t′ h bs)) (normal-same m fs ws cs t′ bs))

------------------------------------------------------------------------
-- 3. Indexes of one question agree. What an index says of a key depends on the paths alone, not
-- on what was read, in which order, or dropped in between.

Kinds    : (m : Nat) (fs : Bits m) → Keys m → List (Path A) → Held A m fs → Set
Kinds-at : (m : Nat) (fs : Bits m) → ID → Keys m → List (Path A) → Place (Held A m fs) → Set
Kinds zero    _            _        cs c          = ⊤
Kinds (suc m) (false , fs) (_ , is) cs t          = Kinds m fs is cs t
Kinds (suc m) (true , fs)  _        cs (unread _) = ⊤
Kinds (suc m) (true , fs)  (i , is) cs (read p)   = Kinds-at m fs i is cs p
Kinds-at m fs i is cs (same _ t)    = (drawn i cs ≡ false) × Kinds m fs is (kept i false cs) t
Kinds-at m fs i is cs (split _ l r) = (drawn i cs ≡ true) × (Kinds m fs is (kept i false cs) l × Kinds m fs is (kept i true cs) r)

kinds-agree    : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t t′ : Held A m fs) → Kinds m fs ws cs t → Kinds m fs ws cs t′ → Agree m fs t t′
kinds-agree-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) (p p′ : Place (Held A m fs)) → Kinds-at m fs i is cs p → Kinds-at m fs i is cs p′ → Agree-at m fs p p′
kinds-agree zero    _            _        cs _          _          _ _ = tt
kinds-agree (suc m) (false , fs) (_ , is) cs t          t′         h g = kinds-agree m fs is cs t t′ h g
kinds-agree (suc m) (true , fs)  _        cs (unread _) _          _ _ = tt
kinds-agree (suc m) (true , fs)  _        cs (read _)   (unread _) _ _ = tt
kinds-agree (suc m) (true , fs)  (i , is) cs (read p)   (read p′)  h g = kinds-agree-at m fs i is cs p p′ h g
kinds-agree-at m fs i is cs (same _ t)    (same _ t′)     (_ , h)      (_ , g)       = kinds-agree m fs is _ t t′ h g
kinds-agree-at m fs i is cs (split _ l r) (split _ l′ r′) (_ , h , h′) (_ , g , g′) = kinds-agree m fs is _ l l′ h g , kinds-agree m fs is _ r r′ h′ g′
kinds-agree-at m fs i is cs (same _ _)    (split _ _ _)   (e , _)      (d , _)       = differ (trans (sym d) e)
kinds-agree-at m fs i is cs (split _ _ _) (same _ _)      (d , _)      (e , _)       = differ (trans (sym d) e)

seat-kinds : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (c : Cell A) → Kinds m fs ws cs (seat m fs c)
seat-kinds zero    _            _        cs c = tt
seat-kinds (suc m) (true , fs)  _        cs c = tt
seat-kinds (suc m) (false , fs) (_ , is) cs c = seat-kinds m fs is cs c

look-kinds : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) → Kinds-at m fs i is cs (look m fs i cs)
look-kinds {A} m fs i is cs = go (drawn i cs) refl
  where
  go : (b : Bool) → drawn i cs ≡ b → Kinds-at m fs i is cs (look-at b m fs i cs)
  go true  e = e , (seat-kinds m fs is _ _ , seat-kinds m fs is _ _)
  go false e = e , seat-kinds m fs is _ _

-- Whatever number is asked
find-kinds  : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) → Holds m fs ws cs t → Kinds m fs ws cs t → (k : Nat) → Kinds m fs ws cs (snd (find m fs ε ws t k))
place-kinds : (m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (cs : List (Path A)) (p : Place (Held A m fs)) → Place-holds m fs i is cs p → Kinds-at m fs i is cs p → (k : Nat)
            → Kinds (suc m) (true , fs) (i , is) cs (snd (at-place m fs ε i is p k))
find-kinds zero    _            ε _        cs c          _ _ k = tt
find-kinds (suc m) (false , fs) ε (i , is) cs t          h g k = find-kinds m fs ε is cs t h g k
find-kinds (suc m) (true , fs)  ε (i , is) cs (unread c) h _ k = place-kinds m fs ε i is cs (look m fs i (content c))
  (subst (λ ds → Place-holds m fs i is cs (look m fs i ds)) (sym h) (look-holds m fs i is cs)) (subst (λ ds → Kinds-at m fs i is cs (look m fs i ds)) (sym h) (look-kinds m fs i is cs)) k
find-kinds (suc m) (true , fs)  ε (i , is) cs (read p)   h g k = place-kinds m fs ε i is cs p h g k
place-kinds {A} m fs ε i is cs (same s t) (_ , _ , h) (e , g) k = by (k < s)
  where
  by : (b : Bool) → Kinds (suc m) (true , fs) (i , is) cs (snd (in-same b m fs ε i is s t k))
  by true  = e , find-kinds m fs ((i , false) ∷ ε) is _ t h g k
  by false = e , find-kinds m fs ((i , true) ∷ ε) is _ t h g (k - s)
place-kinds {A} m fs ε i is cs (split s l r) (_ , hl , hr) (e , gl , gr) k = by (k < s)
  where
  by : (b : Bool) → Kinds (suc m) (true , fs) (i , is) cs (snd (in-split b m fs ε i is s l r k))
  by true  = e , (find-kinds m fs ((i , false) ∷ ε) is _ l hl gl k , gr)
  by false = e , (gl , find-kinds m fs ((i , true) ∷ ε) is _ r hr gr (k - s))

-- Whatever part is dropped
dropped-kinds    : (m : Nat) (fs : Bits m) (ws : Keys m) (bs : List Bool) (cs ds : List (Path A)) (t : Held A m fs) → Kinds m fs ws cs t → Kinds m fs ws cs (dropped m fs ws bs ds t)
dropped-kinds-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (b : Bool) (bs : List Bool) (cs ds : List (Path A)) (p : Place (Held A m fs)) → Kinds-at m fs i is cs p → Kinds-at m fs i is cs (dropped-at m fs i is b bs ds p)
dropped-kinds m       fs           ws       []       cs ds t          g = seat-kinds m fs ws cs (ready ds)
dropped-kinds zero    _            _        (_ ∷ _)  cs ds c          g = tt
dropped-kinds (suc m) (false , fs) (_ , is) (b ∷ bs) cs ds t          g = dropped-kinds m fs is (b ∷ bs) cs ds t g
dropped-kinds (suc m) (true , fs)  (_ , _)  (_ ∷ _)  cs ds (unread _) g = tt
dropped-kinds (suc m) (true , fs)  (i , is) (b ∷ bs) cs ds (read p)   g = dropped-kinds-at m fs i is b bs cs ds p g
dropped-kinds-at m fs i is b     bs cs ds (same _ t)    (e , g)      = e , dropped-kinds m fs is bs _ _ t g
dropped-kinds-at m fs i is false bs cs ds (split _ l _) (e , g , g′) = e , (dropped-kinds m fs is bs _ _ l g , g′)
dropped-kinds-at m fs i is true  bs cs ds (split _ _ r) (e , g , g′) = e , (g , dropped-kinds m fs is bs _ _ r g′)

------------------------------------------------------------------------
-- 4. An extension: every place that was read stays, and unread ones may be read.

Longer    : (m : Nat) (fs : Bits m) → (t t′ : Held A m fs) → Set
Longer-at : (m : Nat) (fs : Bits m) → (p p′ : Place (Held A m fs)) → Set
Longer zero    _            _          _          = ⊤
Longer (suc m) (false , fs) t          t′         = Longer m fs t t′
Longer (suc m) (true , fs)  (unread _) _          = ⊤
Longer (suc m) (true , fs)  (read _)   (unread _) = ⊥
Longer (suc m) (true , fs)  (read p)   (read p′)  = Longer-at m fs p p′
Longer-at m fs (same _ t)    (same _ t′)     = Longer m fs t t′
Longer-at m fs (split _ l r) (split _ l′ r′) = Longer m fs l l′ × Longer m fs r r′
Longer-at m fs (same _ _)    (split _ _ _)   = ⊥
Longer-at m fs (split _ _ _) (same _ _)      = ⊥

longer-self : (m : Nat) (fs : Bits m) (t : Held A m fs) → Longer m fs t t
longer-self zero    _            c                    = tt
longer-self (suc m) (false , fs) t                    = longer-self m fs t
longer-self (suc m) (true , fs)  (unread _)           = tt
longer-self (suc m) (true , fs)  (read (same _ t))    = longer-self m fs t
longer-self (suc m) (true , fs)  (read (split _ l r)) = longer-self m fs l , longer-self m fs r

longer-agree : (m : Nat) (fs : Bits m) (t t′ : Held A m fs) → Longer m fs t t′ → Agree m fs t t′
longer-agree zero    _            _                    _                      h        = tt
longer-agree (suc m) (false , fs) t                    t′                     h        = longer-agree m fs t t′ h
longer-agree (suc m) (true , fs)  (unread _)           _                      h        = tt
longer-agree (suc m) (true , fs)  (read _)             (unread _)             h        = tt
longer-agree (suc m) (true , fs)  (read (same _ t))    (read (same _ t′))     h        = longer-agree m fs t t′ h
longer-agree (suc m) (true , fs)  (read (split _ l r)) (read (split _ l′ r′)) (h , h′) = longer-agree m fs l l′ h , longer-agree m fs r r′ h′
longer-agree (suc m) (true , fs)  (read (same _ _))    (read (split _ _ _))   ()
longer-agree (suc m) (true , fs)  (read (split _ _ _)) (read (same _ _))      ()

-- A lookup makes one. This is so for every index, also a wrong one.
find-longer : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (t : Held A m fs) (k : Nat) → Longer m fs t (snd (find m fs ε ws t k))
find-longer zero    _            ε _        c          k = tt
find-longer (suc m) (false , fs) ε (i , is) t          k = find-longer m fs ε is t k
find-longer (suc m) (true , fs)  ε (i , is) (unread _) k = tt
find-longer {A} (suc m) (true , fs) ε (i , is) (read (same s t)) k = by (k < s)
  where
  by : (b : Bool) → Longer (suc m) (true , fs) (read (same s t)) (snd (in-same b m fs ε i is s t k))
  by true  = find-longer m fs ((i , false) ∷ ε) is t k
  by false = find-longer m fs ((i , true) ∷ ε) is t (k - s)
find-longer {A} (suc m) (true , fs) ε (i , is) (read (split s l r)) k = by (k < s)
  where
  by : (b : Bool) → Longer (suc m) (true , fs) (read (split s l r)) (snd (in-split b m fs ε i is s l r k))
  by true  = find-longer m fs ((i , false) ∷ ε) is l k , longer-self m fs r
  by false = longer-self m fs l , find-longer m fs ((i , true) ∷ ε) is r (k - s)

-- Noted once more, for the longer index, a way is as if it had been noted there only.
noted-later    : (m : Nat) (fs : Bits m) (t t′ : Held A m fs) → Longer m fs t t′ → (bs : List Bool) → noted m fs t′ (noted m fs t bs) ≡ noted m fs t′ bs
noted-later-at : (m : Nat) (fs : Bits m) (p p′ : Place (Held A m fs)) → Longer-at m fs p p′ → (b : Bool) (bs : List Bool) → noted (suc m) (true , fs) (read p′) (noted-at m fs p b bs) ≡ noted-at m fs p′ b bs
noted-later m       fs           t          t′         h []       = refl
noted-later zero    _            c          c′         h (_ ∷ _)  = refl
noted-later (suc m) (false , fs) t          t′         h (b ∷ bs) = trans (past-noted m fs t′ (noted m fs t (b ∷ bs))) (noted-later m fs t t′ h (b ∷ bs))
noted-later (suc m) (true , fs)  (unread _) t′         h (_ ∷ _)  = refl
noted-later (suc m) (true , fs)  (read _)   (unread _) ()
noted-later (suc m) (true , fs)  (read p)   (read p′)  h (b ∷ bs) = noted-later-at m fs p p′ h b bs
noted-later-at m fs (same _ t)    (same _ t′)     h       b     bs = cong (false ∷_) (noted-later m fs t t′ h bs)
noted-later-at m fs (split _ l _) (split _ l′ _)  (h , _) false bs = cong (false ∷_) (noted-later m fs l l′ h bs)
noted-later-at m fs (split _ _ r) (split _ _ r′)  (_ , h) true  bs = cong (true ∷_) (noted-later m fs r r′ h bs)
noted-later-at m fs (same _ _)    (split _ _ _)   ()
noted-later-at m fs (split _ _ _) (same _ _)      ()

------------------------------------------------------------------------
-- 5. When the old normal form itself is still right

-- The last bit of a way names the side 0, or a key that no path has drawn.
Ends-in-0 : (m : Nat) (fs : Bits m) → Place (Held A m fs) → Bool → List Bool → Set
Ends-in-0 m fs p             b (_ ∷ _) = ⊥
Ends-in-0 m fs (same _ _)    b []      = ⊤
Ends-in-0 m fs (split _ _ _) b []      = b ≡ false

-- Where the old walk stopped at an unread place, that place is still unread, or the way ends in 0.
Stands    : (m : Nat) (fs : Bits m) → (t t′ : Held A m fs) → List Bool → Set
Stands-at : (m : Nat) (fs : Bits m) → (p p′ : Place (Held A m fs)) → Bool → List Bool → Set
Stands m       fs           t          t′         []       = ⊤
Stands zero    _            _          _          (_ ∷ _)  = ⊤
Stands (suc m) (false , fs) t          t′         (b ∷ bs) = Stands m fs t t′ (b ∷ bs)
Stands (suc m) (true , fs)  (unread _) (unread _) (_ ∷ _)  = ⊤
Stands (suc m) (true , fs)  (unread _) (read p′)  (b ∷ bs) = Ends-in-0 m fs p′ b bs
Stands (suc m) (true , fs)  (read _)   (unread _) (_ ∷ _)  = ⊥
Stands (suc m) (true , fs)  (read p)   (read p′)  (b ∷ bs) = Stands-at m fs p p′ b bs
Stands-at m fs (same _ t)    (same _ t′)    _     bs = Stands m fs t t′ bs
Stands-at m fs (split _ l _) (split _ l′ _) false bs = Stands m fs l l′ bs
Stands-at m fs (split _ _ r) (split _ _ r′) true  bs = Stands m fs r r′ bs
Stands-at m fs (same _ _)    (split _ _ _)  _     _  = ⊥
Stands-at m fs (split _ _ _) (same _ _)     _     _  = ⊥

reusable    : (m : Nat) (fs : Bits m) (t t′ : Held A m fs) (bs : List Bool) → Stands m fs t t′ bs → normal m fs t′ bs ≡ normal m fs t bs
reusable-at : (m : Nat) (fs : Bits m) (p p′ : Place (Held A m fs)) (b : Bool) (bs : List Bool) → Stands-at m fs p p′ b bs → normal-at m fs p′ b bs ≡ normal-at m fs p b bs
reusable m       fs           t          t′         []       h = refl
reusable zero    _            _          _          (_ ∷ _)  h = refl
reusable (suc m) (false , fs) t          t′         (b ∷ bs) h = reusable m fs t t′ (b ∷ bs) h
reusable (suc m) (true , fs)  (unread _) (unread _) (_ ∷ _)  h = refl
reusable (suc m) (true , fs)  (unread _) (read p′)  (b ∷ bs) h = by p′ b bs h
  where
  by : (p : Place (Held _ m fs)) (b : Bool) (bs : List Bool) → Ends-in-0 m fs p b bs → normal-at m fs p b bs ≡ false ∷ []
  by (same _ _)    b     []      _ = refl
  by (split _ _ _) false []      _ = refl
  by (split _ _ _) true  []      ()
  by (same _ _)    b     (_ ∷ _) ()
  by (split _ _ _) b     (_ ∷ _) ()
reusable (suc m) (true , fs)  (read _)   (unread _) (_ ∷ _)  ()
reusable (suc m) (true , fs)  (read p)   (read p′)  (b ∷ bs) h = reusable-at m fs p p′ b bs h
reusable-at m fs (same _ t)    (same _ t′)    b     bs h = cong (false ∷_) (reusable m fs t t′ bs h)
reusable-at m fs (split _ l _) (split _ l′ _) false bs h = cong (false ∷_) (reusable m fs l l′ bs h)
reusable-at m fs (split _ _ r) (split _ _ r′) true  bs h = cong (true ∷_) (reusable m fs r r′ bs h)
reusable-at m fs (same _ _)    (split _ _ _)  b     bs ()
reusable-at m fs (split _ _ _) (same _ _)     b     bs ()

private
  first : List Bool → Bool
  first []      = false
  first (b ∷ _) = b

  rest-of : List Bool → List Bool
  rest-of []       = []
  rest-of (_ ∷ bs) = bs

  Is-empty : List Bool → Set
  Is-empty []      = ⊤
  Is-empty (_ ∷ _) = ⊥

  -- Only the empty way has an empty normal form.
  from-empty : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs : List Bool) → normal m fs t bs ≡ [] → Is-empty bs
  from-empty m       fs           t                    []           _ = tt
  from-empty zero    _            c                    (_ ∷ _)     ()
  from-empty (suc m) (false , fs) t                    (b ∷ bs)     e = from-empty m fs t (b ∷ bs) e
  from-empty (suc m) (true , fs)  (unread _)           (_ ∷ _)     ()
  from-empty (suc m) (true , fs)  (read (same _ _))    (_ ∷ _)     ()
  from-empty (suc m) (true , fs)  (read (split _ _ _)) (false ∷ _) ()
  from-empty (suc m) (true , fs)  (read (split _ _ _)) (true ∷ _)  ()

only-if    : (m : Nat) (fs : Bits m) (t t′ : Held A m fs) → Longer m fs t t′ → (bs : List Bool) → normal m fs t′ bs ≡ normal m fs t bs → Stands m fs t t′ bs
only-if-at : (m : Nat) (fs : Bits m) (p p′ : Place (Held A m fs)) → Longer-at m fs p p′ → (b : Bool) (bs : List Bool) → normal-at m fs p′ b bs ≡ normal-at m fs p b bs → Stands-at m fs p p′ b bs
only-if m       fs           t          t′         h []       e = tt
only-if zero    _            _          _          h (_ ∷ _)  e = tt
only-if (suc m) (false , fs) t          t′         h (b ∷ bs) e = only-if m fs t t′ h (b ∷ bs) e
only-if (suc m) (true , fs)  (unread _) (unread _) h (_ ∷ _)  e = tt
only-if (suc m) (true , fs)  (unread _) (read p′)  h (b ∷ bs) e = by p′ b bs e
  where
  by : (p : Place (Held _ m fs)) (b : Bool) (bs : List Bool) → normal-at m fs p b bs ≡ false ∷ [] → Ends-in-0 m fs p b bs
  by (same _ _)    b     []       _ = tt
  by (split _ _ _) false []       _ = refl
  by (split _ _ _) true  bs       e = differ (cong first e)
  by (same _ t)    b     (x ∷ xs) e = from-empty m fs t (x ∷ xs) (cong rest-of e)
  by (split _ l _) false (x ∷ xs) e = from-empty m fs l (x ∷ xs) (cong rest-of e)
only-if (suc m) (true , fs)  (read _)   (unread _) ()
only-if (suc m) (true , fs)  (read p)   (read p′)  h (b ∷ bs) e = only-if-at m fs p p′ h b bs e
only-if-at m fs (same _ t)    (same _ t′)     h       b     bs e = only-if m fs t t′ h bs (cong rest-of e)
only-if-at m fs (split _ l _) (split _ l′ _)  (h , _) false bs e = only-if m fs l l′ h bs (cong rest-of e)
only-if-at m fs (split _ _ r) (split _ _ r′)  (_ , h) true  bs e = only-if m fs r r′ h bs (cong rest-of e)
only-if-at m fs (same _ _)    (split _ _ _)   ()
only-if-at m fs (split _ _ _) (same _ _)      ()

-- A check that a program can make: the walk in the longer index passes no more places.
no-longer-walk    : (m : Nat) (fs : Bits m) (t t′ : Held A m fs) → Longer m fs t t′ → (bs : List Bool) → walk m fs t′ bs ≡ walk m fs t bs → Stands m fs t t′ bs
no-longer-walk-at : (m : Nat) (fs : Bits m) (p p′ : Place (Held A m fs)) → Longer-at m fs p p′ → (b : Bool) (bs : List Bool) → walk-at m fs p′ b bs ≡ walk-at m fs p b bs → Stands-at m fs p p′ b bs
no-longer-walk m       fs           t          t′         h []       e = tt
no-longer-walk zero    _            _          _          h (_ ∷ _)  e = tt
no-longer-walk (suc m) (false , fs) t          t′         h (b ∷ bs) e = no-longer-walk m fs t t′ h (b ∷ bs) e
no-longer-walk (suc m) (true , fs)  (unread _) (unread _) h (_ ∷ _)  e = tt
no-longer-walk (suc m) (true , fs)  (unread _) (read _)   h (_ ∷ _)  ()
no-longer-walk (suc m) (true , fs)  (read _)   (unread _) ()
no-longer-walk (suc m) (true , fs)  (read p)   (read p′)  h (b ∷ bs) e = no-longer-walk-at m fs p p′ h b bs (cong (λ n → n - 1) e)
no-longer-walk-at m fs (same _ t)    (same _ t′)     h       b     bs e = no-longer-walk m fs t t′ h bs e
no-longer-walk-at m fs (split _ l _) (split _ l′ _)  (h , _) false bs e = no-longer-walk m fs l l′ h bs e
no-longer-walk-at m fs (split _ _ r) (split _ _ r′)  (_ , h) true  bs e = no-longer-walk m fs r r′ h bs e
no-longer-walk-at m fs (same _ _)    (split _ _ _)   ()
no-longer-walk-at m fs (split _ _ _) (same _ _)      ()

------------------------------------------------------------------------
-- 6. What several noted ways give up

private
  deeper : (b : Bool) {es bs : List Bool} → es inside bs → (b ∷ es) inside (b ∷ bs)
  deeper b (x , p) = x , cong (b ∷_) p

  under : {a b : Bool} {as bs : List Bool} → (a ∷ as) inside (b ∷ bs) → as inside bs
  under (x , p) = x , cong rest-of p

  same-first : {a b : Bool} {as bs : List Bool} → (a ∷ as) inside (b ∷ bs) → a ≡ b
  same-first (_ , p) = cong first p

-- For a place that is there, the two forms name the same part. They differ only below unread ones.
as-noted    : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs as : List Bool) → has m fs t as ≡ true → as inside normal m fs t bs → as inside noted m fs t bs
as-noted-at : (m : Nat) (fs : Bits m) (p : Place (Held A m fs)) (b : Bool) (bs as : List Bool) → has-at m fs p as ≡ true → as inside normal-at m fs p b bs → as inside noted-at m fs p b bs
as-noted m       fs           t          []       as _ i = i
as-noted zero    _            c          (_ ∷ _)  as () i
as-noted (suc m) (false , fs) t          (b ∷ bs) as h i = as-noted m fs t (b ∷ bs) as h i
as-noted (suc m) (true , fs)  (unread _) (_ ∷ _)  as () i
as-noted (suc m) (true , fs)  (read p)   (b ∷ bs) as h i = as-noted-at m fs p b bs as h i
as-noted-at m fs (same _ _)    b     bs []           h (_ , ())
as-noted-at m fs (same _ t)    b     bs (false ∷ as) h i = deeper false (as-noted m fs t bs as h (under i))
as-noted-at m fs (same _ _)    b     bs (true ∷ as)  () i
as-noted-at m fs (split _ _ _) false bs []           h (_ , ())
as-noted-at m fs (split _ _ _) true  bs []           h (_ , ())
as-noted-at m fs (split _ l _) false bs (false ∷ as) h i = deeper false (as-noted m fs l bs as h (under i))
as-noted-at m fs (split _ _ r) true  bs (true ∷ as)  h i = deeper true (as-noted m fs r bs as h (under i))
as-noted-at m fs (split _ _ _) false bs (true ∷ as)  h i = differ (same-first i)
as-noted-at m fs (split _ _ _) true  bs (false ∷ as) h i = differ (sym (same-first i))

module _ {A : Set} (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) where

  -- The wishes as they were asked, and the versions of the index in which they were noted since.
  -- `Now C bs`: bs is what is noted of one of them for this index.
  Now : Parts → Parts
  Now C bs = Σ (List Bool) (λ es → C es × (bs ≡ noted m fs t es))

  noted-gives : (es as : List Bool) → (Gives m fs ws cs t (noted m fs t es) as → Gives m fs ws cs t es as) × (Gives m fs ws cs t es as → Gives m fs ws cs t (noted m fs t es) as)
  noted-gives es as = subst (λ u → has m fs u as ≡ false) e , subst (λ u → has m fs u as ≡ false) (sym e)
    where
    e = carried-drops m fs ws cs t t (agree-self m fs t) es

  -- If each wish gives up a place that is there, the noted ways have a common part, and with it
  -- the place goes.
  all-give : (C : Parts) (r : Maybe (List Bool)) → Reads (Now C) r → (as : List Bool) → has m fs t as ≡ true → ((es : List Bool) → C es → Gives m fs ws cs t es as)
           → Σ (List Bool) (λ ds → (r ≡ just ds) × Gives m fs ws cs t ds as)
  all-give C r R as p g = by r R
    where
    leads : (bs : List Bool) → Now C bs → as inside bs
    leads bs (es , (c , e)) = subst (as inside_) (sym e) (as-noted m fs t es as p (only-goes m fs ws cs t es as p (g es c)))
    by : (r : Maybe (List Bool)) → Reads (Now C) r → Σ (List Bool) (λ ds → (r ≡ just ds) × Gives m fs ws cs t ds as)
    by nothing   R                             = ⊥-elim (R as leads)
    by (just ds) (_ , inl (es , (c , e)))      = ds , (refl , subst (λ xs → Gives m fs ws cs t xs as) (sym e) (snd (noted-gives es as) (g es c)))
    by (just ds) (_ , inr e)                   = ds , (refl , subst (λ xs → Gives m fs ws cs t xs as) (sym e) (goes m fs ws cs t [] as (as , refl)))

  -- What goes with the common part is given up by each wish as it was asked.
  only-all-give : (C : Parts) (ds : List Bool) → Reads (Now C) (just ds) → (as : List Bool) → has m fs t as ≡ true → Gives m fs ws cs t ds as → (es : List Bool) → C es → Gives m fs ws cs t es as
  only-all-give C ds R as p g es c = fst (noted-gives es as) (Normal.only-all-give m fs ws cs t (Now C) ds R as p g (noted m fs t es) (es , (c , refl)))
