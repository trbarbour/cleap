{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34L, one name for each part of an index. A part is named by the way of bits that
-- leads to it. Where no path has drawn the key, one index serves both bits (CA27G's `same`),
-- so ways that differ only there lead to one part. CA33L compares ways, and calls such parts
-- apart. Here a way is written in one normal form: at such a place the bit is always 0, and a
-- way that leads beyond what was read stops there.
--
-- Proved for each index, whatever was asked before:
--   the normal way drops the same index, not only the same places (`normal-same`)
--   a place goes exactly if the normal way leads to it or above it (`goes`, `only-goes`)
--   for normal ways, the part common to several (CA33L's rule) has exactly the places that
--     each of them gives up (`all-give`, `only-all-give`)
--   where CA33L's rule finds a common part of the ways as they were asked, the normal ways have
--     the same one (`old-then-same`)
--   the walk takes at most one step for each bit, and for each key (`walk-short`, `walk-low`)
module CA34L.Normal where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; _≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-mono ; +-suc ; more)
open import CA14C.Program using (Keys ; Bits)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Path ; kept)
open import CA27G.Index
open import CA28Q.Bound using (place-count ; seat-empty)
open import CA28Q.Bounded
open import CA33L.Bound using (_inside_ ; inside-again)
open import CA33S.Shared using (Parts ; Reads ; only-one)

private variable
  A : Set

private
  clash : {X : Set} → false ≡ true → X
  clash ()

  tail-is : {a b : Bool} {as bs : List Bool} → (a ∷ as) ≡ (b ∷ bs) → (a ≡ b) × (as ≡ bs)
  tail-is {a} e = cong first e , cong rest e
    where
    first : List Bool → Bool
    first []      = a
    first (x ∷ _) = x
    rest : List Bool → List Bool
    rest []       = []
    rest (_ ∷ xs) = xs

  deeper : (b : Bool) {es bs : List Bool} → es inside bs → (b ∷ es) inside (b ∷ bs)
  deeper b (x , p) = x , cong (b ∷_) p

  under : {a b : Bool} {as bs : List Bool} → (a ∷ as) inside (b ∷ bs) → (a ≡ b) × (as inside bs)
  under (x , p) = fst (tail-is p) , (x , snd (tail-is p))

------------------------------------------------------------------------
-- 1. The normal way

normal    : (m : Nat) (fs : Bits m) → Held A m fs → List Bool → List Bool
normal-at : (m : Nat) (fs : Bits m) → Place (Held A m fs) → Bool → List Bool → List Bool
normal m       fs           t          []       = []
normal zero    _            c          (_ ∷ _)  = false ∷ []
normal (suc m) (false , fs) t          (b ∷ bs) = normal m fs t (b ∷ bs)
normal (suc m) (true , fs)  (unread _) (_ ∷ _)  = false ∷ []
normal (suc m) (true , fs)  (read p)   (b ∷ bs) = normal-at m fs p b bs
normal-at m fs (same _ t)    _     bs = false ∷ normal m fs t bs
normal-at m fs (split _ l _) false bs = false ∷ normal m fs l bs
normal-at m fs (split _ _ r) true  bs = true ∷ normal m fs r bs

-- It drops the same index.
normal-same    : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) (bs : List Bool) → dropped m fs ws (normal m fs t bs) cs t ≡ dropped m fs ws bs cs t
normal-same-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) (p : Place (Held A m fs)) (b : Bool) (bs : List Bool)
               → dropped (suc m) (true , fs) (i , is) (normal-at m fs p b bs) cs (read p) ≡ dropped (suc m) (true , fs) (i , is) (b ∷ bs) cs (read p)
normal-same m       fs           ws       cs t          []       = refl
normal-same zero    _            ws       cs c          (_ ∷ _)  = refl
normal-same (suc m) (false , fs) (_ , is) cs t          (b ∷ bs) = trans (skipped (normal m fs t (b ∷ bs)) (not-empty m fs t b bs)) (normal-same m fs is cs t (b ∷ bs))
  where
  -- A key that is decided takes no bit. Only the empty way ends above it.
  Longer : List Bool → Set
  Longer []      = ⊥
  Longer (_ ∷ _) = ⊤
  not-empty : (m : Nat) (fs : Bits m) (t : Held _ m fs) (b : Bool) (bs : List Bool) → Longer (normal m fs t (b ∷ bs))
  not-empty zero    _            c                      b     bs = tt
  not-empty (suc m) (false , fs) t                      b     bs = not-empty m fs t b bs
  not-empty (suc m) (true , fs)  (unread _)             b     bs = tt
  not-empty (suc m) (true , fs)  (read (same _ _))    b     bs = tt
  not-empty (suc m) (true , fs)  (read (split _ _ _)) false bs = tt
  not-empty (suc m) (true , fs)  (read (split _ _ _)) true  bs = tt
  skipped : (ds : List Bool) → Longer ds → dropped (suc m) (false , fs) (_ , is) ds cs t ≡ dropped m fs is ds cs t
  skipped (_ ∷ _) _ = refl
normal-same (suc m) (true , fs)  (_ , _)  cs (unread _) (_ ∷ _)  = refl
normal-same (suc m) (true , fs)  (i , is) cs (read p)   (b ∷ bs) = normal-same-at m fs i is cs p b bs
normal-same-at m fs i is cs (same s t)    b     bs = cong (λ u → read (same s u)) (normal-same m fs is (kept i false cs) t bs)
normal-same-at m fs i is cs (split s l r) false bs = cong (λ u → read (split s u r)) (normal-same m fs is (kept i false cs) l bs)
normal-same-at m fs i is cs (split s l r) true  bs = cong (λ u → read (split s l u)) (normal-same m fs is (kept i true cs) r bs)

-- What is normal stays as it is.
normal-again    : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs : List Bool) → normal m fs t (normal m fs t bs) ≡ normal m fs t bs
normal-again-at : (m : Nat) (fs : Bits m) (p : Place (Held A m fs)) (b : Bool) (bs : List Bool) → normal (suc m) (true , fs) (read p) (normal-at m fs p b bs) ≡ normal-at m fs p b bs
normal-again m       fs           t          []       = refl
normal-again zero    _            c          (_ ∷ _)  = refl
normal-again (suc m) (false , fs) t          (b ∷ bs) = skipped (normal m fs t (b ∷ bs)) (normal-again m fs t (b ∷ bs))
  where
  skipped : (ds : List Bool) → normal m fs t ds ≡ ds → normal (suc m) (false , fs) t ds ≡ ds
  skipped []      _ = refl
  skipped (_ ∷ _) e = e
normal-again (suc m) (true , fs)  (unread _) (_ ∷ _)  = refl
normal-again (suc m) (true , fs)  (read p)   (b ∷ bs) = normal-again-at m fs p b bs
normal-again-at m fs (same _ t)    b     bs = cong (false ∷_) (normal-again m fs t bs)
normal-again-at m fs (split _ l _) false bs = cong (false ∷_) (normal-again m fs l bs)
normal-again-at m fs (split _ _ r) true  bs = cong (true ∷_) (normal-again m fs r bs)

-- A way that goes on goes on in normal form.
normal-inside    : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs es : List Bool) → normal m fs t (bs ++ es) inside normal m fs t bs
normal-inside-at : (m : Nat) (fs : Bits m) (p : Place (Held A m fs)) (b : Bool) (bs es : List Bool) → normal-at m fs p b (bs ++ es) inside normal-at m fs p b bs
normal-inside m       fs           t          []       es = normal m fs t es , refl
normal-inside zero    _            c          (_ ∷ _)  es = [] , refl
normal-inside (suc m) (false , fs) t          (b ∷ bs) es = normal-inside m fs t (b ∷ bs) es
normal-inside (suc m) (true , fs)  (unread _) (_ ∷ _)  es = [] , refl
normal-inside (suc m) (true , fs)  (read p)   (b ∷ bs) es = normal-inside-at m fs p b bs es
normal-inside-at m fs (same _ t)    b     bs es = deeper false (normal-inside m fs t bs es)
normal-inside-at m fs (split _ l _) false bs es = deeper false (normal-inside m fs l bs es)
normal-inside-at m fs (split _ _ r) true  bs es = deeper true (normal-inside m fs r bs es)

------------------------------------------------------------------------
-- 2. The places one by one. A place is named by the way to it, with 0 where no path has drawn
-- the key.

has    : (m : Nat) (fs : Bits m) → Held A m fs → List Bool → Bool
has-at : (m : Nat) (fs : Bits m) → Place (Held A m fs) → List Bool → Bool
has zero    _            c          as = false
has (suc m) (false , fs) t          as = has m fs t as
has (suc m) (true , fs)  (unread _) as = false
has (suc m) (true , fs)  (read p)   as = has-at m fs p as
has-at m fs p             []           = true
has-at m fs (same _ t)    (false ∷ as) = has m fs t as
has-at m fs (same _ t)    (true ∷ as)  = false
has-at m fs (split _ l _) (false ∷ as) = has m fs l as
has-at m fs (split _ _ r) (true ∷ as)  = has m fs r as

seat-none : (m : Nat) (fs : Bits m) (c : Cell A) (as : List Bool) → has m fs (seat m fs c) as ≡ false
seat-none zero    _            c as = refl
seat-none (suc m) (false , fs) c as = seat-none m fs c as
seat-none (suc m) (true , fs)  c as = refl

-- A place that the way leads to, or that lies below, goes.
goes    : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) (bs as : List Bool) → as inside normal m fs t bs → has m fs (dropped m fs ws bs cs t) as ≡ false
goes-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) (p : Place (Held A m fs)) (b : Bool) (bs as : List Bool) → as inside normal-at m fs p b bs → has-at m fs (dropped-at m fs i is b bs cs p) as ≡ false
goes m       fs           ws       cs t          []       as _ = seat-none m fs (ready cs) as
goes zero    _            ws       cs c          (_ ∷ _)  as _ = refl
goes (suc m) (false , fs) (_ , is) cs t          (b ∷ bs) as h = goes m fs is cs t (b ∷ bs) as h
goes (suc m) (true , fs)  (_ , _)  cs (unread _) (_ ∷ _)  as _ = refl
goes (suc m) (true , fs)  (i , is) cs (read p)   (b ∷ bs) as h = goes-at m fs i is cs p b bs as h
goes-at m fs i is cs (same _ _)    b     bs []           (_ , ())
goes-at m fs i is cs (same _ t)    b     bs (false ∷ as) h = goes m fs is _ t bs as (snd (under h))
goes-at m fs i is cs (same _ _)    b     bs (true ∷ as)  h = refl
goes-at m fs i is cs (split _ _ _) false bs []           (_ , ())
goes-at m fs i is cs (split _ l _) false bs (false ∷ as) h = goes m fs is _ l bs as (snd (under h))
goes-at m fs i is cs (split _ _ _) false bs (true ∷ as)  h = clash (sym (fst (under h)))
goes-at m fs i is cs (split _ _ _) true  bs []           (_ , ())
goes-at m fs i is cs (split _ _ _) true  bs (false ∷ as) h = clash (fst (under h))
goes-at m fs i is cs (split _ _ r) true  bs (true ∷ as)  h = goes m fs is _ r bs as (snd (under h))

-- No other place goes.
only-goes    : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) (bs as : List Bool) → has m fs t as ≡ true → has m fs (dropped m fs ws bs cs t) as ≡ false → as inside normal m fs t bs
only-goes-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) (p : Place (Held A m fs)) (b : Bool) (bs as : List Bool) → has-at m fs p as ≡ true → has-at m fs (dropped-at m fs i is b bs cs p) as ≡ false → as inside normal-at m fs p b bs
only-goes m       fs           ws       cs t          []       as _ _ = as , refl
only-goes zero    _            ws       cs c          (_ ∷ _)  as ()
only-goes (suc m) (false , fs) (_ , is) cs t          (b ∷ bs) as h g = only-goes m fs is cs t (b ∷ bs) as h g
only-goes (suc m) (true , fs)  (_ , _)  cs (unread _) (_ ∷ _)  as ()
only-goes (suc m) (true , fs)  (i , is) cs (read p)   (b ∷ bs) as h g = only-goes-at m fs i is cs p b bs as h g
only-goes-at m fs i is cs (same _ _)    b     bs []           h ()
only-goes-at m fs i is cs (same _ t)    b     bs (false ∷ as) h g = deeper false (only-goes m fs is _ t bs as h g)
only-goes-at m fs i is cs (same _ _)    b     bs (true ∷ as)  ()
only-goes-at m fs i is cs (split _ _ _) false bs []           h ()
only-goes-at m fs i is cs (split _ l _) false bs (false ∷ as) h g = deeper false (only-goes m fs is _ l bs as h g)
only-goes-at m fs i is cs (split _ _ _) false bs (true ∷ as)  h g = clash (trans (sym g) h)
only-goes-at m fs i is cs (split _ _ _) true  bs []           h ()
only-goes-at m fs i is cs (split _ _ _) true  bs (false ∷ as) h g = clash (trans (sym g) h)
only-goes-at m fs i is cs (split _ _ r) true  bs (true ∷ as)  h g = deeper true (only-goes m fs is _ r bs as h g)

-- And none is new.
none-new    : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) (bs as : List Bool) → has m fs t as ≡ false → has m fs (dropped m fs ws bs cs t) as ≡ false
none-new-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) (p : Place (Held A m fs)) (b : Bool) (bs as : List Bool) → has-at m fs p as ≡ false → has-at m fs (dropped-at m fs i is b bs cs p) as ≡ false
none-new m       fs           ws       cs t          []       as _ = seat-none m fs (ready cs) as
none-new zero    _            ws       cs c          (_ ∷ _)  as _ = refl
none-new (suc m) (false , fs) (_ , is) cs t          (b ∷ bs) as h = none-new m fs is cs t (b ∷ bs) as h
none-new (suc m) (true , fs)  (_ , _)  cs (unread _) (_ ∷ _)  as _ = refl
none-new (suc m) (true , fs)  (i , is) cs (read p)   (b ∷ bs) as h = none-new-at m fs i is cs p b bs as h
none-new-at m fs i is cs p             b     bs []           ()
none-new-at m fs i is cs (same _ t)    b     bs (false ∷ as) h = none-new m fs is _ t bs as h
none-new-at m fs i is cs (same _ _)    b     bs (true ∷ as)  h = refl
none-new-at m fs i is cs (split _ l _) false bs (false ∷ as) h = none-new m fs is _ l bs as h
none-new-at m fs i is cs (split _ _ _) false bs (true ∷ as)  h = h
none-new-at m fs i is cs (split _ _ _) true  bs (false ∷ as) h = h
none-new-at m fs i is cs (split _ _ r) true  bs (true ∷ as)  h = none-new m fs is _ r bs as h

-- If one goes, fewer are counted.
counts-less    : (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) (bs as : List Bool) → has m fs t as ≡ true → has m fs (dropped m fs ws bs cs t) as ≡ false → suc (places-in m fs (dropped m fs ws bs cs t)) ≤ places-in m fs t
counts-less-at : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) (p : Place (Held A m fs)) (b : Bool) (bs as : List Bool) → has-at m fs p as ≡ true → has-at m fs (dropped-at m fs i is b bs cs p) as ≡ false
               → suc (place-count m fs (dropped-at m fs i is b bs cs p)) ≤ place-count m fs p
counts-less m       fs           ws       cs t          []       as h _ = subst (λ n → suc n ≤ places-in m fs t) (sym (seat-empty m fs (ready cs))) (some m fs t as h)
  where
  some : (m : Nat) (fs : Bits m) (t : Held _ m fs) (as : List Bool) → has m fs t as ≡ true → 1 ≤ places-in m fs t
  some zero    _            c                     as ()
  some (suc m) (false , fs) t                     as h = some m fs t as h
  some (suc m) (true , fs)  (unread _)            as ()
  some (suc m) (true , fs)  (read (same _ _))    as h = tt
  some (suc m) (true , fs)  (read (split _ _ _)) as h = tt
counts-less zero    _            ws       cs c          (_ ∷ _)  as ()
counts-less (suc m) (false , fs) (_ , is) cs t          (b ∷ bs) as h g = counts-less m fs is cs t (b ∷ bs) as h g
counts-less (suc m) (true , fs)  (_ , _)  cs (unread _) (_ ∷ _)  as ()
counts-less (suc m) (true , fs)  (i , is) cs (read p)   (b ∷ bs) as h g = counts-less-at m fs i is cs p b bs as h g
counts-less-at m fs i is cs (same _ _)    b     bs []           h ()
counts-less-at m fs i is cs (same _ t)    b     bs (false ∷ as) h g = counts-less m fs is _ t bs as h g
counts-less-at m fs i is cs (same _ _)    b     bs (true ∷ as)  ()
counts-less-at m fs i is cs (split _ _ _) false bs []           h ()
counts-less-at m fs i is cs (split _ l r) false bs (false ∷ as) h g = +-mono (suc (places-in m fs (dropped m fs is bs (kept i false cs) l))) (places-in m fs l) (places-in m fs r) (places-in m fs r) (counts-less m fs is _ l bs as h g) (≤-refl (places-in m fs r))
counts-less-at m fs i is cs (split _ _ _) false bs (true ∷ as)  h g = clash (trans (sym g) h)
counts-less-at m fs i is cs (split _ _ _) true  bs []           h ()
counts-less-at m fs i is cs (split _ _ _) true  bs (false ∷ as) h g = clash (trans (sym g) h)
counts-less-at m fs i is cs (split _ l r) true  bs (true ∷ as)  h g = subst (_≤ (places-in m fs l + places-in m fs r)) (+-suc (places-in m fs l) (places-in m fs (dropped m fs is bs (kept i true cs) r)))
  (+-mono (places-in m fs l) (places-in m fs l) (suc (places-in m fs (dropped m fs is bs (kept i true cs) r))) (places-in m fs r) (≤-refl (places-in m fs l)) (counts-less m fs is _ r bs as h g))

------------------------------------------------------------------------
-- 3. Several ways, and what all of them give up. `Reads C r` is CA33S's: r is the part common
-- to the ways in C, or `nothing` if they lie apart.

module _ {A : Set} (m : Nat) (fs : Bits m) (ws : Keys m) (cs : List (Path A)) (t : Held A m fs) where

  Gives : List Bool → List Bool → Set
  Gives bs as = has m fs (dropped m fs ws bs cs t) as ≡ false

  Is-normal : List Bool → Set
  Is-normal bs = normal m fs t bs ≡ bs

  -- A part that lies in another gives up no more.
  inside-gives : (ds bs : List Bool) → ds inside bs → (as : List Bool) → has m fs t as ≡ true → Gives ds as → Gives bs as
  inside-gives ds bs (es , e) as p g = goes m fs ws cs t bs as (inside-again as (normal m fs t ds) (normal m fs t bs) (only-goes m fs ws cs t ds as p g)
    (subst (λ xs → normal m fs t xs inside normal m fs t bs) (sym e) (normal-inside m fs t bs es)))

  -- What goes with the common part is given up by each. This needs no normal ways.
  only-all-give : (C : Parts) (ds : List Bool) → Reads C (just ds) → (as : List Bool) → has m fs t as ≡ true → Gives ds as → (bs : List Bool) → C bs → Gives bs as
  only-all-give C ds (h , _) as p g bs c = inside-gives ds bs (h bs c) as p g

  -- If each of the normal ways gives up a place, they have a common part, and the place goes.
  all-give : (C : Parts) (r : Maybe (List Bool)) → Reads C r → ((bs : List Bool) → C bs → Is-normal bs) → (as : List Bool) → has m fs t as ≡ true → ((bs : List Bool) → C bs → Gives bs as) → Σ (List Bool) (λ ds → (r ≡ just ds) × Gives ds as)
  all-give C r R n as p g = by r R
    where
    leads : (bs : List Bool) → C bs → as inside bs
    leads bs c = subst (as inside_) (n bs c) (only-goes m fs ws cs t bs as p (g bs c))
    by : (r : Maybe (List Bool)) → Reads C r → Σ (List Bool) (λ ds → (r ≡ just ds) × Gives ds as)
    by nothing   R           = ⊥-elim (R as leads)
    by (just ds) (_ , inl c) = ds , (refl , g ds c)
    by (just ds) (_ , inr e) = ds , (refl , subst (λ xs → Gives xs as) (sym e) (goes m fs ws cs t [] as (as , refl)))

  -- The ways in normal form
  Normals : Parts → Parts
  Normals C bs = Σ (List Bool) (λ es → C es × (bs ≡ normal m fs t es))

  -- Where the ways as they were asked have a common part, the normal ones have the same.
  old-then-same : (C : Parts) (ds : List Bool) (r : Maybe (List Bool)) → Reads C (just ds) → Reads (Normals C) r → (r ≡ just (normal m fs t ds)) × (dropped m fs ws (normal m fs t ds) cs t ≡ dropped m fs ws ds cs t)
  old-then-same C ds r (h , c) R = only-one (Normals C) r (just (normal m fs t ds)) R (inner , by c) , normal-same m fs ws cs t ds
    where
    further : (es : List Bool) → ds inside es → normal m fs t ds inside normal m fs t es
    further es (xs , e) = subst (λ ys → normal m fs t ys inside normal m fs t es) (sym e) (normal-inside m fs t es xs)
    inner : (bs : List Bool) → Normals C bs → normal m fs t ds inside bs
    inner bs (es , (i , e)) = subst (normal m fs t ds inside_) (sym e) (further es (h es i))
    by : C ds ⊎ (ds ≡ []) → Normals C (normal m fs t ds) ⊎ (normal m fs t ds ≡ [])
    by (inl i)    = inl (ds , (i , refl))
    by (inr refl) = inr refl

------------------------------------------------------------------------
-- 4. What the walk costs: one step for each place that it passes

walk    : (m : Nat) (fs : Bits m) → Held A m fs → List Bool → Nat
walk-at : (m : Nat) (fs : Bits m) → Place (Held A m fs) → Bool → List Bool → Nat
walk m       fs           t          []       = 0
walk zero    _            c          (_ ∷ _)  = 0
walk (suc m) (false , fs) t          (b ∷ bs) = walk m fs t (b ∷ bs)
walk (suc m) (true , fs)  (unread _) (_ ∷ _)  = 0
walk (suc m) (true , fs)  (read p)   (b ∷ bs) = suc (walk-at m fs p b bs)
walk-at m fs (same _ t)    _     bs = walk m fs t bs
walk-at m fs (split _ l _) false bs = walk m fs l bs
walk-at m fs (split _ _ r) true  bs = walk m fs r bs

walk-short    : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs : List Bool) → walk m fs t bs ≤ length bs
walk-short-at : (m : Nat) (fs : Bits m) (p : Place (Held A m fs)) (b : Bool) (bs : List Bool) → walk-at m fs p b bs ≤ length bs
walk-short m       fs           t          []       = tt
walk-short zero    _            c          (_ ∷ _)  = tt
walk-short (suc m) (false , fs) t          (b ∷ bs) = walk-short m fs t (b ∷ bs)
walk-short (suc m) (true , fs)  (unread _) (_ ∷ _)  = tt
walk-short (suc m) (true , fs)  (read p)   (b ∷ bs) = walk-short-at m fs p b bs
walk-short-at m fs (same _ t)    b     bs = walk-short m fs t bs
walk-short-at m fs (split _ l _) false bs = walk-short m fs l bs
walk-short-at m fs (split _ _ r) true  bs = walk-short m fs r bs

walk-low    : (m : Nat) (fs : Bits m) (t : Held A m fs) (bs : List Bool) → walk m fs t bs ≤ m
walk-low-at : (m : Nat) (fs : Bits m) (p : Place (Held A m fs)) (b : Bool) (bs : List Bool) → walk-at m fs p b bs ≤ m
walk-low m       fs           t          []       = tt
walk-low zero    _            c          (_ ∷ _)  = tt
walk-low (suc m) (false , fs) t          (b ∷ bs) = ≤-trans (walk m fs t (b ∷ bs)) m (suc m) (walk-low m fs t (b ∷ bs)) (more 1 m)
walk-low (suc m) (true , fs)  (unread _) (_ ∷ _)  = tt
walk-low (suc m) (true , fs)  (read p)   (b ∷ bs) = walk-low-at m fs p b bs
walk-low-at m fs (same _ t)    b     bs = walk-low m fs t bs
walk-low-at m fs (split _ l _) false bs = walk-low m fs l bs
walk-low-at m fs (split _ _ r) true  bs = walk-low m fs r bs
