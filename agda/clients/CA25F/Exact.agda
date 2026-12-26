{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25F, the theorems. If the request covers the tree, selection is indexing into
-- CA24L's table without the rows that failed or were halted, and the numbers used on the way
-- are the numbers of its rows with the bits chosen so far.
module CA25F.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_ ; _-_ ; _<_)
open import Kics.Bag using (to ; each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided ; sameID)
open import CA14C.Program using (Keys ; Bits ; map ; select ; keep-if ; same-bit)
open import CA14C.Order using (each-map ; each-++)
open import CA14C.Project using (size)
open import CA18D.Order using (walk ; walkC ; walk-fitting)
open import CA18D.Paths using (fitting-once)
open import CA18D.Word using (need ; shut ; length ; open-keys ; open-keysC ; open-keys-cong ; shut-more ; known ; sameID-self ; sameID-sound)
open import CA19B.Plan using (Route)
open import CA19B.Table using (follow ; completions)
open import CA20C.Assign using (assigned ; assigned-respects ; fate ; fateC ; Named ; or-false ; row-decisions ; side)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends ; endsC ; step)
open import CA20C.Order using (assignments)
open import CA20C.Partition using (Covers ; CoversC)
open import CA21F.Paid using (Paid)
open import CA21G.Exact using (as-walk ; all-places)
open import CA21G.Position using (Place)
open import CA22G.Exact using (_!_ ; mapped) renaming (successes to path-successes)
open import CA22G.Success using (Success ; ladder ; top ; rest)
open import CA23P.Exact using () renaming (select-list to path-list)
open import CA23P.Select using () renaming (selected to path-selected)
open import CA24L.Exact using (same-list)
open import CA24L.Slice using (own-place ; table)
open import CA25F.Select

private variable
  A B C : Set

------------------------------------------------------------------------
-- The specification: the rows of a table that won

won-row : {m : Nat} → Place m A → List (Won m A)
won-row (ρ , r , won v)  = (ρ , r , v) ∷ []
won-row (ρ , r , lost)   = []
won-row (ρ , r , halted) = []

successes : (m : Nat) → Keys m → Nat → Decisions → Tree A → List (Won m A)
successes m ws f δ t = each (table m ws f δ t) won-row

begins : List Bool → {m : Nat} → Bits m → Bool
begins []      ρ             = true
begins (b ∷ p) {zero}  _       = false
begins (b ∷ p) {suc m} (c , ρ) = same-bit c b && begins p ρ

------------------------------------------------------------------------
-- Lists and numbers

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  sum : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
  sum refl refl = refl

  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  double : (s : Nat) → s * 2 ≡ s + s
  double zero    = refl
  double (suc s) = cong suc (trans (cong suc (double s)) (sym (+-suc s s)))

  over : (b k : Nat) → (k < b) ≡ false → b + (k - b) ≡ k
  over zero    k       e = refl
  over (suc b) zero    ()
  over (suc b) (suc k) e = cong suc (over b k e)

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-each : (g : B → C) (h : A → List B) (xs : List A) → map g (each xs h) ≡ each xs (λ x → map g (h x))
  map-each g h []       = refl
  map-each g h (x ∷ xs) = trans (map-++ g (h x) (each xs h)) (cong (map g (h x) ++_) (map-each g h xs))

  each-same : (g h : A → List B) (xs : List A) → ((x : A) → x ∈ xs → g x ≡ h x) → each xs g ≡ each xs h
  each-same g h []       e = refl
  each-same g h (x ∷ xs) e = two (e x (inl refl)) (each-same g h xs λ y i → e y (inr i))

  !-left : (xs ys : List A) (k : Nat) → (k < size xs) ≡ true → (xs ++ ys) ! k ≡ xs ! k
  !-left []       ys k       ()
  !-left (x ∷ xs) ys zero    e = refl
  !-left (x ∷ xs) ys (suc k) e = !-left xs ys k e

  !-right : (xs ys : List A) (k : Nat) → (xs ++ ys) ! (size xs + k) ≡ ys ! k
  !-right []       ys k = refl
  !-right (x ∷ xs) ys k = !-right xs ys k

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

  or-right : (a b : Bool) → b ≡ true → (a || b) ≡ true
  or-right true  b e = refl
  or-right false b e = e

  just-in : {a b : Bool} → just a ≡ just b → a ≡ b
  just-in e = cong or-false e

  same-self : (b : Bool) → same-bit b b ≡ true
  same-self false = refl
  same-self true  = refl

  same-sound : (a b : Bool) → same-bit a b ≡ true → a ≡ b
  same-sound false false e = refl
  same-sound false true  ()
  same-sound true  false ()
  same-sound true  true  e = refl

  same-swap : (a b : Bool) → same-bit a b ≡ same-bit b a
  same-swap false false = refl
  same-swap false true  = refl
  same-swap true  false = refl
  same-swap true  true  = refl

  All : (A → Set) → List A → Set
  All P []       = ⊤
  All P (x ∷ xs) = P x × All P xs

------------------------------------------------------------------------
-- 1. All rows of a list of paths, in the order of the request, and their number

hits  : (m : Nat) → Decisions → Keys m → List (Path A) → List (Won m A)
hitsC : Maybe Bool → (m : Nat) → Decisions → ID → Keys m → List (Path A) → List (Won (suc m) A)
hits zero    ε _        cs = map (λ c → tt , fst c , fst (snd c)) cs
hits (suc m) ε (i , is) cs = hitsC (decided i ε) m ε i is cs
hitsC (just b) m ε i is cs = map (λ p → (b , fst p) , snd p) (hits m ε is cs)
hitsC nothing  m ε i is cs = map (λ p → (false , fst p) , snd p) (hits m ((i , false) ∷ ε) is (kept i false cs))
                          ++ map (λ p → (true , fst p) , snd p) (hits m ((i , true) ∷ ε) is (kept i true cs))

private
  -- The keys that are neither decided nor on the route
  off : Decisions → Route → ID → Bool
  off ε r j = shut r j || shut ε j

  Weighed : (m : Nat) → Decisions → Keys m → Path A → Set
  Weighed m ε ws (r , _ , ss) = ss ≡ ladder (length (open-keys m (off ε r) ws))

  kept-all : (P Q : Path A → Set) (i : ID) (b : Bool) (cs : List (Path A))
           → ((r : Route) (v : A) (ss : List Nat) → decided i r ≡ just b → P (r , v , ss) → Q (r , v , ss))
           → ((r : Route) (v : A) (ss : List Nat) → decided i r ≡ nothing → P (r , v , ss) → Q (r , v , rest ss))
           → All P cs → All Q (kept i b cs)
  kept-all P Q i b []                  x o h       = tt
  kept-all P Q i b ((r , v , ss) ∷ cs) x o (h , hs) = go (decided i r) refl
    where
    more = kept-all P Q i b cs x o hs
    go : (c : Maybe Bool) → decided i r ≡ c → All Q (kept-one c b (r , v , ss) (kept i b cs))
    go nothing  e = o r v ss e h , more
    go (just c) e = by (same-bit c b) refl
      where
      by : (s : Bool) → same-bit c b ≡ s → All Q (kept-same s (r , v , ss) (kept i b cs))
      by true  q = x r v ss (trans e (cong just (same-sound c b q))) h , more
      by false q = more

  all-map : (P Q : A → Set) (xs : List A) → ((x : A) → P x → Q x) → All P xs → All Q xs
  all-map P Q []       g h        = tt
  all-map P Q (x ∷ xs) g (h , hs) = g x h , all-map P Q xs g hs

  open-at : (m : Nat) (s : ID → Bool) (i : ID) (is : Keys m) (b : Bool) → s i ≡ b → open-keys (suc m) s (i , is) ≡ open-keysC b m s i is
  open-at m s i is b e = cong (λ c → open-keysC c m s i is) e

  -- A key with a bit takes nothing away.
  weighed-shut : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (b : Bool) → decided i ε ≡ just b → (c : Path A) → Weighed (suc m) ε (i , is) c → Weighed m ε is c
  weighed-shut m ε i is b u (r , v , ss) w = trans w (cong (λ os → ladder (length os)) (open-at m (off ε r) i is true (or-right (shut r i) _ (cong known u))))

  weighed-on : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (b : Bool) (r : Route) (v : A) (ss : List Nat) → decided i r ≡ just b
             → Weighed (suc m) ε (i , is) (r , v , ss) → Weighed m ((i , b) ∷ ε) is (r , v , ss)
  weighed-on m ε i is b r v ss q w = trans w (cong (λ os → ladder (length os)) (trans (open-at m (off ε r) i is true (cong (λ c → known c || shut ε i) q)) (open-keys-cong m _ _ same is)))
    where
    same : (j : ID) → off ε r j ≡ off ((i , b) ∷ ε) r j
    same j = trans (go (sameID j i) refl) (cong (shut r j ||_) (sym (shut-more i b ε j)))
      where
      go : (c : Bool) → sameID j i ≡ c → (shut r j || shut ε j) ≡ (shut r j || (c || shut ε j))
      go false e = refl
      go true  e = trans (cong (_|| shut ε j) on) (sym (cong (_|| true) on))
        where
        on : shut r j ≡ true
        on = trans (cong (shut r) (sameID-sound j i e)) (cong known q)

  weighed-free : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (b : Bool) → decided i ε ≡ nothing → (r : Route) (v : A) (ss : List Nat) → decided i r ≡ nothing
               → Weighed (suc m) ε (i , is) (r , v , ss) → Weighed m ((i , b) ∷ ε) is (r , v , rest ss)
  weighed-free m ε i is b u r v ss q w = trans (cong rest (trans w (cong (λ os → ladder (length os)) (open-at m (off ε r) i is false (open-too (decided i r) (decided i ε) q u)))))
    (cong (λ os → ladder (length os)) (open-keys-cong m _ _ same is))
    where
    open-too : (c d : Maybe Bool) → c ≡ nothing → d ≡ nothing → (known c || known d) ≡ false
    open-too nothing nothing  p q = refl
    open-too nothing (just _) p ()
    open-too (just _) d       () q
    same : (j : ID) → (sameID j i || off ε r j) ≡ off ((i , b) ∷ ε) r j
    same j = trans (swap (sameID j i) (shut r j) (shut ε j)) (cong (shut r j ||_) (sym (shut-more i b ε j)))
      where
      swap : (a b c : Bool) → (a || (b || c)) ≡ (b || (a || c))
      swap true  true  c = refl
      swap true  false c = refl
      swap false b     c = refl

  next-weighed : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (b : Bool) → decided i ε ≡ nothing → (cs : List (Path A)) → All (Weighed (suc m) ε (i , is)) cs
               → All (Weighed m ((i , b) ∷ ε) is) (kept i b cs)
  next-weighed m ε i is b u cs = kept-all _ _ i b cs (weighed-on m ε i is b) (weighed-free m ε i is b u)

  -- The two sides of an open key share out the rows.
  shared : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) → decided i ε ≡ nothing → (cs : List (Path A)) → All (Weighed (suc m) ε (i , is)) cs
         → total (kept i false cs) + total (kept i true cs) ≡ total cs
  shared m ε i is u []                  h        = refl
  shared m ε i is u ((r , v , ss) ∷ cs) (h , hs) = go (decided i r) refl
    where
    F = kept i false cs
    T = kept i true cs
    more = shared m ε i is u cs hs
    go : (c : Maybe Bool) → decided i r ≡ c → total (kept-one c false (r , v , ss) F) + total (kept-one c true (r , v , ss) T) ≡ top ss + total cs
    go (just false) e = trans (+-assoc (top ss) (total F) (total T)) (cong (top ss +_) more)
    go (just true)  e = trans (sym (+-assoc (total F) (top ss) (total T))) (trans (cong (_+ total T) (+-comm (total F) (top ss))) (trans (+-assoc (top ss) (total F) (total T)) (cong (top ss +_) more)))
    go nothing      e = trans (four (top (rest ss)) (total F) (total T)) (sum half more)
      where
      four : (a f t : Nat) → (a + f) + (a + t) ≡ (a + a) + (f + t)
      four a f t = trans (+-assoc a f (a + t)) (trans (cong (a +_) (trans (sym (+-assoc f a t)) (trans (cong (_+ t) (+-comm f a)) (+-assoc a f t)))) (sym (+-assoc a a (f + t))))
      n = length (open-keys m (λ j → sameID j i || off ε r j) is)
      grown : ss ≡ ladder (suc n)
      grown = trans h (cong (λ os → ladder (length os)) (open-at m (off ε r) i is false (trans (cong (λ c → known c || shut ε i) e) (cong known u))))
      half : top (rest ss) + top (rest ss) ≡ top ss
      half = trans (cong (λ s → top (rest s) + top (rest s)) grown) (trans (sym (double (top (ladder n)))) (cong top (sym grown)))

-- A list of paths has as many rows as `total` says.
hits-size : (m : Nat) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) → All (Weighed m ε ws) cs → size (hits m ε ws cs) ≡ total cs
hits-size zero    ε _        cs h = trans (size-map _ cs) (ones cs h)
  where
  ones : (cs : List (Path _)) → All (Weighed zero ε _) cs → size cs ≡ total cs
  ones []                  h        = refl
  ones ((r , v , ss) ∷ cs) (h , hs) = trans (cong suc (ones cs hs)) (cong (_+ total cs) (sym (cong top h)))
hits-size {A} (suc m) ε (i , is) cs h = go (decided i ε) refl
  where
  go : (c : Maybe Bool) → decided i ε ≡ c → size (hitsC c m ε i is cs) ≡ total cs
  go (just b) u = trans (size-map _ (hits m ε is cs)) (hits-size m ε is cs (all-map _ _ cs (weighed-shut m ε i is b u) h))
  go nothing  u = trans (size-++ (map _ (hits m ((i , false) ∷ ε) is (kept i false cs))) _) (trans (sum (part false) (part true)) (shared m ε i is u cs h))
    where
    part : (b : Bool) → size (map (λ (p : Won m A) → (b , fst p) , snd p) (hits m ((i , b) ∷ ε) is (kept i b cs))) ≡ total (kept i b cs)
    part b = trans (size-map _ (hits m ((i , b) ∷ ε) is (kept i b cs))) (hits-size m _ is _ (next-weighed m ε i is b u cs h))

------------------------------------------------------------------------
-- 2. Selection is indexing, and the counts are those of the prefixes.

private
  ahead-map : {m : Nat} (b : Bool) (xs : List (Won m A)) (k : Nat) → ahead b (xs ! k) ≡ map (λ p → (b , fst p) , snd p) xs ! k
  ahead-map b []       k       = refl
  ahead-map b (x ∷ xs) zero    = refl
  ahead-map b (x ∷ xs) (suc k) = ahead-map b xs k

  nth-list : (cs : List (Path A)) (k : Nat) → nth cs k ≡ map (λ c → tt , fst c , fst (snd c)) cs ! k
  nth-list []       k       = refl
  nth-list (c ∷ cs) zero    = refl
  nth-list (c ∷ cs) (suc k) = nth-list cs k

pick-list : (m : Nat) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) → All (Weighed m ε ws) cs → (k : Nat) → pick m ε ws cs k ≡ hits m ε ws cs ! k
pick-list zero    ε _        cs h k = nth-list cs k
pick-list {A} (suc m) ε (i , is) cs h k = go (decided i ε) refl
  where
  onto : Bool → Won m A → Won (suc m) A
  onto b p = (b , fst p) , snd p
  go : (c : Maybe Bool) → decided i ε ≡ c → pickC c m ε i is cs k ≡ hitsC c m ε i is cs ! k
  go (just b) u = trans (cong (ahead b) (pick-list m ε is cs (all-map _ _ cs (weighed-shut m ε i is b u) h) k)) (ahead-map b (hits m ε is cs) k)
  go nothing  u = by (or-else (k < s))
    where
    s = total (kept i false cs)
    H : Bool → List (Won m A)
    H b = hits m ((i , b) ∷ ε) is (kept i b cs)
    F = map (onto false) (H false)
    T = map (onto true) (H true)
    side-of : (b : Bool) (k : Nat) → ahead b (pick m ((i , b) ∷ ε) is (kept i b cs) k) ≡ map (onto b) (H b) ! k
    side-of b k = trans (cong (ahead b) (pick-list m _ is _ (next-weighed m ε i is b u cs h) k)) (ahead-map b (H b) k)
    sF : size F ≡ s
    sF = trans (size-map _ (H false)) (hits-size m _ is _ (next-weighed m ε i is false u cs h))
    by : ((k < s) ≡ true) ⊎ ((k < s) ≡ false) → pick-in (k < s) m ε i is cs (kept i false cs) s k ≡ (F ++ T) ! k
    by (inl e) = trans (cong (λ c → pick-in c m ε i is cs (kept i false cs) s k) e) (trans (side-of false k) (sym (!-left F T k (trans (cong (k <_) sF) e))))
    by (inr e) = trans (cong (λ c → pick-in c m ε i is cs (kept i false cs) s k) e) (trans (side-of true (k - s))
      (sym (trans (cong ((F ++ T) !_) (trans (sym (over s k e)) (cong (_+ (k - s)) (sym sF)))) (!-right F T (k - s)))))

private
  select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
  select-++ p []       ys = refl
  select-++ p (x ∷ xs) ys = go (p x)
    where
    go : (b : Bool) → keep-if b x (select p (xs ++ ys)) ≡ keep-if b x (select p xs) ++ select p ys
    go true  = cong (x ∷_) (select-++ p xs ys)
    go false = select-++ p xs ys

  select-all : (xs : List A) → select (λ _ → true) xs ≡ xs
  select-all []       = refl
  select-all (x ∷ xs) = cong (x ∷_) (select-all xs)

  -- The rows with the bit `c` in front, and those whose bits begin with `b` and `p`
  same-first : {m : Nat} (c b : Bool) (p : List Bool) (xs : List (Won m A))
             → size (select (λ q → begins (b ∷ p) (fst q)) (map (λ q → (c , fst q) , snd q) xs)) ≡ if-same (same-bit c b) (size (select (λ q → begins p (fst q)) xs))
  same-first c b p []       = sym (none (same-bit c b))
    where
    none : (s : Bool) → if-same s 0 ≡ 0
    none true  = refl
    none false = refl
  same-first c b p (x ∷ xs) = go (same-bit c b) (begins p (fst x)) (same-first c b p xs)
    where
    go : (s e : Bool) {ys : List (Won _ _)} {zs : List (Won _ _)} → size ys ≡ if-same s (size zs)
       → size (keep-if (s && e) ((c , fst x) , snd x) ys) ≡ if-same s (size (keep-if e x zs))
    go true  true  h = cong suc h
    go true  false h = h
    go false e     h = h

count-hits : (m : Nat) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) → All (Weighed m ε ws) cs → (p : List Bool)
           → count-from m ε ws cs p ≡ size (select (λ q → begins p (fst q)) (hits m ε ws cs))
count-hits m       ε ws       cs h []      = sym (trans (cong size (select-all (hits m ε ws cs))) (hits-size m ε ws cs h))
count-hits zero    ε ws       cs h (b ∷ p) = sym (none cs)
  where
  none : (cs : List (Path _)) → size (select (λ q → begins (b ∷ p) (fst q)) (hits zero ε _ cs)) ≡ 0
  none []       = refl
  none (_ ∷ cs) = none cs
count-hits (suc m) ε (i , is) cs h (b ∷ p) = go (decided i ε) refl
  where
  go : (c : Maybe Bool) → decided i ε ≡ c → count-at c m ε i is cs b p ≡ size (select (λ q → begins (b ∷ p) (fst q)) (hitsC c m ε i is cs))
  go (just c) u = trans (cong (if-same (same-bit c b)) (count-hits m ε is cs (all-map _ _ cs (weighed-shut m ε i is c u) h) p)) (sym (same-first c b p (hits m ε is cs)))
  go nothing  u = sym (trans (cong size (select-++ _ (map _ (H false)) (map _ (H true)))) (trans (size-++ (select _ (map _ (H false))) _)
    (trans (sum (same-first false b p (H false)) (same-first true b p (H true))) (only b))))
    where
    H : Bool → List (Won m _)
    H c = hits m ((i , c) ∷ ε) is (kept i c cs)
    n : Bool → Nat
    n c = size (select (λ q → begins p (fst q)) (H c))
    only : (b : Bool) → if-same (same-bit false b) (n false) + if-same (same-bit true b) (n true) ≡ count-from m ((i , b) ∷ ε) is (kept i b cs) p
    only false = trans (+-zero (n false)) (sym (count-hits m _ is _ (next-weighed m ε i is false u cs h) p))
    only true  = sym (count-hits m _ is _ (next-weighed m ε i is true u cs h) p)

------------------------------------------------------------------------
-- 3. The rows of a list of paths are the rows of the request, each with the paths that agree
-- with it.

private
  matches : (ID → Bool) → Route → Bool
  matches α []            = true
  matches α ((i , b) ∷ r) = same-bit (α i) b && matches α r

  agree : (ID → Bool) → List (Path A) → List (Route × A)
  agree α []                 = []
  agree α ((r , v , _) ∷ cs) = keep-if (matches α r) (r , v) (agree α cs)

  -- The first bit of a key on a route counts, and there is no other.
  Once : Route → Set
  Once r = (j : ID) (b : Bool) → (j , b) ∈ r → decided j r ≡ just b

  Fits : (m : Nat) → Decisions → Keys m → Path A → Set
  Fits m ε ws (r , _) = Once r × ((j : ID) (b : Bool) → (j , b) ∈ r → (decided j ε ≡ just b) ⊎ ((decided j ε ≡ nothing) × Named m ws j))

  nothing≢just : {b : Bool} → nothing ≡ just b → ⊥
  nothing≢just ()

  other-key : (i j : ID) (b : Bool) (ε : Decisions) → sameID j i ≡ false → decided j ((i , b) ∷ ε) ≡ decided j ε
  other-key i j b ε q with sameID j i
  other-key i j b ε () | true
  other-key i j b ε q  | false = refl

  own-key : (i j : ID) (b : Bool) (ε : Decisions) → sameID j i ≡ true → decided j ((i , b) ∷ ε) ≡ just b
  own-key i j b ε q with sameID j i
  own-key i j b ε q  | true = refl
  own-key i j b ε () | false

  later-key : (m : Nat) (i : ID) (is : Keys m) (j : ID) → sameID j i ≡ false → Named (suc m) (i , is) j → Named m is j
  later-key m i is j q (inl _ , e) = ⊥-elim (true≢false (trans (sym (trans (cong (λ k → sameID k i) (sym e)) (sameID-self i))) q))
  later-key m i is j q (inr x , e) = x , e

  fits-shut : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (b : Bool) → decided i ε ≡ just b → (c : Path A) → Fits (suc m) ε (i , is) c → Fits m ε is c
  fits-shut m ε i is b u (r , _) (o , g) = o , λ j c q → later j (g j c q)
    where
    later : (j : ID) {c : Bool} → (decided j ε ≡ just c) ⊎ ((decided j ε ≡ nothing) × Named (suc m) (i , is) j) → (decided j ε ≡ just c) ⊎ ((decided j ε ≡ nothing) × Named m is j)
    later j (inl e)       = inl e
    later j (inr (e , n)) = by (or-else (sameID j i))
      where
      by : (sameID j i ≡ true) ⊎ (sameID j i ≡ false) → _
      by (inl q) = ⊥-elim (nothing≢just (trans (sym e) (trans (cong (λ k → decided k ε) (sameID-sound j i q)) u)))
      by (inr q) = inr (e , later-key m i is j q n)

  fits-drawn : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (b : Bool) (r : Route) → ((c : Bool) → (i , c) ∈ r → c ≡ b) → (v : A) (ss ss′ : List Nat)
             → Fits (suc m) ε (i , is) (r , v , ss) → Fits m ((i , b) ∷ ε) is (r , v , ss′)
  fits-drawn m ε i is b r one v ss ss′ (o , g) = o , λ j c q → by j c q (or-else (sameID j i)) (g j c q)
    where
    by : (j : ID) (c : Bool) → (j , c) ∈ r → (sameID j i ≡ true) ⊎ (sameID j i ≡ false) → (decided j ε ≡ just c) ⊎ ((decided j ε ≡ nothing) × Named (suc m) (i , is) j)
       → (decided j ((i , b) ∷ ε) ≡ just c) ⊎ ((decided j ((i , b) ∷ ε) ≡ nothing) × Named m is j)
    by j c q (inl s) _             = inl (trans (own-key i j b ε s) (cong just (sym (one c (subst (λ k → (k , c) ∈ r) (sameID-sound j i s) q)))))
    by j c q (inr s) (inl e)       = inl (trans (other-key i j b ε s) e)
    by j c q (inr s) (inr (e , n)) = inr (trans (other-key i j b ε s) e , later-key m i is j s n)

  next-fits : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (b : Bool) (cs : List (Path A)) → All (Fits (suc m) ε (i , is)) cs → All (Fits m ((i , b) ∷ ε) is) (kept i b cs)
  next-fits m ε i is b cs = kept-all _ _ i b cs
    (λ r v ss e h → fits-drawn m ε i is b r (λ c q → just-in (trans (sym (fst h i c q)) e)) v ss ss h)
    (λ r v ss e h → fits-drawn m ε i is b r (λ c q → ⊥-elim (nothing≢just (trans (sym e) (fst h i c q)))) v ss (rest ss) h)

  -- A route that has the other bit at `i` doesn't match.
  clash : (α : ID → Bool) (r : Route) (i : ID) (c : Bool) → decided i r ≡ just c → same-bit (α i) c ≡ false → matches α r ≡ false
  clash α []            i c () n
  clash α ((j , b) ∷ r) i c e  n = go (or-else (sameID i j))
    where
    go : (sameID i j ≡ true) ⊎ (sameID i j ≡ false) → (same-bit (α j) b && matches α r) ≡ false
    go (inl q) = cong (_&& matches α r) (trans (cong (λ x → same-bit x b) (cong α (sym (sameID-sound i j q)))) (trans (cong (same-bit (α i)) (just-in (trans (sym (own-key j i b r q)) e))) n))
    go (inr q) = off-too (same-bit (α j) b) (clash α r i c (trans (sym (other-key j i b r q)) e) n)
      where
      off-too : (a : Bool) {x : Bool} → x ≡ false → (a && x) ≡ false
      off-too true  e = e
      off-too false e = refl

  matches-same : (α β : ID → Bool) → ((j : ID) → α j ≡ β j) → (r : Route) → matches α r ≡ matches β r
  matches-same α β e []            = refl
  matches-same α β e ((i , b) ∷ r) = trans (cong (λ a → same-bit a b && matches α r) (e i)) (cong (same-bit (β i) b &&_) (matches-same α β e r))

  agree-kept : (α β : ID → Bool) (i : ID) (b : Bool) → α i ≡ b → ((j : ID) → α j ≡ β j) → (cs : List (Path A)) → agree α (kept i b cs) ≡ agree β cs
  agree-kept α β i b a e []                  = refl
  agree-kept α β i b a e ((r , v , ss) ∷ cs) = go (decided i r) refl
    where
    more = agree-kept α β i b a e cs
    both : keep-if (matches α r) (r , v) (agree α (kept i b cs)) ≡ keep-if (matches β r) (r , v) (agree β cs)
    both = trans (cong (λ c → keep-if c (r , v) (agree α (kept i b cs))) (matches-same α β e r)) (cong (keep-if (matches β r) (r , v)) more)
    go : (c : Maybe Bool) → decided i r ≡ c → agree α (kept-one c b (r , v , ss) (kept i b cs)) ≡ keep-if (matches β r) (r , v) (agree β cs)
    go nothing  q = both
    go (just c) q = by (same-bit c b) refl
      where
      by : (s : Bool) → same-bit c b ≡ s → agree α (kept-same s (r , v , ss) (kept i b cs)) ≡ keep-if (matches β r) (r , v) (agree β cs)
      by true  s = both
      by false s = trans more (cong (λ c → keep-if c (r , v) (agree β cs)) (sym (clash β r i c q (trans (cong (λ x → same-bit x c) (trans (sym (e i)) a)) (trans (same-swap b c) s)))))

  agree-same : (α β : ID → Bool) → ((j : ID) → α j ≡ β j) → (cs : List (Path A)) → agree α cs ≡ agree β cs
  agree-same α β e []                 = refl
  agree-same α β e ((r , v , _) ∷ cs) = trans (cong (λ c → keep-if c (r , v) (agree α cs)) (matches-same α β e r)) (cong (keep-if (matches β r) (r , v)) (agree-same α β e cs))

  -- What a row says of each key, with its first bit counted among its own or before them
  moved : (m : Nat) (is : Keys m) (ε : Decisions) (i : ID) (b : Bool) (ρ : Bits m) → assigned m is ((i , b) ∷ ε) ρ i ≡ b
        → (j : ID) → assigned m is ((i , b) ∷ ε) ρ j ≡ assigned (suc m) (i , is) ε (b , ρ) j
  moved m is ε i b ρ a j = go (or-else (sameID j i))
    where
    skip : (ζ : Decisions) → sameID j i ≡ false → decided j (ζ ++ (i , b) ∷ ε) ≡ decided j (ζ ++ ε)
    skip []            q = other-key i j b ε q
    skip ((k , c) ∷ ζ) q with sameID j k
    ... | true  = refl
    ... | false = skip ζ q
    go : (sameID j i ≡ true) ⊎ (sameID j i ≡ false) → _
    go (inl q) = trans (cong (assigned m is ((i , b) ∷ ε) ρ) (sameID-sound j i q)) (trans a (sym (cong or-false (own-key i j b (row-decisions m is ρ ++ ε) q))))
    go (inr q) = cong or-false (trans (skip (row-decisions m is ρ) q) (sym (other-key i j b (row-decisions m is ρ ++ ε) q)))

  settled : (m : Nat) (is : Keys m) (ε : Decisions) (i : ID) (b : Bool) (ρ : Bits m) → assigned m is ε ρ i ≡ b → (j : ID) → assigned m is ε ρ j ≡ assigned (suc m) (i , is) ε (b , ρ) j
  settled m is ε i b ρ a j = go (or-else (sameID j i))
    where
    go : (sameID j i ≡ true) ⊎ (sameID j i ≡ false) → _
    go (inl q) = trans (cong (assigned m is ε ρ) (sameID-sound j i q)) (trans a (sym (cong or-false (own-key i j b (row-decisions m is ρ ++ ε) q))))
    go (inr q) = cong or-false (sym (other-key i j b (row-decisions m is ρ ++ ε) q))

  its-bit : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) → ρ ∈ walk m δ ws → (i : ID) (b : Bool) → decided i δ ≡ just b → assigned m ws δ ρ i ≡ b
  its-bit m ws δ ρ q = assigned-respects m ws δ ρ (to (fitting-once m δ ws ρ) (subst (ρ ∈_) (walk-fitting m δ ws) q))

hits-table : (m : Nat) (ε : Decisions) (ws : Keys m) (cs : List (Path A)) → All (Fits m ε ws) cs → hits m ε ws cs ≡ each (walk m ε ws) λ ρ → map (ρ ,_) (agree (assigned m ws ε ρ) cs)
hits-table {A} zero ε _ cs h = trans (go cs h) (nil _)
  where
  nil : (xs : List (Won 0 A)) → xs ≡ xs ++ []
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)
  α = assigned zero tt ε tt
  all-in : (r : Route) → ((j : ID) (b : Bool) → (j , b) ∈ r → decided j ε ≡ just b) → matches α r ≡ true
  all-in []            g = refl
  all-in ((i , b) ∷ r) g = trans (cong (_&& matches α r) (trans (cong (λ x → same-bit x b) (cong or-false (g i b (inl refl)))) (same-self b))) (all-in r λ j c q → g j c (inr q))
  go : (cs : List (Path A)) → All (Fits zero ε tt) cs → map (λ c → tt , fst c , fst (snd c)) cs ≡ map (tt ,_) (agree α cs)
  go []                 h              = refl
  go ((r , v , _) ∷ cs) ((_ , g) , hs) = trans (cong ((tt , r , v) ∷_) (go cs hs))
    (cong (λ c → map (tt ,_) (keep-if c (r , v) (agree α cs))) (sym (all-in r λ j b q → now (g j b q))))
    where
    now : {j : ID} {b : Bool} → (decided j ε ≡ just b) ⊎ ((decided j ε ≡ nothing) × Named zero tt j) → decided j ε ≡ just b
    now (inl e)            = e
    now (inr (_ , () , _))
hits-table {A} (suc m) ε (i , is) cs h = go (decided i ε) refl
  where
  g : Bits (suc m) → List (Won (suc m) A)
  g ρ = map (ρ ,_) (agree (assigned (suc m) (i , is) ε ρ) cs)
  -- One side: the rows with the bit `b` at `i`
  part : (b : Bool) (ζ : Decisions) (ds : List (Path A)) → All (Fits m ζ is) ds → ((ρ : Bits m) → ρ ∈ walk m ζ is → agree (assigned m is ζ ρ) ds ≡ agree (assigned (suc m) (i , is) ε (b , ρ)) cs)
       → map (λ p → (b , fst p) , snd p) (hits m ζ is ds) ≡ each (map (b ,_) (walk m ζ is)) g
  part b ζ ds k e = trans (cong (map _) (hits-table m ζ is ds k)) (trans (map-each _ _ (walk m ζ is))
    (trans (each-same _ _ (walk m ζ is) λ ρ q → trans (map-map _ _ (agree (assigned m is ζ ρ) ds)) (cong (map ((b , ρ) ,_)) (e ρ q))) (sym (each-map (b ,_) g (walk m ζ is)))))
  go : (c : Maybe Bool) → decided i ε ≡ c → hitsC c m ε i is cs ≡ each (walkC c m ε i is) g
  go (just b) u = part b ε cs (all-map _ _ cs (fits-shut m ε i is b u) h) λ ρ q → agree-same _ _ (settled m is ε i b ρ (its-bit m is ε ρ q i b u)) cs
  go nothing  u = trans (two (drawn false) (drawn true)) (sym (each-++ g (map (false ,_) (walk m ((i , false) ∷ ε) is)) _))
    where
    drawn : (b : Bool) → map (λ p → (b , fst p) , snd p) (hits m ((i , b) ∷ ε) is (kept i b cs)) ≡ each (map (b ,_) (walk m ((i , b) ∷ ε) is)) g
    drawn b = part b _ _ (next-fits m ε i is b cs h) λ ρ q →
      let a = its-bit m is ((i , b) ∷ ε) ρ q i b (own-key i i b ε (sameID-self i)) in agree-kept _ _ i b a (moved m is ε i b ρ a) cs

------------------------------------------------------------------------
-- 4. Of the tree's successful paths, a row agrees with its own if it won, and with no other.

private
  payload : End A → List (Route × A)
  payload (r , won v)  = (r , v) ∷ []
  payload (r , lost)   = []
  payload (r , halted) = []

  if-any : {X : Set} → Bool → List X → List X
  if-any true  xs = xs
  if-any false xs = []

  own : (ID → Bool) → List (End A) → List (Route × A)
  own α es = each es λ e → if-any (matches α (fst e)) (payload e)

  agree-own : (α : ID → Bool) (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → agree α (paths m ws δ es) ≡ own α es
  agree-own α m ws δ []                  = refl
  agree-own α m ws δ ((r , won v) ∷ es)  = go (matches α r)
    where
    go : (c : Bool) → keep-if c (r , v) (agree α (paths m ws δ es)) ≡ if-any c ((r , v) ∷ []) ++ own α es
    go true  = cong ((r , v) ∷_) (agree-own α m ws δ es)
    go false = agree-own α m ws δ es
  agree-own α m ws δ ((r , lost) ∷ es)   = trans (agree-own α m ws δ es) (cong (_++ own α es) (sym (none (matches α r))))
    where
    none : (c : Bool) → if-any {Route × _} c [] ≡ []
    none true  = refl
    none false = refl
  agree-own α m ws δ ((r , halted) ∷ es) = trans (agree-own α m ws δ es) (cong (_++ own α es) (sym (none (matches α r))))
    where
    none : (c : Bool) → if-any {Route × _} c [] ≡ []
    none true  = refl
    none false = refl

  longer : ID → Bool → Route × A → Route × A
  longer i b (r , v) = (i , b) ∷ r , v

  payload-step : (i : ID) (b : Bool) (e : End A) → payload (step i b e) ≡ map (longer i b) (payload e)
  payload-step i b (r , won v)  = refl
  payload-step i b (r , lost)   = refl
  payload-step i b (r , halted) = refl

  -- Below a paid draw: the row's own side is followed, and the other gives nothing.
  own-side : (α : ID → Bool) (i : ID) (b : Bool) (es : List (End A)) → own α (map (step i b) es) ≡ if-any (same-bit (α i) b) (map (longer i b) (own α es))
  own-side α i b es = trans (each-map (step i b) _ es) (go (same-bit (α i) b))
    where
    go : (c : Bool) → each es (λ e → if-any (c && matches α (fst e)) (payload (step i b e))) ≡ if-any c (map (longer i b) (own α es))
    go true  = trans (each-same _ _ es λ e _ → by (matches α (fst e)) e) (sym (map-each (longer i b) _ es))
      where
      by : (c : Bool) (e : End _) → if-any c (payload (step i b e)) ≡ map (longer i b) (if-any c (payload e))
      by true  e = payload-step i b e
      by false e = refl
    go false = none es
      where
      none : (es : List (End _)) → each es (λ _ → []) ≡ []
      none []       = refl
      none (_ ∷ es) = none es

  its-own : (α : ID → Bool) (f : Nat) (δ : Decisions) (t : Tree A) → own α (ends f δ t) ≡ payload (fate α f δ t)
  its-own α f δ (ret v)        = refl
  its-own α f δ fail           = refl
  its-own {A} α f δ (choice i l r) = go (decided i δ) f
    where
    go : (c : Maybe Bool) (f : Nat) → own α (endsC c f δ i l r) ≡ payload (fateC α c f δ i l r)
    go (just false) f       = its-own α f δ l
    go (just true)  f       = its-own α f δ r
    go nothing      zero    = refl
    go nothing      (suc f) = trans (each-++ _ (map (step i false) L) (map (step i true) R)) (trans (two (own-side α i false L) (own-side α i true R)) (by (α i)))
      where
      L = ends f ((i , false) ∷ δ) l
      R = ends f ((i , true) ∷ δ) r
      nil : (xs : List (Route × A)) → xs ++ [] ≡ xs
      nil []       = refl
      nil (x ∷ xs) = cong (x ∷_) (nil xs)
      by : (b : Bool) → if-any (same-bit b false) (map (longer i false) (own α L)) ++ if-any (same-bit b true) (map (longer i true) (own α R))
         ≡ payload (step i b (side b (fate α f ((i , false) ∷ δ) l) (fate α f ((i , true) ∷ δ) r)))
      by false = trans (nil _) (trans (cong (map (longer i false)) (its-own α f _ l)) (sym (payload-step i false _)))
      by true  = trans (cong (map (longer i true)) (its-own α f _ r)) (sym (payload-step i true _))

------------------------------------------------------------------------
-- 5. The paths that the selector starts with

  Drawn : (m : Nat) → Keys m → Decisions → End A → Set
  Drawn m ws δ (r , _) = (j : ID) (b : Bool) → (j , b) ∈ r → (decided j δ ≡ nothing) × (Named m ws j × (decided j r ≡ just b))

  all-++ : (P : A → Set) (xs ys : List A) → All P xs → All P ys → All P (xs ++ ys)
  all-++ P []       ys h        k = k
  all-++ P (x ∷ xs) ys (h , hs) k = h , all-++ P xs ys hs k

  all-step : (P : B → Set) (g : A → B) (xs : List A) → All (λ x → P (g x)) xs → All P (map g xs)
  all-step P g []       h        = tt
  all-step P g (x ∷ xs) (h , hs) = h , all-step P g xs hs

  drawn : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → All (Drawn m ws δ) (ends f δ t)
  drawn m ws f δ (ret v)        h = (λ _ _ ()) , tt
  drawn m ws f δ fail           h = (λ _ _ ()) , tt
  drawn {A} m ws f δ (choice i l r) h = go (decided i δ) refl f h
    where
    go : (c : Maybe Bool) → decided i δ ≡ c → (f : Nat) → CoversC c m ws δ i l r → All (Drawn m ws δ) (endsC c f δ i l r)
    go (just false) u f       h           = drawn m ws f δ l h
    go (just true)  u f       h           = drawn m ws f δ r h
    go nothing      u zero    h           = (λ _ _ ()) , tt
    go nothing      u (suc f) (n , p , q) = all-++ _ (map (step i false) (ends f _ l)) _ (below false l p) (below true r q)
      where
      below : (b : Bool) (t : Tree A) → Covers m ws ((i , b) ∷ δ) t → All (Drawn m ws δ) (map (step i b) (ends f ((i , b) ∷ δ) t))
      below b t p = all-step _ (step i b) (ends f _ t) (all-map _ _ (ends f _ t) one (drawn m ws f _ t p))
        where
        one : (e : End A) → Drawn m ws ((i , b) ∷ δ) e → Drawn m ws δ (step i b e)
        one (s , _) d j c (inl e) = subst (λ x → (decided (fst x) δ ≡ nothing) × (Named m ws (fst x) × (decided (fst x) ((i , b) ∷ s) ≡ just (snd x)))) e (u , n , own-key i i b s (sameID-self i))
        one (s , _) d j c (inr q) = let a , k , o = d j c q ; ne = elsewhere a in trans (sym (other-key i j b δ ne)) a , k , trans (other-key i j b s ne) o
          where
          elsewhere : decided j ((i , b) ∷ δ) ≡ nothing → sameID j i ≡ false
          elsewhere a = by (or-else (sameID j i))
            where
            by : (sameID j i ≡ true) ⊎ (sameID j i ≡ false) → sameID j i ≡ false
            by (inl e) = ⊥-elim (nothing≢just (trans (sym a) (own-key i j b δ e)))
            by (inr e) = e

  paths-all : (P : Path A → Set) (Q : End A → Set) (m : Nat) (ws : Keys m) (δ : Decisions) → ((r : Route) (v : A) → Q (r , won v) → P (r , v , ladder (need m (follow δ r) ws)))
            → (es : List (End A)) → All Q es → All P (paths m ws δ es)
  paths-all P Q m ws δ g []                  h        = tt
  paths-all P Q m ws δ g ((r , won v) ∷ es)  (h , hs) = g r v h , paths-all P Q m ws δ g es hs
  paths-all P Q m ws δ g ((r , lost) ∷ es)   (h , hs) = paths-all P Q m ws δ g es hs
  paths-all P Q m ws δ g ((r , halted) ∷ es) (h , hs) = paths-all P Q m ws δ g es hs

  shut-follow : (δ : Decisions) (r : Route) (j : ID) → shut (follow δ r) j ≡ off δ r j
  shut-follow δ []            j = refl
  shut-follow δ ((i , b) ∷ r) j = trans (shut-follow ((i , b) ∷ δ) r j) (trans (cong (shut r j ||_) (shut-more i b δ j)) (trans (swap (shut r j) (sameID j i) (shut δ j)) (cong (_|| shut δ j) (sym (shut-more i b r j)))))
    where
    swap : (a b c : Bool) → (a || (b || c)) ≡ ((b || a) || c)
    swap true  true  c = refl
    swap true  false c = refl
    swap false true  c = refl
    swap false false c = refl

  anything : (es : List (End A)) → All (λ _ → ⊤) es
  anything []       = tt
  anything (_ ∷ es) = tt , anything es

  weights : (m : Nat) (ws : Keys m) (δ : Decisions) (es : List (End A)) → All (Weighed m δ ws) (paths m ws δ es)
  weights m ws δ es = paths-all _ (λ _ → ⊤) m ws δ (λ r v _ → cong (λ os → ladder (length os)) (open-keys-cong m _ _ (shut-follow δ r) ws)) es (anything es)

------------------------------------------------------------------------
-- 6. What a caller has

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) (h : Covers m ws δ t) where

  private
    CS = won-paths m ws f δ t

    with-own : Bits m → List (Won m A)
    with-own ρ = map (ρ ,_) (agree (assigned m ws δ ρ) CS)

    won-one : (ρ : Bits m) (e : End A) → map (ρ ,_) (payload e) ≡ won-row (ρ , e)
    won-one ρ (r , won v)  = refl
    won-one ρ (r , lost)   = refl
    won-one ρ (r , halted) = refl

  -- The rows of the successful paths are CA24L's table without the other rows: the same
  -- order, each as often as there, with its own route and result.
  hits-are : hits m δ ws CS ≡ successes m ws f δ t
  hits-are = trans (hits-table m δ ws CS (paths-all _ _ m ws δ (λ r v d → (λ j b q → snd (snd (d j b q))) , λ j b q → inr (fst (d j b q) , fst (snd (d j b q)))) (ends f δ t) (drawn m ws f δ t h)))
    (trans (cong (λ rows → each rows with-own) (sym (as-walk m ws δ))) (trans (each-same _ _ (assignments m ws δ) λ ρ _ →
      trans (cong (map (ρ ,_)) (trans (agree-own (assigned m ws δ ρ) m ws δ (ends f δ t)) (its-own (assigned m ws δ ρ) f δ t))) (won-one ρ _)) (sym (each-map (own-place m ws f δ t) won-row (assignments m ws δ)))))

  -- For every number, also one that is too large: then both sides are `nothing`.
  exact : (k : Nat) → selected m ws f δ t k ≡ successes m ws f δ t ! k
  exact k = trans (pick-list m δ ws CS (weights m ws δ (ends f δ t)) k) (cong (_! k) hits-are)

  -- The number of successes whose bits begin with `p`, for every `p`
  prefix-count : (p : List Bool) → counted m ws f δ t p ≡ size (select (λ q → begins p (fst q)) (successes m ws f δ t))
  prefix-count p = trans (count-hits m δ ws CS (weights m ws δ (ends f δ t)) p) (cong (λ xs → size (select (λ q → begins p (fst q)) xs)) hits-are)

  all-counted : counted m ws f δ t [] ≡ size (successes m ws f δ t)
  all-counted = trans (sym (hits-size m δ ws CS (weights m ws δ (ends f δ t)))) (cong size hits-are)

------------------------------------------------------------------------
-- 7. Beside the order of the paths. The two orders agree if each paid split takes the first
-- open key (CA21F). Then CA23P's selection gives the same rows, routes and results.

unnumbered : {m : Nat} → Success m A → Won m A
unnumbered (ρ , r , _ , v) = ρ , r , v

private
  !-map : (g : A → B) (xs : List A) (k : Nat) → mapped g (xs ! k) ≡ map g xs ! k
  !-map g []       k       = refl
  !-map g (x ∷ xs) zero    = refl
  !-map g (x ∷ xs) (suc k) = !-map g xs k

  by-paths : (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (es : List (End A)) → map unnumbered (path-successes m ws δ n es) ≡ each (all-places m ws δ es) won-row
  by-paths m ws δ n []                  = refl
  by-paths m ws δ n ((r , won v) ∷ es)  = trans (map-++ unnumbered (map _ R) _) (trans (two (trans (map-map _ _ R) (ones R)) (by-paths m ws δ (suc n) es)) (sym (each-++ won-row (map _ R) _)))
    where
    R = completions m ws δ r
    ones : (ρs : List (Bits m)) → map (λ ρ → ρ , r , v) ρs ≡ each (map (_, (r , won v)) ρs) won-row
    ones []       = refl
    ones (ρ ∷ ρs) = cong ((ρ , r , v) ∷_) (ones ρs)
  by-paths m ws δ n ((r , lost) ∷ es)   = trans (by-paths m ws δ n es) (sym (trans (each-++ won-row (map _ R) _) (cong (_++ each (all-places m ws δ es) won-row) (none R))))
    where
    R = completions m ws δ r
    none : (ρs : List (Bits m)) → each (map (_, (r , lost)) ρs) won-row ≡ []
    none []       = refl
    none (_ ∷ ρs) = none ρs
  by-paths m ws δ n ((r , halted) ∷ es) = trans (by-paths m ws δ n es) (sym (trans (each-++ won-row (map _ R) _) (cong (_++ each (all-places m ws δ es) won-row) (none R))))
    where
    R = completions m ws δ r
    none : (ρs : List (Bits m)) → each (map (_, (r , halted)) ρs) won-row ≡ []
    none []       = refl
    none (_ ∷ ρs) = none ρs

same-as-path : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → Paid m ws f δ t
             → (k : Nat) → selected m ws f δ t k ≡ mapped unnumbered (path-selected m ws f δ t k)
same-as-path m ws f δ t h p k = trans (exact m ws f δ t h k) (trans (cong (_! k) (trans (cong (λ xs → each xs won-row) (same-list m ws f δ t h p)) (sym (by-paths m ws δ 0 (ends f δ t)))))
  (trans (sym (!-map unnumbered (path-successes m ws δ 0 (ends f δ t)) k)) (cong (mapped unnumbered) (sym (path-list m ws f δ t k)))))
