{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33L, wishes and versions, without soundness of the pool. Each wish is of a session
-- that is there and still has the version it named, and no session has two (`Bound`). So there
-- are at most as many wishes as sessions (`few-wishes`). What goes is inside the part of each
-- wish that it is taken for (`agreed-inside`).
module CA33L.Bound where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded)
open import CA29I.Fresh using (All ; map-length)
open import CA29I.Pool using (among ; taken-if)
open import CA30K.Pool using (Question ; taken ; beside ; is)
open import CA30K.Charge using (==-self ; ==-reads ; ==-flip ; just-reads)
open import CA31L.Kept using (Pairs)
open import CA32L.Thrift using (keepers ; keeps ; keeps-if)
open import CA33L.Wishes

private variable
  A E : Set

------------------------------------------------------------------------
-- 1. Lists of wishes

unless-all : {P : Wish → Set} (t : Wish → Bool) (ws : List Wish) → All P ws → All (λ w → P w × (t w ≡ false)) (unless t ws)
unless-all t []       h = tt
unless-all {P} t (w ∷ ws) (h , hs) = by (t w) refl
  where
  by : (b : Bool) → t w ≡ b → All (λ w → P w × (t w ≡ false)) (kept-unless b w (unless t ws))
  by true  e = unless-all t ws hs
  by false e = (h , e) , unless-all t ws hs

unless-still : {P : Wish → Set} (t : Wish → Bool) (ws : List Wish) → All P ws → All P (unless t ws)
unless-still t []       h = tt
unless-still {P} t (w ∷ ws) (h , hs) = by (t w)
  where
  by : (b : Bool) → All P (kept-unless b w (unless t ws))
  by true  = unless-still t ws hs
  by false = h , unless-still t ws hs

unless-pairs : {R : Wish → Wish → Set} (t : Wish → Bool) (ws : List Wish) → Pairs R ws → Pairs R (unless t ws)
unless-pairs t []       h = tt
unless-pairs {R} t (w ∷ ws) (h , hs) = by (t w)
  where
  by : (b : Bool) → Pairs R (kept-unless b w (unless t ws))
  by true  = unless-pairs t ws hs
  by false = unless-still t ws h , unless-pairs t ws hs

------------------------------------------------------------------------
-- 2. Sessions with a version

-- Some session of this name has this version.
Holds : (name version : Nat) → List (Member A) → Set
Holds m k []       = ⊥
Holds m k (U ∷ Us) = ((called U ≡ m) × (entry-of U ≡ just k)) ⊎ Holds m k Us

Holds-found : (name version : Nat) → Maybe (Member A × List (Member A)) → Set
Holds-found m k nothing         = ⊤
Holds-found m k (just (M , Ms)) = Holds m k (M ∷ Ms)

-- `taken` only changes the order.
holds-taken : (n m k : Nat) (all : List (Member A)) → Holds m k all → Holds-found m k (taken called n all)
holds-taken n m k (U ∷ Us) h = by (n == called U) h
  where
  put : (r : Maybe (Member _ × List (Member _))) → (((called U ≡ m) × (entry-of U ≡ just k)) ⊎ Holds-found m k r) → Holds-found m k (beside U r)
  put nothing         _             = tt
  put (just (V , Vs)) (inl u)       = inr (inl u)
  put (just (V , Vs)) (inr (inl v)) = inl v
  put (just (V , Vs)) (inr (inr h)) = inr (inr h)
  by : (b : Bool) → Holds m k (U ∷ Us) → Holds-found m k (taken-if b called n U Us)
  by true  h       = h
  by false (inl u) = put (taken called n Us) (inl u)
  by false (inr h) = put (taken called n Us) (inr (holds-taken n m k Us h))

-- A session of another name isn't the first one.
in-rest : (n m k : Nat) (M : Member A) (Ms : List (Member A)) → (n == called M) ≡ true → (n == m) ≡ false → Holds m k (M ∷ Ms) → Holds m k Ms
in-rest n m k M Ms a d (inr h)       = h
in-rest n m k M Ms a d (inl (c , _)) with trans (sym d) (trans (cong (n ==_) (sym c)) a)
... | ()

-- A change that leaves alone who has version k
holds-map : (m k : Nat) (g : Member A → Member A) → ((U : Member A) → entry-of U ≡ just k → g U ≡ U) → (Us : List (Member A)) → Holds m k Us → Holds m k (map g Us)
holds-map m k g same (U ∷ Us) (inl (c , e)) = inl (trans (cong called (same U e)) c , trans (cong entry-of (same U e)) e)
holds-map m k g same (U ∷ Us) (inr h)       = inr (holds-map m k g same Us h)

-- An index is handed out to those that have the one it replaces, or none. Whoever has another
-- version keeps it.
untouched : (f : Nat) (e : Maybe Nat) (q : Question A) (S : Bounded A (Question.width q)) (i k : Nat) → no-other e (just k) ≡ false → (U : Member A) → entry-of U ≡ just k → given f e q S i U ≡ U
untouched f e q S i k d U h = cong (λ b → given-if b f q S i U) (trans (cong (λ x → if-kin (f == Member.family U) (no-other e x)) h) (trans (cong (if-kin (f == Member.family U)) d) (none (f == Member.family U))))
  where
  none : (b : Bool) → if-kin b false ≡ false
  none true  = refl
  none false = refl

------------------------------------------------------------------------
-- 3. Wishes that are bound to what their sessions have

Of : List (Member A) → Wish → Set
Of all w = Holds (Wish.who w) (Wish.version w) all

Apart : Wish → Wish → Set
Apart v w = (Wish.who v == Wish.who w) ≡ false

record Bound (ws : List Wish) (all : List (Member A)) : Set where
  constructor bound
  field
    held  : All (Of all) ws
    apart : Pairs Apart ws

all-map : {P Q : E → Set} → ((x : E) → P x → Q x) → (xs : List E) → All P xs → All Q xs
all-map f []       h        = tt
all-map f (x ∷ xs) (h , hs) = f x h , all-map f xs hs

-- Other sessions, in which each of the wishes still has its own
moved : {ws : List Wish} {all all′ : List (Member A)} → ((m k : Nat) → Holds m k all → Holds m k all′) → Bound ws all → Bound ws all′
moved {ws = ws} f (bound h a) = bound (all-map (λ w → f (Wish.who w) (Wish.version w)) ws h) a

-- Some wishes are forgotten, and then more is known of the others.
fewer : {ws : List Wish} {all all′ : List (Member A)} (t : Wish → Bool) → ((w : Wish) → t w ≡ false → Of all w → Of all′ w) → Bound ws all → Bound (unless t ws) all′
fewer {ws = ws} t f (bound h a) = bound (all-map (λ w (o , e) → f w e o) (unless t ws) (unless-all t ws h)) (unless-pairs t ws a)

-- Each wish takes a session of its own.
few-wishes : (ws : List Wish) (all : List (Member A)) → Bound ws all → length ws ≤ length all
few-wishes []       all _ = tt
few-wishes (w ∷ ws) all (bound (h , hs) (a , as)) = by (taken called (Wish.who w) all) refl (found-one all h)
  where
  n = Wish.who w
  Is-found : Maybe (Member _ × List (Member _)) → Nat → Set
  Is-found nothing         l = ⊥
  Is-found (just (M , Ms)) l = ((n == called M) ≡ true) × (l ≡ suc (length Ms))
  found-one : (Us : List (Member _)) → Holds n (Wish.version w) Us → Is-found (taken called n Us) (length Us)
  found-one (U ∷ Us) h = go (n == called U) refl h
    where
    put : (r : Maybe (Member _ × List (Member _))) → Is-found r (length Us) → Is-found (beside U r) (suc (length Us))
    put nothing         ()
    put (just (V , Vs)) (c , l) = c , cong suc l
    go : (b : Bool) → (n == called U) ≡ b → Holds n (Wish.version w) (U ∷ Us) → Is-found (taken-if b called n U Us) (suc (length Us))
    go true  e _             = e , refl
    go false e (inr h)       = put (taken called n Us) (found-one Us h)
    go false e (inl (c , _)) with trans (sym e) (trans (cong (n ==_) c) (==-self n))
    ... | ()
  by : (r : Maybe (Member _ × List (Member _))) → taken called n all ≡ r → Is-found r (length all) → suc (length ws) ≤ length all
  by nothing         _ ()
  by (just (M , Ms)) e (c , l) = subst (suc (length ws) ≤_) (sym l) (few-wishes ws Ms (bound (rest ws hs a) as))
    where
    rest : (vs : List Wish) → All (Of all) vs → All (Apart w) vs → All (Of Ms) vs
    rest []       _        _        = tt
    rest (v ∷ vs) (o , os) (d , ds) = in-rest n (Wish.who v) (Wish.version v) M Ms c d (subst (Holds-found (Wish.who v) (Wish.version v)) e (holds-taken n (Wish.who v) (Wish.version v) all o)) , rest vs os ds

------------------------------------------------------------------------
-- 4. What is given up

infix 4 _inside_

-- The way down to the first part goes by the second one.
_inside_ : List Bool → List Bool → Set
ds inside bs = Σ (List Bool) λ es → ds ≡ bs ++ es

private
  just-is : {x y : List Bool} → just x ≡ just y → x ≡ y
  just-is {x} e = cong (within x) e
    where
    within : List Bool → Maybe (List Bool) → List Bool
    within x nothing  = x
    within x (just y) = y

  ++-end : (xs : List Bool) → (xs ++ []) ≡ xs
  ++-end []       = refl
  ++-end (x ∷ xs) = cong (x ∷_) (++-end xs)

  deeper : (b : Bool) {es bs : List Bool} → es inside bs → (b ∷ es) inside (b ∷ bs)
  deeper b (x , p) = x , cong (b ∷_) p

common-inside : (bs cs ds : List Bool) → common bs cs ≡ just ds → (ds inside bs) × (ds inside cs)
common-inside []       cs       ds e = (ds , refl) , ([] , trans (sym (just-is e)) (sym (++-end cs)))
common-inside (b ∷ bs) []       ds e = ([] , trans (sym (just-is e)) (sym (++-end (b ∷ bs)))) , (ds , refl)
common-inside (b ∷ bs) (c ∷ cs) ds e = by b c (common bs cs) refl e
  where
  by : (b c : Bool) (r : Maybe (List Bool)) → common bs cs ≡ r → common-below b c r ≡ just ds → (ds inside (b ∷ bs)) × (ds inside (c ∷ cs))
  by true  true  (just es) h e = subst (λ xs → (xs inside (true ∷ bs)) × (xs inside (true ∷ cs))) (just-is e) (deeper true (fst (common-inside bs cs es h)) , deeper true (snd (common-inside bs cs es h)))
  by false false (just es) h e = subst (λ xs → (xs inside (false ∷ bs)) × (xs inside (false ∷ cs))) (just-is e) (deeper false (fst (common-inside bs cs es h)) , deeper false (snd (common-inside bs cs es h)))
  by true  true  nothing   h ()
  by false false nothing   h ()
  by true  false _         h ()
  by false true  _         h ()

inside-again : (ds cs bs : List Bool) → ds inside cs → cs inside bs → ds inside bs
inside-again ds cs bs (x , p) (y , r) = (y ++ x) , trans p (trans (cong (_++ x) r) (join bs y x))
  where
  join : (as bs cs : List Bool) → ((as ++ bs) ++ cs) ≡ (as ++ (bs ++ cs))
  join []       bs cs = refl
  join (a ∷ as) bs cs = cong (a ∷_) (join as bs cs)

-- What goes lies in the part of each wish about this version.
agreed-inside : (j : Nat) (ws : List Wish) (ds : List Bool) → agreed j ws ≡ just ds → All (λ w → (j == Wish.version w) ≡ true → ds inside Wish.part w) ws
agreed-inside j []                 ds e = tt
agreed-inside j (wish n i bs ∷ ws) ds e = by (j == i) (agreed j ws) refl refl e
  where
  Goal = All (λ w → (j == Wish.version w) ≡ true → ds inside Wish.part w) (wish n i bs ∷ ws)
  by : (b : Bool) (r : Maybe (List Bool)) → (j == i) ≡ b → agreed j ws ≡ r → agreed-if b bs r ≡ just ds → Goal
  by true  nothing   _ _ ()
  by true  (just cs) _ a h = (λ _ → fst (common-inside bs cs ds h)) , all-map (λ w g d → inside-again ds cs (Wish.part w) (snd (common-inside bs cs ds h)) (g d)) ws (agreed-inside j ws cs a)
  by false _         d a h = (λ t → different (trans (sym d) t)) , agreed-inside j ws ds (trans a h)
    where
    different : {X : Set} → false ≡ true → X
    different ()

-- This session wished to give up a part of this version, and `ds` lies in it.
Wished : (name version : Nat) (ds : List Bool) → List Wish → Set
Wished n j ds []       = ⊥
Wished n j ds (w ∷ ws) = ((Wish.who w ≡ n) × ((Wish.version w ≡ j) × (ds inside Wish.part w))) ⊎ Wished n j ds ws

asker-wished : (n j : Nat) (ds : List Bool) (ws : List Wish) → All (λ w → (j == Wish.version w) ≡ true → ds inside Wish.part w) ws → among n (askers j ws) ≡ true → Wished n j ds ws
asker-wished n j ds []                 _        ()
asker-wished n j ds (wish m i bs ∷ ws) (h , hs) a = by (j == i) refl a
  where
  by : (b : Bool) → (j == i) ≡ b → among n (askers-if b m (askers j ws)) ≡ true → Wished n j ds (wish m i bs ∷ ws)
  by false _ a = inr (asker-wished n j ds ws hs a)
  by true  d a = or (n == m) refl a
    where
    or : (c : Bool) → (n == m) ≡ c → (c || among n (askers j ws)) ≡ true → Wished n j ds (wish m i bs ∷ ws)
    or true  e _ = inl (sym (==-reads n m e) , sym (==-reads j i d) , h d)
    or false _ a = inr (asker-wished n j ds ws hs a)

wished-asker : (n j : Nat) (ds : List Bool) (ws : List Wish) → Wished n j ds ws → among n (askers j ws) ≡ true
wished-asker n j ds (wish m i bs ∷ ws) (inl (refl , refl , _)) = trans (cong (λ b → among m (askers-if b m (askers i ws))) (==-self i)) (cong (_|| among m (askers i ws)) (==-self m))
wished-asker n j ds (wish m i bs ∷ ws) (inr h) = by (j == i)
  where
  by : (b : Bool) → among n (askers-if b m (askers j ws)) ≡ true
  by false = wished-asker n j ds ws h
  by true  = or (n == m)
    where
    or : (c : Bool) → (c || among n (askers j ws)) ≡ true
    or true  = refl
    or false = wished-asker n j ds ws h

-- If each session with this version is named, nobody keeps it.
none-keeps : (ns : List Nat) (j : Nat) (Us : List (Member A)) → All (λ U → entry-of U ≡ just j → among (called U) ns ≡ true) Us → keepers ns j Us ≡ 0
none-keeps ns j []       h = refl
none-keeps ns j (U ∷ Us) (h , hs) = trans (cong (_+ keepers ns j Us) (by (entry-of U) refl)) (none-keeps ns j Us hs)
  where
  by : (e : Maybe Nat) → entry-of U ≡ e → keeps-if (is j e) (among (called U) ns) ≡ 0
  by nothing  _ = refl
  by (just i) e = go (j == i) refl
    where
    go : (b : Bool) → (j == i) ≡ b → keeps-if b (among (called U) ns) ≡ 0
    go false _ = refl
    go true  d = cong (keeps-if true) (h (trans e (cong just (sym (==-reads j i d)))))
