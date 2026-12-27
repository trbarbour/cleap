{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28Q, what is kept. No session has more places than its limit, so the sessions of a
-- tree have together at most the limit for each one that is kept. The account of the places
-- that are made (`built`) can be far smaller: none for a number past the end, for one whose
-- places were all read, and for one that doesn't fit, and otherwise one for each open key.
module CA28Q.Bound where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _*_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; decided ; _≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (+-assoc ; +-suc ; +-comm ; +-zero ; +-mono ; more ; +-cancel)
open import CA14C.Project using () renaming (size to length)
open import CA14C.Program using (Keys ; Bits ; same-bit)
open import CA22H.Index using (start)
open import CA23P.Select using (from-index)
open import CA25F.Select using (Path ; Won ; kept ; kept-one ; kept-same ; total)

open import CA27G.Exact using (find-again)
open import CA27G.Index
open import CA28Q.Bounded
open import CA28Q.Exact using (request-in ; request-out)
open import CA28Q.Forks

private variable
  A : Set
  m : Nat

------------------------------------------------------------------------
-- 1. `adds` is right: so many places more, and no other

place-count : (m : Nat) (fs : Bits m) → Place (Held A m fs) → Nat
place-count m fs p = places-in (suc m) (true , fs) (read p)

seat-empty : (m : Nat) (fs : Bits m) (c : Cell A) → places-in m fs (seat m fs c) ≡ 0
seat-empty zero    _            c = refl
seat-empty (suc m) (true , fs)  c = refl
seat-empty (suc m) (false , fs) c = seat-empty m fs c

seat-adds : (m : Nat) (fs : Bits m) (c : Cell A) (k : Nat) → adds m fs (seat m fs c) k ≡ opens m fs
seat-adds zero    _            c k = refl
seat-adds (suc m) (true , fs)  c k = refl
seat-adds (suc m) (false , fs) c k = seat-adds m fs c k

look-count : (m : Nat) (fs : Bits m) (i : ID) (cs : List (Path A)) (k : Nat) → (place-count m fs (look m fs i cs) ≡ 1) × (adds-at m fs (look m fs i cs) k ≡ opens m fs)
look-count {A} m fs i cs k = by (drawn i cs)
  where
  Fs = kept i false cs
  either : (b : Bool) (s : Nat) (c d : Cell A) → in-one b m fs s (seat m fs c) (seat m fs d) k ≡ opens m fs
  either true  s c d = seat-adds m fs c k
  either false s c d = seat-adds m fs d (k - s)
  by : (b : Bool) → (place-count m fs (look-at b m fs i cs) ≡ 1) × (adds-at m fs (look-at b m fs i cs) k ≡ opens m fs)
  by false = cong suc (seat-empty m fs (ready (halved cs))) , either (k < total (halved cs)) (total (halved cs)) (ready (halved cs)) (ready (halved cs))
  by true  = cong suc (trans (cong (_+ places-in m fs (seat m fs (later i true cs))) (seat-empty m fs (ready Fs))) (seat-empty m fs (later i true cs))) , either (k < total Fs) (total Fs) (ready Fs) (later i true cs)

private
  swap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+-assoc a b c)) (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

find-adds  : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (t : Held A m fs) (k : Nat) → places-in m fs (snd (find m fs ε ws t k)) ≡ adds m fs t k + places-in m fs t
place-adds : (m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (p : Place (Held A m fs)) (k : Nat)
           → places-in (suc m) (true , fs) (snd (at-place m fs ε i is p k)) ≡ adds-at m fs p k + place-count m fs p
find-adds zero    _            ε _        c          k = refl
find-adds (suc m) (false , fs) ε (i , is) t          k = find-adds m fs ε is t k
find-adds (suc m) (true , fs)  ε (i , is) (unread c) k = trans (place-adds m fs ε i is (look m fs i (content c)) k)
  (trans (cong (_+ place-count m fs (look m fs i (content c))) (snd (look-count m fs i (content c) k))) (trans (cong (opens m fs +_) (fst (look-count m fs i (content c) k))) (+-suc (opens m fs) 0)))
find-adds (suc m) (true , fs)  ε (i , is) (read p)   k = place-adds m fs ε i is p k
place-adds m fs ε i is (same s t) k = by (k < s)
  where
  T = places-in m fs t
  by : (b : Bool) → places-in (suc m) (true , fs) (snd (in-same b m fs ε i is s t k)) ≡ in-one b m fs s t t k + suc (places-in m fs t)
  by true  = trans (cong suc (find-adds m fs ((i , false) ∷ ε) is t k)) (sym (+-suc (adds m fs t k) T))
  by false = trans (cong suc (find-adds m fs ((i , true) ∷ ε) is t (k - s))) (sym (+-suc (adds m fs t (k - s)) T))
place-adds m fs ε i is (split s l r) k = by (k < s)
  where
  L = places-in m fs l
  R = places-in m fs r
  by : (b : Bool) → places-in (suc m) (true , fs) (snd (in-split b m fs ε i is s l r k)) ≡ in-one b m fs s l r k + suc (L + R)
  by true  = trans (cong (λ n → suc (n + R)) (find-adds m fs ((i , false) ∷ ε) is l k)) (trans (cong suc (+-assoc (adds m fs l k) L R)) (sym (+-suc (adds m fs l k) (L + R))))
  by false = trans (cong (λ n → suc (L + n)) (find-adds m fs ((i , true) ∷ ε) is r (k - s))) (trans (cong suc (swap L (adds m fs r (k - s)) R)) (sym (+-suc (adds m fs r (k - s)) (L + R))))

-- Never more than one for each open key
adds-few    : (m : Nat) (fs : Bits m) (t : Held A m fs) (k : Nat) → adds m fs t k ≤ opens m fs
adds-few-at : (m : Nat) (fs : Bits m) (p : Place (Held A m fs)) (k : Nat) → adds-at m fs p k ≤ suc (opens m fs)
adds-few zero    _            c          k = tt
adds-few (suc m) (false , fs) t          k = adds-few m fs t k
adds-few (suc m) (true , fs)  (unread _) k = ≤-refl (opens m fs)
adds-few (suc m) (true , fs)  (read p)   k = adds-few-at m fs p k
adds-few-at {A} m fs p k = go p
  where
  one : (b : Bool) (s : Nat) (l r : Held A m fs) → in-one b m fs s l r k ≤ suc (opens m fs)
  one true  s l r = ≤-trans (adds m fs l k) (opens m fs) (suc (opens m fs)) (adds-few m fs l k) (more 1 (opens m fs))
  one false s l r = ≤-trans (adds m fs r (k - s)) (opens m fs) (suc (opens m fs)) (adds-few m fs r (k - s)) (more 1 (opens m fs))
  go : (p : Place (Held A m fs)) → adds-at m fs p k ≤ suc (opens m fs)
  go (same s t)    = one (k < s) s t t
  go (split s l r) = one (k < s) s l r

-- After a number, nothing is added by the same one.
adds-again : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (t : Held A m fs) (k : Nat) → adds m fs (snd (find m fs ε ws t k)) k ≡ 0
adds-again m fs ε ws t k = +-cancel P (trans (+-comm P (adds m fs (snd (find m fs ε ws t k)) k)) (trans (sym (find-adds m fs ε ws (snd (find m fs ε ws t k)) k)) (trans (cong (λ r → places-in m fs (snd r)) (find-again m fs ε ws t k)) (sym (+-zero P)))))
  where P = places-in m fs (snd (find m fs ε ws t k))

-- A drop adds none.
dropped-fewer : (m : Nat) (fs : Bits m) (ws : Keys m) (bs : List Bool) (cs : List (Path A)) (t : Held A m fs) → places-in m fs (dropped m fs ws bs cs t) ≤ places-in m fs t
dropped-less  : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (b : Bool) (bs : List Bool) (cs : List (Path A)) (p : Place (Held A m fs)) → place-count m fs (dropped-at m fs i is b bs cs p) ≤ place-count m fs p
dropped-fewer m       fs           ws       []       cs t          = subst (_≤ places-in m fs t) (sym (seat-empty m fs (ready cs))) tt
dropped-fewer zero    _            _        (_ ∷ _)  cs c          = tt
dropped-fewer (suc m) (false , fs) (_ , is) (b ∷ bs) cs t          = dropped-fewer m fs is (b ∷ bs) cs t
dropped-fewer (suc m) (true , fs)  (i , is) (b ∷ bs) cs (unread c) = tt
dropped-fewer (suc m) (true , fs)  (i , is) (b ∷ bs) cs (read p)   = dropped-less m fs i is b bs cs p
dropped-less m fs i is b     bs cs (same s t)    = dropped-fewer m fs is bs (kept i false cs) t
dropped-less m fs i is false bs cs (split s l r) = +-mono (places-in m fs (dropped m fs is bs (kept i false cs) l)) (places-in m fs l) (places-in m fs r) (places-in m fs r) (dropped-fewer m fs is bs (kept i false cs) l) (≤-refl (places-in m fs r))
dropped-less m fs i is true  bs cs (split s l r) = +-mono (places-in m fs l) (places-in m fs l) (places-in m fs (dropped m fs is bs (kept i true cs) r)) (places-in m fs r) (≤-refl (places-in m fs l)) (dropped-fewer m fs is bs (kept i true cs) r)

------------------------------------------------------------------------
-- 2. One session: the count that it holds is right, and within its limit

Within : Nat → Bounded A m → Set
Within l S = (Bounded.limit S ≡ l) × ((Bounded.used S ≡ places (Bounded.index S)) × (Bounded.used S ≤ l))

opened-within : (l m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Within l (bounded-by l m ws f δ t)
opened-within l m ws f δ t = refl , sym (seat-empty m (first-open m ws n) (ready (winning (from-index f δ n t)))) , tt
  where n = start m ws δ

private
  below : (a b : Nat) → (a < b) ≡ true → suc a ≤ b
  below a       zero    ()
  below zero    (suc b) e = tt
  below (suc a) (suc b) e = below a b e

  room-fits : (n u l : Nat) → room n u l ≡ fits → (u + n) ≤ l
  room-fits zero    u l ()
  room-fits (suc n) u l e = by (u + n < l) refl e
    where
    by : (b : Bool) → (u + n < l) ≡ b → CA28Q.Bounded.if-room b ≡ fits → (u + suc n) ≤ l
    by true  q _ = subst (_≤ l) (sym (+-suc u n)) (below (u + n) l q)
    by false q ()

request-within : (l : Nat) (S : Bounded A m) → Within l S → (k : Nat) → Within l (snd (request S k))
request-within {m = m} l S@(bounded .l cs s u (session ws δ fs t)) (refl , e , h) k = by (k < s)
  where
  n = adds m fs t k
  kept-or-not : (r : Room) → room n u l ≡ r → Within l (snd (settled r n S (ask (session ws δ fs t) k)))
  kept-or-not fits        q = refl , trans (cong (_+ n) e) (trans (+-comm (places-in m fs t) n) (sym (find-adds m fs δ ws t k))) , room-fits n u l q
  kept-or-not nothing-new q = refl , e , h
  kept-or-not full        q = refl , e , h
  by : (b : Bool) → Within l (snd (in-range b S k))
  by true  = kept-or-not (room n u l) refl
  by false = refl , e , h

evict-within : (l : Nat) (S : Bounded A m) → Within l S → (bs : List Bool) → Within l (evict bs S)
evict-within {m = m} l (bounded .l cs s u (session ws δ fs t)) (refl , e , h) bs = refl , refl , ≤-trans (places-in m fs (dropped m fs ws bs cs t)) (places-in m fs t) l (dropped-fewer m fs ws bs cs t) (subst (_≤ l) e h)

------------------------------------------------------------------------
-- 3. A tree. The bound is for any sessions that are kept, not only for all of them.

All : (A → Set) → List A → Set
All P []       = ⊤
All P (x ∷ xs) = P x × All P xs

private
  both : (P : A → Set) (xs ys : List A) → All P xs → All P ys → All P (xs ++ ys)
  both P []       ys h        g = g
  both P (x ∷ xs) ys (h , hs) g = h , both P xs ys hs g

  length-++ : (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (_ ∷ xs) ys = cong suc (length-++ xs ys)

stepped-within : (l : Nat) (e : Step) (S : Bounded A m) → Within l S → Within l (snd (stepped e S))
stepped-within l (number k) S h = request-within l S h k
stepped-within l (drop bs)  S h = evict-within l S h bs

sessions-within : (l : Nat) (F : Forks) (S : Bounded A m) → Within l S → All (Within l) (sessions F S)
sessions-within l none                       S h = tt
sessions-within l (e then below beside rest) S h = both (Within l) (snd (stepped e S) ∷ sessions below (snd (stepped e S))) (sessions rest S) (now , sessions-within l below (snd (stepped e S)) now) (sessions-within l rest S h)
  where now = stepped-within l e S h

kept-within : (l : Nat) (Ss : List (Bounded A m)) → All (Within l) Ss → logical Ss ≤ length Ss * l
kept-within l []       h                  = tt
kept-within l (S ∷ Ss) ((_ , e , h) , hs) = +-mono (places (Bounded.index S)) l (logical Ss) (length Ss * l) (subst (_≤ l) e h) (kept-within l Ss hs)

one-each : (F : Forks) (S : Bounded A m) → length (sessions F S) ≡ steps F
one-each none                       S = refl
one-each (e then below beside rest) S = trans (length-++ (snd (stepped e S) ∷ sessions below (snd (stepped e S))) (sessions rest S)) (cong suc (trans (cong (_+ length (sessions rest S)) (one-each below (snd (stepped e S)))) (cong (steps below +_) (one-each rest S))))

tree-bound : (l : Nat) (F : Forks) (S : Bounded A m) → Within l S → logical (sessions F S) ≤ steps F * l
tree-bound l F S h = subst (λ n → logical (sessions F S) ≤ n * l) (one-each F S) (kept-within l (sessions F S) (sessions-within l F S h))

------------------------------------------------------------------------
-- 4. When nothing is made: the session behind the step is the one before it

-- A number past the end, before any place is read
rejected : (S : Bounded A m) (k : Nat) → (k < Bounded.size S) ≡ false → (request S k ≡ (nothing , S)) × (built-by (number k) S ≡ 0)
rejected S k e = request-out S k e , cong (λ b → built-if b (room (adding (Bounded.index S) k) (Bounded.used S) (Bounded.limit S)) (opens-of (Bounded.index S))) e

-- A tree in which every number is past the end. Drops aren't asked of it.
Outside : Nat → Forks → Set
Outside s none                            = ⊤
Outside s (number k then below beside rest) = ((k < s) ≡ false) × (Outside s below × Outside s rest)
Outside s (drop _ then below beside rest)   = ⊥

only-outside : (F : Forks) (S : Bounded A m) → Outside (Bounded.size S) F → All (_≡ S) (sessions F S) × (built F S ≡ 0)
only-outside none                             S h           = tt , refl
only-outside (number k then below beside rest) S (e , h , g) = both (_≡ S) (S′ ∷ sessions below S′) (sessions rest S) (as-it-was , fst under) (fst (only-outside rest S g))
  , trans (cong (λ n → n + built below S′ + built rest S) (snd (rejected S k e))) (trans (cong (_+ built rest S) (snd under)) (snd (only-outside rest S g)))
  where
  S′ = snd (request S k)
  as-it-was : S′ ≡ S
  as-it-was = cong snd (fst (rejected S k e))
  under : All (_≡ S) (sessions below S′) × (built below S′ ≡ 0)
  under = subst (λ T → All (_≡ S) (sessions below T) × (built below T ≡ 0)) (sym as-it-was) (only-outside below S h)
only-outside (drop _ then below beside rest)   S ()

-- A number whose places were all read
nothing-to-add : (S : Bounded A m) (k : Nat) → adding (Bounded.index S) k ≡ 0 → (snd (request S k) ≡ S) × (built-by (number k) S ≡ 0)
nothing-to-add S k e = by (k < Bounded.size S)
  where
  i = Bounded.index S
  R = λ n → room n (Bounded.used S) (Bounded.limit S)
  by : (b : Bool) → (snd (in-range b S k) ≡ S) × (built-if b (R (adding i k)) (opens-of i) ≡ 0)
  by true  = cong (λ n → snd (settled (R n) n S (ask i k))) e , cong (λ n → built-if true (R n) (opens-of i)) e
  by false = refl , refl

-- The same number again: the same reply, and the session stays, whether it had room or not.
again : (S : Bounded A m) (k : Nat) → request (snd (request S k)) k ≡ request S k
again {A} {m} S@(bounded l cs s u (session ws δ fs t)) k = by (k < s) refl
  where
  i = session ws δ fs t
  n = adds m fs t k
  t′ = snd (find m fs δ ws t k)
  i′ = session ws δ fs t′
  after-it : (r : Room) → room n u l ≡ r → with-new (adding (Bounded.index (snd (settled r n S (ask i k)))) k) (snd (settled r n S (ask i k))) k ≡ settled r n S (ask i k)
  after-it fits        q = trans (cong (λ n′ → settled (room n′ (u + n) l) n′ T (ask i′ k)) (adds-again m fs δ ws t k)) (cong (λ r → fst r , T) (find-again m fs δ ws t k))
    where T = bounded l cs s (u + n) i′
  after-it nothing-new q = cong (λ r → settled r n S (ask i k)) q
  after-it full        q = cong (λ r → settled r n S (ask i k)) q
  by : (b : Bool) → (k < s) ≡ b → request (snd (in-range b S k)) k ≡ in-range b S k
  by false e = request-out S k e
  by true  e = trans (request-in (snd (with-new n S k)) k (trans (cong (k <_) (size-stays (room n u l))) e)) (after-it (room n u l) refl)
    where
    size-stays : (r : Room) → Bounded.size (snd (settled r n S (ask i k))) ≡ s
    size-stays fits        = refl
    size-stays nothing-new = refl
    size-stays full        = refl

------------------------------------------------------------------------
-- 5. A fan: k sessions from one

fan-logical : (k : Nat) (e : Step) (S : Bounded A m) → logical (sessions (fan k e none) S) ≡ k * places (Bounded.index (snd (stepped e S)))
fan-logical zero    e S = refl
fan-logical (suc k) e S = cong (places (Bounded.index (snd (stepped e S))) +_) (fan-logical k e S)

fan-built : (k : Nat) (e : Step) (S : Bounded A m) → built (fan k e none) S ≡ k * built-by e S
fan-built zero    e S = refl
fan-built (suc k) e S = trans (cong (_+ built (fan k e none) S) (+-zero (built-by e S))) (cong (built-by e S +_) (fan-built k e S))

-- After the number was asked once, a fan of it makes nothing, though each session counts all its places.
warm-fan : (k j : Nat) (S : Bounded A m) → built (fan k (number j) none) (snd (request S j)) ≡ 0
warm-fan k j S = trans (fan-built k (number j) (snd (request S j))) (trans (cong (k *_) (quiet S j)) (none-at-all k))
  where
  none-at-all : (k : Nat) → k * 0 ≡ 0
  none-at-all zero    = refl
  none-at-all (suc k) = none-at-all k
  quiet : (S : Bounded A m) (j : Nat) → built-by (number j) (snd (request S j)) ≡ 0
  quiet {m = m} S@(bounded l cs s u (session ws δ fs t)) j = by (j < s) refl
    where
    n = adds m fs t j
    kept-or-not : (r : Room) → room n u l ≡ r → built-if true (room (adding (Bounded.index (snd (settled r n S (ask (session ws δ fs t) j)))) j) (Bounded.used (snd (settled r n S (ask (session ws δ fs t) j)))) l) (opens m fs) ≡ 0
    kept-or-not fits        q = cong (λ n′ → built-if true (room n′ (u + n) l) (opens m fs)) (adds-again m fs δ ws t j)
    kept-or-not nothing-new q = cong (λ r → built-if true r (opens m fs)) q
    kept-or-not full        q = cong (λ r → built-if true r (opens m fs)) q
    by : (b : Bool) → (j < s) ≡ b → built-by (number j) (snd (in-range b S j)) ≡ 0
    by false e = snd (rejected S j e)
    by true  e = whole (room n u l) refl
      where
      whole : (r : Room) → room n u l ≡ r → built-by (number j) (snd (settled r n S (ask (session ws δ fs t) j))) ≡ 0
      whole fits        q = trans (cong (λ b → built-if b (room (adds m fs (snd (find m fs δ ws t j)) j) (u + n) l) (opens m fs)) e) (kept-or-not fits q)
      whole nothing-new q = trans (cong (λ b → built-if b (room n u l) (opens m fs)) e) (kept-or-not nothing-new q)
      whole full        q = trans (cong (λ b → built-if b (room n u l) (opens m fs)) e) (kept-or-not full q)

------------------------------------------------------------------------
-- 6. What a tree makes: at most one place for each open key and step

above-few    : (m : Nat) (fs : Bits m) (bs : List Bool) (t : Held A m fs) → above m fs bs t ≤ opens m fs
above-few-at : (m : Nat) (fs : Bits m) (b : Bool) (bs : List Bool) (p : Place (Held A m fs)) → above-at m fs b bs p ≤ opens m fs
above-few m       fs           []       t          = tt
above-few zero    _            (_ ∷ _)  c          = tt
above-few (suc m) (false , fs) (b ∷ bs) t          = above-few m fs (b ∷ bs) t
above-few (suc m) (true , fs)  (b ∷ bs) (unread _) = tt
above-few (suc m) (true , fs)  (b ∷ bs) (read p)   = above-few-at m fs b bs p
above-few-at m fs b     bs (same _ t)    = above-few m fs bs t
above-few-at m fs false bs (split _ l _) = above-few m fs bs l
above-few-at m fs true  bs (split _ _ r) = above-few m fs bs r

step-built : (e : Step) (S : Bounded A m) → built-by e S ≤ opens-of (Bounded.index S)
step-built (drop bs)  (bounded _ _ _ _ (session _ _ fs t)) = above-few _ fs bs t
step-built (number k) (bounded l _ s u i) = by (k < s) (room (adding i k) u l)
  where
  by : (b : Bool) (r : Room) → built-if b r (opens-of i) ≤ opens-of i
  by true  fits        = ≤-refl (opens-of i)
  by true  nothing-new = tt
  by true  full        = tt
  by false r           = tt

opens-stay : (e : Step) (S : Bounded A m) → opens-of (Bounded.index (snd (stepped e S))) ≡ opens-of (Bounded.index S)
opens-stay (drop bs)  S = refl
opens-stay (number k) S = by (k < Bounded.size S)
  where
  n = adding (Bounded.index S) k
  settled-in : (r : Room) → opens-of (Bounded.index (snd (settled r n S (ask (Bounded.index S) k)))) ≡ opens-of (Bounded.index S)
  settled-in fits        = refl
  settled-in nothing-new = refl
  settled-in full        = refl
  by : (b : Bool) → opens-of (Bounded.index (snd (in-range b S k))) ≡ opens-of (Bounded.index S)
  by true  = settled-in (room n (Bounded.used S) (Bounded.limit S))
  by false = refl

built-bound : (F : Forks) (S : Bounded A m) → built F S ≤ steps F * opens-of (Bounded.index S)
built-bound none                       S = tt
built-bound (e then below beside rest) S = subst (built (e then below beside rest) S ≤_) (cong (O +_) (sym (shares (steps below) (steps rest) O)))
  (subst (_≤ O + (steps below * O + steps rest * O)) (sym (+-assoc (built-by e S) (built below S′) (built rest S)))
    (+-mono (built-by e S) O (built below S′ + built rest S) _ (step-built e S)
      (+-mono (built below S′) _ (built rest S) _ (subst (λ o → built below S′ ≤ steps below * o) (opens-stay e S) (built-bound below S′)) (built-bound rest S))))
  where
  O = opens-of (Bounded.index S)
  S′ = snd (stepped e S)
  shares : (a b o : Nat) → (a + b) * o ≡ a * o + b * o
  shares zero    b o = refl
  shares (suc a) b o = trans (cong (o +_) (shares a b o)) (sym (+-assoc o (a * o) (b * o)))

------------------------------------------------------------------------
-- 7. With few places there are few paths. A cell never has more of them than there are
-- successful paths, and an index has at most one cell more than places.

many : List (Path A) → Nat
many cs = Amount.paths-held (in-cell (ready cs))

private
  kept-shorter : (i : ID) (b : Bool) (cs : List (Path A)) → many (kept i b cs) ≤ many cs
  kept-shorter i b []                   = tt
  kept-shorter i b ((r , v , ss) ∷ cs) = by (decided i r)
    where
    longer : many (kept i b cs) ≤ suc (many cs)
    longer = ≤-trans (many (kept i b cs)) (many cs) (suc (many cs)) (kept-shorter i b cs) (more 1 (many cs))
    if : (c : Bool) → many (kept-same c (r , v , ss) (kept i b cs)) ≤ suc (many cs)
    if true  = kept-shorter i b cs
    if false = longer
    by : (c : Maybe Bool) → many (kept-one c b (r , v , ss) (kept i b cs)) ≤ suc (many cs)
    by nothing  = kept-shorter i b cs
    by (just c) = if (same-bit c b)

  halved-long : (cs : List (Path A)) → many (halved cs) ≡ many cs
  halved-long []             = refl
  halved-long ((r , p) ∷ cs) = cong suc (halved-long cs)

  Few : Nat → Cell A → Set
  Few n c = Amount.paths-held (in-cell c) ≤ n

  content-few : (n : Nat) (c : Cell A) → Few n c → many (content c) ≤ n
  content-few n (ready cs)     h = h
  content-few n (later i b cs) h = ≤-trans (many (kept i b cs)) (many cs) n (kept-shorter i b cs) h

Short : Nat → (m : Nat) (fs : Bits m) → Held A m fs → Set
Short-place : Nat → (m : Nat) (fs : Bits m) → Place (Held A m fs) → Set
Short n zero    _            c          = Amount.paths-held (in-cell c) ≤ n
Short n (suc m) (false , fs) t          = Short n m fs t
Short n (suc m) (true , fs)  (unread c) = Amount.paths-held (in-cell c) ≤ n
Short n (suc m) (true , fs)  (read p)   = Short-place n m fs p
Short-place n m fs (same _ t)    = Short n m fs t
Short-place n m fs (split _ l r) = Short n m fs l × Short n m fs r

seat-short : (n m : Nat) (fs : Bits m) (c : Cell A) → Few n c → Short n m fs (seat m fs c)
seat-short n zero    _            c h = h
seat-short n (suc m) (true , fs)  c h = h
seat-short n (suc m) (false , fs) c h = seat-short n m fs c h

look-short : (n m : Nat) (fs : Bits m) (i : ID) (cs : List (Path A)) → many cs ≤ n → Short-place n m fs (look m fs i cs)
look-short n m fs i cs h = by (drawn i cs)
  where
  by : (b : Bool) → Short-place n m fs (look-at b m fs i cs)
  by false = seat-short n m fs (ready (halved cs)) (subst (_≤ n) (sym (halved-long cs)) h)
  by true  = seat-short n m fs (ready (kept i false cs)) (≤-trans (many (kept i false cs)) (many cs) n (kept-shorter i false cs) h) , seat-short n m fs (later i true cs) h

find-short  : (n m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (t : Held A m fs) (k : Nat) → Short n m fs t → Short n m fs (snd (find m fs ε ws t k))
place-short : (n m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (p : Place (Held A m fs)) (k : Nat) → Short-place n m fs p → Short n (suc m) (true , fs) (snd (at-place m fs ε i is p k))
find-short n zero    _            ε _        c          k h = content-few n c h
find-short n (suc m) (false , fs) ε (i , is) t          k h = find-short n m fs ε is t k h
find-short n (suc m) (true , fs)  ε (i , is) (unread c) k h = place-short n m fs ε i is (look m fs i (content c)) k (look-short n m fs i (content c) (content-few n c h))
find-short n (suc m) (true , fs)  ε (i , is) (read p)   k h = place-short n m fs ε i is p k h
place-short n m fs ε i is (same s t) k h = by (k < s)
  where
  by : (b : Bool) → Short n (suc m) (true , fs) (snd (in-same b m fs ε i is s t k))
  by true  = find-short n m fs ((i , false) ∷ ε) is t k h
  by false = find-short n m fs ((i , true) ∷ ε) is t (k - s) h
place-short n m fs ε i is (split s l r) k (h , g) = by (k < s)
  where
  by : (b : Bool) → Short n (suc m) (true , fs) (snd (in-split b m fs ε i is s l r k))
  by true  = find-short n m fs ((i , false) ∷ ε) is l k h , g
  by false = h , find-short n m fs ((i , true) ∷ ε) is r (k - s) g

dropped-short : (n m : Nat) (fs : Bits m) (ws : Keys m) (bs : List Bool) (cs : List (Path A)) (t : Held A m fs) → many cs ≤ n → Short n m fs t → Short n m fs (dropped m fs ws bs cs t)
dropped-few   : (n m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (b : Bool) (bs : List Bool) (cs : List (Path A)) (p : Place (Held A m fs)) → many cs ≤ n → Short-place n m fs p → Short-place n m fs (dropped-at m fs i is b bs cs p)
dropped-short n m       fs           ws       []       cs t          w h = seat-short n m fs (ready cs) w
dropped-short n zero    _            _        (_ ∷ _)  cs c          w h = h
dropped-short n (suc m) (false , fs) (_ , is) (b ∷ bs) cs t          w h = dropped-short n m fs is (b ∷ bs) cs t w h
dropped-short n (suc m) (true , fs)  (i , is) (b ∷ bs) cs (unread c) w h = h
dropped-short n (suc m) (true , fs)  (i , is) (b ∷ bs) cs (read p)   w h = dropped-few n m fs i is b bs cs p w h
dropped-few n m fs i is b bs cs p w = by b p
  where
  under : (b : Bool) → many (kept i b cs) ≤ n
  under b = ≤-trans (many (kept i b cs)) (many cs) n (kept-shorter i b cs) w
  by : (b : Bool) (p : Place (Held _ m fs)) → Short-place n m fs p → Short-place n m fs (dropped-at m fs i is b bs cs p)
  by b     (same s t)    h       = dropped-short n m fs is bs (kept i false cs) t (under false) h
  by false (split s l r) (h , g) = dropped-short n m fs is bs (kept i false cs) l (under false) h , g
  by true  (split s l r) (h , g) = h , dropped-short n m fs is bs (kept i true cs) r (under true) g

short-held : (n m : Nat) (fs : Bits m) (t : Held A m fs) → Short n m fs t → Amount.paths-held (weigh m fs t) ≤ suc (places-in m fs t) * n
short-held n zero    _            c                    h       = subst (Amount.paths-held (in-cell c) ≤_) (sym (+-zero n)) h
short-held n (suc m) (false , fs) t                    h       = short-held n m fs t h
short-held n (suc m) (true , fs)  (unread c)           h       = subst (Amount.paths-held (in-cell c) ≤_) (sym (+-zero n)) h
short-held n (suc m) (true , fs)  (read (same s t))    h       = ≤-trans (Amount.paths-held (weigh m fs t)) (suc (places-in m fs t) * n) (n + suc (places-in m fs t) * n) (short-held n m fs t h) (more n (suc (places-in m fs t) * n))
short-held n (suc m) (true , fs)  (read (split s l r)) (h , g) = subst (Amount.paths-held (weigh m fs l) + Amount.paths-held (weigh m fs r) ≤_) (added (places-in m fs l) (places-in m fs r))
  (+-mono (Amount.paths-held (weigh m fs l)) _ (Amount.paths-held (weigh m fs r)) _ (short-held n m fs l h) (short-held n m fs r g))
  where
  shares : (a b : Nat) → (a + b) * n ≡ a * n + b * n
  shares zero    b = refl
  shares (suc a) b = trans (cong (n +_) (shares a b)) (sym (+-assoc n (a * n) (b * n)))
  added : (a b : Nat) → suc a * n + suc b * n ≡ suc (suc (a + b)) * n
  added a b = trans (sym (shares (suc a) (suc b))) (cong (λ c → suc c * n) (+-suc a b))

-- A session within its limit holds at most limit + 1 times the successful paths in its index.
Slim : Nat → Bounded A m → Set
Slim {m = m} n (bounded _ cs _ _ (session _ _ fs t)) = (many cs ≤ n) × Short n m fs t

step-slim : (n : Nat) (e : Step) (S : Bounded A m) → Slim n S → Slim n (snd (stepped e S))
step-slim n (drop bs)  (bounded l cs s u (session ws δ fs t)) (w , h) = w , dropped-short n _ fs ws bs cs t w h
step-slim n (number k) S@(bounded l cs s u (session ws δ fs t)) (w , h) = by (k < s)
  where
  settled-in : (r : Room) → Slim n (snd (settled r (adds _ fs t k) S (ask (session ws δ fs t) k)))
  settled-in fits        = w , find-short n _ fs δ ws t k h
  settled-in nothing-new = w , h
  settled-in full        = w , h
  by : (b : Bool) → Slim n (snd (in-range b S k))
  by true  = settled-in (room (adds _ fs t k) u l)
  by false = w , h

opened-slim : (l m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Slim (many (Bounded.found (bounded-by l m ws f δ t))) (bounded-by l m ws f δ t)
opened-slim l m ws f δ t = ≤-refl (many cs) , seat-short (many cs) m (first-open m ws (start m ws δ)) (ready cs) (≤-refl (many cs))
  where cs = winning (from-index f δ (start m ws δ) t)

paths-few : (l n : Nat) (S : Bounded A m) → Within l S → Slim n S → Amount.paths-held (held-by (Bounded.index S)) ≤ suc l * n
paths-few l n S@(bounded _ _ _ _ (session _ _ fs t)) (_ , e , h) (_ , g) =
  ≤-trans (Amount.paths-held (weigh _ fs t)) (suc (places-in _ fs t) * n) (suc l * n) (short-held n _ fs t g) (+-mono n n (places-in _ fs t * n) (l * n) (≤-refl n) (*-up (places-in _ fs t) l (subst (_≤ l) e h)))
  where
  *-up : (a b : Nat) → a ≤ b → a * n ≤ b * n
  *-up zero    b       h = tt
  *-up (suc a) zero    ()
  *-up (suc a) (suc b) h = +-mono n n (a * n) (b * n) (≤-refl n) (*-up a b h)
