{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37O, what the operations of a program can cost.
--
--   `alike`      whatever is kept of the notes, a program does the same, and each operation is on small numbers:
--                no sum and no other operand is above M, and of the two numbers compared one is at most M;
--   `counts-are` so the client's count is that of the list of all operations;
--   `few`        a step makes at most five operations;
--   `cost-is`    and if an operation costs no more than the size of the numbers in it, whatever `size` is as long as
--                it grows with the number, then s steps cost at most 5 s times the size of M.
--
-- That a comparison costs the size of the smaller number, and an addition that of its result, is what is assumed of
-- the machine here. It isn't proved of GHC's numbers.
module CA37O.Costs where

open import Kics.Base
open import Kics.Bag using (sym ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _*_)
open import CA11F.Machine using (length)
open import CA19J.Runs using (≤-trans ; ≤-both ; +-suc)
open import CA21D.Checking using (smaller)
open import CA29K.Room using (larger)
open import CA33M.Lengths using (is-below ; isn't-below ; on-left ; comm ; up-from)
open import CA33O.Adaptive using (Last)
open import CA34O.Budgeted using (Budget)
open import CA36O.Language using (Input ; Var ; Atom ; x ; y ; num ; inp ; var ; Op ; plus ; minus ; Statement ; _≔_[_]_ ; give ; when_<_then_else_ ; while_<_do′_ ;
                                  Program ; Inputs ; inputs ; Vars ; vars ; value ; assign ; choose ; refused-length)
open import CA37O.Bounded

Small : (M : Nat) → Operation → Set
Small M (compare m n)  = smaller m n ≤ M
Small M (add m n)      = m + n ≤ M
Small M (subtract m n) = (m ≤ M) × (n ≤ M)

private
  smaller-left : (m n : Nat) → smaller m n ≤ m
  smaller-left m n with m < n in e
  ... | true  = ≤-refl m
  ... | false = isn't-below m n e

  smaller-right : (m n : Nat) → smaller m n ≤ n
  smaller-right m n with m < n in e
  ... | true  = ≤-trans m (suc m) n (up-from 1 m) (is-below m n e)
  ... | false = ≤-refl n

  minus-below : (m n : Nat) → m - n ≤ m
  minus-below m       zero    = ≤-refl m
  minus-below zero    (suc n) = tt
  minus-below (suc m) (suc n) = ≤-trans (m - n) m (suc m) (minus-below m n) (up-from 1 m)

  -- What the check of a sum says
  sum-fits : (M m n : Nat) → m ≤ M → n ≤ M - m → m + n ≤ M
  sum-fits M       zero    n p q = q
  sum-fits (suc M) (suc m) n p q = sum-fits M m n p q

------------------------------------------------------------------------
-- Two ways to keep the notes

module _ {L L′ : Set} (note : Operation → L → L) (note′ : Operation → L′ → L′) (look : Vars → L → Bool) (look′ : Vars → L′ → Bool) (M : Nat) (i : Inputs) (R : L → L′ → Set)
         (kept : (o : Operation) (l : L) (l′ : L′) → Small M o → R l l′ → R (note o l) (note′ o l′)) where

  private
    module A = Run note look M i
    module B = Run note′ look′ M i

  Alike : (Bool × Nat) × L → (Bool × Nat) × L′ → Set
  Alike ((b , m) , l) ((c , n) , l′) = (b ≡ c) × ((m ≡ n) × ((m ≤ M) × R l l′))

  Same : Outcome L → Outcome L′ → Set
  Same (decided n t l) (decided n′ t′ l′) = (n ≡ n′) × ((t ≡ t′) × ((n ≤ M) × R l l′))
  Same (undecided l)   (undecided l′)     = R l l′
  Same (too-large t l) (too-large t′ l′)  = (t ≡ t′) × R l l′
  Same _               _                  = ⊥

  Low : Vars → Set
  Low (vars m n) = (m ≤ M) × (n ≤ M)

  private
    assigned : (r : Var) (n : Nat) (v : Vars) → n ≤ M → Low v → Low (assign r n v)
    assigned x n (vars _ _) p (_ , q) = p , q
    assigned y n (vars _ _) p (q , _) = q , p

    of-var : (r : Var) (v : Vars) → Low v → value i v (var r) ≤ M
    of-var x (vars _ _) (p , _) = p
    of-var y (vars _ _) (_ , q) = q

    alike-read : (v : Vars) (a : Atom) (l : L) (l′ : L′) → Low v → R l l′ → Alike (A.read v a l) (B.read v a l′)
    alike-read v (var r) l l′ w q = refl , (refl , (of-var r v w , q))
    alike-read v (num n) l l′ w q with M < n in e
    ... | true  = refl , (refl , (tt , kept (compare M n) l l′ (smaller-left M n) q))
    ... | false = refl , (refl , (isn't-below M n e , kept (compare M n) l l′ (smaller-left M n) q))
    alike-read v (inp a) l l′ w q with M < value i v (inp a) in e
    ... | true  = refl , (refl , (tt , kept (compare M (value i v (inp a))) l l′ (smaller-left M (value i v (inp a))) q))
    ... | false = refl , (refl , (isn't-below M (value i v (inp a)) e , kept (compare M (value i v (inp a))) l l′ (smaller-left M (value i v (inp a))) q))

    alike-result : (o : Op) (m n : Nat) (l : L) (l′ : L′) → m ≤ M → n ≤ M → R l l′ → Alike (A.result o m n l) (B.result o m n l′)
    alike-result minus m n l l′ p q r = refl , (refl , (≤-trans (m - n) m M (minus-below m n) p , kept (subtract m n) l l′ (p , q) r))
    alike-result plus  m n l l′ p q r with (M - m) < n in e
    ... | true  = refl , (refl , (tt , checked))
      where checked = kept (compare (M - m) n) (note (subtract M m) l) (note′ (subtract M m) l′) (≤-trans (smaller (M - m) n) n M (smaller-right (M - m) n) q) (kept (subtract M m) l l′ (≤-refl M , p) r)
    ... | false = refl , (refl , (fits , kept (add m n) _ _ fits checked))
      where
      checked = kept (compare (M - m) n) (note (subtract M m) l) (note′ (subtract M m) l′) (≤-trans (smaller (M - m) n) n M (smaller-right (M - m) n) q) (kept (subtract M m) l l′ (≤-refl M , p) r)
      fits = sum-fits M m n p (isn't-below (M - m) n e)

  private
    both-after : (b c : Bool) {x : Outcome L} {y : Outcome L′} → Same x y → Same (after b x) (after c y)
    both-after true  true  q = q
    both-after true  false q = q
    both-after false true  q = q
    both-after false false q = q

  alike   : (s : Nat) (l : L) (l′ : L′) (k : List Program) (v : Vars) → Low v → R l l′ → Same (A.exec s l k v) (B.exec s l′ k v)
  private
    first  : (s : Nat) (o : Op) (r : Var) (b : Atom) (k : List Program) (v : Vars) (a : _) (a′ : _) → Low v → Alike a a′ → Same (A.first s o r b k v a) (B.first s o r b k v a′)
    second : (s : Nat) (o : Op) (r : Var) (m : Nat) (k : List Program) (v : Vars) (a : _) (a′ : _) → m ≤ M → Low v → Alike a a′ → Same (A.second s o r m k v a) (B.second s o r m k v a′)
    put    : (s : Nat) (r : Var) (k : List Program) (v : Vars) (a : _) (a′ : _) → Low v → Alike a a′ → Same (A.put s r k v a) (B.put s r k v a′)
    given  : (s : Nat) (a : _) (a′ : _) → Alike a a′ → Same (A.granted s a) (B.granted s a′)
    test   : (s : Nat) (b : Atom) (yes no : List Program) (v : Vars) (a : _) (a′ : _) → Low v → Alike a a′ → Same (A.test s b yes no v a) (B.test s b yes no v a′)
    tested : (s : Nat) (m : Nat) (yes no : List Program) (v : Vars) (a : _) (a′ : _) → m ≤ M → Low v → Alike a a′ → Same (A.tested s m yes no v a) (B.tested s m yes no v a′)
  alike s       l l′ []                                   v w q = refl , (refl , (tt , q))
  alike zero    l l′ (_ ∷ _)                              v w q = q
  alike (suc s) l l′ ([] ∷ k)                             v w q = alike s l l′ k v w q
  alike (suc s) l l′ ((r ≔ a [ o ] b ∷ p) ∷ k)            v w q = first s o r b (p ∷ k) v (A.read v a l) (B.read v a l′) w (alike-read v a l l′ w q)
  alike (suc s) l l′ ((give a ∷ _) ∷ _)                   v w q = given s (A.read v a l) (B.read v a l′) (alike-read v a l l′ w q)
  alike (suc s) l l′ ((when a < b then q else r ∷ p) ∷ k) v w z = test s b (q ∷ p ∷ k) (r ∷ p ∷ k) v (A.read v a l) (B.read v a l′) w (alike-read v a l l′ w z)
  alike (suc s) l l′ ((while a < b do′ q ∷ p) ∷ k)        v w z = test s b (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k) v (A.read v a l) (B.read v a l′) w (alike-read v a l l′ w z)
  first s o r b k v ((false , m) , l) ((.false , _) , l′) w (refl , (_ , (_ , q)))    = refl , q
  first s o r b k v ((true  , m) , l) ((.true  , .m) , l′) w (refl , (refl , (p , q))) = second s o r m k v (A.read v b l) (B.read v b l′) p w (alike-read v b l l′ w q)
  second s o r m k v ((false , n) , l) ((.false , _) , l′) p w (refl , (_ , (_ , q)))    = refl , q
  second s o r m k v ((true  , n) , l) ((.true  , .n) , l′) p w (refl , (refl , (z , q))) = put s r k v (A.result o m n l) (B.result o m n l′) w (alike-result o m n l l′ p z q)
  put s r k v ((false , n) , l) ((.false , _) , l′) w (refl , (_ , (_ , q)))    = refl , q
  put s r k v ((true  , n) , l) ((.true  , .n) , l′) w (refl , (refl , (p , q))) = alike s l l′ k (assign r n v) (assigned r n v p w) q
  given s ((false , n) , l) ((.false , _) , l′) (refl , (_ , (_ , q)))    = refl , q
  given s ((true  , n) , l) ((.true  , .n) , l′) (refl , (refl , (p , q))) = refl , (refl , (p , q))
  test s b yes no v ((false , m) , l) ((.false , _) , l′) w (refl , (_ , (_ , q)))    = refl , q
  test s b yes no v ((true  , m) , l) ((.true  , .m) , l′) w (refl , (refl , (p , q))) = tested s m yes no v (A.read v b l) (B.read v b l′) p w (alike-read v b l l′ w q)
  tested s m yes no v ((false , n) , l) ((.false , _) , l′) p w (refl , (_ , (_ , q)))    = refl , q
  tested s m yes no v ((true  , n) , l) ((.true  , .n) , l′) p w (refl , (refl , (z , q))) = both-after (look v l) (look′ v l′)
    (alike s (note (compare m n) l) (note′ (compare m n) l′) (choose (m < n) yes no) v w (kept (compare m n) l l′ (≤-trans (smaller m n) m M (smaller-left m n) p) q))

------------------------------------------------------------------------
-- All operations, the last one first

log-of : {L : Set} → Outcome L → L
log-of (decided _ _ l) = l
log-of (undecided l)   = l
log-of (too-large _ l) = l

steps-left : {L : Set} → Outcome L → Nat
steps-left (decided _ t _) = t
steps-left (undecided _)   = 0
steps-left (too-large t _) = t

listed : (M : Nat) → Program → Budget → (work : Nat) → Last → (steps : Nat) → Outcome (List Operation)
listed = call-with _∷_ (λ _ _ → true) []

count : List Operation → Worked
count []       = worked 0 0
count (o ∷ os) = counted o (count os)

All-small : (M : Nat) → List Operation → Set
All-small M []       = ⊤
All-small M (o ∷ os) = Small M o × All-small M os

module _ (M : Nat) (p : Program) (b : Budget) (w : Nat) (last : Last) (s : Nat) where

  private
    i = inputs b w (refused-length last)

  counts-are : Same counted _∷_ all-known (λ _ _ → true) M i (λ c os → c ≡ count os) (λ o c os _ e → cong (counted o) e) (call M p b w last s) (listed M p b w last s)
  counts-are = alike counted _∷_ all-known (λ _ _ → true) M i (λ c os → c ≡ count os) (λ o c os _ e → cong (counted o) e) s (worked 0 0) [] (p ∷ []) (vars 0 0) (tt , tt) refl

  all-small : All-small M (log-of (listed M p b w last s))
  all-small = by (listed M p b w last s) (listed M p b w last s)
    (alike _∷_ _∷_ (λ _ _ → true) (λ _ _ → true) M i (λ os _ → All-small M os) (λ o os _ z q → z , q) s [] [] (p ∷ []) (vars 0 0) (tt , tt) tt)
    where
    by : (a c : Outcome (List Operation)) → Same _∷_ _∷_ (λ _ _ → true) (λ _ _ → true) M i (λ os _ → All-small M os) (λ o os _ z q → z , q) a c → All-small M (log-of a)
    by (decided _ _ _) (decided _ _ _) (_ , (_ , (_ , q))) = q
    by (undecided _)   (undecided _)   q                   = q
    by (too-large _ _) (too-large _ _) (_ , q)             = q
    by (decided _ _ _) (undecided _)   ()
    by (decided _ _ _) (too-large _ _) ()
    by (undecided _)   (decided _ _ _) ()
    by (undecided _)   (too-large _ _) ()
    by (too-large _ _) (decided _ _ _) ()
    by (too-large _ _) (undecided _)   ()

  -- No grant is above M.
  small-grant : (n t : Nat) (c : Worked) → call M p b w last s ≡ decided n t c → n ≤ M
  small-grant n t c e = by (call M p b w last s) (listed M p b w last s) counts-are e
    where
    grant : Called → Nat
    grant (decided n _ _) = n
    grant _               = 0
    by : (a : Called) (d : Outcome (List Operation)) → Same counted _∷_ all-known (λ _ _ → true) M i (λ c os → c ≡ count os) (λ o c os _ e → cong (counted o) e) a d → a ≡ decided n t c → n ≤ M
    by (decided n′ _ _) (decided _ _ _) (_ , (_ , (q , _))) e = subst (_≤ M) (cong grant e) q
    by (undecided _)   (undecided _) q ()
    by (undecided _)   (decided _ _ _) ()
    by (undecided _)   (too-large _ _) ()
    by (decided _ _ _) (undecided _)   ()
    by (decided _ _ _) (too-large _ _) ()
    by (too-large _ _) (too-large _ _) q ()
    by (too-large _ _) (decided _ _ _) ()
    by (too-large _ _) (undecided _)   ()

------------------------------------------------------------------------
-- At most five for each step

five : Nat → Nat
five zero    = 0
five (suc s) = 5 + five s

module _ {L : Set} (note : Operation → L → L) (look : Vars → L → Bool) (total : L → Nat) (one : (o : Operation) (l : L) → total (note o l) ≡ suc (total l)) (M : Nat) (i : Inputs) (B : Nat) where

  open Run note look M i

  private
    -- j more, and those of s more steps, are within B.
    Room : (j s : Nat) → L → Set
    Room j s l = total l + (j + five s) ≤ B

    used : (j s : Nat) (o : Operation) (l : L) → Room (suc j) s l → Room j s (note o l)
    used j s o l p = subst (λ n → n + (j + five s) ≤ B) (sym (one o l)) (subst (_≤ B) (+-suc (total l) (j + five s)) p)

    unused : (j s : Nat) (l : L) → Room (suc j) s l → Room j s l
    unused j s l p = ≤-trans (total l + (j + five s)) (total l + (suc j + five s)) B (on-left (total l) {j + five s} {suc j + five s} (up-from 1 (j + five s))) p

    all-unused : (j s : Nat) (l : L) → Room j s l → Room 0 s l
    all-unused zero    s l p = p
    all-unused (suc j) s l p = all-unused j s l (unused j s l p)

    after-read : (j s : Nat) (v : Vars) (a : Atom) (l : L) → Room (suc j) s l → Room j s (snd (read v a l))
    after-read j s v (var r) l p = unused j s l p
    after-read j s v (num n) l p with M < n
    ... | true  = used j s (compare M n) l p
    ... | false = used j s (compare M n) l p
    after-read j s v (inp a) l p with M < value i v (inp a)
    ... | true  = used j s (compare M (value i v (inp a))) l p
    ... | false = used j s (compare M (value i v (inp a))) l p

    after-result : (s : Nat) (o : Op) (m n : Nat) (l : L) → Room 3 s l → Room 0 s (snd (result o m n l))
    after-result s minus m n l p = all-unused 2 s (note (subtract m n) l) (used 2 s (subtract m n) l p)
    after-result s plus  m n l p with (M - m) < n
    ... | true  = unused 0 s _ (used 1 s (compare (M - m) n) (note (subtract M m) l) (used 2 s (subtract M m) l p))
    ... | false = used 0 s (add m n) _ (used 1 s (compare (M - m) n) (note (subtract M m) l) (used 2 s (subtract M m) l p))

  Few : Outcome L → Set
  Few c = total (log-of c) + five (steps-left c) ≤ B

  private
    by-after : (b : Bool) {c : Outcome L} → Few c → Few (after b c)
    by-after true  p = p
    by-after false p = p

  few-in : (s : Nat) (l : L) (k : List Program) (v : Vars) → total l + five s ≤ B → Few (exec s l k v)
  private
    first′  : (s : Nat) (o : Op) (r : Var) (b : Atom) (k : List Program) (v : Vars) (a : (Bool × Nat) × L) → Room 4 s (snd a) → Few (first s o r b k v a)
    second′ : (s : Nat) (o : Op) (r : Var) (m : Nat) (k : List Program) (v : Vars) (a : (Bool × Nat) × L) → Room 3 s (snd a) → Few (second s o r m k v a)
    put′    : (s : Nat) (r : Var) (k : List Program) (v : Vars) (a : (Bool × Nat) × L) → Room 0 s (snd a) → Few (put s r k v a)
    given′  : (s : Nat) (a : (Bool × Nat) × L) → Room 0 s (snd a) → Few (granted s a)
    test′   : (s : Nat) (b : Atom) (yes no : List Program) (v : Vars) (a : (Bool × Nat) × L) → Room 4 s (snd a) → Few (test s b yes no v a)
    tested′ : (s : Nat) (m : Nat) (yes no : List Program) (v : Vars) (a : (Bool × Nat) × L) → Room 3 s (snd a) → Few (tested s m yes no v a)
  few-in s       l []                                   v p = p
  few-in zero    l (_ ∷ _)                              v p = p
  few-in (suc s) l ([] ∷ k)                             v p = few-in s l k v (all-unused 5 s l p)
  few-in (suc s) l ((r ≔ a [ o ] b ∷ q) ∷ k)            v p = first′ s o r b (q ∷ k) v (read v a l) (after-read 4 s v a l p)
  few-in (suc s) l ((give a ∷ _) ∷ _)                   v p = given′ s (read v a l) (all-unused 4 s _ (after-read 4 s v a l p))
  few-in (suc s) l ((when a < b then q else r ∷ t) ∷ k) v p = test′ s b (q ∷ t ∷ k) (r ∷ t ∷ k) v (read v a l) (after-read 4 s v a l p)
  few-in (suc s) l ((while a < b do′ q ∷ t) ∷ k)        v p = test′ s b (q ∷ (while a < b do′ q ∷ t) ∷ k) (t ∷ k) v (read v a l) (after-read 4 s v a l p)
  first′ s o r b k v ((false , m) , l) p = all-unused 4 s l p
  first′ s o r b k v ((true  , m) , l) p = second′ s o r m k v (read v b l) (after-read 3 s v b l p)
  second′ s o r m k v ((false , n) , l) p = all-unused 3 s l p
  second′ s o r m k v ((true  , n) , l) p = put′ s r k v (result o m n l) (after-result s o m n l p)
  put′ s r k v ((false , n) , l) p = p
  put′ s r k v ((true  , n) , l) p = few-in s l k (assign r n v) p
  given′ s ((false , n) , l) p = p
  given′ s ((true  , n) , l) p = p
  test′ s b yes no v ((false , m) , l) p = all-unused 4 s l p
  test′ s b yes no v ((true  , m) , l) p = tested′ s m yes no v (read v b l) (after-read 3 s v b l p)
  tested′ s m yes no v ((false , n) , l) p = all-unused 3 s l p
  tested′ s m yes no v ((true  , n) , l) p = by-after (look v l) (few-in s (note (compare m n) l) (choose (m < n) yes no) v (all-unused 2 s (note (compare m n) l) (used 2 s (compare m n) l p)))

few : (M : Nat) (p : Program) (b : Budget) (w : Nat) (last : Last) (s : Nat) → let c = listed M p b w last s in length (log-of c) + five (steps-left c) ≤ five s
few M p b w last s = few-in _∷_ (λ _ _ → true) length (λ _ _ → refl) M (inputs b w (refused-length last)) (five s) s [] (p ∷ []) (vars 0 0) (≤-refl (five s))

------------------------------------------------------------------------
-- What they cost

module _ (size : Nat → Nat) (grows : (m n : Nat) → m ≤ n → size m ≤ size n) where

  cost : Operation → Nat
  cost (compare m n)  = size (smaller m n)
  cost (add m n)      = size (m + n)
  cost (subtract m n) = size (larger m n)

  cost-of : List Operation → Nat
  cost-of []       = 0
  cost-of (o ∷ os) = cost o + cost-of os

  private
    larger-low : (m n k : Nat) → m ≤ k → n ≤ k → larger m n ≤ k
    larger-low m n k p q with m < n
    ... | true  = q
    ... | false = p

    one-cost : (M : Nat) (o : Operation) → Small M o → cost o ≤ size M
    one-cost M (compare m n)  p       = grows (smaller m n) M p
    one-cost M (add m n)      p       = grows (m + n) M p
    one-cost M (subtract m n) (p , q) = grows (larger m n) M (larger-low m n M p q)

    all-cost : (M : Nat) (os : List Operation) → All-small M os → cost-of os ≤ length os * size M
    all-cost M []       a       = tt
    all-cost M (o ∷ os) (p , a) = ≤-both (cost o) (size M) (cost-of os) (length os * size M) (one-cost M o p) (all-cost M os a)

    times : (m n k : Nat) → m ≤ n → m * k ≤ n * k
    times zero    n       k p = tt
    times (suc m) (suc n) k p = on-left k {m * k} {n * k} (times m n k p)

  cost-is : (M : Nat) (p : Program) (b : Budget) (w : Nat) (last : Last) (s : Nat) → cost-of (log-of (listed M p b w last s)) ≤ five s * size M
  cost-is M p b w last s = ≤-trans (cost-of os) (length os * size M) (five s * size M) (all-cost M os (all-small M p b w last s))
    (times (length os) (five s) (size M) (≤-trans (length os) (length os + five (steps-left c)) (five s) (subst (length os ≤_) (comm (five (steps-left c)) (length os)) (up-from (five (steps-left c)) (length os))) (few M p b w last s)))
    where
    c  = listed M p b w last s
    os = log-of c
