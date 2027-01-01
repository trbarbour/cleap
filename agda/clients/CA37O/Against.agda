{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37O, a call with a largest number M beside CA36O's call without one, for every program.
--
--   `agrees`       whatever M is, a call grants what CA36O's grants, with as many steps left, or it is undecided
--                  where that one is, or a number was too large. It never grants anything else;
--   `left-of`      no more steps are left than there were, also after a number was too large;
--   `never`        with s steps no number is above 2^s times the largest one that is there at the start. So with
--                  that as M none is too large;
--   `larger-limit` and an M with which none was too large can be raised.
module CA37O.Against where

open import Kics.Base
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA19J.Runs using (≤-trans ; ≤-both)
open import CA33M.Lengths using (isn't-below ; up-from ; up-to)
open import CA33O.Adaptive using (Last)
open import CA34O.Budgeted using (Budget ; budget)
open import CA36O.Language as Before using (Input ; the-commands ; the-rows ; the-refusals ; the-work ; the-refused ; Var ; x ; y ; Atom ; num ; inp ; var ; Op ; plus ; minus ;
                                            Statement ; _≔_[_]_ ; give ; when_<_then_else_ ; while_<_do′_ ; Program ; Inputs ; inputs ; Vars ; vars ; value ; calculate ; assign ; choose ; refused-length)
open import CA37O.Bounded

private variable
  L : Set

------------------------------------------------------------------------
-- The same as before, or too large

Agrees : Outcome L → Before.Called → Set
Agrees (decided n t _) (Before.decided n′ t′ _) = (n ≡ n′) × (t ≡ t′)
Agrees (undecided _)   (Before.undecided _)     = ⊤
Agrees (too-large _ _) _                        = ⊤
Agrees _               _                        = ⊥

private
  -- To work something out before doesn't change what comes.
  through : {A : Set} (P : A → Set) (b : Bool) {a : A} → P a → P (after b a)
  through P true  p = p
  through P false p = p

module _ (note : Operation → L → L) (look : Vars → L → Bool) (M : Nat) (i : Inputs) where

  open Run note look M i

  -- If it is a number, it is that one.
  Is : (Bool × Nat) × L → Nat → Set
  Is ((true  , m) , _) n = m ≡ n
  Is ((false , _) , _) n = ⊤

  private
    read-is : (v : Vars) (a : Atom) (l : L) → Is (read v a l) (value i v a)
    read-is v (var r) l = refl
    read-is v (num n) l with M < n
    ... | true  = tt
    ... | false = refl
    read-is v (inp a) l with M < value i v (inp a)
    ... | true  = tt
    ... | false = refl

    result-is : (o : Op) (m n : Nat) (l : L) → Is (result o m n l) (calculate o m n)
    result-is minus m n l = refl
    result-is plus  m n l with (M - m) < n
    ... | true  = tt
    ... | false = refl

  agree-in : (s : Nat) (l : L) (c : Nat) (k : List Program) (v : Vars) → Agrees (exec s l k v) (Before.exec i s c k v)
  private
    first′  : (s : Nat) (o : Op) (r : Var) (a b : Atom) (c : Nat) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → Is z (value i v a)
            → Agrees (first s o r b k v z) (Before.exec i s c k (assign r (calculate o (value i v a) (value i v b)) v))
    second′ : (s : Nat) (o : Op) (r : Var) (m : Nat) (b : Atom) (c : Nat) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → Is z (value i v b)
            → Agrees (second s o r m k v z) (Before.exec i s c k (assign r (calculate o m (value i v b)) v))
    put′    : (s : Nat) (r : Var) (n c : Nat) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → Is z n → Agrees (put s r k v z) (Before.exec i s c k (assign r n v))
    given′  : (s : Nat) (n c : Nat) (z : (Bool × Nat) × L) → Is z n → Agrees (granted s z) (Before.decided n s c)
    test′   : (s : Nat) (a b : Atom) (c : Nat) (yes no : List Program) (v : Vars) (z : (Bool × Nat) × L) → Is z (value i v a)
            → Agrees (test s b yes no v z) (Before.exec i s c (choose (value i v a < value i v b) yes no) v)
    tested′ : (s : Nat) (m : Nat) (b : Atom) (c : Nat) (yes no : List Program) (v : Vars) (z : (Bool × Nat) × L) → Is z (value i v b)
            → Agrees (tested s m yes no v z) (Before.exec i s c (choose (m < value i v b) yes no) v)
    -- CA36O chooses the block, and here it is all that is still to be done.
    on-top  : (s c : Nat) (d : Bool) (q r : Program) (k : List Program) (v : Vars) (a : Outcome L) → Agrees a (Before.exec i s c (choose d (q ∷ k) (r ∷ k)) v) → Agrees a (Before.exec i s c (choose d q r ∷ k) v)
  agree-in s       l c []                                   v = refl , refl
  agree-in zero    l c (_ ∷ _)                              v = tt
  agree-in (suc s) l c ([] ∷ k)                             v = agree-in s l c k v
  agree-in (suc s) l c ((r ≔ a [ o ] b ∷ p) ∷ k)            v = first′ s o r a b c (p ∷ k) v (read v a l) (read-is v a l)
  agree-in (suc s) l c ((give a ∷ _) ∷ _)                   v = given′ s (value i v a) c (read v a l) (read-is v a l)
  agree-in (suc s) l c ((when a < b then q else r ∷ p) ∷ k) v = on-top s (suc c) (value i v a < value i v b) q r (p ∷ k) v _
    (test′ s a b (suc c) (q ∷ p ∷ k) (r ∷ p ∷ k) v (read v a l) (read-is v a l))
  agree-in (suc s) l c ((while a < b do′ q ∷ p) ∷ k)        v = test′ s a b (suc c) (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k) v (read v a l) (read-is v a l)
  first′ s o r a b c k v ((false , _) , l) e    = tt
  first′ s o r a b c k v ((true  , m) , l) refl = second′ s o r (value i v a) b c k v (read v b l) (read-is v b l)
  second′ s o r m b c k v ((false , _) , l) e    = tt
  second′ s o r m b c k v ((true  , n) , l) refl = put′ s r (calculate o m n) c k v (result o m n l) (result-is o m n l)
  put′ s r n c k v ((false , _) , l) e    = tt
  put′ s r n c k v ((true  , n) , l) refl = agree-in s l c k (assign r n v)
  given′ s n c ((false , _) , l) e = tt
  given′ s n c ((true  , _) , l) e = e , refl
  test′ s a b c yes no v ((false , _) , l) e    = tt
  test′ s a b c yes no v ((true  , m) , l) refl = tested′ s (value i v a) b c yes no v (read v b l) (read-is v b l)
  tested′ s m b c yes no v ((false , _) , l) e    = tt
  tested′ s m b c yes no v ((true  , n) , l) refl = through (λ a → Agrees a (Before.exec i s c (choose (m < n) yes no) v)) (look v l) (agree-in s (note (compare m n) l) c (choose (m < n) yes no) v)
  on-top s c true  q r k v a e = e
  on-top s c false q r k v a e = e

  -- Steps
  Left : Nat → Outcome L → Set
  Left s (decided _ t _) = t ≤ s
  Left s (undecided _)   = ⊤
  Left s (too-large t _) = t ≤ s

  private
    one-more : (s : Nat) (a : Outcome L) → Left s a → Left (suc s) a
    one-more s (decided _ t _) p = ≤-trans t s (suc s) p (up-from 1 s)
    one-more s (undecided _)   p = tt
    one-more s (too-large t _) p = ≤-trans t s (suc s) p (up-from 1 s)

  left-in : (s : Nat) (l : L) (k : List Program) (v : Vars) → Left s (exec s l k v)
  private
    first″  : (s : Nat) (o : Op) (r : Var) (b : Atom) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → Left s (first s o r b k v z)
    second″ : (s : Nat) (o : Op) (r : Var) (m : Nat) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → Left s (second s o r m k v z)
    put″    : (s : Nat) (r : Var) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → Left s (put s r k v z)
    given″  : (s : Nat) (z : (Bool × Nat) × L) → Left s (granted s z)
    test″   : (s : Nat) (b : Atom) (yes no : List Program) (v : Vars) (z : (Bool × Nat) × L) → Left s (test s b yes no v z)
    tested″ : (s : Nat) (m : Nat) (yes no : List Program) (v : Vars) (z : (Bool × Nat) × L) → Left s (tested s m yes no v z)
  left-in s       l []                                   v = ≤-refl s
  left-in zero    l (_ ∷ _)                              v = tt
  left-in (suc s) l ([] ∷ k)                             v = one-more s (exec s l k v) (left-in s l k v)
  left-in (suc s) l ((r ≔ a [ o ] b ∷ p) ∷ k)            v = one-more s (first s o r b (p ∷ k) v (read v a l)) (first″ s o r b (p ∷ k) v (read v a l))
  left-in (suc s) l ((give a ∷ _) ∷ _)                   v = one-more s (granted s (read v a l)) (given″ s (read v a l))
  left-in (suc s) l ((when a < b then q else r ∷ p) ∷ k) v = one-more s (test s b (q ∷ p ∷ k) (r ∷ p ∷ k) v (read v a l)) (test″ s b (q ∷ p ∷ k) (r ∷ p ∷ k) v (read v a l))
  left-in (suc s) l ((while a < b do′ q ∷ p) ∷ k)        v = one-more s (test s b (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k) v (read v a l)) (test″ s b (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k) v (read v a l))
  first″ s o r b k v ((false , _) , l) = ≤-refl s
  first″ s o r b k v ((true  , m) , l) = second″ s o r m k v (read v b l)
  second″ s o r m k v ((false , _) , l) = ≤-refl s
  second″ s o r m k v ((true  , n) , l) = put″ s r k v (result o m n l)
  put″ s r k v ((false , _) , l) = ≤-refl s
  put″ s r k v ((true  , n) , l) = left-in s l k (assign r n v)
  given″ s ((false , _) , l) = ≤-refl s
  given″ s ((true  , _) , l) = ≤-refl s
  test″ s b yes no v ((false , _) , l) = ≤-refl s
  test″ s b yes no v ((true  , m) , l) = tested″ s m yes no v (read v b l)
  tested″ s m yes no v ((false , _) , l) = ≤-refl s
  tested″ s m yes no v ((true  , n) , l) = through (Left s) (look v l) (left-in s (note (compare m n) l) (choose (m < n) yes no) v)

agrees : (M : Nat) (p : Program) (b : Budget) (w : Nat) (last : Last) (s : Nat) → Agrees (call M p b w last s) (Before.call p b w last s)
agrees M p b w last s = agree-in counted all-known M (inputs b w (refused-length last)) s (worked 0 0) 0 (p ∷ []) (vars 0 0)

left-of : (M : Nat) (p : Program) (b : Budget) (w : Nat) (last : Last) (s : Nat) → Left counted all-known M (inputs b w (refused-length last)) s (call M p b w last s)
left-of M p b w last s = left-in counted all-known M (inputs b w (refused-length last)) s (worked 0 0) (p ∷ []) (vars 0 0)

------------------------------------------------------------------------
-- When no number is too large

Fits : Outcome L → Set
Fits (too-large _ _) = ⊥
Fits _               = ⊤

-- All numerals of a program are at most K.
Numeral : Nat → Atom → Set
Numeral K (num n) = n ≤ K
Numeral K _       = ⊤

Numerals  : Nat → Program → Set
Numerals₁ : Nat → Statement → Set
Numerals K []       = ⊤
Numerals K (c ∷ cs) = Numerals₁ K c × Numerals K cs
Numerals₁ K (_ ≔ a [ _ ] b)              = Numeral K a × Numeral K b
Numerals₁ K (give a)                     = Numeral K a
Numerals₁ K (when a < b then q else r)   = (Numeral K a × Numeral K b) × (Numerals K q × Numerals K r)
Numerals₁ K (while a < b do′ q)          = (Numeral K a × Numeral K b) × Numerals K q

All-numerals : Nat → List Program → Set
All-numerals K []       = ⊤
All-numerals K (p ∷ k) = Numerals K p × All-numerals K k

Inputs-low : Nat → Inputs → Set
Inputs-low K (inputs (budget k R F) w r) = ((k ≤ K) × ((R ≤ K) × (F ≤ K))) × ((w ≤ K) × (r ≤ K))

-- s times twice
doubled : Nat → Nat → Nat
doubled zero    V = V
doubled (suc s) V = doubled s (V + V)

grows : (s V : Nat) → V ≤ doubled s V
grows zero    V = ≤-refl V
grows (suc s) V = ≤-trans V (V + V) (doubled s (V + V)) (up-to V V) (grows s (V + V))

more-doubled : (s t V : Nat) → s ≤ t → doubled s V ≤ doubled t V
more-doubled zero    t       V p = grows t V
more-doubled (suc s) (suc t) V p = more-doubled s t (V + V) p

private
  not-below : (a b : Nat) → b ≤ a → (a < b) ≡ false
  not-below a       zero    p = refl
  not-below (suc a) (suc b) p = not-below a b p

  room-for : (M m n : Nat) → m + n ≤ M → n ≤ M - m
  room-for M       zero    n p = p
  room-for (suc M) (suc m) n p = room-for M m n p

  minus-low : (m n : Nat) → m - n ≤ m
  minus-low m       zero    = ≤-refl m
  minus-low zero    (suc n) = tt
  minus-low (suc m) (suc n) = ≤-trans (m - n) m (suc m) (minus-low m n) (up-from 1 m)


module _ (note : Operation → L → L) (look : Vars → L → Bool) (M : Nat) (i : Inputs) (K : Nat) (low : Inputs-low K i) where

  open Run note look M i

  private
    -- Both variables, and K, are at most V.
    Under : Nat → Vars → Set
    Under V (vars m n) = (m ≤ V) × (n ≤ V)

    assigned : (V : Nat) (r : Var) (n : Nat) (v : Vars) → n ≤ V → Under V v → Under V (assign r n v)
    assigned V x n (vars _ _) p (_ , q) = p , q
    assigned V y n (vars _ _) p (q , _) = q , p

    wider : (V : Nat) (v : Vars) → Under V v → Under (V + V) v
    wider V (vars m n) (p , q) = ≤-trans m V (V + V) p (up-to V V) , ≤-trans n V (V + V) q (up-to V V)

    input : (a : Input) (v : Vars) → value i v (inp a) ≤ K
    input the-commands v = fst (fst low)
    input the-rows     v = fst (snd (fst low))
    input the-refusals v = snd (snd (fst low))
    input the-work     v = fst (snd low)
    input the-refused  v = snd (snd low)

    -- A number, and at most V
    Good : Nat → (Bool × Nat) × L → Set
    Good V ((true  , m) , _) = m ≤ V
    Good V ((false , _) , _) = ⊥

    read-good : (V : Nat) (v : Vars) (a : Atom) (l : L) → K ≤ V → V ≤ M → Under V v → Numeral K a → Good V (read v a l)
    read-good V (vars _ _) (var x) l p q (u , _) n = u
    read-good V (vars _ _) (var y) l p q (_ , u) n = u
    read-good V v (num m) l p q u n with M < m | not-below M m (≤-trans m K M n (≤-trans K V M p q))
    ... | false | _ = ≤-trans m K V n p
    ... | true  | ()
    read-good V v (inp a) l p q u n with M < value i v (inp a) | not-below M (value i v (inp a)) (≤-trans (value i v (inp a)) K M (input a v) (≤-trans K V M p q))
    ... | false | _ = ≤-trans (value i v (inp a)) K V (input a v) p
    ... | true  | ()

    result-good : (V : Nat) (o : Op) (m n : Nat) (l : L) → V + V ≤ M → m ≤ V → n ≤ V → Good (V + V) (result o m n l)
    result-good V minus m n l q a b = ≤-trans (m - n) m (V + V) (minus-low m n) (≤-trans m V (V + V) a (up-to V V))
    result-good V plus  m n l q a b with (M - m) < n | not-below (M - m) n (room-for M m n (≤-trans (m + n) (V + V) M (≤-both m V n V a b) q))
    ... | false | _ = ≤-both m V n V a b
    ... | true  | ()

  never-in : (s V : Nat) (l : L) (k : List Program) (v : Vars) → K ≤ V → doubled s V ≤ M → Under V v → All-numerals K k → Fits (exec s l k v)
  private
    first′  : (s V : Nat) (o : Op) (r : Var) (b : Atom) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → K ≤ V → doubled s (V + V) ≤ M → Under V v → Numeral K b → All-numerals K k → Good V z → Fits (first s o r b k v z)
    second′ : (s V : Nat) (o : Op) (r : Var) (m : Nat) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → K ≤ V → doubled s (V + V) ≤ M → Under V v → m ≤ V → All-numerals K k → Good V z → Fits (second s o r m k v z)
    put′    : (s V : Nat) (r : Var) (k : List Program) (v : Vars) (z : (Bool × Nat) × L) → K ≤ V → doubled s (V + V) ≤ M → Under V v → All-numerals K k → Good (V + V) z → Fits (put s r k v z)
    given′  : (s V : Nat) (z : (Bool × Nat) × L) → Good V z → Fits (granted s z)
    test′   : (s V : Nat) (b : Atom) (yes no : List Program) (v : Vars) (z : (Bool × Nat) × L) → K ≤ V → doubled s (V + V) ≤ M → Under V v → Numeral K b → All-numerals K yes → All-numerals K no → Good V z → Fits (test s b yes no v z)
    tested′ : (s V : Nat) (m : Nat) (yes no : List Program) (v : Vars) (z : (Bool × Nat) × L) → K ≤ V → doubled s (V + V) ≤ M → Under V v → All-numerals K yes → All-numerals K no → Good V z → Fits (tested s m yes no v z)
    chosen  : (d : Bool) (yes no : List Program) → All-numerals K yes → All-numerals K no → All-numerals K (choose d yes no)
    chosen true  yes no a b = a
    chosen false yes no a b = b
    twice : (s V : Nat) → K ≤ V → K ≤ V + V
    twice s V p = ≤-trans K V (V + V) p (up-to V V)
    under-M : (s V : Nat) → doubled s (V + V) ≤ M → V ≤ M
    under-M s V q = ≤-trans V (doubled (suc s) V) M (grows (suc s) V) q
  never-in s       V l []                                   v p q u n = tt
  never-in zero    V l (_ ∷ _)                              v p q u n = tt
  never-in (suc s) V l ([] ∷ k)                             v p q u (_ , n) = never-in s (V + V) l k v (twice s V p) q (wider V v u) n
  never-in (suc s) V l ((r ≔ a [ o ] b ∷ t) ∷ k)            v p q u (((na , nb) , nt) , n) = first′ s V o r b (t ∷ k) v (read v a l) p q u nb (nt , n) (read-good V v a l p (under-M s V q) u na)
  never-in (suc s) V l ((give a ∷ _) ∷ _)                   v p q u ((na , _) , n) = given′ s V (read v a l) (read-good V v a l p (under-M s V q) u na)
  never-in (suc s) V l ((when a < b then c else d ∷ t) ∷ k) v p q u ((((na , nb) , (nc , nd)) , nt) , n) =
    test′ s V b (c ∷ t ∷ k) (d ∷ t ∷ k) v (read v a l) p q u nb (nc , (nt , n)) (nd , (nt , n)) (read-good V v a l p (under-M s V q) u na)
  never-in (suc s) V l ((while a < b do′ c ∷ t) ∷ k)        v p q u ((all@((na , nb) , nc) , nt) , n) =
    test′ s V b (c ∷ (while a < b do′ c ∷ t) ∷ k) (t ∷ k) v (read v a l) p q u nb (nc , ((all , nt) , n)) (nt , n) (read-good V v a l p (under-M s V q) u na)
  first′ s V o r b k v ((true  , m) , l) p q u nb n g = second′ s V o r m k v (read v b l) p q u g n (read-good V v b l p (under-M s V q) u nb)
  first′ s V o r b k v ((false , _) , l) p q u nb n ()
  second′ s V o r m k v ((true  , c) , l) p q u a n g = put′ s V r k v (result o m c l) p q u n (result-good V o m c l (≤-trans (V + V) (doubled s (V + V)) M (grows s (V + V)) q) a g)
  second′ s V o r m k v ((false , _) , l) p q u a n ()
  put′ s V r k v ((true  , c) , l) p q u n g = never-in s (V + V) l k (assign r c v) (twice s V p) q (assigned (V + V) r c v g (wider V v u)) n
  put′ s V r k v ((false , _) , l) p q u n ()
  given′ s V ((true  , c) , l) g = tt
  given′ s V ((false , _) , l) ()
  test′ s V b yes no v ((true  , m) , l) p q u nb a d g = tested′ s V m yes no v (read v b l) p q u a d (read-good V v b l p (under-M s V q) u nb)
  test′ s V b yes no v ((false , _) , l) p q u nb a d ()
  tested′ s V m yes no v ((true  , c) , l) p q u a d g = through Fits (look v l) (never-in s (V + V) (note (compare m c) l) (choose (m < c) yes no) v (twice s V p) q (wider V v u) (chosen (m < c) yes no a d))
  tested′ s V m yes no v ((false , _) , l) p q u a d ()

never : (M K : Nat) (p : Program) (b : Budget) (w : Nat) (last : Last) (s : Nat) → Inputs-low K (inputs b w (refused-length last)) → Numerals K p → doubled s K ≤ M → Fits (call M p b w last s)
never M K p b w last s low n q = never-in counted all-known M (inputs b w (refused-length last)) K low s K (worked 0 0) (p ∷ []) (vars 0 0) (≤-refl K) q (tt , tt) (n , tt)

------------------------------------------------------------------------
-- A larger limit

module _ (note : Operation → L → L) (look : Vars → L → Bool) (M M′ : Nat) (more : M ≤ M′) (i : Inputs) where

  private
    module A = Run note look M i
    module B = Run note look M′ i

    -- If the first is a number, the second is the same one.
    Also : (Bool × Nat) × L → (Bool × Nat) × L → Set
    Also ((true  , m) , _) ((c , n) , _) = (c ≡ true) × (m ≡ n)
    Also ((false , _) , _) _             = ⊤

    also-read : (v : Vars) (a : Atom) (l l′ : L) → Also (A.read v a l) (B.read v a l′)
    also-read v (var r) l l′ = refl , refl
    also-read v (num n) l l′ with M < n in e
    ... | true  = tt
    ... | false with M′ < n | not-below M′ n (≤-trans n M M′ (isn't-below M n e) more)
    ...   | false | _ = refl , refl
    ...   | true  | ()
    also-read v (inp a) l l′ with M < value i v (inp a) in e
    ... | true  = tt
    ... | false with M′ < value i v (inp a) | not-below M′ (value i v (inp a)) (≤-trans (value i v (inp a)) M M′ (isn't-below M (value i v (inp a)) e) more)
    ...   | false | _ = refl , refl
    ...   | true  | ()

    minus-more : (m : Nat) (M M′ : Nat) → M ≤ M′ → M - m ≤ M′ - m
    minus-more zero    M       M′       p = p
    minus-more (suc m) zero    M′       p = tt
    minus-more (suc m) (suc M) (suc M′) p = minus-more m M M′ p

    also-result : (o : Op) (m n : Nat) (l l′ : L) → Also (A.result o m n l) (B.result o m n l′)
    also-result minus m n l l′ = refl , refl
    also-result plus  m n l l′ with (M - m) < n in e
    ... | true  = tt
    ... | false with (M′ - m) < n | not-below (M′ - m) n (≤-trans n (M - m) (M′ - m) (isn't-below (M - m) n e) (minus-more m M M′ more))
    ...   | false | _ = refl , refl
    ...   | true  | ()

  private
    back : (b : Bool) {a : Outcome L} → Fits (after b a) → Fits a
    back true  f = f
    back false f = f

  larger-in : (s : Nat) (l l′ : L) (k : List Program) (v : Vars) → Fits (A.exec s l k v) → Fits (B.exec s l′ k v)
  private
    first′  : (s : Nat) (o : Op) (r : Var) (b : Atom) (k : List Program) (v : Vars) (a a′ : (Bool × Nat) × L) → Also a a′ → Fits (A.first s o r b k v a) → Fits (B.first s o r b k v a′)
    second′ : (s : Nat) (o : Op) (r : Var) (m : Nat) (k : List Program) (v : Vars) (a a′ : (Bool × Nat) × L) → Also a a′ → Fits (A.second s o r m k v a) → Fits (B.second s o r m k v a′)
    put′    : (s : Nat) (r : Var) (k : List Program) (v : Vars) (a a′ : (Bool × Nat) × L) → Also a a′ → Fits (A.put s r k v a) → Fits (B.put s r k v a′)
    given′  : (s : Nat) (a a′ : (Bool × Nat) × L) → Also a a′ → Fits (A.granted s a) → Fits (B.granted s a′)
    test′   : (s : Nat) (b : Atom) (yes no : List Program) (v : Vars) (a a′ : (Bool × Nat) × L) → Also a a′ → Fits (A.test s b yes no v a) → Fits (B.test s b yes no v a′)
    tested′ : (s : Nat) (m : Nat) (yes no : List Program) (v : Vars) (a a′ : (Bool × Nat) × L) → Also a a′ → Fits (A.tested s m yes no v a) → Fits (B.tested s m yes no v a′)
  larger-in s       l l′ []                                   v f = tt
  larger-in zero    l l′ (_ ∷ _)                              v f = tt
  larger-in (suc s) l l′ ([] ∷ k)                             v f = larger-in s l l′ k v f
  larger-in (suc s) l l′ ((r ≔ a [ o ] b ∷ p) ∷ k)            v f = first′ s o r b (p ∷ k) v (A.read v a l) (B.read v a l′) (also-read v a l l′) f
  larger-in (suc s) l l′ ((give a ∷ _) ∷ _)                   v f = given′ s (A.read v a l) (B.read v a l′) (also-read v a l l′) f
  larger-in (suc s) l l′ ((when a < b then q else r ∷ p) ∷ k) v f = test′ s b (q ∷ p ∷ k) (r ∷ p ∷ k) v (A.read v a l) (B.read v a l′) (also-read v a l l′) f
  larger-in (suc s) l l′ ((while a < b do′ q ∷ p) ∷ k)        v f = test′ s b (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k) v (A.read v a l) (B.read v a l′) (also-read v a l l′) f
  first′ s o r b k v ((false , _) , l) a′ e ()
  first′ s o r b k v ((true  , m) , l) ((.true , .m) , l′) (refl , refl) f = second′ s o r m k v (A.read v b l) (B.read v b l′) (also-read v b l l′) f
  second′ s o r m k v ((false , _) , l) a′ e ()
  second′ s o r m k v ((true  , n) , l) ((.true , .n) , l′) (refl , refl) f = put′ s r k v (A.result o m n l) (B.result o m n l′) (also-result o m n l l′) f
  put′ s r k v ((false , _) , l) a′ e ()
  put′ s r k v ((true  , n) , l) ((.true , .n) , l′) (refl , refl) f = larger-in s l l′ k (assign r n v) f
  given′ s ((false , _) , l) a′ e ()
  given′ s ((true  , n) , l) ((.true , .n) , l′) (refl , refl) f = tt
  test′ s b yes no v ((false , _) , l) a′ e ()
  test′ s b yes no v ((true  , m) , l) ((.true , .m) , l′) (refl , refl) f = tested′ s m yes no v (A.read v b l) (B.read v b l′) (also-read v b l l′) f
  tested′ s m yes no v ((false , _) , l) a′ e ()
  tested′ s m yes no v ((true  , n) , l) ((.true , .n) , l′) (refl , refl) f = through Fits (look v l′) (larger-in s (note (compare m n) l) (note (compare m n) l′) (choose (m < n) yes no) v (back (look v l) f))

larger-limit : (M M′ : Nat) → M ≤ M′ → (p : Program) (b : Budget) (w : Nat) (last : Last) (s : Nat) → Fits (call M p b w last s) → Fits (call M′ p b w last s)
larger-limit M M′ q p b w last s = larger-in counted all-known M M′ q (inputs b w (refused-length last)) s (worked 0 0) (worked 0 0) (p ∷ []) (vars 0 0)
