{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36O, what a program does with its steps, for every program.
--
--   `more-steps`   with more steps it decides the same, and the others are left;
--   `no-more-left` no more steps are left than there were, and each comparison was one of those that are gone;
--   `limited-is`   so a policy of CA35O that runs the program with s steps grants what it grants with any less,
--                  wherever that is enough;
--   `within-any`   if s steps are enough for all inputs, no call ever takes more;
--   `slow-takes`   to count to n takes 3 n + 3 steps and n + 1 comparisons;
--   `for-ever-is`  a loop without an end is undecided with any number of steps;
--   `checkable-is` a program that is CA35O's `affordable` policy, in at most 6 steps.
module CA36O.Steps where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_ ; _*_ ; _<_)
open import CA13D.Arithmetic using (+-zero)
open import CA19J.Runs using (≤-trans ; +-suc)
open import CA21D.Checking using (smaller)
open import CA32M.Steps using (module Numbers)
open Numbers using (up-from)
open import CA33M.Lengths using (comm ; minus-is ; on-left)
open import CA33O.Adaptive using (Last ; passed ; refused)
open import CA34O.Budgeted as Budgeted using (Budget ; budget)
open import CA35O.Metered as Before using (blind ; affordable)
open import CA36O.Language

Decides : Called → Nat → Nat → Nat → Set
Decides a n t c = a ≡ decided n t c

module _ (i : Inputs) where

  more-steps : (e s c : Nat) (k : List Program) (v : Vars) {n t d : Nat} → Decides (exec i s c k v) n t d → Decides (exec i (s + e) c k v) n (t + e) d
  more-steps e s       c []                                   v j = cong (more e) j
    where
    more : Nat → Called → Called
    more e (decided n t d) = decided n (t + e) d
    more e (undecided d)   = undecided d
  more-steps e zero    c (_ ∷ _)                              v ()
  more-steps e (suc s) c ([] ∷ k)                             v j = more-steps e s c k v j
  more-steps e (suc s) c ((r ≔ a [ o ] b ∷ p) ∷ k)            v j = more-steps e s c (p ∷ k) (assign r (calculate o (value i v a) (value i v b)) v) j
  more-steps e (suc s) c ((give a ∷ _) ∷ _)                   v j = cong more j
    where
    more : Called → Called
    more (decided n t d) = decided n (t + e) d
    more (undecided d)   = undecided d
  more-steps e (suc s) c ((when a < b then q else r ∷ p) ∷ k) v j = more-steps e s (suc c) (choose (value i v a < value i v b) q r ∷ p ∷ k) v j
  more-steps e (suc s) c ((while a < b do′ q ∷ p) ∷ k)        v j = more-steps e s (suc c) (choose (value i v a < value i v b) (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k)) v j

  -- The steps that are gone, with those that compare among them
  data Paid (s c : Nat) : Called → Set where
    decides : (n used t d : Nat) → s ≡ used + t → d ≤ c + used → Paid s c (decided n t d)
    stopped : (d : Nat) → d ≤ c + s → Paid s c (undecided d)

  paid : (s c : Nat) (k : List Program) (v : Vars) → Paid s c (exec i s c k v)
  paid s       c []                                   v = decides 0 0 s c refl (subst (c ≤_) (sym (+-zero c)) (≤-refl c))
  paid zero    c (_ ∷ _)                              v = stopped c (subst (c ≤_) (sym (+-zero c)) (≤-refl c))
  paid (suc s) c ([] ∷ k)                             v = plain (paid s c k v)
    where
    plain : {a : Called} → Paid s c a → Paid (suc s) c a
    plain (decides n u t d e p) = decides n (suc u) t d (cong suc e) (≤-trans d (c + u) (c + suc u) p (on-left c {u} {suc u} (up-from 1 u)))
    plain (stopped d p)         = stopped d (≤-trans d (c + s) (c + suc s) p (on-left c {s} {suc s} (up-from 1 s)))
  paid (suc s) c ((r ≔ a [ o ] b ∷ p) ∷ k)            v = plain (paid s c (p ∷ k) (assign r (calculate o (value i v a) (value i v b)) v))
    where
    plain : {a : Called} → Paid s c a → Paid (suc s) c a
    plain (decides n u t d e p) = decides n (suc u) t d (cong suc e) (≤-trans d (c + u) (c + suc u) p (on-left c {u} {suc u} (up-from 1 u)))
    plain (stopped d p)         = stopped d (≤-trans d (c + s) (c + suc s) p (on-left c {s} {suc s} (up-from 1 s)))
  paid (suc s) c ((give a ∷ _) ∷ _)                   v = decides (value i v a) 1 s c refl (subst (c ≤_) (sym (trans (+-suc c 0) (cong suc (+-zero c)))) (up-from 1 c))
  paid (suc s) c ((when a < b then q else r ∷ p) ∷ k) v = compared (paid s (suc c) (choose (value i v a < value i v b) q r ∷ p ∷ k) v)
    where
    compared : {a : Called} → Paid s (suc c) a → Paid (suc s) c a
    compared (decides n u t d e p) = decides n (suc u) t d (cong suc e) (subst (d ≤_) (sym (+-suc c u)) p)
    compared (stopped d p)         = stopped d (subst (d ≤_) (sym (+-suc c s)) p)
  paid (suc s) c ((while a < b do′ q ∷ p) ∷ k)        v = compared (paid s (suc c) (choose (value i v a < value i v b) (q ∷ (while a < b do′ q ∷ p) ∷ k) (p ∷ k)) v)
    where
    compared : {a : Called} → Paid s (suc c) a → Paid (suc s) c a
    compared (decides n u t d e p) = decides n (suc u) t d (cong suc e) (subst (d ≤_) (sym (+-suc c u)) p)
    compared (stopped d p)         = stopped d (subst (d ≤_) (sym (+-suc c s)) p)

------------------------------------------------------------------------
-- Calls

call-more : (p : Program) (b : Budget) (w : Nat) (l : Last) (e s : Nat) {n t d : Nat} → Decides (call p b w l s) n t d → Decides (call p b w l (s + e)) n (t + e) d
call-more p b w l e s j = more-steps (inputs b w (refused-length l)) e s 0 (p ∷ []) (vars 0 0) j

call-paid : (p : Program) (b : Budget) (w : Nat) (l : Last) (s : Nat) → Paid (inputs b w (refused-length l)) s 0 (call p b w l s)
call-paid p b w l s = paid (inputs b w (refused-length l)) s 0 (p ∷ []) (vars 0 0)

no-more-left : (p : Program) (b : Budget) (w : Nat) (l : Last) (s : Nat) {n t d : Nat} → Decides (call p b w l s) n t d → (t ≤ s) × (d ≤ s - t)
no-more-left p b w l s j = by (call-paid p b w l s) j
  where
  by : {a : Called} {n t d : Nat} → Paid (inputs b w (refused-length l)) s 0 a → Decides a n t d → (t ≤ s) × (d ≤ s - t)
  by (decides n u t d e q) j = subst (_≤ s) (cong left-of j) (subst (t ≤_) (sym e) (up-from u t)) ,
    subst (λ a → compared-of a ≤ s - left-of a) j (subst (d ≤_) (sym (trans (cong (_- t) e) (back u t))) q)
    where
    left-of compared-of : Called → Nat
    left-of (decided _ t _) = t
    left-of (undecided _)   = 0
    compared-of (decided _ _ d) = d
    compared-of (undecided d)   = d
    back : (u t : Nat) → (u + t) - t ≡ u
    back u       zero    = +-zero u
    back zero    (suc t) = back zero t
    back (suc u) (suc t) = trans (cong (_- t) (+-suc u t)) (back (suc u) t)
  by (stopped d q) ()

compares : Called → Nat
compares (decided _ _ d) = d
compares (undecided d)   = d

all-compared : (p : Program) (b : Budget) (w : Nat) (l : Last) (s : Nat) → compares (call p b w l s) ≤ s
all-compared p b w l s = by (call-paid p b w l s)
  where
  by : {a : Called} → Paid (inputs b w (refused-length l)) s 0 a → compares a ≤ s
  by (decides n u t d e q) = ≤-trans d u s q (subst (u ≤_) (sym (trans e (comm u t))) (up-from t u))
  by (stopped d q)         = q

-- The policy of CA35O that a program is, if each of its calls gets s steps. It grants 0 where they aren't enough.
limited : Nat → Program → Before.Policy
limited s p b w l = grant-of (call p b w l s)

limited-is : (p : Program) (b : Budget) (w : Nat) (l : Last) (s m : Nat) {n t d : Nat} → s ≤ m → Decides (call p b w l s) n t d → limited m p b w l ≡ n
limited-is p b w l s m q j = trans (cong (λ m → grant-of (call p b w l m)) (sym (trans (comm s (m - s)) (minus-is m s q)))) (cong grant-of (call-more p b w l (m - s) s j))

-- So many steps are enough for each call.
Within : Nat → Program → Set
Within s p = (b : Budget) (w : Nat) (l : Last) → is-decided (call p b w l s) ≡ true

within-any : (p : Program) (s : Nat) → Within s p → (b : Budget) (w : Nat) (l : Last) (e : Nat)
           → Σ Nat λ n → Σ Nat λ t → Σ Nat λ d → Decides (call p b w l (s + e)) n (t + e) d
within-any p s a b w l e = by (call p b w l s) refl (a b w l)
  where
  by : (c : Called) → call p b w l s ≡ c → is-decided c ≡ true → Σ Nat λ n → Σ Nat λ t → Σ Nat λ d → Decides (call p b w l (s + e)) n (t + e) d
  by (decided n t d) j _ = n , (t , (d , call-more p b w l e s j))
  by (undecided d)   j ()

------------------------------------------------------------------------
-- The programs

always-within : (g : Nat) → Within 1 (always g)
always-within g b w l = refl

private
  below : (m e : Nat) → (m < (m + suc e)) ≡ true
  below zero    e = refl
  below (suc m) e = below m e

  not-below : (m : Nat) → (m < m) ≡ false
  not-below zero    = refl
  not-below (suc m) = not-below m

-- With one step less it isn't decided.
slow-takes : (n g : Nat) (b : Budget) (w : Nat) (l : Last) (e : Nat) → Decides (call (slow n g) b w l ((3 + n * 3) + e)) g e (suc n)
slow-takes n g b w l e = trans (cong (λ s → exec i s 0 (body ∷ []) (vars 0 0)) (fewer n)) (loop n 0 0 refl)
  where
  i = inputs b w (refused-length l)
  body = (while var x < num n do′ ((x ≔ var x [ plus ] num 1) ∷ [])) ∷ give (num g) ∷ []
  times : Nat → Nat
  times zero    = 2 + e
  times (suc m) = suc (suc (suc (times m)))
  fewer : (n : Nat) → suc (suc (n * 3 + e)) ≡ times n
  fewer zero    = refl
  fewer (suc n) = cong (λ m → suc (suc (suc m))) (fewer n)
  loop : (m j c : Nat) → j + m ≡ n → exec i (times m) c (body ∷ []) (vars j 0) ≡ decided g e (suc (c + m))
  loop zero    j c q = trans (cong (λ d → exec i (suc e) (suc c) (choose d (((x ≔ var x [ plus ] num 1) ∷ []) ∷ body ∷ []) ((give (num g) ∷ []) ∷ [])) (vars j 0)) (trans (cong (_< n) (trans (sym (+-zero j)) q)) (not-below n)))
    (cong (λ c → decided g e (suc c)) (sym (+-zero c)))
  loop (suc m) j c q = trans (cong (λ d → exec i (suc (suc (times m))) (suc c) (choose d (((x ≔ var x [ plus ] num 1) ∷ []) ∷ body ∷ []) ((give (num g) ∷ []) ∷ [])) (vars j 0)) (trans (cong (j <_) (sym q)) (below j m)))
    (trans (cong (λ j → exec i (times m) (suc c) (body ∷ []) (vars j 0)) (trans (+-suc j 0) (cong suc (+-zero j)))) (trans (loop m (suc j) (suc c) (trans (sym (+-suc j m)) q)) (cong (λ c → decided g e (suc c)) (sym (+-suc c m)))))

for-ever-is : (b : Budget) (w : Nat) (l : Last) (s : Nat) → is-decided (call for-ever b w l s) ≡ false
for-ever-is b w l s = go s 0
  where
  go : (s c : Nat) → is-decided (exec (inputs b w (refused-length l)) s c (for-ever ∷ []) (vars 0 0)) ≡ false
  go zero          c = refl
  go (suc zero)    c = refl
  go (suc (suc s)) c = go s (suc c)

-- A refused page was asked for one row at least.
Asked : Last → Set
Asked (passed _)      = ⊤
Asked (refused _ n _) = 1 ≤ n

checkable-is : (k R F w e : Nat) (l : Last) → Asked l → Σ Nat λ d → Decides (call checkable (budget k R F) w l (6 + e)) (affordable (blind Budgeted.all-at-once) (budget k R F) w l) e d
checkable-is k R F w e = by
  where
  end : Program
  end = (when var y < var x then give (var y) ∷ [] else (give (var x) ∷ [])) ∷ []
  Ends : (r m : Nat) → Nat → Set
  Ends r m n = Σ Nat λ d → Decides (exec (inputs (budget k R F) w r) (2 + e) 1 (end ∷ []) (vars (w - 2) m)) n e d
  -- y holds the grant that is wanted, and x what can be checked.
  last : (r m : Nat) → Ends r m (smaller m (w - 2))
  last r m with m < (w - 2)
  ... | true  = 2 , refl
  ... | false = 2 , refl
  by : (l : Last) → Asked l → Σ Nat λ d → Decides (call checkable (budget k R F) w l (6 + e)) (affordable (blind Budgeted.all-at-once) (budget k R F) w l) e d
  by (passed h)            a = subst (λ m → Ends 0 m (smaller R (w - 2))) (sym (+-zero R)) (last 0 R)
  by (refused r zero h)    ()
  by (refused r (suc n) h) a = last (suc n) 1
