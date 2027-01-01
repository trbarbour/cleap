{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37O, the theorems about the whole reader, for every program, every limit, and whoever answers.
--
--   `goes-on`     what the reader does is what CA36O's does, step by step, up to the call in which a number is too
--                 large. From there that one can go on, and the whole is what it does in one go;
--   `prefix`      so the rows are the first ones of those that it gives;
--   `first-rows`  and they are the first answers, as many as were granted;
--   `never`       if all limits and numerals are at most K and there are S steps, a largest number of 2^S x K is
--                 never too small;
--   `as-before`   and then it is CA36O's reader from beginning to end, also if the steps run out;
--   `accounts`    the steps of all calls and those that are left are the allowance, and there are at most five
--                 operations on numbers for each step.
module CA37O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Outcome ; _≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA13D.Draws using (request)
open import CA19J.Runs using (≤-trans ; ≤-both)
open import CA21D.Checking using (smaller)
open import CA29O.Page
open import CA31O.Sequence
open import CA31O.Right
open import CA33M.Lengths using (comm ; minus-is ; minus-least ; up-to ; up-from ; off-left ; is-below)
open import CA33O.Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer)
open import CA34O.Budgeted using (budget)
open import CA35O.Meter
open import CA35O.Metered as Metered using (Policy)
import CA35O.Right as Metered-right
open import CA36O.Language as Language using (Program ; inputs ; refused-length ; vars)
import CA36O.Stepped as Before
import CA36O.Right as Before-right
open import CA36O.Steps using (limited)
open import CA37O.Bounded hiding (Outcome)
open import CA37O.Costs using (five ; few-in ; log-of ; steps-left)
open import CA37O.Against
open import CA37O.Reader

------------------------------------------------------------------------
-- As CA36O's reader

module _ (M : Nat) (program : Program) (answer : Answerer) where

  goes-on : (k R F W S : Nat) (l : Last) (s : So-far) → resumed program answer (run M program answer k R F W S l s) ≡ plain (Before.run program answer k R F W S l s)
  goes-on k R F W S l s@(so-far _ _ false _) = refl
  goes-on k R F W S l s@(so-far _ _ true  _) =
    by (call M program (budget k R F) W l S) (Language.call program (budget k R F) W l S) refl (agrees M program (budget k R F) W l S) (left-of M program (budget k R F) W l S)
    where
    granted : (n d : Nat) (c : Worked) (t k R F W T : Nat)
            → resumed program answer (run-by M program answer n (took t c) k R F W T l s) ≡ plain (Before.run-by program answer n (Before.took t d) k R F W T l s)
    granted zero    d c t k       R       F       W       T = refl
    granted (suc n) d c t zero    R       F       W       T = refl
    granted (suc n) d c t (suc k) R       zero    W       T = refl
    granted (suc n) d c t (suc k) zero    (suc F) W       T = refl
    granted (suc n) d c t (suc k) (suc R) (suc F) zero    T = refl
    granted (suc n) d c t (suc k) (suc R) (suc F) (suc v) T = with-page (metered (suc v) (next-question s (suc n′)) h)
      where
      n′ = smaller n R
      h  = answer k (next-question s (suc n′))
      with-page : (a : Checked) → resumed program answer (checked M program answer a n′ (took t c) k R F (suc v) T l s h) ≡ plain (Before.checked program answer a n′ (Before.took t d) k R F (suc v) T l s h)
      with-page ran-out               = refl
      with-page (finished (just r) V) = cong (r Before.to suc n′ looks (suc v - V) after Before.took t 0 again_) (goes-on k (suc R) F V T (refused r (suc n′) (page-in-last l)) s)
      with-page (finished nothing V)  = cong (rows-of h Before.for suc n′ after Before.took t 0 then_) (goes-on k (R - n′) (suc F) (suc v) T (passed h) (further s (suc n′) h))
    by : (a : Called) (b : Language.Called) → Language.call program (budget k R F) W l S ≡ b → Agrees a b → Left counted all-known M (inputs (budget k R F) W (refused-length l)) S a
       → resumed program answer (run-with M program answer a k R F W S l s) ≡ plain (Before.run-with program answer b k R F W S l s)
    by (decided n T c)  (Language.decided .n .T d) j (refl , refl) q = granted n d c (S - T) k R F W T
    by (undecided c)    (Language.undecided d)     j a             q = refl
    by (too-large T c)  b                          j a             q =
      trans (cong (λ z → plain (Before.run program answer k R F W z l s)) (minus-is S T q)) (cong (λ z → plain (Before.run-with program answer z k R F W S l s)) j)
    by (decided _ _ _)  (Language.undecided _)     j ()            q
    by (undecided _)    (Language.decided _ _ _)   j ()            q

  -- If no number was too large, nobody has to go on.
  alone : (x : Taken) → was-too-large x ≡ false → (p : Program) (f : Answerer) → resumed program answer x ≡ resumed p f x
  alone (vs for n after took t _ then x)         e p f = cong (vs Before.for n after Before.took t 0 then_) (alone x e p f)
  alone (r to n looks c after took t _ again x)  e p f = cong (r Before.to n looks c after Before.took t 0 again_) (alone x e p f)
  alone (stops _ _ _ _ _ (just _) _)             e p f = refl
  alone (stops _ _ _ _ _ nothing _)              e p f = refl
  alone (undecided-after _ at _ _ _ _)           e p f = refl
  alone (too-large-after _ at _ _ _ _ _)         () p f

------------------------------------------------------------------------
-- What came is a beginning

private
  -- CA35O's transcripts don't have the steps.
  plain-is : (f : Policy) (answer : Answerer) (x : Before.Taken) → Before.resumed f answer (plain x) ≡ Before.resumed f answer x
  plain-is f answer (vs Before.for n after _ then x)                   = cong (vs Metered.for n then_) (plain-is f answer x)
  plain-is f answer (r Before.to n looks c after _ again x)            = cong (r Metered.to n looks c again_) (plain-is f answer x)
  plain-is f answer (Before.stops _ _ _ _ _ _ _)                       = refl
  plain-is f answer (Before.undecided-after _ at _ (budget _ _ _) _ _) = refl

  ++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

module _ (program : Program) (f : Policy) (answer : Answerer) where
  -- In what the reader of CA35O does in the end
  at-first : (x : Taken) → let y = Before.resumed f answer (resumed program answer x) in (given x ≡ Metered.rows-in (pages x) y) × (granted-in x ≡ Metered.granted-in (pages x) y)
  at-first (vs for n after _ then x)         = cong (vs ++_) (fst (at-first x)) , cong (n +_) (snd (at-first x))
  at-first (_ to _ looks _ after _ again x)  = at-first x
  at-first (stops _ _ _ _ _ _ _)             = refl , refl
  at-first (undecided-after _ at _ _ _ _)    = refl , refl
  at-first (too-large-after _ at _ _ _ _ _)  = refl , refl

module _ (M : Nat) (program : Program) (answer : Answerer) where

  prefix : (k R F W S : Nat) (l : Last) (s : So-far) → Σ (List Row) λ later → Before.given (Before.run program answer k R F W S l s) ≡ given (run M program answer k R F W S l s) ++ later
  prefix k R F W S l s = subst (λ y → Σ (List Row) λ later → y ≡ given x ++ later) (trans (cong Before.given (goes-on M program answer k R F W S l s)) (plain-given (Before.run program answer k R F W S l s))) (of x)
    where
    x = run M program answer k R F W S l s
    plain-given : (y : Before.Taken) → Before.given (plain y) ≡ Before.given y
    plain-given (vs Before.for n after _ then y)        = cong (vs ++_) (plain-given y)
    plain-given (_ Before.to _ looks _ after _ again y) = plain-given y
    plain-given (Before.stops _ _ _ _ _ _ _)            = refl
    plain-given (Before.undecided-after _ at _ _ _ _)   = refl
    of : (x : Taken) → Σ (List Row) λ later → Before.given (resumed program answer x) ≡ given x ++ later
    of (vs for n after _ then x)        with of x
    ... | later , e = later , trans (cong (vs ++_) e) (sym (++-assoc vs (given x) later))
    of (_ to _ looks _ after _ again x) = of x
    of (stops _ _ _ _ _ (just _) _)     = [] , refl
    of (stops _ _ _ _ _ nothing _)      = [] , refl
    of (undecided-after _ at _ _ _ _)   = [] , refl
    of y@(too-large-after _ at _ _ _ _ _) = Before.given (resumed program answer y) , refl

  -- As CA35O's reader does with the policy that the program is with S steps
  as-policy : (k R F W S : Nat) (l : Last) (s : So-far) → Before.resumed (limited S program) answer (resumed program answer (run M program answer k R F W S l s)) ≡ Metered.run (limited S program) answer k R F W l s
  as-policy k R F W S l s = trans (cong (Before.resumed f answer) (goes-on M program answer k R F W S l s))
    (trans (plain-is f answer (Before.run program answer k R F W S l s)) (Before-right.goes-on program answer S k R F W S l s (≤-refl S)))
    where f = limited S program

module _ (p t b c fuel : Nat) (o : Outcome Row) (is : o ≡ request (suc p) t b c fuel) (start : Nat) where
  open Sequences p t b c fuel o is start using (said ; rows-to)

  -- After m rows in all. From the start that is with 0.
  first-rows : (M : Nat) (program : Program) (answer : Answerer) (k R F W S m : Nat) (l : Last) → let x = run M program answer k R F W S l (said m) in
               rows-to m ++ given x ≡ rows-to (m + granted-in x)
  first-rows M program answer k R F W S m l = trans (cong (rows-to m ++_) (trans (fst (at-first program f answer x)) (cong (Metered.rows-in (pages x)) same)))
      (trans (Metered-right.Reader.each-prefix p t b c fuel o is start f answer k R F W m l (pages x)) (cong (λ n → rows-to (m + n)) (sym (trans (snd (at-first program f answer x)) (cong (Metered.granted-in (pages x)) same)))))
    where
    f = limited S program
    x = run M program answer k R F W S l (said m)
    same = as-policy M program answer k R F W S l (said m)

------------------------------------------------------------------------
-- A largest number that is enough

private
  smaller-low : (a b : Nat) → smaller a b ≤ b
  smaller-low a b with a < b in e
  ... | true  = ≤-trans a (suc a) b (up-from 1 a) (is-below a b e)
  ... | false = ≤-refl b

  less : (a n : Nat) → a - n ≤ a
  less a n = minus-least a n a (up-to a n)

  left-low : (w : Nat) (q : Question) (h : Page) (r : Maybe Refusal) (V : Nat) → metered w q h ≡ finished r V → V ≤ w
  left-low w q h r V e with Metered-right.by-cost w q h
  ... | inl (u , (i , j)) = subst (_≤ w) (cong rest (trans (sym j) e)) (subst (u ≤_) (sym i) (up-from _ u))
    where
    rest : Checked → Nat
    rest (finished _ n) = n
    rest ran-out        = 0
  ... | inr (_ , j) with trans (sym j) e
  ...   | ()

module _ (M K S₀ : Nat) (enough : doubled S₀ K ≤ M) (program : Program) (numerals : Numerals K program) (answer : Answerer) where

  never-any : (k R F W S : Nat) (l : Last) (s : So-far) → k ≤ K → R ≤ K → F ≤ K → W ≤ K → S ≤ S₀ → refused-length l ≤ K → was-too-large (run M program answer k R F W S l s) ≡ false
  never-any k R F W S l s@(so-far _ _ false _) a b c d e g = refl
  never-any k R F W S l s@(so-far _ _ true  _) a b c d e g =
    by (call M program (budget k R F) W l S) (never M K program (budget k R F) W l S ((a , (b , c)) , (d , g)) numerals (≤-trans (doubled S K) (doubled S₀ K) M (more-doubled S S₀ K e) enough)) (left-of M program (budget k R F) W l S)
    where
    granted : (n : Nat) (u : Took) (k R F W T : Nat) → k ≤ K → R ≤ K → F ≤ K → W ≤ K → T ≤ S₀ → was-too-large (run-by M program answer n u k R F W T l s) ≡ false
    granted zero    u k       R       F       W       T a b c d e = refl
    granted (suc n) u zero    R       F       W       T a b c d e = refl
    granted (suc n) u (suc k) R       zero    W       T a b c d e = refl
    granted (suc n) u (suc k) zero    (suc F) W       T a b c d e = refl
    granted (suc n) u (suc k) (suc R) (suc F) zero    T a b c d e = refl
    granted (suc n) u (suc k) (suc R) (suc F) (suc v) T a b c d e = with-page (metered (suc v) (next-question s (suc n′)) h) refl
      where
      n′ = smaller n R
      h  = answer k (next-question s (suc n′))
      k≤ = ≤-trans k (suc k) K (up-from 1 k) a
      with-page : (z : Checked) → metered (suc v) (next-question s (suc n′)) h ≡ z → was-too-large (checked M program answer z n′ u k R F (suc v) T l s h) ≡ false
      with-page ran-out               i = refl
      with-page (finished (just r) V) i = never-any k (suc R) F V T (refused r (suc n′) (page-in-last l)) s k≤ b (≤-trans F (suc F) K (up-from 1 F) c)
        (≤-trans V (suc v) K (left-low (suc v) (next-question s (suc n′)) h (just r) V i) d) e (≤-trans (suc n′) (suc R) K (smaller-low n R) b)
      with-page (finished nothing V)  i = never-any k (R - n′) (suc F) (suc v) T (passed h) (further s (suc n′) h) k≤ (≤-trans (R - n′) R K (less R n′) (≤-trans R (suc R) K (up-from 1 R) b)) c d e tt
    by : (z : Called) → Fits z → Left counted all-known M (inputs (budget k R F) W (refused-length l)) S z → was-too-large (run-with M program answer z k R F W S l s) ≡ false
    by (decided n T w) f q = granted n (took (S - T) w) k R F W T a b c d (≤-trans T S S₀ q e)
    by (undecided w)   f q = refl
    by (too-large _ _) () q

  -- Then it is the transcript of CA36O, whoever would go on.
  as-before : (k R F W S : Nat) (l : Last) (s : So-far) → k ≤ K → R ≤ K → F ≤ K → W ≤ K → S ≤ S₀ → refused-length l ≤ K
            → (p : Program) (f : Answerer) → resumed p f (run M program answer k R F W S l s) ≡ plain (Before.run program answer k R F W S l s)
  as-before k R F W S l s a b c d e g p f =
    trans (sym (alone M program answer (run M program answer k R F W S l s) (never-any k R F W S l s a b c d e g) p f)) (goes-on M program answer k R F W S l s)

------------------------------------------------------------------------
-- The accounts

private
  five-and : (m n : Nat) → five (m + n) ≡ five m + five n
  five-and zero    n = refl
  five-and (suc m) n = trans (cong (5 +_) (five-and m n)) (sym (+-assoc 5 (five m) (five n)))

  one-each : (o : Operation) (w : Worked) → both (counted o w) ≡ suc (both w)
  one-each (compare _ _)  (worked c a) = refl
  one-each (add _ _)      (worked c a) = more c a
    where
    more : (c a : Nat) → c + suc a ≡ suc (c + a)
    more zero    a = refl
    more (suc c) a = cong suc (more c a)
  one-each (subtract _ _) (worked c a) = one-each (add 0 0) (worked c a)

  middle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  middle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

record Paid-for (S : Nat) (x : Taken) : Set where
  field
    all-paid : steps-in x + steps-left-in x ≡ S
    few-work : work-in x ≤ five (steps-in x)

accounts : (M : Nat) (program : Program) (answer : Answerer) (k R F W S : Nat) (l : Last) (s : So-far) → Paid-for S (run M program answer k R F W S l s)
accounts M program answer = go
  where
  go : (k R F W S : Nat) (l : Last) (s : So-far) → Paid-for S (run M program answer k R F W S l s)
  go k R F W S l s@(so-far _ _ false _) = record { all-paid = refl ; few-work = tt }
  go k R F W S l s@(so-far _ _ true  _) = by (call M program (budget k R F) W l S) (left-of M program (budget k R F) W l S)
    (few-in counted all-known both one-each M (inputs (budget k R F) W (refused-length l)) (five S) S (worked 0 0) (program ∷ []) (vars 0 0) (≤-refl (five S)))
    where
    module _ (T : Nat) (c : Worked) (e : (S - T) + T ≡ S) (q : both c ≤ five (S - T)) where
      u = took (S - T) c
      -- One call more, with these steps
      more : (x y : Taken) → Paid-for T x → steps-in y ≡ (S - T) + steps-in x → steps-left-in y ≡ steps-left-in x → work-in y ≡ both c + work-in x → Paid-for S y
      more x y a i j w = record
        { all-paid = trans (cong (_+ steps-left-in y) i) (trans (cong (((S - T) + steps-in x) +_) j) (trans (+-assoc (S - T) (steps-in x) (steps-left-in x)) (trans (cong ((S - T) +_) all-paid) e)))
        ; few-work = subst (_≤ five (steps-in y)) (sym w) (subst (both c + work-in x ≤_) (sym (trans (cong five i) (five-and (S - T) (steps-in x)))) (≤-both (both c) (five (S - T)) (work-in x) (five (steps-in x)) q few-work)) }
        where open Paid-for a
      granted : (n k R F W : Nat) → Paid-for S (run-by M program answer n u k R F W T l s)
      granted zero    k       R       F       W       = record { all-paid = e ; few-work = q }
      granted (suc n) zero    R       F       W       = record { all-paid = e ; few-work = q }
      granted (suc n) (suc k) R       zero    W       = record { all-paid = e ; few-work = q }
      granted (suc n) (suc k) zero    (suc F) W       = record { all-paid = e ; few-work = q }
      granted (suc n) (suc k) (suc R) (suc F) zero    = record { all-paid = e ; few-work = q }
      granted (suc n) (suc k) (suc R) (suc F) (suc v) = with-page (metered (suc v) (next-question s (suc n′)) h)
        where
        n′ = smaller n R
        h  = answer k (next-question s (suc n′))
        with-page : (z : Checked) → Paid-for S (checked M program answer z n′ u k R F (suc v) T l s h)
        with-page ran-out               = record { all-paid = e ; few-work = q }
        with-page (finished (just r) V) = more (run M program answer k (suc R) F V T (refused r (suc n′) (page-in-last l)) s) _ (go k (suc R) F V T (refused r (suc n′) (page-in-last l)) s) refl refl refl
        with-page (finished nothing V)  = more (run M program answer k (R - n′) (suc F) (suc v) T (passed h) (further s (suc n′) h)) _ (go k (R - n′) (suc F) (suc v) T (passed h) (further s (suc n′) h)) refl refl refl
    -- From the count with the steps that are left
    for-its-own : (T : Nat) (n : Nat) → T ≤ S → n + five T ≤ five S → n ≤ five (S - T)
    for-its-own T n p r = off-left (five T) (subst (_≤ five T + five (S - T)) (comm n (five T)) (subst (n + five T ≤_) (trans (sym (cong five (minus-is S T p))) (trans (five-and (S - T) T) (comm (five (S - T)) (five T)))) r))
    by : (z : Called) → Left counted all-known M (inputs (budget k R F) W (refused-length l)) S z → both (log-of z) + five (steps-left z) ≤ five S → Paid-for S (run-with M program answer z k R F W S l s)
    by (decided n T c) p r = granted T c (minus-is S T p) (for-its-own T (both c) p r) n k R F W
    by (undecided c)   p r = record { all-paid = +-zero S ; few-work = subst (_≤ five S) (+-zero (both c)) r }
    by (too-large T c) p r = record { all-paid = minus-is S T p ; few-work = for-its-own T (both c) p r }
