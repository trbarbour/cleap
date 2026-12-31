{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36O, the theorems, for every program, every number of steps, whoever answers, and all of CA35O's limits.
--
--   `goes-on`       what the reader does is what CA35O's reader does with the policy that the program is, up to
--                   the call in which the steps run out. From there that reader can go on, and the whole is what
--                   it does in one go;
--   `enough`        with (commands + 1) x s steps, if s are enough for each call, they never run out;
--   `as-before`     and then it is CA35O's reader from beginning to end;
--   `prefix`        with any number of steps the rows are the first ones of those that it gives;
--   `first-rows`    so they are the first answers, as many as were granted;
--   `all-paid`      the steps of all calls and those that are left are the allowance. Nothing comes back;
--   `few-compared`  the comparisons are among them;
--   `calls-are`     there is a call for each command that is used, and at most one besides, at the end.
module CA36O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Outcome ; _≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_ ; _*_)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA13D.Draws using (request)
open import CA19J.Runs using (≤-trans ; ≤-both)
open import CA21D.Checking using (smaller)
open import CA29O.Page
open import CA31O.Sequence
open import CA31O.Right
open import CA32M.Steps using (module Numbers)
open import CA33M.Lengths using (comm ; minus-is ; up-to ; off-left)
open import CA33O.Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer)
open import CA34O.Budgeted using (Budget ; budget)
open import CA35O.Meter
open import CA35O.Metered as Before using (Policy)
import CA35O.Right as Earlier
open import CA36O.Language using (Program ; Called ; decided ; undecided ; call)
open import CA36O.Steps
open import CA36O.Stepped

module _ (program : Program) (answer : Answerer) where

  -- The one who goes on has the policy that the program is with m steps for each call, m no less than there are here.
  goes-on : (m k R F W S : Nat) (l : Last) (s : So-far) → S ≤ m → resumed (limited m program) answer (run program answer k R F W S l s) ≡ Before.run (limited m program) answer k R F W l s
  goes-on m = go
    where
    f = limited m program
    go : (k R F W S : Nat) (l : Last) (s : So-far) → S ≤ m → resumed f answer (run program answer k R F W S l s) ≡ Before.run f answer k R F W l s
    go k R F W S l s@(so-far _ _ false _) p = refl
    go k R F W S l s@(so-far _ _ true  _) p = by (call program (budget k R F) W l S) refl
      where
      granted : (n : Nat) (u : Took) (k R F W T : Nat) → T ≤ m → resumed f answer (run-by program answer n u k R F W T l s) ≡ Before.run-by f answer n k R F W l s
      granted zero    u k       R       F       W       T q = refl
      granted (suc n) u zero    R       F       W       T q = refl
      granted (suc n) u (suc k) R       zero    W       T q = refl
      granted (suc n) u (suc k) zero    (suc F) W       T q = refl
      granted (suc n) u (suc k) (suc R) (suc F) zero    T q = refl
      granted (suc n) u (suc k) (suc R) (suc F) (suc v) T q = with-page (metered (suc v) (next-question s (suc n′)) h)
        where
        n′ = smaller n R
        h  = answer k (next-question s (suc n′))
        with-page : (d : Checked) → resumed f answer (checked program answer d n′ u k R F (suc v) T l s h) ≡ Before.run-with f answer d n′ k R F (suc v) l s h
        with-page ran-out               = refl
        with-page (finished (just r) V) = cong (r Before.to suc n′ looks (suc v - V) again_) (go k (suc R) F V T (refused r (suc n′) (page-in-last l)) s q)
        with-page (finished nothing V)  = cong (rows-of h Before.for suc n′ then_) (go k (R - n′) (suc F) (suc v) T (passed h) (further s (suc n′) h) q)
      by : (c : Called) → call program (budget k R F) W l S ≡ c → resumed f answer (run-with program answer c k R F W S l s) ≡ Before.run-by f answer (f (budget k R F) W l) k R F W l s
      by (undecided d)   j = sym refl
      by (decided n T d) j = trans (granted n (took (S - T) d) k R F W T (≤-trans T S m (fst (no-more-left program (budget k R F) W l S j)) p))
        (cong (λ n → Before.run-by f answer n k R F W l s) (sym (limited-is program (budget k R F) W l S m p j)))

  ----------------------------------------------------------------------
  -- Enough steps

  enough : (c : Nat) → Within c program → (k R F W S : Nat) (l : Last) (s : So-far) → suc k * c ≤ S → is-undecided (run program answer k R F W S l s) ≡ false
  enough c a = go
    where
    go : (k R F W S : Nat) (l : Last) (s : So-far) → suc k * c ≤ S → is-undecided (run program answer k R F W S l s) ≡ false
    go k R F W S l s@(so-far _ _ false _) p = refl
    go k R F W S l s@(so-far _ _ true  _) p = by (within-any program c a (budget k R F) W l (S - c))
      where
      split : c + (S - c) ≡ S
      split = trans (comm c (S - c)) (minus-is S c (≤-trans c (c + k * c) S (up-to c (k * c)) p))
      rest : k * c ≤ S - c
      rest = off-left c (subst (c + k * c ≤_) (sym split) p)
      granted : (n : Nat) (u : Took) (k R F W T : Nat) → k * c ≤ T → is-undecided (run-by program answer n u k R F W T l s) ≡ false
      granted zero    u k       R       F       W       T q = refl
      granted (suc n) u zero    R       F       W       T q = refl
      granted (suc n) u (suc k) R       zero    W       T q = refl
      granted (suc n) u (suc k) zero    (suc F) W       T q = refl
      granted (suc n) u (suc k) (suc R) (suc F) zero    T q = refl
      granted (suc n) u (suc k) (suc R) (suc F) (suc v) T q = with-page (metered (suc v) (next-question s (suc n′)) h)
        where
        n′ = smaller n R
        h  = answer k (next-question s (suc n′))
        with-page : (d : Checked) → is-undecided (checked program answer d n′ u k R F (suc v) T l s h) ≡ false
        with-page ran-out               = refl
        with-page (finished (just r) V) = go k (suc R) F V T (refused r (suc n′) (page-in-last l)) s q
        with-page (finished nothing V)  = go k (R - n′) (suc F) (suc v) T (passed h) (further s (suc n′) h) q
      by : (Σ Nat λ n → Σ Nat λ t → Σ Nat λ d → Decides (call program (budget k R F) W l (c + (S - c))) n (t + (S - c)) d)
         → is-undecided (run-with program answer (call program (budget k R F) W l S) k R F W S l s) ≡ false
      by (n , (t , (d , j))) = subst (λ a → is-undecided (run-with program answer a k R F W S l s) ≡ false) (sym (trans (cong (call program (budget k R F) W l) (sym split)) j))
        (granted n (took (S - (t + (S - c))) d) k R F W (t + (S - c)) (≤-trans (k * c) (S - c) (t + (S - c)) rest (Numbers.up-from t (S - c))))

-- A transcript that isn't undecided is one of CA35O's by itself, whatever policy would go on.
decided-alone : (f g : Policy) (answer : Answerer) (x : Taken) → is-undecided x ≡ false → resumed f answer x ≡ resumed g answer x
decided-alone f g answer (vs for n after _ then x)        e = cong (vs Before.for n then_) (decided-alone f g answer x e)
decided-alone f g answer (r to n looks c after _ again x) e = cong (r Before.to n looks c again_) (decided-alone f g answer x e)
decided-alone f g answer (stops _ _ _ _ _ _ _)            e = refl
decided-alone f g answer (undecided-after _ at _ _ _ _)   ()

as-before : (program : Program) (answer : Answerer) (c : Nat) → Within c program → (k R F W S : Nat) (l : Last) (s : So-far) → suc k * c ≤ S
          → let x = run program answer k R F W S l s in (is-undecided x ≡ false) × ((f : Policy) → resumed f answer x ≡ Before.run (limited S program) answer k R F W l s)
as-before program answer c a k R F W S l s p = e , λ f → trans (decided-alone f (limited S program) answer (run program answer k R F W S l s) e) (goes-on program answer S k R F W S l s (≤-refl S))
  where e = enough program answer c a k R F W S l s p

------------------------------------------------------------------------
-- What came is a beginning

private
  ++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

-- Its pages, and the grants for them
granted : Taken → Nat
granted (_ for n after _ then x)        = n + granted x
granted (_ to _ looks _ after _ again x) = granted x
granted _                                = 0

at-first : (f : Policy) (answer : Answerer) (x : Taken) → (given x ≡ Before.rows-in (pages x) (resumed f answer x)) × (granted x ≡ Before.granted-in (pages x) (resumed f answer x))
at-first f answer (vs for n after _ then x)        = cong (vs ++_) (fst (at-first f answer x)) , cong (n +_) (snd (at-first f answer x))
at-first f answer (r to n looks c after _ again x) = at-first f answer x
at-first f answer (stops _ _ _ _ _ _ _)            = refl , refl
at-first f answer (undecided-after _ at _ _ _ _)   = refl , refl

prefix : (program : Program) (answer : Answerer) (m k R F W S : Nat) (l : Last) (s : So-far) → S ≤ m
       → Σ (List Row) λ later → Before.given (Before.run (limited m program) answer k R F W l s) ≡ given (run program answer k R F W S l s) ++ later
prefix program answer m k R F W S l s p = by (Earlier.stays (pages x) (resumed f answer x))
  where
  f = limited m program
  x = run program answer k R F W S l s
  by : (Σ (List Row) λ later → Before.given (resumed f answer x) ≡ Before.rows-in (pages x) (resumed f answer x) ++ later) → Σ (List Row) λ later → Before.given (Before.run f answer k R F W l s) ≡ given x ++ later
  by (later , e) = later , trans (cong Before.given (sym (goes-on program answer m k R F W S l s p))) (trans e (cong (_++ later) (sym (fst (at-first f answer x)))))

module _ (p t b c fuel : Nat) (o : Outcome Row) (is : o ≡ request (suc p) t b c fuel) (start : Nat) where
  open Sequences p t b c fuel o is start using (said ; rows-to)

  -- After m rows in all. From the start that is with 0.
  first-rows : (program : Program) (answer : Answerer) (k R F W S m : Nat) (l : Last) → let x = run program answer k R F W S l (said m) in
               rows-to m ++ given x ≡ rows-to (m + granted x)
  first-rows program answer k R F W S m l = trans (cong (rows-to m ++_) (trans (fst (at-first f answer x)) (cong (Before.rows-in (pages x)) same)))
      (trans (Earlier.Reader.each-prefix p t b c fuel o is start f answer k R F W m l (pages x)) (cong (λ n → rows-to (m + n)) (sym (trans (snd (at-first f answer x)) (cong (Before.granted-in (pages x)) same)))))
    where
    f = limited S program
    x = run program answer k R F W S l (said m)
    same = goes-on program answer S k R F W S l (said m) (≤-refl S)

------------------------------------------------------------------------
-- The account of the steps

private
  middle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  middle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

record Paid-for (k S : Nat) (x : Taken) : Set where
  field
    all-paid     : steps-in x + steps-left x ≡ S
    few-compared : compared-in x ≤ steps-in x
    calls-are    : calls x + Budget.commands (unspent x) ≡ k + in-vain x
    one-in-vain  : in-vain x ≤ 1

accounts : (program : Program) (answer : Answerer) (k R F W S : Nat) (l : Last) (s : So-far) → Paid-for k S (run program answer k R F W S l s)
accounts program answer = go
  where
  go : (k R F W S : Nat) (l : Last) (s : So-far) → Paid-for k S (run program answer k R F W S l s)
  go k R F W S l s@(so-far _ _ false _) = record { all-paid = refl ; few-compared = tt ; calls-are = sym (+-zero k) ; one-in-vain = tt }
  go k R F W S l s@(so-far _ _ true  _) = by (call program (budget k R F) W l S) refl
    where
    one-more : (k : Nat) → 1 + k ≡ k + 1
    one-more k = comm 1 k
    module _ (T d : Nat) (e : (S - T) + T ≡ S) (q : d ≤ S - T) where
      u = took (S - T) d
      granted-one : (n k R F W : Nat) → Paid-for k S (run-by program answer n u k R F W T l s)
      granted-one zero    k       R       F       W       = record { all-paid = e ; few-compared = q ; calls-are = one-more k ; one-in-vain = tt }
      granted-one (suc n) zero    R       F       W       = record { all-paid = e ; few-compared = q ; calls-are = refl ; one-in-vain = tt }
      granted-one (suc n) (suc k) R       zero    W       = record { all-paid = e ; few-compared = q ; calls-are = one-more (suc k) ; one-in-vain = tt }
      granted-one (suc n) (suc k) zero    (suc F) W       = record { all-paid = e ; few-compared = q ; calls-are = one-more (suc k) ; one-in-vain = tt }
      granted-one (suc n) (suc k) (suc R) (suc F) zero    = record { all-paid = e ; few-compared = q ; calls-are = one-more (suc k) ; one-in-vain = tt }
      granted-one (suc n) (suc k) (suc R) (suc F) (suc v) = with-page (metered (suc v) (next-question s (suc n′)) h)
        where
        n′ = smaller n R
        h  = answer k (next-question s (suc n′))
        -- One call more, with these steps
        more : (x : Taken) → Paid-for k T x → (y : Taken) → steps-in y ≡ (S - T) + steps-in x → steps-left y ≡ steps-left x → compared-in y ≡ d + compared-in x
             → calls y ≡ suc (calls x) → unspent y ≡ unspent x → in-vain y ≡ in-vain x → Paid-for (suc k) S y
        more x a y i j c m b w = record
          { all-paid     = trans (cong (_+ steps-left y) i) (trans (cong (((S - T) + steps-in x) +_) j) (trans (+-assoc (S - T) (steps-in x) (steps-left x)) (trans (cong ((S - T) +_) all-paid) e)))
          ; few-compared = subst (_≤ steps-in y) (sym c) (subst (d + compared-in x ≤_) (sym i) (≤-both d (S - T) (compared-in x) (steps-in x) q few-compared))
          ; calls-are    = trans (cong (_+ Budget.commands (unspent y)) m) (trans (cong (λ b → suc (calls x + Budget.commands b)) b) (trans (cong suc calls-are) (cong (suc k +_) (sym w))))
          ; one-in-vain  = subst (_≤ 1) (sym w) one-in-vain }
          where open Paid-for a
        with-page : (c : Checked) → Paid-for (suc k) S (checked program answer c n′ u k R F (suc v) T l s h)
        with-page ran-out               = record { all-paid = e ; few-compared = q ; calls-are = sym (+-zero (suc k)) ; one-in-vain = tt }
        with-page (finished (just r) V) = more _ (go k (suc R) F V T (refused r (suc n′) (page-in-last l)) s) _ refl refl refl refl refl refl
        with-page (finished nothing V)  = more _ (go k (R - n′) (suc F) (suc v) T (passed h) (further s (suc n′) h)) _ refl refl refl refl refl refl
    by : (a : Called) → call program (budget k R F) W l S ≡ a → Paid-for k S (run-with program answer a k R F W S l s)
    by (decided n T d) j = granted-one T d (minus-is S T (fst (no-more-left program (budget k R F) W l S j))) (snd (no-more-left program (budget k R F) W l S j)) n k R F W
    by (undecided d)   j = record { all-paid = +-zero S ; few-compared = subst (λ a → compares a ≤ S) j (all-compared program (budget k R F) W l S) ; calls-are = one-more k ; one-in-vain = tt }
