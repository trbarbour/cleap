{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35O, the theorems, for every equation, fuel, start, budget, limit on the work, and every policy.
--
--   `accounts`     whoever answers: each budget is what was used and what is left, the work, too, and none
--                  pays for another. The rows that were given out are those of one page as long as the passed
--                  grants together, the state is that page's, and the end is right (`Rightly`). If the check
--                  of a page isn't finished, that takes a command and all work, and nothing else;
--   `each-prefix`  the same rows for each beginning of a transcript;
--   `stays`        what a beginning gave out is given out in the end;
--   `agrees`       from the start they are the first ones of the answers under this fuel;
--   `goes-on`      if work is what ends it, CA34O's reader can go on from there: with that state, those
--                  budgets and that reply it gives the rest of what it would have given in one go;
--   `enough`       with refusals x (rows + 2) units it is never work that ends it, and so it is CA34O's reader
--                  (`as-before`);
--   `all-or-spent` with right answers and one refusal, rows + 2 units are enough for all rows, and none is used;
--   `no-halves`    an `affordable` policy never has a check that isn't finished;
--   `none-ever-is` at `none-ever` no larger fuel has another answer.
module CA35O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Outcome ; answers ; _≤_ ; ≤-refl)
open import Agda.Builtin.Nat using (_-_ ; _*_)
open import CA13D.Arithmetic using (+-assoc ; +-zero)
open import CA13D.Draws using (request)
open import CA19J.Runs using (≤-trans ; ≤-both ; +-suc)
open import CA21D.Checking using (smaller)
open import CA25M.Updates using (skip)
open import CA29O.Page
open import CA29O.Right using (module Pages)
open import CA31O.Sequence
open import CA31O.Right
open import CA32M.Steps using (module Numbers)
open Numbers using (smaller-is)
open import CA32O.Right using (Positive ; count)
open import CA33M.Lengths using (smaller-of ; minus-is ; comm ; up-to ; off-left)
open import CA33O.Adaptive as Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer ; none-ever ; standing)
import CA33O.Right as Before
open import CA34O.Budgeted as Budgeted using (Budget ; budget)
import CA34O.Right as Kept
open import CA35O.Meter
open import CA35O.Cost
open import CA35O.Metered

-- The cost of any page, and what `metered` says, without the page's parts
by-cost : (w : Nat) (q : Question) (h : Page) → (Σ Nat λ e → (w ≡ cost q h + e) × (metered w q h ≡ finished (verdict q h) e)) ⊎ ((suc w ≤ cost q h) × (metered w q h ≡ ran-out))
by-cost w (asks p t b c fuel start most) (page about rows next more end) = Checking.by-cost p t b c fuel start most about rows next more end w

length-asked : Question → Nat
length-asked (asks _ _ _ _ _ _ most) = most

costs-at-most : (q : Question) (h : Page) → cost q h ≤ suc (suc (length-asked q))
costs-at-most (asks p t b c fuel start most) (page about rows next more end) = Checking.at-most p t b c fuel start most about rows next more end

asks-for : (s : So-far) (n : Nat) → length-asked (next-question s n) ≡ n
asks-for (so-far (asks _ _ _ _ _ _ _) _ _ _) n = refl

minus-same : (a e : Nat) → (a + e) - e ≡ a
minus-same zero    zero    = refl
minus-same zero    (suc e) = minus-same zero e
minus-same (suc a) zero    = cong suc (+-zero a)
minus-same (suc a) (suc e) = trans (cong (_- e) (+-suc a e)) (minus-same (suc a) e)

private
  ++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

  ++-[] : {A : Set} (vs : List A) → vs ++ [] ≡ vs
  ++-[] []       = refl
  ++-[] (v ∷ vs) = cong (v ∷_) (++-[] vs)

module Reader (p t b c fuel : Nat) (o : Outcome Row) (is : o ≡ request (suc p) t b c fuel) (start : Nat) where
  open Sequences p t b c fuel o is start hiding (finished)
  open Pages p t b c fuel o is

  private
    goes-to : (m n : Nat) (h : Page) → verdict (next-question (said m) n) h ≡ nothing → (further (said m) n h ≡ said (m + n)) × (rows-to m ++ rows-of h ≡ rows-to (m + n))
    goes-to m n h e = trans (cong (further (said m) n) i) (said-further m n) , trans (cong (λ h → rows-to m ++ rows-of h) i) (rows-further m n)
      where i = accepted-page (next-to m) n h e

  -- Why it ends, after pages with m rows in all: what is said of the next page, the budgets, the work and
  -- the last reply is so.
  Rightly : Policy → Nat → Why → Budget → (work : Nat) → Last → Set
  Rightly policy m no-more-rows     b w l = (more-after m ≡ false) × (rows-to m ≡ skip start (answers o))
  Rightly policy m no-grant         b w l = (more-after m ≡ true) × (policy b w l ≡ 0)
  Rightly policy m (no-command _)   b w l = (more-after m ≡ true) × (Budget.commands b ≡ 0)
  Rightly policy m (no-refusal _)   b w l = (more-after m ≡ true) × (Budget.refusals b ≡ 0)
  Rightly policy m (no-row _)       b w l = (more-after m ≡ true) × (Budget.rows b ≡ 0)
  Rightly policy m (no-work _)      b w l = (more-after m ≡ true) × (w ≡ 0)
  Rightly policy m (unfinished n v) b w l = (more-after m ≡ true) × ((w ≡ 0) × (Σ Page λ h → suc v ≤ cost (next-question (said m) n) h))

  private
    -- What holds of all transcripts, if it holds of each end and is kept by each question. `Of` gets the
    -- length so far, the budgets, the work, and the last reply.
    Of : Set₁
    Of = (m k R F W : Nat) → Last → Taken → Set

    record Each (policy : Policy) (P : Of) : Set where
      field
        at-end    : (m k R F W : Nat) (l : Last) (y : Why) → halves y ≡ 0 → looks-of y ≡ 0 → Rightly policy m y (budget k R F) W l → P m k R F W l (stops y (said m) (budget k R F) W l)
        half-way  : (m n k R F W : Nat) (l : Last) → Rightly policy m (unfinished (suc n) W) (budget k (suc R) (suc F)) 0 l
                  → P m (suc k) (suc R) (suc F) W l (stops (unfinished (suc n) W) (said m) (budget k (suc R) (suc F)) 0 l)
        after-no  : (m n k R F v V : Nat) (l : Last) (r : Refusal) (x : Taken) → n ≤ R → v ≤ suc (suc (suc n))
                  → P m k (suc R) F V (refused r (suc n) (page-in-last l)) x → P m (suc k) (suc R) (suc F) (v + V) l (r to suc n looks v again x)
        after-yes : (m n k R F W : Nat) (l : Last) (h : Page) (x : Taken) → n ≤ R → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing
                  → P (m + suc n) k (R - n) (suc F) W (passed h) x → P m (suc k) (suc R) (suc F) W l (rows-of h for suc n then x)

    always : (policy : Policy) (answer : Answerer) (P : Of) → Each policy P → (k R F W m : Nat) (l : Last) → P m k R F W l (run policy answer k R F W l (said m))
    always policy answer P each = go
      where
      open Each each
      go : (k R F W m : Nat) (l : Last) → P m k R F W l (run policy answer k R F W l (said m))
      go k R F W m l = more? (more-after m) refl
        where
        granted : (n : Nat) → policy (budget k R F) W l ≡ n → more-after m ≡ true → P m k R F W l (run-by policy answer n k R F W l (said m))
        granted zero    i e = at-end m k R F W l no-grant refl refl (e , i)
        granted (suc n) i e = with-all k R F W
          where
          with-all : (k R F W : Nat) → P m k R F W l (run-by policy answer (suc n) k R F W l (said m))
          with-all zero    R       F       W       = at-end m 0 R F W l (no-command (suc n)) refl refl (e , refl)
          with-all (suc k) R       zero    W       = at-end m (suc k) R 0 W l (no-refusal (suc n)) refl refl (e , refl)
          with-all (suc k) zero    (suc F) W       = at-end m (suc k) 0 (suc F) W l (no-row (suc n)) refl refl (e , refl)
          with-all (suc k) (suc R) (suc F) zero    = at-end m (suc k) (suc R) (suc F) 0 l (no-work (suc n)) refl refl (e , refl)
          with-all (suc k) (suc R) (suc F) (suc w) = checked (by-cost U q h)
            where
            U  = suc w
            n′ = smaller n R
            q  = next-question (said m) (suc n′)
            h  = answer k q
            q≤R = snd (smaller-of n R)
            Next : Checked → Set
            Next d = P m (suc k) (suc R) (suc F) U l (run-with policy answer d n′ k R F U l (said m) h)
            checked : _ → Next (metered U q h)
            checked (inr (a , j))       = subst Next (sym j) (half-way m n′ k R F U l (e , (refl , (h , a))))
            checked (inl (V , (a , j))) = subst Next (sym j) (by (verdict q h) refl)
              where
              by : (v : Maybe Refusal) → verdict q h ≡ v → Next (finished v V)
              by nothing  i = after-yes m n′ k R F U l h _ q≤R e i
                (subst (λ s → P (m + suc n′) k (R - n′) (suc F) U (passed h) (run policy answer k (R - n′) (suc F) U (passed h) s)) (sym (fst (goes-to m (suc n′) h i))) (go k (R - n′) (suc F) U (m + suc n′) (passed h)))
              by (just r) i = subst (λ v → P m (suc k) (suc R) (suc F) U l (r to suc n′ looks v again run policy answer k (suc R) F V l′ (said m))) (sym (trans (cong (_- V) a) (minus-same (cost q h) V)))
                (subst (λ w → P m (suc k) (suc R) (suc F) w l (r to suc n′ looks cost q h again run policy answer k (suc R) F V l′ (said m))) (sym a)
                  (after-no m n′ k R F (cost q h) V l r _ q≤R (subst (λ n → cost q h ≤ suc (suc n)) (asks-for (said m) (suc n′)) (costs-at-most q h)) (go k (suc R) F V m l′)))
                where l′ = refused r (suc n′) (page-in-last l)
        more? : (d : Bool) → more-after m ≡ d → P m k R F W l (run-if policy answer d k R F W l (said m))
        more? false e = at-end m k R F W l no-more-rows refl refl (e , all-rows m e)
        more? true  e = granted (policy (budget k R F) W l) refl e

  --------------------------------------------------------------------
  -- Whoever answers

  well-ended : Policy → Nat → Taken → Set
  well-ended policy m (_ for _ then x)         = well-ended policy m x
  well-ended policy m (_ to _ looks _ again x) = well-ended policy m x
  well-ended policy m (stops y _ b w l)        = Rightly policy m y b w l

  record Accounts (policy : Policy) (m k R F W : Nat) (x : Taken) : Set where
    field
      positive      : Positive (realised x)
      by-commands   : count (realised x) + (refusals x + (half-done x + Budget.commands (unspent x))) ≡ k
      by-rows       : sum (realised x) + Budget.rows (unspent x) ≡ R
      by-refusals   : refusals x + Budget.refusals (unspent x) ≡ F
      by-work       : in-vain x + work-left x ≡ W
      prefix        : rows-to m ++ given x ≡ rows-to (m + sum (realised x))
      so            : reached x ≡ said (m + sum (realised x))
      rightly       : well-ended policy (m + sum (realised x)) x

  accounts : (policy : Policy) (answer : Answerer) (k R F W m : Nat) (l : Last) → Accounts policy m k R F W (run policy answer k R F W l (said m))
  accounts policy answer = always policy answer (λ m k R F W _ → Accounts policy m k R F W) record
    { at-end    = λ m k R F W l y i j r → at-once m k R F W y (budget k R F) W l r (cong (_+ k) i) refl refl (cong (_+ W) j)
    ; half-way  = λ m n k R F W l r → at-once m (suc k) (suc R) (suc F) W (unfinished (suc n) W) (budget k (suc R) (suc F)) 0 l r refl refl refl (+-zero W)
    ; after-no  = λ m n k R F v V l r x q u a → let open Accounts a in record
        { positive = positive ; by-commands = trans (+-suc (count (realised x)) (refusals x + (half-done x + Budget.commands (unspent x)))) (cong suc by-commands)
        ; by-rows = by-rows ; by-refusals = cong suc by-refusals ; by-work = trans (+-assoc v (in-vain x) (work-left x)) (cong (v +_) by-work) ; prefix = prefix ; so = so ; rightly = rightly }
    ; after-yes = one-page }
    where
    at-once : (m k R F W : Nat) (y : Why) (b : Budget) (w : Nat) (l : Last) → Rightly policy m y b w l → halves y + Budget.commands b ≡ k → Budget.rows b ≡ R → Budget.refusals b ≡ F → looks-of y + w ≡ W
            → Accounts policy m k R F W (stops y (said m) b w l)
    at-once m k R F W y b w l r i j f v = record
      { positive = tt ; by-commands = i ; by-rows = j ; by-refusals = f ; by-work = v
      ; prefix = trans (++-[] (rows-to m)) (cong rows-to there) ; so = cong said there ; rightly = subst (λ m → Rightly policy m y b w l) there r }
      where
      there : m ≡ m + 0
      there = sym (+-zero m)
    one-page : (m n k R F W : Nat) (l : Last) (h : Page) (x : Taken) → n ≤ R → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing
             → Accounts policy (m + suc n) k (R - n) (suc F) W x → Accounts policy m (suc k) (suc R) (suc F) W (rows-of h for suc n then x)
    one-page m n k R F W l h x q e j a = record
      { positive = positive ; by-commands = cong suc by-commands
      ; by-rows = cong suc (trans (+-assoc n (sum (realised x)) (Budget.rows (unspent x))) (trans (cong (n +_) by-rows) (trans (comm n (R - n)) (minus-is R n q))))
      ; by-refusals = by-refusals ; by-work = by-work
      ; prefix = trans (sym (++-assoc (rows-to m) (rows-of h) (given x))) (trans (cong (_++ given x) (snd (goes-to m (suc n) h j))) (trans prefix (cong rows-to there)))
      ; so = trans so (cong said there) ; rightly = subst (λ m → well-ended policy m x) there rightly }
      where
      open Accounts a
      there : (m + suc n) + sum (realised x) ≡ m + (suc n + sum (realised x))
      there = +-assoc m (suc n) (sum (realised x))

  -- After each step
  each-prefix : (policy : Policy) (answer : Answerer) (k R F W m : Nat) (l : Last) (j : Nat) → let x = run policy answer k R F W l (said m) in
                rows-to m ++ rows-in j x ≡ rows-to (m + granted-in j x)
  each-prefix policy answer k R F W m l = always policy answer (λ m k R F W l x → (j : Nat) → rows-to m ++ rows-in j x ≡ rows-to (m + granted-in j x)) record
    { at-end    = λ { m k R F W l y i j r zero → none m ; m k R F W l y i j r (suc _) → none m }
    ; half-way  = λ { m n k R F W l r zero → none m ; m n k R F W l r (suc _) → none m }
    ; after-no  = λ { m n k R F v V l r x q u a zero → none m ; m n k R F v V l r x q u a (suc j) → a j }
    ; after-yes = λ { m n k R F W l h x q e i a zero → none m ; m n k R F W l h x q e i a (suc j) →
        trans (sym (++-assoc (rows-to m) (rows-of h) (rows-in j x))) (trans (cong (_++ rows-in j x) (snd (goes-to m (suc n) h i))) (trans (a j) (cong rows-to (+-assoc m (suc n) (granted-in j x))))) } }
    k R F W m l
    where
    none : (m : Nat) → rows-to m ++ [] ≡ rows-to (m + 0)
    none m = trans (++-[] (rows-to m)) (cong rows-to (sym (+-zero m)))

  -- The looks at refused pages are at most the rows that these were asked for, and 2 for each.
  few-looks : (policy : Policy) (answer : Answerer) (k R F W m : Nat) (l : Last) → let x = run policy answer k R F W l (said m) in
              half-done x ≡ 0 → in-vain x ≤ rejected x + (refusals x + refusals x)
  few-looks policy answer = always policy answer (λ m k R F W l x → half-done x ≡ 0 → in-vain x ≤ rejected x + (refusals x + refusals x)) record
    { at-end    = λ m k R F W l y i j r _ → subst (_≤ 0) (sym j) tt
    ; half-way  = λ { m n k R F W l r () }
    ; after-no  = λ m n k R F v V l r x q u a i → subst (v + in-vain x ≤_) (sorted n (rejected x) (refusals x)) (≤-both v (suc (suc (suc n))) (in-vain x) (rejected x + (refusals x + refusals x)) u (a i))
    ; after-yes = λ m n k R F W l h x q e i a → a }
    where
    sorted : (n a f : Nat) → suc (suc (suc n)) + (a + (f + f)) ≡ (suc n + a) + (suc f + suc f)
    sorted n a f = trans (cong (λ z → suc (suc (suc z))) (sym (+-assoc n a (f + f)))) (cong suc (sym (trans (cong ((n + a) +_) (cong suc (+-suc f f))) (trans (+-suc (n + a) (suc (f + f))) (cong suc (+-suc (n + a) (f + f)))))))

  --------------------------------------------------------------------
  -- With right answers

  all-or-spent : (policy : Policy) (answer : Answerer) → ((b : Budget) (w : Nat) (g : Page) → 1 ≤ policy b w (passed g)) → ((k : Nat) (q : Question) → answer k q ≡ honest q)
               → (k R F W m : Nat) (g : Page) → R ≤ k → suc (suc R) ≤ W → let x = run policy answer k R (suc F) W (passed g) (said m) in
                 ((refusals x ≡ 0) × (work-left x ≡ W)) × ((rows-to m ++ given x ≡ skip start (answers o)) ⊎ (sum (realised x) ≡ R))
  all-or-spent policy answer some honestly k R F W m g p w = by (goes k R m g p w)
    where
    x = run policy answer k R (suc F) W (passed g) (said m)
    Ends : Nat → Taken → Set
    Ends m x = ((refusals x ≡ 0) × (work-left x ≡ W)) × ((rows-to m ++ given x ≡ skip start (answers o)) ⊎ (Budget.rows (unspent x) ≡ 0))
    by : Ends m x → _
    by (e , inl a) = e , inl a
    by (e , inr a) = e , inr (trans (sym (+-zero (sum (realised x)))) (trans (cong (sum (realised x) +_) (sym a)) (Accounts.by-rows (accounts policy answer k R (suc F) W m (passed g)))))
    goes : (k R m : Nat) (g : Page) → R ≤ k → suc (suc R) ≤ W → Ends m (run policy answer k R (suc F) W (passed g) (said m))
    goes k R m g p w = more? (more-after m) refl
      where
      granted : (n : Nat) → 1 ≤ n → more-after m ≡ true → Ends m (run-by policy answer n k R (suc F) W (passed g) (said m))
      granted zero    () e
      granted (suc n) s e = with-all k R W refl p w
        where
        with-all : (k R U : Nat) → U ≡ W → R ≤ k → suc (suc R) ≤ W → Ends m (run-by policy answer (suc n) k R (suc F) U (passed g) (said m))
        with-all zero    zero    U       u p w = (refl , u) , inr refl
        with-all (suc k) zero    U       u p w = (refl , u) , inr refl
        with-all zero    (suc R) U       u ()
        with-all (suc k) (suc R) zero    u p w = ⊥-elim (subst (suc (suc (suc R)) ≤_) (sym u) w)
        with-all (suc k) (suc R) (suc v) u p w = subst (λ d → Ends m (run-with policy answer d n′ k R F (suc v) (passed g) (said m) h)) (sym (checked (by-cost (suc v) q h))) (after u)
          where
          n′ = smaller n R
          q  = next-question (said m) (suc n′)
          h  = answer k q
          j : verdict q h ≡ nothing
          j = trans (cong (verdict q) (honestly k q)) (page-accepted (next-to m) (suc n′))
          enough : cost q h ≤ suc v
          enough = subst (cost q h ≤_) (sym u) (≤-trans (cost q h) (suc (suc (suc n′))) W (subst (λ n → cost q h ≤ suc (suc n)) (asks-for (said m) (suc n′)) (costs-at-most q h))
                     (≤-trans (suc (suc (suc n′))) (suc (suc (suc R))) W (snd (smaller-of n R)) w))
          back = suc v - cost q h
          checked : _ → metered (suc v) q h ≡ finished nothing back
          checked (inl (e , (a , i))) = trans i (trans (cong (λ v → finished v e) j) (cong (finished nothing) (sym (trans (cong (_- cost q h) (trans a (comm (cost q h) e))) (minus-same e (cost q h))))))
          checked (inr (a , _))       = ⊥-elim (not-both (cost q h) (suc v) enough a)
            where
            not-both : (a b : Nat) → a ≤ b → suc b ≤ a → ⊥
            not-both zero    b       p ()
            not-both (suc a) zero    ()
            not-both (suc a) (suc b) p q = not-both a b p q
          after : suc v ≡ W → Ends m (rows-of h for suc n′ then run policy answer k (R - n′) (suc F) (suc v) (passed h) (further (said m) (suc n′) h))
          after u = subst (λ U → Ends m (rows-of h for suc n′ then run policy answer k (R - n′) (suc F) U (passed h) (further (said m) (suc n′) h))) (sym u) (fst rest , longer (snd rest))
            where
            y = run policy answer k (R - n′) (suc F) W (passed h) (further (said m) (suc n′) h)
            less : R - n′ ≤ R
            less = subst (R - n′ ≤_) (minus-is R n′ (snd (smaller-of n R))) (up-to (R - n′) n′)
            rest : Ends (m + suc n′) y
            rest = subst (λ s → Ends (m + suc n′) (run policy answer k (R - n′) (suc F) W (passed h) s)) (sym (fst (goes-to m (suc n′) h j)))
              (goes k (R - n′) (m + suc n′) h (≤-trans (R - n′) R k less p) (≤-trans (suc (suc (R - n′))) (suc (suc (suc R))) W (≤-trans (R - n′) R (suc R) less (Numbers.up-from 1 R)) w))
            longer : _ → (rows-to m ++ (rows-of h ++ given y) ≡ skip start (answers o)) ⊎ (Budget.rows (unspent y) ≡ 0)
            longer (inl a) = inl (trans (sym (++-assoc (rows-to m) (rows-of h) (given y))) (trans (cong (_++ given y) (snd (goes-to m (suc n′) h j))) a))
            longer (inr a) = inr a
      more? : (d : Bool) → more-after m ≡ d → Ends m (run-if policy answer d k R (suc F) W (passed g) (said m))
      more? false e = (refl , refl) , inl (trans (++-[] (rows-to m)) (all-rows m e))
      more? true  e = granted (policy (budget k R (suc F)) W (passed g)) (some (budget k R (suc F)) W g) e

  --------------------------------------------------------------------
  -- The end of the rows, and the end of the search

  none-ever-is : (policy : Policy) (answer : Answerer) (k R F W m : Nat) (l : Last) → let x = run policy answer k R F W l (said m) in
                 standing (reached x) ≡ none-ever → (rows-to m ++ given x ≡ skip start (Before.Adapted.every p t b c fuel o is start)) × ((fuel′ : Nat) → fuel ≤ fuel′ → answers (request (suc p) t b c fuel′) ≡ Before.Adapted.every p t b c fuel o is start)
  none-ever-is policy answer k R F W m l e = trans prefix (fst known) , snd known
    where
    open Accounts (accounts policy answer k R F W m l)
    known = Before.Adapted.none-ever-is p t b c fuel o is start _ (trans (cong standing (sym so)) e)

  --------------------------------------------------------------------
  -- From the start

  from-the-start : (policy : Policy) (answer : Answerer) (k R F W : Nat) (x : Taken) → from-zero policy answer p t b c fuel start (budget k R F) W ≡ begun x → Accounts policy 0 k R F W x
  from-the-start policy answer k R F W x = by (by-cost W q g)
    where
    q = asks p t b c fuel start 0
    g = answer k q
    the-rows : Begun → Taken
    the-rows (begun x) = x
    the-rows _         = x
    by : _ → begun-if policy answer (metered W q g) (budget k R F) W g ≡ begun x → Accounts policy 0 k R F W x
    by (inr (_ , j)) i = no (trans (sym (cong (λ d → begun-if policy answer d (budget k R F) W g) j)) i)
      where
      no : not-checked ≡ begun x → _
      no ()
    by (inl (e , (_ , j))) i = with-page (verdict q g) refl (trans (sym (cong (λ d → begun-if policy answer d (budget k R F) W g) j)) i)
      where
      with-page : (v : Maybe Refusal) → verdict q g ≡ v → begun-if policy answer (finished v e) (budget k R F) W g ≡ begun x → Accounts policy 0 k R F W x
      with-page nothing  a i = subst (Accounts policy 0 k R F W) (trans (cong (λ s → run policy answer k R F W (passed g) (without-rows s)) (sym (accepted-page start 0 g a))) (cong the-rows i)) (accounts policy answer k R F W 0 (passed g))
      with-page (just _) a ()

  -- The rows given out are the first ones after `start`, as many as were granted or as there are.
  agrees : (policy : Policy) (answer : Answerer) (k R F W : Nat) (x : Taken) → from-zero policy answer p t b c fuel start (budget k R F) W ≡ begun x → given x ≡ take (sum (realised x)) (skip start (answers o))
  agrees policy answer k R F W x e = Accounts.prefix (from-the-start policy answer k R F W x e)

------------------------------------------------------------------------
-- An end takes nothing back

-- In any transcript, also one that no reader gives
stays : (j : Nat) (x : Taken) → Σ (List Row) λ later → given x ≡ rows-in j x ++ later
stays zero    x                         = given x , refl
stays (suc j) (vs for n then x)         = fst (stays j x) , trans (cong (vs ++_) (snd (stays j x))) (sym (++-assoc vs (rows-in j x) (fst (stays j x))))
stays (suc j) (_ to _ looks _ again x)  = stays j x
stays (suc j) (stops _ _ _ _ _)         = [] , refl

------------------------------------------------------------------------
-- Where work is what ends it

goes-on : (f : Budgeted.Policy) (answer : Answerer) (k R F W : Nat) (l : Last) (s : So-far) → resumed f answer (run (blind f) answer k R F W l s) ≡ Budgeted.run f answer k R F l s
goes-on f answer = go
  where
  go : (k R F W : Nat) (l : Last) (s : So-far) → resumed f answer (run (blind f) answer k R F W l s) ≡ Budgeted.run f answer k R F l s
  go k R F W l s@(so-far _ _ false _) = refl
  go k R F W l s@(so-far _ _ true  _) = granted (f (budget k R F) l) k R F W
    where
    granted : (n k R F W : Nat) → resumed f answer (run-by (blind f) answer n k R F W l s) ≡ Budgeted.run-by f answer n k R F l s
    granted zero    k       R       F       W       = refl
    granted (suc n) zero    R       F       W       = refl
    granted (suc n) (suc k) R       zero    W       = refl
    granted (suc n) (suc k) zero    (suc F) W       = refl
    granted (suc n) (suc k) (suc R) (suc F) zero    = refl
    granted (suc n) (suc k) (suc R) (suc F) (suc v) = checked (by-cost (suc v) q h)
      where
      n′ = smaller n R
      q  = next-question s (suc n′)
      h  = answer k q
      Same : Checked → Set
      Same d = resumed f answer (run-with (blind f) answer d n′ k R F (suc v) l s h) ≡ Budgeted.run-with f answer (verdict q h) n′ k R F l s h
      checked : _ → Same (metered (suc v) q h)
      checked (inr (_ , j))       = subst Same (sym j) (cong (λ n → Budgeted.ask f answer n k R F l s) (smaller-is n′ R (snd (smaller-of n R))))
      checked (inl (V , (_ , j))) = subst Same (sym j) (by (verdict q h))
        where
        by : (r : Maybe Refusal) → resumed f answer (run-with (blind f) answer (finished r V) n′ k R F (suc v) l s h) ≡ Budgeted.run-with f answer r n′ k R F l s h
        by nothing  = cong (rows-of h Budgeted.for suc n′ then_) (go k (R - n′) (suc F) (suc v) (passed h) (further s (suc n′) h))
        by (just r) = cong (r Budgeted.to suc n′ again_) (go k (suc R) F V (refused r (suc n′) (page-in-last l)) s)

-- Is it work that ends it?
for-work : Taken → Bool
for-work (_ for _ then x)         = for-work x
for-work (_ to _ looks _ again x) = for-work x
for-work (stops y _ _ _ _)        = by y
  where
  by : Why → Bool
  by (no-work _)      = true
  by (unfinished _ _) = true
  by _                = false

private
  more-each : (f : Nat) {a b : Nat} → a ≤ b → f * a ≤ f * b
  more-each zero            p = tt
  more-each (suc f) {a} {b} p = ≤-both a b (f * a) (f * b) p (more-each f p)

  not-both : (a b : Nat) → a ≤ b → suc b ≤ a → ⊥
  not-both zero    b       p ()
  not-both (suc a) zero    ()
  not-both (suc a) (suc b) p q = not-both a b p q

-- For any policy, also one that looks at the work
enough : (policy : Policy) (answer : Answerer) (k R F W : Nat) (l : Last) (s : So-far) → F * suc (suc R) ≤ W → for-work (run policy answer k R F W l s) ≡ false
enough policy answer = go
  where
  go : (k R F W : Nat) (l : Last) (s : So-far) → F * suc (suc R) ≤ W → for-work (run policy answer k R F W l s) ≡ false
  go k R F W l s@(so-far _ _ false _) p = refl
  go k R F W l s@(so-far _ _ true  _) p = granted (policy (budget k R F) W l) k R F W p
    where
    granted : (n k R F W : Nat) → F * suc (suc R) ≤ W → for-work (run-by policy answer n k R F W l s) ≡ false
    granted zero    k       R       F       W       p = refl
    granted (suc n) zero    R       F       W       p = refl
    granted (suc n) (suc k) R       zero    W       p = refl
    granted (suc n) (suc k) zero    (suc F) W       p = refl
    granted (suc n) (suc k) (suc R) (suc F) zero    ()
    granted (suc n) (suc k) (suc R) (suc F) (suc v) p = checked (by-cost U q h)
      where
      U  = suc v
      G  = suc (suc (suc R))
      n′ = smaller n R
      q  = next-question s (suc n′)
      h  = answer k q
      few : cost q h ≤ G
      few = ≤-trans (cost q h) (suc (suc (suc n′))) G (subst (λ n → cost q h ≤ suc (suc n)) (asks-for s (suc n′)) (costs-at-most q h)) (snd (smaller-of n R))
      Good : Checked → Set
      Good d = for-work (run-with policy answer d n′ k R F U l s h) ≡ false
      checked : _ → Good (metered U q h)
      checked (inr (a , _))       = ⊥-elim (not-both (cost q h) U (≤-trans (cost q h) G U few (≤-trans G (G + F * G) U (up-to G (F * G)) p)) a)
      checked (inl (V , (a , j))) = subst Good (sym j) (by (verdict q h))
        where
        by : (r : Maybe Refusal) → Good (finished r V)
        by nothing  = go k (R - n′) (suc F) U (passed h) (further s (suc n′) h) (≤-trans (suc F * suc (suc (R - n′))) (suc F * G) U
                        (more-each (suc F) {suc (suc (R - n′))} {G} (≤-trans (R - n′) R (suc R) (subst (R - n′ ≤_) (minus-is R n′ (snd (smaller-of n R))) (up-to (R - n′) n′)) (Numbers.up-from 1 R))) p)
        by (just r) = go k (suc R) F V (refused r (suc n′) (page-in-last l)) s (off-left (cost q h) (≤-trans (cost q h + F * G) (G + F * G) (cost q h + V)
                        (≤-both (cost q h) G (F * G) (F * G) few (≤-refl (F * G))) (subst (G + F * G ≤_) a p)))

as-before : (f : Budgeted.Policy) (answer : Answerer) (k R F W : Nat) (l : Last) (s : So-far) → F * suc (suc R) ≤ W → let x = run (blind f) answer k R F W l s in
            (for-work x ≡ false) × (resumed f answer x ≡ Budgeted.run f answer k R F l s)
as-before f answer k R F W l s p = enough (blind f) answer k R F W l s p , goes-on f answer k R F W l s

------------------------------------------------------------------------
-- A policy that asks for what it can check

no-halves : (f : Policy) (answer : Answerer) (k R F W : Nat) (l : Last) (s : So-far) → half-done (run (affordable f) answer k R F W l s) ≡ 0
no-halves f answer = go
  where
  go : (k R F W : Nat) (l : Last) (s : So-far) → half-done (run (affordable f) answer k R F W l s) ≡ 0
  go k R F W l s@(so-far _ _ false _) = refl
  go k R F W l s@(so-far _ _ true  _) = granted (affordable f (budget k R F) W l) k R F W (snd (smaller-of (f (budget k R F) W l) (W - 2)))
    where
    granted : (n k R F W : Nat) → n ≤ W - 2 → half-done (run-by (affordable f) answer n k R F W l s) ≡ 0
    granted zero    k       R       F       W       p = refl
    granted (suc n) zero    R       F       W       p = refl
    granted (suc n) (suc k) R       zero    W       p = refl
    granted (suc n) (suc k) zero    (suc F) W       p = refl
    granted (suc n) (suc k) (suc R) (suc F) zero    p = refl
    granted (suc n) (suc k) (suc R) (suc F) (suc v) p = checked (by-cost (suc v) q h)
      where
      n′ = smaller n R
      q  = next-question s (suc n′)
      h  = answer k q
      two-more : (w : Nat) → suc n ≤ w - 2 → suc (suc (suc n)) ≤ w
      two-more zero          ()
      two-more (suc zero)    ()
      two-more (suc (suc w)) p = p
      Good : Checked → Set
      Good d = half-done (run-with (affordable f) answer d n′ k R F (suc v) l s h) ≡ 0
      checked : _ → Good (metered (suc v) q h)
      checked (inr (a , _))       = ⊥-elim (not-both (cost q h) (suc v) (≤-trans (cost q h) (suc (suc (suc n′))) (suc v) (subst (λ n → cost q h ≤ suc (suc n)) (asks-for s (suc n′)) (costs-at-most q h))
                                      (≤-trans (suc (suc (suc n′))) (suc (suc (suc n))) (suc v) (fst (smaller-of n R)) (two-more (suc v) p))) a)
      checked (inl (V , (_ , j))) = subst Good (sym j) (by (verdict q h))
        where
        by : (r : Maybe Refusal) → Good (finished r V)
        by nothing  = go k (R - n′) (suc F) (suc v) (passed h) (further s (suc n′) h)
        by (just r) = go k (suc R) F V (refused r (suc n′) (page-in-last l)) s
