{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34O, the theorems, for every equation, fuel, start, budget, and every policy.
--
--   `accounts`     whoever answers: each budget is what was used and what is left, and none pays for another.
--                  The rows that were given out are those of one page as long as the passed grants together,
--                  the state is that page's, and the end is right (`Rightly`). The refused pages were asked
--                  for no more than all rows of the budget, each;
--   `each-prefix`  the same rows for each beginning of a transcript, whether its last page passed or not;
--   `stays`        what a beginning gave out is given out in the end;
--   `agrees`       from the start they are the first ones of the answers under this fuel;
--   `realises`     without its refusals the transcript is CA32O's, for the list of the passed grants;
--   `all-or-spent` with right answers, a policy that gives no 0 after a page that passed, as many commands
--                  as rows and one refusal: nothing is refused, and all rows come, or as many as the budget
--                  has;
--   `for-ever`     if every page is refused, a policy that never gives 0 uses all commands or all refusals,
--                  and nothing else changes;
--   `as-before`    with enough rows and refusals it is CA33O's reader;
--   `none-ever-is` at `none-ever` no larger fuel has another answer. At `none-yet` that isn't said.
module CA34O.Right where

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
import CA32O.Schedule as Listed
open import CA33M.Lengths using (smaller-of ; minus-is ; comm ; up-to)
open import CA33O.Adaptive as Adaptive using (Last ; passed ; refused ; page-in-last ; Answerer ; none-ever ; standing)
import CA33O.Right as Before
open import CA34O.Budgeted

module Kept (p t b c fuel : Nat) (o : Outcome Row) (is : o ≡ request (suc p) t b c fuel) (start : Nat) where
  open Sequences p t b c fuel o is start
  open Pages p t b c fuel o is

  private
    goes-to : (m n : Nat) (h : Page) → verdict (next-question (said m) n) h ≡ nothing → (further (said m) n h ≡ said (m + n)) × (rows-to m ++ rows-of h ≡ rows-to (m + n))
    goes-to m n h e = trans (cong (further (said m) n) i) (said-further m n) , trans (cong (λ h → rows-to m ++ rows-of h) i) (rows-further m n)
      where i = accepted-page (next-to m) n h e

    ++-assoc : {A : Set} (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
    ++-assoc []       vs ws = refl
    ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

    ++-[] : {A : Set} (vs : List A) → vs ++ [] ≡ vs
    ++-[] []       = refl
    ++-[] (v ∷ vs) = cong (v ∷_) (++-[] vs)

    -- What holds of all transcripts, if it holds of each end and is kept by each question. `Of` gets the rows
    -- so far, the three budgets, and the last reply.
    Of : Set₁
    Of = (m k R F : Nat) → Last → Taken → Set

    record Each (policy : Policy) (P : Of) : Set where
      field
        at-end     : (m k R F : Nat) (l : Last) → more-after m ≡ false → P m k R F l (no-more-rows (said m) (budget k R F))
        at-zero    : (m k R F : Nat) (l : Last) → more-after m ≡ true → policy (budget k R F) l ≡ 0 → P m k R F l (no-grant (said m) (budget k R F) l)
        no-more-k  : (m n R F : Nat) (l : Last) → more-after m ≡ true → P m 0 R F l (no-command (said m) (budget 0 R F) (suc n) l)
        no-more-F  : (m n k R : Nat) (l : Last) → more-after m ≡ true → P m (suc k) R 0 l (no-refusal (said m) (budget (suc k) R 0) (suc n) l)
        no-more-R  : (m n k F : Nat) (l : Last) → more-after m ≡ true → P m (suc k) 0 (suc F) l (no-row (said m) (budget (suc k) 0 (suc F)) (suc n) l)
        after-no   : (m n k R F : Nat) (l : Last) (r : Refusal) (x : Taken) → n ≤ R → P m k (suc R) F (refused r (suc n) (page-in-last l)) x → P m (suc k) (suc R) (suc F) l (r to suc n again x)
        after-yes  : (m n k R F : Nat) (l : Last) (h : Page) (x : Taken) → n ≤ R → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing
                   → P (m + suc n) k (R - n) (suc F) (passed h) x → P m (suc k) (suc R) (suc F) l (rows-of h for suc n then x)

    always : (policy : Policy) (answer : Answerer) (P : Of) → Each policy P → (k R F m : Nat) (l : Last) → P m k R F l (run policy answer k R F l (said m))
    always policy answer P each = go
      where
      open Each each
      go : (k R F m : Nat) (l : Last) → P m k R F l (run policy answer k R F l (said m))
      go k R F m l = more? (more-after m) refl
        where
        granted : (n : Nat) → policy (budget k R F) l ≡ n → more-after m ≡ true → P m k R F l (run-by policy answer n k R F l (said m))
        granted zero    i e = at-zero m k R F l e i
        granted (suc n) i e = with-all k R F
          where
          with-all : (k R F : Nat) → P m k R F l (run-by policy answer (suc n) k R F l (said m))
          with-all zero    R       F       = no-more-k m n R F l e
          with-all (suc k) R       zero    = no-more-F m n k R l e
          with-all (suc k) zero    (suc F) = no-more-R m n k F l e
          with-all (suc k) (suc R) (suc F) = checked (verdict (next-question (said m) (suc n′)) h) refl
            where
            n′ = smaller n R
            h  = answer k (next-question (said m) (suc n′))
            checked : (v : Maybe Refusal) → verdict (next-question (said m) (suc n′)) h ≡ v → P m (suc k) (suc R) (suc F) l (run-with policy answer v n′ k R F l (said m) h)
            checked (just r) j = after-no m n′ k R F l r _ (snd (smaller-of n R)) (go k (suc R) F m (refused r (suc n′) (page-in-last l)))
            checked nothing  j = after-yes m n′ k R F l h _ (snd (smaller-of n R)) e j
              (subst (λ s → P (m + suc n′) k (R - n′) (suc F) (passed h) (run policy answer k (R - n′) (suc F) (passed h) s)) (sym (fst (goes-to m (suc n′) h j))) (go k (R - n′) (suc F) (m + suc n′) (passed h)))
        more? : (d : Bool) → more-after m ≡ d → P m k R F l (run-if policy answer d k R F l (said m))
        more? false e = at-end m k R F l e
        more? true  e = granted (policy (budget k R F) l) refl e

  --------------------------------------------------------------------
  -- Whoever answers

  -- Why it ends, after pages with m rows in all
  Rightly : Policy → Nat → Taken → Set
  Rightly policy m (_ for _ then x)     = Rightly policy m x
  Rightly policy m (_ to _ again x)     = Rightly policy m x
  Rightly policy m (no-more-rows _ _)   = (more-after m ≡ false) × (rows-to m ≡ skip start (answers o))
  Rightly policy m (no-grant _ b l)     = (more-after m ≡ true) × (policy b l ≡ 0)
  Rightly policy m (no-command _ b _ _) = (more-after m ≡ true) × (Budget.commands b ≡ 0)
  Rightly policy m (no-refusal _ b _ _) = (more-after m ≡ true) × (Budget.refusals b ≡ 0)
  Rightly policy m (no-row _ b _ _)     = (more-after m ≡ true) × (Budget.rows b ≡ 0)

  record Accounts (policy : Policy) (m k R F : Nat) (x : Taken) : Set where
    field
      positive      : Positive (realised x)
      by-commands   : count (realised x) + (refusals x + Budget.commands (unspent x)) ≡ k
      by-rows       : sum (realised x) + Budget.rows (unspent x) ≡ R
      by-refusals   : refusals x + Budget.refusals (unspent x) ≡ F
      in-vain       : rejected x ≤ refusals x * R
      prefix        : rows-to m ++ given x ≡ rows-to (m + sum (realised x))
      so            : reached x ≡ said (m + sum (realised x))
      rightly       : Rightly policy (m + sum (realised x)) x

  accounts : (policy : Policy) (answer : Answerer) (k R F m : Nat) (l : Last) → Accounts policy m k R F (run policy answer k R F l (said m))
  accounts policy answer = always policy answer (λ m k R F _ → Accounts policy m k R F) record
    { at-end    = λ m k R F l e → at-once m k R F _ (e , all-rows m e) refl refl refl refl refl refl
    ; at-zero   = λ m k R F l e i → at-once m k R F _ (e , i) refl refl refl refl refl refl
    ; no-more-k = λ m n R F l e → at-once m 0 R F _ (e , refl) refl refl refl refl refl refl
    ; no-more-F = λ m n k R l e → at-once m (suc k) R 0 _ (e , refl) refl refl refl refl refl refl
    ; no-more-R = λ m n k F l e → at-once m (suc k) 0 (suc F) _ (e , refl) refl refl refl refl refl refl
    ; after-no  = λ m n k R F l r x q a → let open Accounts a in record
        { positive = positive ; by-commands = trans (+-suc (count (realised x)) (refusals x + Budget.commands (unspent x))) (cong suc by-commands)
        ; by-rows = by-rows ; by-refusals = cong suc by-refusals ; in-vain = ≤-both (suc n) (suc R) (rejected x) (refusals x * suc R) q in-vain ; prefix = prefix ; so = so ; rightly = rightly }
    ; after-yes = one-page }
    where
    at-once : (m k R F : Nat) (x : Taken) → Rightly policy m x → realised x ≡ [] → refusals x ≡ 0 → unspent x ≡ budget k R F → rejected x ≡ 0 → given x ≡ [] → reached x ≡ said m → Accounts policy m k R F x
    at-once m k R F x w r f u j g s = record
      { positive = subst Positive (sym r) tt
      ; by-commands = trans (cong (λ ns → count ns + (refusals x + Budget.commands (unspent x))) r) (trans (cong (_+ Budget.commands (unspent x)) f) (cong Budget.commands u))
      ; by-rows = trans (cong (λ ns → sum ns + Budget.rows (unspent x)) r) (cong Budget.rows u)
      ; by-refusals = trans (cong (_+ Budget.refusals (unspent x)) f) (cong Budget.refusals u)
      ; in-vain = subst (_≤ refusals x * R) (sym j) tt
      ; prefix = trans (cong (rows-to m ++_) g) (trans (++-[] (rows-to m)) (cong rows-to there)) ; so = trans s (cong said there) ; rightly = subst (λ m → Rightly policy m x) there w }
      where
      there : m ≡ m + sum (realised x)
      there = trans (sym (+-zero m)) (cong (λ ns → m + sum ns) (sym r))
    one-page : (m n k R F : Nat) (l : Last) (h : Page) (x : Taken) → n ≤ R → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing
             → Accounts policy (m + suc n) k (R - n) (suc F) x → Accounts policy m (suc k) (suc R) (suc F) (rows-of h for suc n then x)
    one-page m n k R F l h x q e j a = record
      { positive = positive ; by-commands = cong suc by-commands
      ; by-rows = cong suc (trans (+-assoc n (sum (realised x)) (Budget.rows (unspent x))) (trans (cong (n +_) by-rows) (trans (comm n (R - n)) (minus-is R n q))))
      ; by-refusals = by-refusals
      ; in-vain = ≤-trans (rejected x) (refusals x * (R - n)) (refusals x * suc R) in-vain (more-each (refusals x) (≤-trans (R - n) (n + (R - n)) (suc R) (Numbers.up-from n (R - n))
                    (subst (_≤ suc R) (trans (sym (minus-is R n q)) (comm (R - n) n)) (Numbers.up-from 1 R))))
      ; prefix = trans (sym (++-assoc (rows-to m) (rows-of h) (given x))) (trans (cong (_++ given x) (snd (goes-to m (suc n) h j))) (trans prefix (cong rows-to there)))
      ; so = trans so (cong said there) ; rightly = subst (λ m → Rightly policy m x) there rightly }
      where
      open Accounts a
      there : (m + suc n) + sum (realised x) ≡ m + (suc n + sum (realised x))
      there = +-assoc m (suc n) (sum (realised x))
      more-each : (f : Nat) {a b : Nat} → a ≤ b → f * a ≤ f * b
      more-each zero            p = tt
      more-each (suc f) {a} {b} p = ≤-both a b (f * a) (f * b) p (more-each f p)

  --------------------------------------------------------------------
  -- After each step

  each-prefix : (policy : Policy) (answer : Answerer) (k R F m : Nat) (l : Last) (j : Nat) → let x = run policy answer k R F l (said m) in
                rows-to m ++ rows-in j x ≡ rows-to (m + granted-in j x)
  each-prefix policy answer k R F m l = always policy answer (λ m k R F l x → (j : Nat) → rows-to m ++ rows-in j x ≡ rows-to (m + granted-in j x)) record
    { at-end    = λ { m k R F l e zero → none m ; m k R F l e (suc j) → none m }
    ; at-zero   = λ { m k R F l e i zero → none m ; m k R F l e i (suc j) → none m }
    ; no-more-k = λ { m n R F l e zero → none m ; m n R F l e (suc j) → none m }
    ; no-more-F = λ { m n k R l e zero → none m ; m n k R l e (suc j) → none m }
    ; no-more-R = λ { m n k F l e zero → none m ; m n k F l e (suc j) → none m }
    ; after-no  = λ { m n k R F l r x q a zero → none m ; m n k R F l r x q a (suc j) → a j }
    ; after-yes = λ { m n k R F l h x q e i a zero → none m ; m n k R F l h x q e i a (suc j) →
        trans (sym (++-assoc (rows-to m) (rows-of h) (rows-in j x))) (trans (cong (_++ rows-in j x) (snd (goes-to m (suc n) h i))) (trans (a j) (cong rows-to (+-assoc m (suc n) (granted-in j x))))) } }
    k R F m l
    where
    none : (m : Nat) → rows-to m ++ [] ≡ rows-to (m + 0)
    none m = trans (++-[] (rows-to m)) (cong rows-to (sym (+-zero m)))

  --------------------------------------------------------------------
  -- As a list of grants

  realises : (policy : Policy) (answer : Answerer) (k R F m : Nat) (l : Last) → let x = run policy answer k R F l (said m) in
             Listed.along honest (realised x) (said m) ≡ Adaptive.as-listed (forget x)
  realises policy answer = always policy answer (λ m k R F l x → Listed.along honest (realised x) (said m) ≡ Adaptive.as-listed (forget x)) record
    { at-end    = λ m k R F l e → stops m e
    ; at-zero   = λ m k R F l e i → stops m e
    ; no-more-k = λ m n R F l e → stops m e
    ; no-more-F = λ m n k R l e → stops m e
    ; no-more-R = λ m n k F l e → stops m e
    ; after-no  = λ m n k R F l r x q a → a
    ; after-yes = one-page }
    where
    stops : (m : Nat) {d : Bool} → more-after m ≡ d → Listed.along-if honest (more-after m) [] (said m) ≡ Listed.along-if honest d [] (said m)
    stops m e = cong (λ d → Listed.along-if honest d [] (said m)) e
    one-page : (m n k R F : Nat) (l : Last) (h : Page) (x : Taken) → n ≤ R → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing
             → Listed.along honest (realised x) (said (m + suc n)) ≡ Adaptive.as-listed (forget x) → Listed.along honest (suc n ∷ realised x) (said m) ≡ (rows-of h Listed.then Adaptive.as-listed (forget x))
    one-page m n k R F l h x q e j a = trans (cong (λ d → Listed.along-if honest d (suc n ∷ realised x) (said m)) e)
      (trans (cong (λ v → Listed.along-with honest v n (realised x) (said m) r) (page-accepted (next-to m) (suc n)))
        (trans (cong (λ s → rows-of r Listed.then Listed.along honest (realised x) s) (said-further m (suc n)))
          (trans (cong (rows-of r Listed.then_) a) (cong (λ h → rows-of h Listed.then Adaptive.as-listed (forget x)) (sym (accepted-page (next-to m) (suc n) h j))))))
      where r = right-page (said m) (suc n)

  --------------------------------------------------------------------
  -- With right answers

  -- The one that has nothing left of its rows has had them all.
  all-or-spent : (policy : Policy) (answer : Answerer) → ((b : Budget) (g : Page) → 1 ≤ policy b (passed g)) → ((k : Nat) (q : Question) → answer k q ≡ honest q)
               → (k R F m : Nat) (g : Page) → R ≤ k → let x = run policy answer k R (suc F) (passed g) (said m) in
                 (refusals x ≡ 0) × ((rows-to m ++ given x ≡ skip start (answers o)) ⊎ (sum (realised x) ≡ R))
  all-or-spent policy answer some honestly k R F m g p = by (goes k R m g p)
    where
    x = run policy answer k R (suc F) (passed g) (said m)
    Ends : Nat → Taken → Set
    Ends m x = (refusals x ≡ 0) × ((rows-to m ++ given x ≡ skip start (answers o)) ⊎ (Budget.rows (unspent x) ≡ 0))
    by : Ends m x → _
    by (e , inl a) = e , inl a
    by (e , inr a) = e , inr (trans (sym (+-zero (sum (realised x)))) (trans (cong (sum (realised x) +_) (sym a)) (Accounts.by-rows (accounts policy answer k R (suc F) m (passed g)))))
    goes : (k R m : Nat) (g : Page) → R ≤ k → Ends m (run policy answer k R (suc F) (passed g) (said m))
    goes k R m g p = more? (more-after m) refl
      where
      granted : (n : Nat) → 1 ≤ n → more-after m ≡ true → Ends m (run-by policy answer n k R (suc F) (passed g) (said m))
      granted zero    () e
      granted (suc n) s e = with-both k R p
        where
        with-both : (k R : Nat) → R ≤ k → Ends m (run-by policy answer (suc n) k R (suc F) (passed g) (said m))
        with-both zero    zero    p = refl , inr refl
        with-both (suc k) zero    p = refl , inr refl
        with-both zero    (suc R) ()
        with-both (suc k) (suc R) p = subst (λ v → Ends m (run-with policy answer v n′ k R F (passed g) (said m) h)) (sym j) (fst rest , longer (snd rest))
          where
          n′ = smaller n R
          q  = next-question (said m) (suc n′)
          h  = answer k q
          j : verdict q h ≡ nothing
          j = trans (cong (verdict q) (honestly k q)) (page-accepted (next-to m) (suc n′))
          y = run policy answer k (R - n′) (suc F) (passed h) (further (said m) (suc n′) h)
          rest : Ends (m + suc n′) y
          rest = subst (λ s → Ends (m + suc n′) (run policy answer k (R - n′) (suc F) (passed h) s)) (sym (fst (goes-to m (suc n′) h j)))
            (goes k (R - n′) (m + suc n′) h (≤-trans (R - n′) R k (subst (R - n′ ≤_) (minus-is R n′ (snd (smaller-of n R))) (up-to (R - n′) n′)) p))
          longer : _ → (rows-to m ++ (rows-of h ++ given y) ≡ skip start (answers o)) ⊎ (Budget.rows (unspent y) ≡ 0)
          longer (inl a) = inl (trans (sym (++-assoc (rows-to m) (rows-of h) (given y))) (trans (cong (_++ given y) (snd (goes-to m (suc n′) h j))) a))
          longer (inr a) = inr a
      more? : (d : Bool) → more-after m ≡ d → Ends m (run-if policy answer d k R (suc F) (passed g) (said m))
      more? false e = refl , inl (trans (++-[] (rows-to m)) (all-rows m e))
      more? true  e = granted (policy (budget k R (suc F)) (passed g)) (some (budget k R (suc F)) g) e

  --------------------------------------------------------------------
  -- With refusals only

  for-ever : (policy : Policy) (answer : Answerer) → ((b : Budget) (l : Last) → 1 ≤ policy b l) → ((k n : Nat) (s : So-far) → Σ Refusal λ r → verdict (next-question s (suc n)) (answer k (next-question s (suc n))) ≡ just r)
           → (k R F m : Nat) (l : Last) → more-after m ≡ true → let x = run policy answer k (suc R) F l (said m) in
             ((given x ≡ []) × (reached x ≡ said m)) × ((Budget.rows (unspent x) ≡ suc R) × (refusals x ≡ smaller k F))
  for-ever policy answer some never k R F m l e = go k F l
    where
    Stuck : Nat → Nat → Taken → Set
    Stuck k F x = ((given x ≡ []) × (reached x ≡ said m)) × ((Budget.rows (unspent x) ≡ suc R) × (refusals x ≡ smaller k F))
    one-more : (a b : Nat) → suc (smaller a b) ≡ smaller (suc a) (suc b)
    one-more a b with a Agda.Builtin.Nat.< b
    ... | true  = refl
    ... | false = refl
    nought : (a : Nat) → 0 ≡ smaller 0 a
    nought zero    = refl
    nought (suc a) = refl
    go : (k F : Nat) (l : Last) → Stuck k F (run policy answer k (suc R) F l (said m))
    go k F l = subst (λ d → Stuck k F (run-if policy answer d k (suc R) F l (said m))) (sym e) (granted (policy (budget k (suc R) F) l) (some (budget k (suc R) F) l))
      where
      granted : (n : Nat) → 1 ≤ n → Stuck k F (run-by policy answer n k (suc R) F l (said m))
      granted zero    ()
      granted (suc n) s = with-both k F
        where
        with-both : (k F : Nat) → Stuck k F (run-by policy answer (suc n) k (suc R) F l (said m))
        with-both zero    F       = (refl , refl) , (refl , nought F)
        with-both (suc k) zero    = (refl , refl) , (refl , refl)
        with-both (suc k) (suc F) = subst (λ v → Stuck (suc k) (suc F) (run-with policy answer v n′ k R F l (said m) (answer k (next-question (said m) (suc n′))))) (sym (snd (never k n′ (said m))))
          (fst rest , (fst (snd rest) , trans (cong suc (snd (snd rest))) (one-more k F)))
          where
          n′ = smaller n R
          rest = go k F (refused (fst (never k n′ (said m))) (suc n′) (page-in-last l))

  --------------------------------------------------------------------
  -- The end of the rows, and the end of the search

  none-ever-is : (policy : Policy) (answer : Answerer) (k R F m : Nat) (l : Last) → let x = run policy answer k R F l (said m) in
                 standing (reached x) ≡ none-ever → (rows-to m ++ given x ≡ skip start (Before.Adapted.every p t b c fuel o is start)) × ((fuel′ : Nat) → fuel ≤ fuel′ → answers (request (suc p) t b c fuel′) ≡ Before.Adapted.every p t b c fuel o is start)
  none-ever-is policy answer k R F m l e = trans prefix (fst known) , snd known
    where
    open Accounts (accounts policy answer k R F m l)
    known = Before.Adapted.none-ever-is p t b c fuel o is start _ (trans (cong standing (sym so)) e)

  --------------------------------------------------------------------
  -- From the start

  from-the-start : (policy : Policy) (answer : Answerer) (k R F : Nat) (x : Taken) → from-zero policy answer p t b c fuel start (budget k R F) ≡ begun x → Accounts policy 0 k R F x
  from-the-start policy answer k R F x = by (verdict (asks p t b c fuel start 0) g) refl
    where
    g = answer k (asks p t b c fuel start 0)
    the-rows : Begun → Taken
    the-rows (begun x)     = x
    the-rows (not-begun _) = x
    by : (v : Maybe Refusal) → verdict (asks p t b c fuel start 0) g ≡ v → begun-if policy answer v (budget k R F) g ≡ begun x → Accounts policy 0 k R F x
    by nothing  e i = subst (Accounts policy 0 k R F) (trans (cong (λ s → run policy answer k R F (passed g) (without-rows s)) (sym (accepted-page start 0 g e))) (cong the-rows i)) (accounts policy answer k R F 0 (passed g))
    by (just _) e ()

  -- The rows given out are the first ones after `start`, as many as were granted or as there are.
  agrees : (policy : Policy) (answer : Answerer) (k R F : Nat) (x : Taken) → from-zero policy answer p t b c fuel start (budget k R F) ≡ begun x → given x ≡ take (sum (realised x)) (skip start (answers o))
  agrees policy answer k R F x e = Accounts.prefix (from-the-start policy answer k R F x e)

------------------------------------------------------------------------
-- A refusal takes nothing back

-- In any transcript, also one that no reader gives
stays : (j : Nat) (x : Taken) → Σ (List Row) λ later → given x ≡ rows-in j x ++ later
stays zero    x                    = given x , refl
stays (suc j) (vs for n then x)    = fst (stays j x) , trans (cong (vs ++_) (snd (stays j x))) (sym (assoc vs (rows-in j x) (fst (stays j x))))
  where
  assoc : (us vs ws : List Row) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  assoc []       vs ws = refl
  assoc (u ∷ us) vs ws = cong (u ∷_) (assoc us vs ws)
stays (suc j) (r to n again x)     = stays j x
stays (suc j) (no-more-rows _ _)   = [] , refl
stays (suc j) (no-grant _ _ _)     = [] , refl
stays (suc j) (no-command _ _ _ _) = [] , refl
stays (suc j) (no-refusal _ _ _ _) = [] , refl
stays (suc j) (no-row _ _ _ _)     = [] , refl

------------------------------------------------------------------------
-- With enough rows and refusals nothing is new

-- G is the largest grant of a policy that doesn't look at the budgets.
as-before : (policy : Adaptive.Policy) (answer : Answerer) (G : Nat) → ((l : Last) → policy l ≤ G)
          → (k R F : Nat) (l : Last) (s : So-far) → k * G ≤ R → k ≤ F → forget (run (blind policy) answer k R F l s) ≡ Adaptive.run policy answer k l s
as-before policy answer G most = go
  where
  go : (k R F : Nat) (l : Last) (s : So-far) → k * G ≤ R → k ≤ F → forget (run (blind policy) answer k R F l s) ≡ Adaptive.run policy answer k l s
  go k R F l s@(so-far _ _ false _) p q = refl
  go k R F l s@(so-far _ _ true  _) p q = granted (policy l) (most l) k R F p q
    where
    granted : (n : Nat) → n ≤ G → (k R F : Nat) → k * G ≤ R → k ≤ F → forget (run-by (blind policy) answer n k R F l s) ≡ Adaptive.run-by policy answer n k l s
    granted zero    g k       R       F       p q = refl
    granted (suc n) g zero    R       F       p q = refl
    granted (suc n) g (suc k) R       zero    p ()
    granted (suc n) g (suc k) zero    (suc F) p q = ⊥-elim (≤-trans (suc n) G 0 g (≤-trans G (G + k * G) 0 (up-to G (k * G)) p))
    granted (suc n) g (suc k) (suc R) (suc F) p q = trans (cong (λ n → forget (ask (blind policy) answer n k R F l s)) (smaller-is n R n≤R)) (checked (verdict (next-question s (suc n)) h))
      where
      h = answer k (next-question s (suc n))
      all : suc n + k * G ≤ suc R
      all = ≤-trans (suc n + k * G) (G + k * G) (suc R) (≤-both (suc n) G (k * G) (k * G) g (≤-refl (k * G))) p
      n≤R : n ≤ R
      n≤R = ≤-trans n (n + k * G) R (up-to n (k * G)) all
      checked : (v : Maybe Refusal) → forget (run-with (blind policy) answer v n k R F l s h) ≡ Adaptive.run-with policy answer v n k l s h
      checked (just r) = cong (r Adaptive.to suc n again_) (go k (suc R) F _ s (≤-trans (k * G) (suc n + k * G) (suc R) (Numbers.up-from (suc n) (k * G)) all) q)
      checked nothing  = cong (rows-of h Adaptive.for suc n then_) (go k (R - n) (suc F) (passed h) (further s (suc n) h) (Numbers.rest-covered n (k * G) R all) (≤-trans k F (suc F) q (Numbers.up-from 1 F)))
